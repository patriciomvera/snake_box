import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34779 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 90117) (lf 90117)) (node (lf 3288670245) (lf 8264952087519248678956) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 140752723230734) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141302345474265) (lf 1153043560733065242) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 11476983951) (lf 98964100251700) (lf 11476983951) (lf 11476983951)) (node (lf 8707800064226900869260) (lf 1022408385884373028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 1153030367398641702) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 981896877006602316) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992464) (lf 1153035866433257532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832328845) (lf 139650460008506) (lf 14832328845) (lf 14832328845)) (node (lf 12685058221) (lf 8486529212276024311894) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 7674566188674247294990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1720444884026638398))) (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 963864884029325356) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1022439171136667668) (lf 15638012103) (lf 15638012103)) (node (lf 1892579) (lf 8560118000500578123808) (lf 1892579) (lf 1892579))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703057) (lf 1080962874669400116) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1022421580158320678) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056429) (lf 1153024870511509552) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 963883578008715342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 140752723771472) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818463007429755056) (lf 990900782826569796) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282450497676) (lf 125358150811726) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228358193) (lf 9298194964217533874272) (lf 4228358193) (lf 4228358193)) (node (lf 1826911) (lf 1153040261392826382) (lf 1826911) (lf 1826911)) (lf 141304358904033))) (node (node (node (lf 1613957) (lf 3260741) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1135001672419835948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 1044959918186889238) (lf 14698520779) (lf 14698520779)) (node (lf 1612349146718330950) (lf 8191291205416773091360) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 8412634134196832010298) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 124809335144496) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501005) (lf 1044956071641022512) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972959257) (lf 112162266251316) (lf 5972959257) (lf 5972959257)) (node (lf 101717040857240) (lf 1035941172046774350) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076770979996205891734) (lf 7674485122781442850828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024101) (lf 999920077514719312) (lf 1024101) (lf 1024101))) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 8191201126827155750932) (lf 140202833862871) (lf 140202833862871)) (lf 3227913))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 8412634130898297126964) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301387) (lf 140752723329050) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642343) (lf 6936804524210208047140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 112155823800327) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 8855365009061525962828) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1022431477239513148) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 1153035866164822072) (lf 7584211023) (lf 7584211023))) (node (node (lf 1270046982567772170) (lf 125356540198966) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548349) (lf 1135030259721961556) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 8560117989505461846028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056411)) (node (node (lf 10846928731713944436742) (lf 139653010145376) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1026930679425286276) (lf 1022399588314824718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 1153022669743390742) (lf 53332287299617) (lf 53332287299617)) (lf 3195157)))) (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 7046832169) (lf 9297996777246626889772) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 141302345474209) (lf 8560036935707285307424) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 16040583311) (lf 8412697181293080428596) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 1022421580024102948) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 140752253665318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182836929063844724740) (lf 1035945571099918422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 8855464088253328293964) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385237) (lf 1044959921273897028) (lf 5973385237) (lf 5973385237)) (node (lf 13577312604388730732592) (lf 999920076172542012) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832378005) (lf 119860458373196) (lf 14832378005) (lf 14832378005)) (node (lf 1135011022429913260) (lf 1035945570093285462) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956382669815962) (lf 7305658328797149446158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358887647))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 94566053740588) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1022405086409916438) (lf 14564335817) (lf 14564335817)) (node (lf 7047258181) (lf 990895282852429856) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021453) (lf 3482023) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 918834387595395126) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 1022435873809694758) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 7969876242132420296752) (lf 1958091) (lf 1958091))) (node (node (lf 7896026202252887867526) (lf 11543412780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 8855419053356566134862) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 8560226106682844512324) (lf 2023603) (lf 2023603))) (node (node (lf 6509830161) (lf 138552290541646) (lf 6509830161) (lf 6509830161)) (node (lf 4228259873) (lf 9298194966416557129828) (lf 4228259873) (lf 4228259873)) (node (lf 53332690001999) (lf 1153049057485979662) (lf 53332690001999) (lf 53332690001999)) (lf 141304291885280))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8043600170231632674868) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1022408385213284378) (lf 13893197963) (lf 13893197963)) (node (lf 128108608413863) (lf 8191327234213792120864) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1008908577555513402) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1022420481854636088) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 7674692312553558081592) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393367) (lf 123157382692916) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1008923970718318676) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 7674512144379207122956) (lf 53332287348821) (lf 53332287348821)) (node (lf 827445) (lf 1153049061915164752) (lf 827445) (lf 827445))) (node (node (lf 88255274414891845003001860) (lf 14362280022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1022420478901846028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 8191291198819703324692) (lf 140202699612367) (lf 140202699612367)) (lf 3178765))) (node (node (node (lf 1646727) (lf 3424597) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 8265069185507607035956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 1022418281220735008) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642341) (lf 8191291207615796346916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252850316) (lf 1026932871938015239) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 828761849185206420) (lf 981896874993287244) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178579089) (lf 1044959920737026108) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 140752253812792) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 138550679928886) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1135032458745249876) (lf 33539064504365) (lf 33539064504365)) (node (lf 123159866687640) (lf 8191291194421656813580) (lf 123159866687640) (lf 123159866687640)) (lf 141304224653501)) (node (node (lf 12282306727) (lf 15436021862) (lf 12282306727) (lf 12282306727)) (node (lf 56630687948871) (lf 1022408384407977998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401054597152) (lf 1153035863883120662) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326229)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 8043699245025388494892) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 141302345375905) (lf 7969786161343779700768) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 9298167918430513791028) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 52232104501263) (lf 1022435873675477028) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 7969822198936891752496) (lf 909421) (lf 909421))) (node (node (lf 12147925139) (lf 1035951068658057312) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 1080976068808933452) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 124809335324742) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 1153049060572987452) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12684796045) (lf 131955086458956) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 9371954915616207143002) (lf 8523341879) (lf 8523341879)) (node (lf 139103053766861) (lf 1153024868229808142) (lf 139103053766861) (lf 139103053766861)) (lf 140203773386943))) (node (node (node (lf 7158066364012550996100) (lf 3309885) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400971) (lf 963864886311043116) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 1022418280549646358) (lf 1663051) (lf 1663051)) (node (lf 130307766132901) (lf 990896382364074016) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 100063611879478) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781587041621250719886) (lf 140752723427366) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056395) (lf 990906279042613296) (lf 2056395) (lf 2056395))) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 8412724217184495861838) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 17181728988) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8560226107782356140102) (lf 1859795) (lf 1859795))) (node (node (lf 123156108083344) (lf 15033172052) (lf 123156108083344) (lf 123156108083344)) (node (lf 3825606689) (lf 9298240003512342544486) (lf 3825606689) (lf 3825606689)) (node (lf 69825364451415) (lf 1153006176934510612) (lf 69825364451415) (lf 69825364451415)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 7527109350565335220276) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 140752253616160) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 1089620) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 1144016568389894202) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 1022431476971077688) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676909) (lf 7674701319752812838968) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877013) (lf 12080578612) (lf 14563877013) (lf 14563877013)) (node (lf 11584834534455803985946) (lf 117655797940308) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287332425) (lf 6493974566855176880140) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783927) (lf 1153049062452035672) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229502117) (lf 131956025983066) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1022431474018287628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621479638) (lf 1153043560330412052) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293453))) (node (node (node (lf 1646737) (lf 3211609) (lf 1646737) (lf 1646737)) (node (lf 12819243179) (lf 927840487338524724) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 1022425977802244128) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500738601) (lf 6789194543922755797030) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 117656804573268) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1080976068271833164) (lf 34638441930791) (lf 34638441930791)) (node (lf 8265082710607389065360) (lf 1022425979815510078) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 1153025970828460092) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797013) (lf 12482936890) (lf 10805797013) (lf 10805797013)) (node (lf 8389107757) (lf 131949449314388) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 140752253452300) (lf 1794139) (lf 1794139)) (lf 1153060609606910140)) (node (node (lf 127005875298467) (lf 16912449656) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 1022421578547707918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212065) (lf 1153049058022850582) (lf 123710025212065) (lf 123710025212065)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 7896134299634698403884) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1022425976996937748) (lf 7047159881) (lf 7047159881)) (node (lf 9445746397716005126304) (lf 7674674284960909033504) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42334217707533) (lf 3359083) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 9298185932829023305780) (lf 3288703017) (lf 3288703017)) (node (lf 122609573945543) (lf 140752723410980) (lf 122609573945543) (lf 122609573945543)) (node (lf 614443) (lf 7674692308155511570480) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 125352379449351) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 1035941170838667342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540282755513507862) (lf 1022435876628267088) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 9445818464107210014896) (lf 990910678028714046) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 846764701211852940) (lf 13825114190) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325179) (lf 8486529217773582450784) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1153030365788028942) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 9371927868729675431980) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1022431474689376278) (lf 6107521091) (lf 6107521091)) (node (lf 8707908163813707907236) (lf 1153029267484344352) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 12148170915) (lf 1026920778652483638) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 1022424879364341808) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 990910677089189936) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 138550008840236) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974313) (lf 8855464089352839921742) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 140754334498910) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024121) (lf 1153043563685855302) (lf 1024121) (lf 1024121))) (node (node (lf 11476967587) (lf 983124) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022398488668962828) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 1153012774004375572) (lf 123710025195735) (lf 123710025195735)) (lf 3547567))) (node (node (node (lf 598033) (lf 3490125) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1022435873004388378) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 6936768495413189017636) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 16912449543) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 927853679062138956) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573321) (lf 140752723574840) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 1153030368606601272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822190145161576596) (lf 112162400469046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 1080983764853276756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865689) (lf 7674638245168773726220) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 1153049062854688862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 1044959917515800588) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1153009475603660822) (lf 1843297) (lf 1843297)) (lf 3244303))) (node (node (node (lf 7379454317793767374980) (lf 3359067) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040468647) (lf 1008905279020630068) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 1022439171941974048) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 990893084231794726) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161191059) (lf 125351037140999) (lf 14161191059) (lf 14161191059)) (node (lf 1396149973103861798) (lf 963882478497087564) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 8855446076609772716176) (lf 1044959920871243838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2089199) (lf 7969930291925018607676) (lf 2089199) (lf 2089199))) (node (node (lf 10403094669) (lf 126456320278586) (lf 10403094669) (lf 10403094669)) (node (lf 139100906021045) (lf 9298140915524447191126) (lf 139100906021045) (lf 139100906021045)) (node (lf 190221619118106) (lf 6124994650483552600078) (lf 190221619118106) (lf 190221619118106)) (lf 2089087)) (node (node (lf 2751782949) (lf 7527082324569524437036) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1022435872199081998) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345490641) (lf 1153030366593335322) (lf 141302345490641) (lf 141302345490641)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 810742498980167724) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 140754333843470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709890961569) (lf 1153049058291286042) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9597722763) (lf 3162463) (lf 9597722763) (lf 9597722763)) (node (lf 12819193999) (lf 1135006070466052148) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132620) (lf 1022413883442593828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388457) (lf 8191291208715307974694) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161240211) (lf 1026938369496236039) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 8412724216084984234060) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 1022435875822960708) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 990910677894496316) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832607387) (lf 113263388508236) (lf 14832607387) (lf 14832607387)) (node (lf 139100905971885) (lf 8855464093750886432854) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956933029675162) (lf 8191075022739054264334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358953199))) (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 981879282807242796) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1044959918052671508) (lf 14027399365) (lf 14027399365)) (node (lf 1859779) (lf 1153022670414479392) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 1144013269855305780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 113813078204559) (lf 1022424878693253158) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941707) (lf 7674701315354766327856) (lf 1941707) (lf 1941707))) (node (node (lf 118209782145171) (lf 102266124582956) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 9298122896727891165262) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 140754334384208) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 8560181070686570725444) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853150860) (lf 126457662455886) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228358177) (lf 9372081019704308629600) (lf 4228358177) (lf 4228358177)) (node (lf 53332690034775) (lf 999920073085534222) (lf 53332690034775) (lf 53332690034775)) (lf 141304224686305))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 6863008549512073887796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 140752723296278) (lf 13758980235) (lf 13758980235)) (node (lf 1612349146718330918) (lf 8560226086891635212320) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 2214731791) (lf 3383707) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 918836586618650682) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434513) (lf 1044959919931719728) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315497005) (lf 140752253747248) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 113261777895476) (lf 5973155865) (lf 5973155865)) (node (lf 833265998702641304) (lf 9298194954321929224270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798002144061472918) (lf 1152999579327774732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024085) (lf 1044956073788506192) (lf 1024085) (lf 1024085))) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 1153024868632461332) (lf 140202833862863) (lf 140202833862863)) (lf 3260681))) (node (node (node (lf 1187975) (lf 3260753) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8855355988668131672116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1022407286104293408) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243913) (lf 990893084097576996) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879587985) (lf 963882479503720524) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 927853681478058060) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 1022435875286089788) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735143) (lf 8191327247407931654200) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064574753816586) (lf 126456051843126) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094124085) (lf 1035953265466703956) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297449857048) (lf 1153022669072302092) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2056379)) (node (node (lf 10847144904496058220550) (lf 126459138850916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878448541828) (lf 1022401787338113038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315920) (lf 1153024868766679062) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227925)))) (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 7600977387255553949740) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 141302345441489) (lf 1153012774809681952) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 981883682867068980) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 52232238784583) (lf 1022424878559035428) (lf 52232238784583) (lf 52232238784583)) (node (lf 1049465172316979368) (lf 1153043561538371622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981044251920580612) (lf 1080981567373705302) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 1026932873280389196) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522401300) (lf 140752723673156) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057856721) (lf 1044956072446328892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684894349) (lf 123158993305676) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1080981566367072342) (lf 1564735) (lf 1564735)) (node (lf 123709890977997) (lf 1153012773601722382) (lf 123709890977997) (lf 123709890977997)) (lf 141304358887615))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 1135001672419541036) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1022407285433204758) (lf 15638077641) (lf 15638077641)) (node (lf 7047258149) (lf 8191201133424225517600) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758505101) (lf 3506545) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 927841586850152502) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 124809335062566) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958059) (lf 1153029268558086192) (lf 1958059) (lf 1958059))) (node (node (lf 963870386017198214) (lf 117659287601196) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655849) (lf 981897976518230094) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 140752723837016) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 1153035866970128452) (lf 2056419) (lf 2056419))) (node (node (lf 1297089471455625232) (lf 139651802185806) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094107697) (lf 1080989262948466788) (lf 4094107697) (lf 4094107697)) (node (lf 69825498701911) (lf 5903633724897170210836) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124345056))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 8264961099116549947444) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 1022413882771505178) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 1153040262600785952) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3506559) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1026922976333430842) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192721) (lf 1022421581366280248) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 990895284463042616) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877015) (lf 125356405981236) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 1026938369496236116) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 7969660049559096819724) (lf 66526426882133) (lf 66526426882133)) (node (lf 696373) (lf 999920078051590232) (lf 696373) (lf 696373))) (node (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 1153035863748902932) (lf 140202699579599) (lf 140202699579599)) (lf 3195149))) (node (node (node (lf 1253509) (lf 3408215) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 8412643138097551884340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1022420480244023328) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454227529) (lf 140752253648932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 112158239719429) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 1008918473160163404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132506252353737) (lf 140752723607612) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 1153043562746331192) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111115) (lf 139650191573046) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 1144039658134208596) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311374549144) (lf 1153035863212032012) (lf 119311374549144) (lf 119311374549144)) (lf 141304224522429)) (node (node (lf 15503532199) (lf 139653412798566) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 1022413881966198798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212121) (lf 1153040261929697302) (lf 123710025212121) (lf 123710025212121)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 8265060173910305767468) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1022420479438716948) (lf 7047028805) (lf 7047028805)) (node (lf 9445746397716005191888) (lf 990888685782564896) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624369291) (lf 3424615) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176731336846) (lf 8486529193584326639668) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 124809335046180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 990893084902883376) (lf 893003) (lf 893003))) (node (node (lf 12147957909) (lf 1035953267547095140) (lf 12147957909) (lf 12147957909)) (node (lf 135802505322647) (lf 963883575726997582) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1022439174492110918) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 990906279982137406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832279693) (lf 13691191372) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705591) (lf 8855464095949909688410) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 1153025967741452302) (lf 14832853197) (lf 14832853197)) (lf 9445881521099734106334))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 9298122878036193493036) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 1022420479572934678) (lf 5302231115) (lf 5302231115)) (node (lf 128108474179749) (lf 8191210140623480274976) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1215980696489771014) (lf 3187075) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1080961228892078224) (lf 963870383869182006) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092566125297806) (lf 1022418282294476848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056363) (lf 8191291214212866113584) (lf 2056363) (lf 2056363))) (node (node (lf 2214797335) (lf 126455380754476) (lf 2214797335) (lf 2214797335)) (node (lf 8120639541) (lf 9298167932724164952142) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 17181925596) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 1153035867104346182) (lf 1859763) (lf 1859763))) (node (node (lf 1335331) (lf 15301640276) (lf 1335331) (lf 1335331)) (node (lf 1441185969646010416) (lf 1135033558257041510) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 69825364451407) (lf 6789122476433113088020) (lf 69825364451407) (lf 69825364451407)) (lf 3227907))) (node (node (node (lf 1630343) (lf 3375437) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 7600896326860307644468) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 1022424877887946778) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 1153043561135718432) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 1106004) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 963872582892437562) (lf 4094074901) (lf 4094074901)) (node (lf 101553901350691461164236816) (lf 1022435875017654328) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 990896383974686776) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416458905) (lf 138550545711156) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 1008926169741606996) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769429) (lf 7674566187574735667212) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 1044957174105440350) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641602578041397330052) (lf 14630715482) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1022435872064864268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621479630) (lf 1153049057888632852) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326221))) (node (node (node (lf 1384601) (lf 3227993) (lf 1384601) (lf 1384601)) (node (lf 11879669903) (lf 9298086853637220974644) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 1022431475360464928) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 7674638259462424887334) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 123151745449991) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 112158239785036) (lf 34638441930775) (lf 34638441930775)) (node (lf 8855378520966094717072) (lf 1022431477373730878) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 8191237177614407335996) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797005) (lf 117660227125306) (lf 10805797005) (lf 10805797005)) (node (lf 11658900734477227950124) (lf 139646433427540) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 190221820584010) (lf 1153043559793541132) (lf 190221820584010) (lf 190221820584010)) (lf 1153060609606779068)) (node (node (lf 15503646887) (lf 17046683768) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 1022424877082640398) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 1153009475872096282) (lf 123710025179345) (lf 123710025179345)) (lf 3293463)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 8412643133699505373228) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1022431474555158548) (lf 13490512069) (lf 13490512069)) (node (lf 9445746397715736690848) (lf 7969822190140798730272) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9887652990688889487364) (lf 3391851) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 9371972909123995729972) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1022413883576811558) (lf 114912858267791) (lf 114912858267791)) (node (lf 1630363545496010794) (lf 7969840213335401267248) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 10256777027746147745798) (lf 125353386246244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925142) (lf 8043744299713359953998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540279456911376406) (lf 124809335406672) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 8892402629997261095088) (lf 999920076306759742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990879889287708812) (lf 117661569302606) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325175) (lf 8855464099248444571744) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 990906276760911886) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054))) (node (node (node (lf 1155205) (lf 3178821) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 1022435872735952918) (lf 6107521035) (lf 6107521035)) (node (lf 1044961022799544484) (lf 8560181050895361425440) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 8855473083357955145782) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 1022425978875985968) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 8191327243009885143088) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825410069) (lf 139649520484396) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 1026933972792016974) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 140753059471464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991333) (lf 1153049061244076102) (lf 991333) (lf 991333))) (node (node (lf 12013838499) (lf 16912449620) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 7674638249566820237332) (lf 123710025195727) (lf 123710025195727)) (lf 3383707))) (node (node (node (lf 335897) (lf 3440975) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 7600977391653600460852) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386436) (lf 124809334964250) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454243941) (lf 7674638258362913259556) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940559) (lf 16912539772) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 8043708269816829296716) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 1022421581634715708) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 7969930289725995352120) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 113261912113206) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1026943867054456916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769417) (lf 1153018271025725452) (lf 66526963769417) (lf 66526963769417)) (lf 1693419987324829752)) (node (node (lf 8412526040113757855876) (lf 131956428636256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 140752723214348) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 7305658333195195957270) (lf 53332690018385) (lf 53332690018385)) (lf 3260687))) (node (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 1026919677798547508) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 1044959918857977888) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404901) (lf 8560118003799113007142) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 125353386082388) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 8265123241897275113548) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698602707) (lf 140752723623998) (lf 14698602707) (lf 14698602707)) (node (lf 1958095) (lf 990906279847919676) (lf 1958095) (lf 1958095))) (node (node (lf 12684845205) (lf 131953878499386) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 7305586271203111387150) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 210015244632158)) (node (node (lf 3288670247) (lf 7600869300864496861228) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 124809334865934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025113761) (lf 7969930273233320935450) (lf 123710025113761) (lf 123710025113761)) (lf 3244315))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 9297969755648862617644) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1022399588717477908) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 1153011675298037792) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10403029131) (lf 3277151) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 1144013269855010868) (lf 12819161231) (lf 12819161231)) (node (lf 8707854107422429315212) (lf 1022418281489170468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 1153035864956862502) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855446073854818779212) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380672499858) (lf 124809335308356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510795824) (lf 8191327249606954909756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805747853) (lf 13690896460) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 1026938370838528086) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 1153009475066789902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304358953183))) (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 1417387) (lf 1008900880974118956) (lf 1417387) (lf 1417387)) (node (lf 14564270277) (lf 140752723279892) (lf 14564270277) (lf 14564270277)) (node (lf 1859747) (lf 7674692299359418548256) (lf 1859747) (lf 1859747))) (node (node (lf 11610988683) (lf 3441009) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 837769591886659638) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 1022425978204897318) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941675) (lf 990896383437815856) (lf 1941675) (lf 1941675))) (node (node (lf 819738705199775878) (lf 112161729380396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655861) (lf 9371909873022863589454) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 124809335472216) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1153030369411907652) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 131955220676686) (lf 1318945) (lf 1318945)) (node (lf 4228325425) (lf 8855473108646722584676) (lf 4228325425) (lf 4228325425)) (node (lf 53332690034767) (lf 140752253468686) (lf 53332690034767) (lf 53332690034767)) (lf 1157564759124345056))) (node (node (node (lf 122887) (lf 3342661) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 7600878312461798129716) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 1022405086678351898) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 1153035864554209312) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473615) (lf 3408255) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 8412643141396086767674) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 140752723509296) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 1153043562209460272) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893333) (lf 12080283700) (lf 10268893333) (lf 10268893333)) (node (lf 101717040758936) (lf 1144027563506466894) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798001593970114710) (lf 5903624713299868942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024053) (lf 140752254009424) (lf 1024053) (lf 1024053))) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 1153030366190682132) (lf 122610245099727) (lf 122610245099727)) (lf 3293449))) (node (node (node (lf 1253511) (lf 3342673) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 918833288083767348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1022408385615937568) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243881) (lf 8560118002699601379364) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14027071633) (lf 1008918473160097799) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571364) (lf 9298086866831360507980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 132506252353741) (lf 124809335242812) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 1153040264211398712) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 131953610063926) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 1080989262411497556) (lf 4094124077) (lf 4094124077)) (node (lf 123159866687688) (lf 1153024868095590412) (lf 123159866687688) (lf 123159866687688)) (lf 2072701)) (node (node (lf 88859811120682653817520134) (lf 131956697071716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649892996) (lf 1022405085873045518) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401457315872) (lf 1153030366324899862) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277077)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 918828887621337132) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 123709622460577) (lf 6936768493214165762080) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369638) (lf 8412724202890844700724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523106831) (lf 1022425978070679588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110232232) (lf 7010591507102250238000) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 83418980840614172431630340) (lf 117656804851798) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 8855473095452583051340) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 1022431477910601798) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 140752253845564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832377997) (lf 125358016593996) (lf 14832377997) (lf 14832377997)) (node (lf 4228341815) (lf 1144031961552978006) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218715) (lf 1153018271159943182) (lf 139103322218715) (lf 139103322218715)) (lf 141304358756543))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 8043744281021662281772) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 57731139018789) (lf 1153024869437767712) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 16174686353) (lf 1026920777310175286) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 1022439172344627238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859787) (lf 1153030368069730352) (lf 1859787) (lf 1859787))) (node (node (lf 963870385950048390) (lf 119858310889516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639543) (lf 9298140911126400680014) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 124809469722718) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 140752253911108) (lf 2056403) (lf 2056403))) (node (node (lf 15100813465) (lf 14362001492) (lf 15100813465) (lf 15100813465)) (node (lf 4094107681) (lf 9298240002412830916708) (lf 4094107681) (lf 4094107681)) (node (lf 69825498701903) (lf 6789077440436839301140) (lf 69825498701903) (lf 69825498701903)) (lf 141304291786976))) (node (node (node (lf 1171591) (lf 3260743) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 8486322028001467220020) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 1022418280818081818) (lf 14698504331) (lf 14698504331)) (node (lf 135805189808295) (lf 999920074293493792) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3539327) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 102262635135034) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553310987325458780586000) (lf 1022424879901212728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484325) (lf 8191201146618365050936) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780629) (lf 126455917625396) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371881812010) (lf 1035945568885194836) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 53332287348809) (lf 1153002877862707212) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783975) (lf 140752254074968) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 1022424876948422668) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918371161194702) (lf 1153040261795479572) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244301))) (node (node (node (lf 1253521) (lf 3424599) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 8486430114392524308532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1022421579755667488) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227497) (lf 1153043561404153892) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 112158239719431) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163456660) (lf 1026932871938080844) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 132506252353681) (lf 140754334220348) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 1153049060304551992) (lf 16175194319) (lf 16175194319))) (node (node (lf 14698373275) (lf 112162668904506) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 1080990361923141716) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 1153040261258608652) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104127525053)) (node (node (lf 12282290339) (lf 16107110512) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 1022418280012775438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 140752253534230) (lf 123710025212113) (lf 123710025212113)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 8855355984270085161004) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1022421578950361108) (lf 5973352521) (lf 5973352521)) (node (lf 8302034753247350751392) (lf 8191147090228696973344) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176328683662) (lf 8855464075059188760628) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858300615) (lf 1022439172210409508) (lf 114912858300615) (lf 114912858300615)) (node (lf 909387) (lf 8560118009296671146032) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 1035953267681312868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1008919572671791182) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1044959921408114758) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419117745) (lf 8560226103384309628990) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832607381) (lf 138552156323916) (lf 14832607381) (lf 14832607381)) (node (lf 12819325111) (lf 1026940569861783642) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1153029266276384782) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302))) (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 9371909854331165917228) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1022424877619511318) (lf 6107537483) (lf 6107537483)) (node (lf 1062977070778040516) (lf 7305793446681575456800) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 981884782378696758) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125265038) (lf 1022420481317765168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 8560226095687728234544) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 8120639529) (lf 9371954909019137376334) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1044959923018727518) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1153040265150922822) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 15435874388) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010400) (lf 1135039055815180400) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 69825364418639) (lf 1153009475469443092) (lf 69825364418639) (lf 69825364418639)) (lf 3416479))) (node (node (node (lf 204817) (lf 3391821) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 837768492375031860) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1022425977399590938) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 1153049058693939232) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731956877) (lf 1089656) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 1026922977675739194) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085573325) (lf 124809335210040) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 8560145035292481929272) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563942553) (lf 139650057355316) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 1026940568519524436) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332377) (lf 1153009474932572172) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 140752388325470) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412490009117514285188) (lf 138553095848026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 124809334849548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465621446862) (lf 1153006177068728342) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162383))) (node (node (node (lf 1646745) (lf 3277145) (lf 1646745) (lf 1646745)) (node (lf 12819243175) (lf 963869282075836468) (lf 12819243175) (lf 12819243175)) (node (lf 130306960629957) (lf 1022435873407041568) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642281) (lf 8560081975002093977638) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 123154362794068) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1135019264605585484) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966672) (lf 1022435875420307518) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1958119) (lf 1153029269363392572) (lf 1958119) (lf 1958119))) (node (node (lf 12684894363) (lf 123157785346106) (lf 12684894363) (lf 12684894363)) (node (lf 103916399665325) (lf 8265123247394833252438) (lf 103916399665325) (lf 103916399665325)) (node (lf 190221820583962) (lf 1153049057351761932) (lf 190221820583962) (lf 190221820583962)) (lf 9445872513899808129212)) (node (node (lf 8486322021408760414342) (lf 139654889193596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393151171) (lf 1022425976594284558) (lf 118211393151171) (lf 118211393151171)) (node (lf 141302345490649) (lf 1153018271965249562) (lf 141302345490649) (lf 141302345490649)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 8486430109994477797420) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 1022435872601735188) (lf 14027399367) (lf 14027399367)) (node (lf 9445746396616225063072) (lf 990893083829141536) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 9887797105876965343236) (lf 3457387) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 8855473082258443518004) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945487) (lf 1022418281623388198) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958125) (lf 990895283926171696) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 1080990363466727526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 8265105228598277226574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110882003) (lf 1022439175163199568) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445818464107209818288) (lf 140752253861950) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 990895282853200020) (lf 119860592590926) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650796044470) (lf 1026943868396666976) (lf 139650796044470) (lf 139650796044470)) (node (lf 16980353229) (lf 8191291195521168441358) (lf 16980353229) (lf 16980353229)) (lf 141304359002353))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 9371954890327439704108) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 124809334931478) (lf 13893214411) (lf 13893214411)) (node (lf 1062975421309026468) (lf 1153030366995988512) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 927820697673220230) (lf 3473789) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550856883) (lf 1035927977907241014) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 1022431476434206768) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 1153040263674527792) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 100067638165556) (lf 5972893717) (lf 5972893717)) (node (lf 833265998702641304) (lf 9298185947122674466894) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 5903597691702104670220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991317) (lf 990910679236673616) (lf 991317) (lf 991317))) (node (node (lf 12013854883) (lf 17046683732) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 1153018271562596372) (lf 140202833862875) (lf 140202833862875)) (lf 3178761))) (node (node (node (lf 598041) (lf 3178833) (lf 598041) (lf 598041)) (node (lf 130304812884133) (lf 918833285667848244) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 1022439171539320858) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66527500755045) (lf 8560081973902582349860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 1080958476085460999) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 8265069198701746569292) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353743) (lf 1022424880169648188) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 990906279579484216) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707987) (lf 12214501430) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 1035951066443415636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 7305739392490930634764) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2072827)) (node (node (lf 1368103) (lf 15033368672) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 140754333827084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018337) (lf 7674638250666331865110) (lf 53332690018337) (lf 53332690018337)) (lf 3326223))) (node (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 1035926877187506228) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 140752723378208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608659657) (lf 1153022670817132582) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 126452897726548) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8412697194487219961932) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 140754334236734) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8191291220809935880252) (lf 1974385) (lf 1974385))) (node (node (lf 14832328853) (lf 12483231802) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021037) (lf 9298167937122211463254) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610379350171) (lf 1153003977508569102) (lf 122610379350171) (lf 122610379350171)) (lf 210015244632126)) (node (node (lf 3825541159) (lf 810742496564248620) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1022439170734014478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345490593) (lf 1153035864151556122) (lf 141302345490593) (lf 141302345490593)) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 123709890896033) (lf 6789149504627947126816) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 963869284357554228) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898083468) (lf 1022420480512458788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461608) (lf 1153040263003439142) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1220629) (lf 1035945570965700694) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8486529206778466173004) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1022439174357893188) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 1153040264479834172) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12684894357) (lf 117661435084876) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 8855473100950141190230) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 1153011674090078222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358953151))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 1026915279752036396) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1022401787874983958) (lf 15638012101) (lf 15638012101)) (node (lf 1876069) (lf 7969840204539308245024) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 8412634131997808754742) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 1022431475763118118) (lf 131406606491847) (lf 131406606491847)) (node (lf 1958115) (lf 1153025970023153712) (lf 1958115) (lf 1958115))) (node (node (lf 963853893275631750) (lf 113261241024556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 8265123242996786741326) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 7969930296323065118788) (lf 2023635) (lf 2023635))) (node (node (lf 6509830169) (lf 13825409102) (lf 6509830169) (lf 6509830169)) (node (lf 4228325409) (lf 1035953266674679908) (lf 4228325409) (lf 4228325409)) (node (lf 69825498701915) (lf 1153043559927758862) (lf 69825498701915) (lf 69825498701915)) (lf 141304291885296))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 819754093865517108) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 1022407285701640218) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288167) (lf 990910676015448096) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5435957263) (lf 3441023) (lf 5435957263) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 963872580610719802) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 140754334122032) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 1153049059767681072) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805780631) (lf 117659824472116) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 981902372551442516) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 827477) (lf 1153043564356943952) (lf 827477) (lf 827477))) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1022418279878557708) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 990906277163565076) (lf 140202699612375) (lf 140202699612375)) (lf 3326217))) (node (node (node (lf 1384583) (lf 3375445) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 9298077846437966217268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 1022413883174158368) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500754985) (lf 1153024869706203172) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 1008918475777507404) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571348) (lf 963882476215369804) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709085556881) (lf 1022439173821022268) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 1044956072177893432) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 12214796342) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 125352379449428) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 1153030365653811212) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 208915598770236)) (node (node (lf 10847144912192706764806) (lf 15301804132) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 1022407284896333838) (lf 1630279) (lf 1630279)) (node (lf 1585320401457250336) (lf 8191291199919214952470) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293461)))) (node (node (node (node (lf 286731) (lf 3260709) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 7896125292435443646508) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 141302345441441) (lf 7674638256163890004000) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 1071953479747289230) (lf 8855446060660679245876) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 52232238784527) (lf 1022431475628900388) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080992018976014504) (lf 7674674293757002055728) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10182981059645284720644) (lf 1026943869403299936) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 1035940072535146572) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314385) (lf 1153043563014766652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832607393) (lf 126457528238156) (lf 14832607393) (lf 14832607393)) (node (lf 8523341883) (lf 9298167939321234718810) (lf 8523341883) (lf 8523341883)) (node (lf 15101305051) (lf 1153022669206519822) (lf 15101305051) (lf 15101305051)) (lf 140204310257855))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 1532075) (lf 8265105209906579554348) (lf 1532075) (lf 1532075)) (node (lf 8560262142083443769540) (lf 1022413882503069718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 7674701306558673305632) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 1035927976699134006) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191291231262545068174) (lf 1044959919260631078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859755) (lf 7969930285327948841008) (lf 1859755) (lf 1859755))) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 9371927887421373104206) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631447) (lf 127558584336488) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 990906280519008326) (lf 2056371) (lf 2056371))) (node (node (lf 15100813457) (lf 14630469716) (lf 15100813457) (lf 15100813457)) (node (lf 4094042145) (lf 1135032458745413732) (lf 4094042145) (lf 4094042145)) (node (lf 52232909938767) (lf 1153003977911222292) (lf 52232909938767) (lf 52232909938767)) (lf 141304157569248))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 9371765743541136310324) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1022420479841370138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 1044956070567280672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1135009369000935482) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1022425979412856888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676941) (lf 1153024871048380472) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393365) (lf 131953475846196) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371881811994) (lf 1080981565829988436) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 66526963769431) (lf 1153003977374351372) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 1153043564893814872) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413531813) (lf 125358956118106) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 1022425976460066828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708973774) (lf 140752253517844) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260685))) (node (node (node (lf 1384593) (lf 3178841) (lf 1384593) (lf 1384593)) (node (lf 11879669927) (lf 8855364995867386429492) (lf 11879669927) (lf 11879669927)) (node (lf 130306960662733) (lf 1022424878290599968) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500738633) (lf 1153049058962374692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 963883579015348302) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1035940071327039564) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 1022424880303865918) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974511) (lf 7674701321951836094524) (lf 1974511) (lf 1974511))) (node (node (lf 981886983751221386) (lf 113262180548666) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107765) (lf 126451891093588) (lf 8389107765) (lf 8389107765)) (node (lf 123159866572952) (lf 999920072951316492) (lf 123159866572952) (lf 123159866572952)) (lf 1153060609606910172)) (node (node (lf 15503515811) (lf 139654083887216) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 1022420479036063758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490653) (lf 1153043560464629782) (lf 141302345490653) (lf 141302345490653)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 12416524453) (lf 918828890037256236) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 1022424877485293588) (lf 7047094345) (lf 7047094345)) (node (lf 9445746397716005191840) (lf 1153018272367902752) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1026919679140855860) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1044959919126413348) (lf 114912858300559) (lf 114912858300559)) (node (lf 909355) (lf 1153022671488221232) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 1080989263955099748) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1026933971449708622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540282755513507910) (lf 140752723689542) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 9445818464107210014928) (lf 1153035866567475262) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832607373) (lf 139651667968076) (lf 14832607373) (lf 14832607373)) (node (lf 140200551866551) (lf 1144034160576233562) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103322218701) (lf 990900779202691086) (lf 139103322218701) (lf 139103322218701)) (lf 9445881521099733975230))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 1062977070778040484) (lf 8560172043696106668064) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1216014781417381894) (lf 3375485) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12550840499) (lf 8486529194683838267446) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092016033906830) (lf 1022421580829409328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 1153035865627951152) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 11543707692) (lf 5972893719) (lf 5972893719)) (node (lf 94300641405253634983526424) (lf 8486529207877977800782) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 140752723886174) (lf 135804653068439) (lf 135804653068439)) (node (lf 1126035161941164210) (lf 140752253927494) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11208532131) (lf 16107044948) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969645944864) (lf 1022395190134030348) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12913288357932668993614) (lf 7231862348601457147924) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3514795))) (node (node (node (lf 335889) (lf 3457357) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 8412553066105004310580) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 1022431474957811738) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870067985174806694) (lf 6789194542823244169252) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715087) (lf 1106040) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 9298185936127558189114) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595533) (lf 1044959920468590648) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 990899682509619256) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 102266795671606) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1035947767908483156) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 1153011673955860492) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 140753059414120) (lf 16577650871) (lf 16577650871))) (node (node (lf 8412526037914533249156) (lf 139652607492186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 1022439170599796748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915530088654) (lf 6789122477532624715798) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211535))) (node (node (node (lf 1646761) (lf 3342681) (lf 1646761) (lf 1646761)) (node (lf 11879637135) (lf 981883680853753908) (lf 11879637135) (lf 11879637135)) (node (lf 121509793800333) (lf 124809335013408) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 1153018272770555942) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 125351037140997) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8486466156383682871372) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906933904) (lf 1022439173955239998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 1153030368875036732) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832378011) (lf 125356808634426) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 981902374564741206) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 1153002877996924942) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1139548160517701820)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1022431474152505358) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 1153024869035114522) (lf 123710025179297) (lf 123710025179297)) (lf 3162395)))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 927836089292013612) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 124809334915092) (lf 14564270279) (lf 14564270279)) (node (lf 1876195) (lf 8191183119025716002848) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 1035926878395613236) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 1022420480646676518) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941731) (lf 8191201142220318539824) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 8486466157483194499150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1044959922079203408) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464106941382832) (lf 7674737355146901635140) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990895282853200012) (lf 123159127523406) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228358201) (lf 8855473106447699329120) (lf 4228358201) (lf 4228358201)) (node (lf 1135030266232520908) (lf 1153035863346249742) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304359002337))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1035922480349102124) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 1022439171270885398) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 990906277968871456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1144014369366933558) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 1022435874480783408) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 999920075367235632) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 102266661453876) (lf 3825475609) (lf 3825475609)) (node (lf 101717040857256) (lf 8855473096552094679118) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798002144061571222) (lf 6493893502061884063756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991285) (lf 1153040265822011472) (lf 991285) (lf 991285))) (node (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1153022669609173012) (lf 123710025162959) (lf 123710025162959)) (lf 3211529))) (node (node (node (lf 598057) (lf 3211601) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 8265060178308352278580) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1044959918455324698) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 1153018272636338212) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 98961684070407) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 8412643151291691417676) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595473) (lf 1022425979681292348) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523751535) (lf 8191291218610912624696) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707979) (lf 117659958689846) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1080987063388209236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 990893082486964236) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089211)) (node (node (lf 56628540137507) (lf 138553498501216) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332689952801) (lf 1153018271696814102) (lf 53332689952801) (lf 53332689952801)) (lf 3178773))) (node (node (node (lf 1812045835) (lf 3490139) (lf 1812045835) (lf 1812045835)) (node (lf 16040468623) (lf 1080962874132299828) (lf 16040468623) (lf 16040468623)) (node (lf 8117504253868195217548) (lf 140754333990944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 1153024869840420902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 9060679764) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8855419052257054507084) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 8560226102284798001212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684845197) (lf 138550948364346) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 9371954913417183887446) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 6493974567954688507918) (lf 122610245066907) (lf 122610245066907)) (lf 210015244501054)) (node (node (lf 7046766631) (lf 8043591158634331406380) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1044959917650018318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 140752253567002) (lf 123709890961617) (lf 123709890961617)) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p34779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd609e803916e942ce35680951fe142c67168ecf07623a82857c3c7089e009428246438dc6190a856c0db092e42aa24ac49507860ff2855c08f017927564ef85a713a9421677583b11ca5412e0148449210922e621e84b28047019c01181d6904f412c45c47bb8f76209a40fc8a9103d42a67338dc3059e3b3a853c4370ae542963fb8160a147091c35b50a18dda137438e508d872e423284fc5b10ae942762d8877a96eb141c5ba509b8a3e1cda84cc2c70e6d414e111836520a5425e0fc8cae966b2cd4030509584e609ec1af509380c22cd405150918dda137438b508f8dde08bc1ca8294a11b1bac3ca48c39ef620d243cc879118622242f147b1808a1ec205bc045016d1f0645687c100c1201e43281ab1066201a837c4d120de0182838c06120e20712845c14900f1422643787eb91661faa83dc15320f5421e28387c38f8601825bfc1ab165b2cb43f74b7596ea042c5bdc8710fc322d43f04b758822158a59ad07f0f7d2c96076811a963b2c742d185a50b4e2c9258ecb1d166a16bc5bf4b1d8b6216cc58e4b27964e16d45ba4b2f96f616a45974b1b8b5616b458d4fc397462e3c2d88b7c8f973f0c3e5508587fe12da276c4ed00f1208e458882290e722b443950838ffe1f5645987d496f306ac4398b2d915a200a591cb2d16462de2596c5b10b6a2cb2840c85f20ff22d43e5507d82aa41ee0718078a0f3039403c507786de0d9c52b50758f9622d43f6507380c2071c838c80b0f7d1f0e3e1810b113e1f92837c7c1115a2182836c2b100f141ae0268294901b22b4406506981b601e27b2cf650765419e0ab8078964716cc59150658552418e3778290a0c308040e2505f8ec21bdc223879b0e4e160282ac7610b0a160c3549054a0bb03940d8807509ed3da61bd8f68a00f0b141618ffa90731d7c37c9006905f20bc41c8880a0b71d7c3a686f10f2940e61c9877e9fd3038c0d84899a0721e52436c8b110d91a6e34d87011fd2226282cc839105d415e1c9834ca0ab1c9c3cd5053871a0d32828c5a30ae5413e07384f9209b01dc159504b9176222a824c6e30ef5411e06c80bca08b1ab439885868c830fa432050438d0e410610d83469ffb109c03c42358ec608d41ae8f6305860b147fe4fd18d8e1eb23fbc8b30fed3d867e88060846b1d8c35a8233046a3d8281fc2190d1940f63b183990f3140ee324868a8f771eec40e50398e520d6281bc6df0ef5227644e869aa06b1bac3c950138d96111c80950338dde0a32818c58d0ee540be3a78792a05b1d8c2c7816d0b0a160c35a873506bd40ae25e8704a05310d47f25027845e1ada812cffb0d6d408e3b287a6a0431d8c11783990df20d64394879aa03f08bc1bd901d8dae02b4134501b918621e280cc3f91ebd223e37387808f6f1edc447412d81f604b280bc5490a3115a62ce84828acb159403a8568a02b21e43dd88a10e09150e3ab83208a7b150c393853ca0271bb435b501188921114018500f87f21d4c32b8285096d4036371877ca017188437983f90ea6195a7f3c43d1fcd40263ce8794a00f0e643ca500587361e52801c7bb11321a6a800c6cb0552099243fc7b710fd3ffe45d887a9ffb113422580309ff7110c21f80309ff31dec27ac4f510f53fde04983c7020600c27fac29d0e053fce44988c69fe3188c312803090af22a442b4fef8e063fb645c88bb11451ec63d887d501693fae46088a09fd3230c4504fe78dae3ec27f2c8c50f6b1ed443d85729fc71b7c3be4fe1853a1c127efc61f0d9a18da7eec61f0da23ec2449c8b111250d061a0869a9fb71a6c43e88a911393f66056826a9faf15cc22e88791186214a7eac0f302293f4e37a8f8c9fa3227c3e14fcf85821cdc07f831a9f9b0ef41fe4fcb807e08340db81d69f930c0419e4fc7807204f4283810e9f8b1f847e1c8b5100103e627d858281ef03e407b87369f830adc1ac4fbf824a1d5c0934f5f8eaa3d7a7dec51d0a4a1cda7ddc03d029e01e27dcc64908423e82325c6210c961ada7dbc1b703a938ee7d886b70ec205ba71bc20f041a099271ace351c76101c71b4e35881a104c71a44a189420f0c1fd4fb58836107423e4fb389423d727d8c76304521ada7d7c6f31f5b10f435b4fab8022000428383d09f5300ec12f8473015d3e860288fa09f4f014410880789f4b1be41ce4fa3844a1b5c22086b69f4307d401783fe8a6714cc29687369f3f107424c84f69f3b014c21080789f37395437f8e449f3309541594f979c2a1e3470b4f9582e205d41754f93830a062c1754f9188561c3c346480b916a202a7c6c20d1f193e3e0a981b09f1b01440db81f49f17004400280011f1301841f587bd108f22cc4234f8789c201e27c2c75d0d9a1dc27c1c42b00f13e0603685669eff152428b4f7d8df612da7bdc8c3104d3dce7b985e289eb1ed446244ef89de01c427a46358c3e18d27bcc7ef115a1f627bbc7570e6d3dd63b084410b0d20de3ae86d30eed1ee63dc88369ee723044444f718ec213ec2e284470b013dbe3b084fb0b8a111c2c44f6d918a20a645d88289ed7109c3464f6984520d6a7b3c7d51166217244dc69b118a0d0645d889a867f0d04039833e9ecb20d4460c8c311813d8e2c3873506b93d862c385010a0600c27afc6210dea07cc32b4f5d8786100a7adc7510f351a1e036807305651a1634280770d0d) (ReplayFast.packedGroup 6 0x20f433c519f860246760a48344a337466c551874b16e5466e39e873f1509466685b853ea32f0a0c35b519580ea0d12807c41b201d464e13886b6a32306d40e2518f816a0204613518d84a207528c5cc2305a2325a4fbc37106ce0dbc4fb51898ec60af47bb518784520d6a8bbc2bd22ed46160a3812aa30704248c0c7e10fd945fe37986b6a2fb0af418d4a6f845e29ba8bdc2051ec120e61cc822f10721ca41af51798f9e1f928bbc395045e0d7a8bacf6122e922661cc8898a2eb21d42af51738daa0df43b85155857a0e548aa517183e60c828b7c0fb024d45561179154a2db08a41bd8358a2d71b543b851698de61d4c1fc864ea2cf10b434748b38ea21be44595165844a09a28b1c2250521458611286b6a2bf0324051515d8df20e643cd515b86ee0adc88f4a6f86ee3f02531ca63097629ba8acd0110d6d444e3799112a2af1b3c31a515586be060c1ac5153810600c28a8c7530cad453e0a28124a29b074431b514b8ea619428a4c077228f01cc2b751458d6a09a28a1c14b0255450621e85cea27f196431b48998df208bc44c513d82aa15bc89dc071036144e60a98344a26f01b427c50e786f6439a12ec25d0d6d44d60a38124a2671f843de513183a21b4431e512f86f21dda896c16d046944ae36a9129870e1dda1a8c36504460d42893c6fb0d6d44961148358a24711042c98586a2430adc39b511f845e0d7288ec87f2237232c3bf51198b3a1dda88bc2291f8144560e582648b1711042c5511387f212b2888c3c107b9443e3a686f10f25443636b80ad0905442e4258860a21323042b986950ef5441e37a864ea20b06ec0e951038aca3cfa880c3bd07f543562cb90d4a1ff1bc43a6841f21fb10b432750fb8de21d3432b864f21f3084c34750f787a243d64198060a1e71b343b743db8d9e0f6c31a50f18d9a18d2877c149024943b60ab856ca1d7055c2b750e9843e1a22873c22906b9439610f868ca1c71efc870c81b03c1437e1488293045a07d286ec1ff0f81436e1178358a1b3395472587591c45435e08e87eb0f654356369876ea1a7022c82350d1811602f2867c43520a1433637c902ea1971be43cc50c98dee40ba863c59d0da61dd2862c5230ad942fe369859d0edd162e2c58580a12b1bdc2e18792a12708540ed508d843a1a2283dc53d0a7613fc0925061843a1a32825c6f70f25216e42d886d0a2d12be35484aea0633a1c31f8f34a01f0ef41ff5009886a15ca802c6f3201d3f6602590c49f93012c85f4fab8066424a7ccc21706853d8e00f904a964b1d8481848998ebe226245dc7631ec522d63af908c91671d7c80248b18ec64252457c047164922b610d907a915300dc83048a782923f2244fc6d71fb122763af9008912f10447d5489181be3e62084c0350211071e01b81c6839300dc0e441c5806e07121e9c03907a50f4601c83d087ab00e41ea409f8066027a050c0330141026e019809a813b00cc04e40a38066028a08ec0470239046e023811a8233011c08c410d806a0432059c045016502d602280b483c701240f141e5809207920f0c04903c1043e01a810e87af00e41eb41e78092079a085c03502150fb602583ec87df012c1f743eb80960faa1f8c04b07e1215645d88549083227c4204819913e2062407c89f101d1f3e44f87ce8fb7227c3ed4863913e218a426c89f109900664568018907f22b441f4817915a205a3f7c8ad0fdd1f8e45687e2909722b442548599122216244ac8a91139221e45488a690d322c44574845916221a2419c8331089220e419889690ef20cc43b486590662192428c83310a120f644388949063221c4184821910e208240dc887103520464438810902722d441e47f9916a1fe23e3c8b311051f16459881280c31f1c03047bf8f8a01823dec7bf00c11ece3de806080331ecc00c487b918a22ec43d857a892b014c24a50ab809a42aa823c04d208d3da63b18f68a0cb089483250358ebe40d282fc5c920bd40f637c903ca05f1d7c8174fbf809e3efa7eac03d1fa93f360298fcc825b013c09640f98ec203e27e0c7631f813ece0298fb28943014c2504fb7841a3eda7dcc2131f713ea60708fa89f23087c7c841f580a207d21ffc05307fd100e029840287fb014c1fe43fb80a60fea200c05308013d760298f5c8f2f1d7c3cb47958ebe1e523ccc75f0f311e4e3af87928f371d7c3cd4f5b8ebe3d6a0eac03f03a916163b085848b071d842c1435f8ec60d7a2c4c7610b1116063b085808b0f1d842c345918b2220da3b9c75d0ee506fe31281be8793188c1e446578c42195a093c04f024d04a602781288257013c09540bd809a02f2057c03b015d045601e8114824b013c09246378c3e18da31dc61f0c75195631086548ca7188432946518c421942327c6210c9d074e01f81d283b700fc0ed41d7807e075a0ecc03f03b10f7e02083de87bb01041ee43e380820f8a1f0c04107c10f9602083e486b31d8c1ac435b8ec60d6a1aec76306b918e630f86388c7b187c31e47778eba1dda3bac75d0ee91dc63ae87708edf1d743b750ad809a42b2011c03f004541163b090449aaf08f411c8d56a18b034c85f50c38bee159a860c3b11ca942fe204906e811f023c35b50bd80c204243f087bea1770ffc31183c50e6d42e639b8105216542de27e84ff006142d67168f010bc23c1a859c6af2165)) (q (ReplayFast.packedGroup 6 0x13bc3af86f90f2626fc49587251f45091e866910f048e16a4260898f00ea01dc459895f13920d144e2832d0cc23b842158eec931f091c24490cd221e1bf42ec8401131e13dc07380db1d5a12446c6498f848e130475b8f33092244ec6cf4247848e131426590cd1166263c03a8077068a04ac8ec8429085610746f58ebd0bba385a6f5c6f90f32443c13a8deb0bba39547119031a45e37626f5cf511bd63cd48189232a3b339142ee924b1e7d263e12384c508a2132c86686fd0bb2263c7428e45220717748814e8581ce13e24c7c5d91c2e3adc2ee84f91f023af2123c4cb219a1d7c37e85d9048e47642ef85dd0df21e4c3cc8725131e483c2b6806d02ae492403682710d0e09547428ee1075a3c02907cebd1e7e037c1388e84931f1be43c987250f32443c3af924b1d7a3cfc13a8271241e10ac20e898f20623d42925c8b300ea04ac37c8429083e3adc7998de92276145425a899aa4933b0c75b924788e213e291ec0e109ed47662ec8e1723b239142ed923d1c95491603b924180e6159a91ecc7d221e1d7c45986f90f3209d41388e0b247a15b40ab814b0d0e388c6ec825905ea1adc4ac843d12b548f603a842d083e04ac72a8e3d1bb218fc919c5151389476606f8c7d221e1d7c37c879904ea09c4705920f09f210ac20e84291caa38f4725863f0a1e2712742d20f09f1091e26582470352385c6aa80c122763612123c4cb219a1bf4742913b048e35546c291d91c4601f405a87d90fae1fbc40b907f013e08dc34388b30df204ac3cc8dd904ea04d470581fd05ea48b608c801303c1476603e821b016a1f5c83f809f046e1a1c6b6c8b30689091e89d90cd0dfa17642ef85dd048e0eb48ec923323aa35ac9168d6ca467367c6d0922d885243b28eccd8f23aa358a123c75f23b247546008d9f1b4236941238d90a3b31d7c5ed8d6b1ada35c46b2824781ce10a427c84f708c211bc37b86b70ada091c343513b8df209ec3cc4e85899643342ec8e170bba159475e4b1fa472042a265d22d219a443c37e85d9163e132c74291d911661be43c98729031e062489d81b11f1e01d4039814705ce1a349209233098a176c7838dcd1dca0b344a052339e7e3b846f4922f8eb214444e4513b8dfa01c403780e30d1a44e4920922f0dfe3c041d58ee09d0b43342ec8564899743342ec84cb1c03055489d9236899748b437e85d9099608dc14e923d1d89132e7a38f55098a06342654b1fa4661b5c11b8451245a4334887875f0dfa17642b280ad0996380437c82250f261e6439292351eba47640c7826904ea0a94071827b036201d409781470d1a490474284c10bb63cd46f590310a2a2c7a742cf3f1ad63ccc7428d9f0832030402581ff1f5547667a285db1e99380637b843d095a403c24044cb8bb23d1c7a78d730982132c0518f550f9a1f240c7818902ee1f8c3ea8f0f1ba238048ec813d01de369c08480d7059a3e3c77552438842100245cc6f7117148ce86685d90aca48ca920cf490bb63d4291fc69d0d52120a919d233245a433437e85d9247a48bc14e8a311e7e1304493523d81c648ee34381b0a46748b486686fd0bb21bdc21e84b301ae3e3c0d88687246648be7628ebd0bb63ada916d0cd221e1d7c37e85d901ca48b437b904b0e4a3e3c0d8807500e6055427c843d246a48cc159922ea4670a749198a319462154c2a78a20946328a42a48a30a46b1b5c8b052339dca0eac783818f1e9948be2ec923708a23af476184691d5648bc919841107a248d491cc8330fd148de0aa856ca46b3b0c0c481771b7a37d409e91f2a46717642b28ebd0a0e3b0c0c48dbca463196c5c4522f87720eec1ff8eaca45b176437e905ca45720d41da52299e8e489e37f8f58a0e700dc331865b20e548961d88ee10bbe4212911c07d013e1f243ea80b2a44301dc03784f6a43f177477247b181021ec290ec19304d5486e76285df1d6d486620687c0a42f08dc0d481a71e8e3bac74584c509920eb40248fab1e1e09546b952158eaa1bd40f98650a4271a8c35a8264a4231b543bb520f88c611cc35b431f840600dc02381351ec10c5e18f8729062d483609e80ed0a260472905c6fb096548263e281e2a37703548dd520782021cda902c0ed0215480e0dd81d6a40317fc2b351ff8212003404d51fd8a1a159a8fdc30905fa1cda8fcc30f0e6d47de40887d0a3eb18cc1f051f381de042a8f8c4990a6a0fea8f7c7ed23db1f8408551eb801a02728f4c0ed23cf042c3ef87eb115d47963e28808a3c720443f351e185ea06d40f251d580fa47528efd07f0fad477608491810235476e1fc84d70d19476603e80b4a3ab02d48ea87d6a3af03c40b1811b0fde1fea8ead07f0139474e04180d501794746460877ca39f1ccc392831ca39b2254464877c9edb3db41a651cb842a075a8e4d01122fd471e17382eb238b085c0ea51c381c63e3a8e0c133235e03c43ec87ef02353ff60208ffca37f18cc1f24a598ec627dc3b1875d237e281652c8365140946fe3b1875d237b0db41b18a08a377020c05751b98b3244328dbc7470e921cec54051b58a9e168c28b4e279e0a3be42ef8e26a36703c408c51b1829e0b7c1a351af810202d2754c415081e3aa28d6c7ef023136de01a8039006e36da8d5c4151a3d46a60a782eaa34f343c654863f1a51469640887bea3470c0409551a18f7e) (ReplayFast.packedGroup 6 0x2d9c32d8b6e95df2bcc577865d15d94b7e08d90890ab94b7654f8a971543196c55052db81823d8296cc0c900fe026c3e5c7cb03554b5e20487bc94970cb452552d58c3e188410f868b00ea0d1a948c61f0c4a4a425cfd2d3173219a45cf52d38cba19845cd52d188aa2f6a967ccd1199a11545e352cd989a311c1678c06a597126c1fe52c98c5a31ba963c13302354b1642087f0a587012c0238c36969b187c3108b4d0cba2d2a960c7250e62188431185410a7e12641fe52bf9a7634ac3ac8cd8a57b10b434552bb8f1a1eb295cc33314c14ade63b92b59a36178469252b38c3e189410c81d6a563342c2838d2aa55f31bc2838c74a55b12748e952ab8b4615d2954c61f0c460f82953c6210c46148c1ff52a59a5634842f08c7ca54711a4950c42307bd4a7e17a8c28a53b325c61182cf19ad4a6e21180e108da13e294cccd70762330a94bcc850c5a333294acc7719aa0ec4660524781c2491a949c0e109e14a4610b81d6964f1de458e8b26a51f31a463182cf18114a3663e8cd90762331261fcd131a4e144c61f528b85521c627ecc48d1fb147e63ce9034a33b10ac389903b81ce13da7d0c16b02ce00c2080c093020205ba6c5c4211b1503f602380fd1af9364e7e592851b1f1b4431a4d8b842640ea48cc7590c5a2462481c3bd07c11936420887481fb012c6cc80fd0687052c2948315883e15aa187c447096503f61a18d85028e01246c5804b1b32300c600830f01fa193490b812481fb01246c5804b1b32300c6009135005a00ac07e81f50a7201dc1ff430f868636140a380491b16012c6cc8c0318020c4418a830f060a3f3c29c8126868701246c5804b1b32300c6008fa10a72240c1a18311060a364c1d38d8e8687012c6cc8c011f42300c0248d8b0c9a14e41a191f91b1d14e629885390e6d3e860248d8b1f420c3c8fc919d1b1d47e61d883a71b1a09d46c94fa1841e08446d0cd8d0762363a6cac8011b0f1f84084434382920d0c09482bb01fe1cda481cda10092362c0258d99180630048078d951f423e347dc8d870c7636a431688f91206152c48c4fa19f420c4418a83051f9e049a7d0c07500e60ffc7d083c5062a47e2944c21103e94a1e7df91f902493f560a28fd4a50b06dc0e94233858608cc1ac52838c7a086431a52818d9e0f6431e527f8dae09aa11ac16d0b2608d293ec3971eb549ee10f8153068d49e62208580a4ef1e748175275829615ba939c02b03ad1c8636383790ee11c7e390869d0e3d49c636484e50e2d49be0a38126a4db21e4853526b8b8e1e6a934ce0f1c5e0e9470c5267829204aa932c3f90ea614ea7d7c6211f5d498e82c88cd0ef916e62dc80f8a4c30aec07b82ea8d2f1df434b834c84830a74120525f857a0d627fac6bf1fe940be375902ea4bb08640ed525b884e0f9286ac7a321a9496636f838f2399495e196838d20a6230e46183b2a4ab1d7c3a89253856a1cda928c8591155493e111834ca49b196414b8702a4971ca41725229a4522322924c1d10da20992920c155247303940d8523385760444173522f84da09a40e5822b006148a64438702a29b1b448a652258056009408f9198a43f0b3c0e2521781fe03f439b520f887a1bec91a5209802a003424680b507d61f7642887dca3b31bd41464487a0e61eca23fc0ed021911ee24386a308fd119e23d84670d6d4696068880709994656161823306b9464e20383bb021648e41e851518c7e078a881c6d10c6d4216068880303550d0e0a48211060a0d0a7d6c3e107ba1b3c7d650738fd60462818c5650ade01cc8a8868c9f4700cc06687b29d171a9435a84829cdb225c04e4e3d85c204526b6c42d0d1618f434686c50d15257e30085ff0e39208642887f48997141c1dd83d0896b041c167850705d229ea257c4af09690a8e378879a848f1efc41082a28367132c12381b300ea01dc4af8ec51ada42126f7c5e11e9d257e0d9807700ea01c426582471ca6433437e82b311661be41a2879902563bac13a8def1d160bd40fe895f12ce485c2a784291e9d06ce26582471ca6433488786fd0bb206cc7a385e11e9e3e242b68f59245201cc03681571d8a0acc77586f904161e6413a92168367091c69b875f0dfa17640d98ec51d0a039c27b86f7087a1e647aa846f232522a60ff8049006e06d483981e30f8a20243d9866b038d06ce26582471ca606a40d390cd221e1bf414f829d210a0ebc8728f0f1eb222cc19f82c905ba39b401b8e3d1d1608447d081f51e7206cc025840d234a22a271ec049036a22a48399209101137ae1e8898f90661f4a123c4cb219a443c37e85d9048e263c71e8deb1c8a3e6c2ed8e4b1f1349043464deba19a091c45984cb1c7a31f44c7829d221e1d7c37e85d90df215947258f8900de01b46f5868d025640c472a4f898bb213dc27c843d246a28c271ec8b3219a132c123898f0bbe177471e83b1053a1d7c37e85d91bd613dc27c86f7209610f43938725246a24ac2d1892d0b26160271ec5d9244a43b479f4deb8bb201bc036856d068a3e8a4c7c247099643342ec898f1bd6177c8814deb9c8a3e6c2ed842d1c95263e202807700ea091c150829f099610a420e8423131e22cc1a28fa30762392c71e8e391bd6050c02583bb00723e227d1d21f1c4537ae725850f1c79271603b9194931f091c14e90cd0dfa176424485a90b4a))) (q (q (ReplayFast.packedGroup 6 0x55c2b7842918e54c460978131027a30a463a812725e6149c63880b7092231e2972d311021204c49728c28a62303ac0768ff1009e30a280ac181031a31123e8c7cd0fc62a5436a83870eee1d9480a818d014a064c6358c0901de1f4463492d3859a04ec08447d182b61abc99087d125224c9c13247d1981203bc63587d110621f343f18733046e0b2417581cf06e604241a5813118da467c6145015a02a056c54a86d5070e1ddc2cd86af04d22efc59fd1c3167d40560ad86d5070e1ddc2cd86af012e09ac134931b167e0b848e1819897e304c45cdc0ed02312cfe36a86af070e09a4135931b0c42187c3b890870e662a543bb859d0c460f8c99082e7246606246348c6b18de31ec1cf8c6d0c3e1884154827b162242cc48a891b0cc2245a54ac61f0daa0e1c3bb859d0c460f8c2cd85950d5e4c843b88621046e2cfc8438a9504d6085498d8bf102fa0b840888b9b19d2313c66e8bc9199200e420980c9263e04fc10587cd0f8201240218c9f04ee42ca5cdc6d5070e1abc54a826b167e4c6c3b887770b3a16542cd821517e20b8430f862307c62e6c1d68ccc97370e8c11b8387167e188430f86d50ee2421c3578a9504d6085498d87770b3a16542cd8bf102fa0b845ce82a9173530563e681a70f812e761d68cd6973700e430f86211622104c1d68bc7189a332c064807f04ea026c64e87cd009207fc3e081a717362e643308b9c97e30b24310861f210e069431183e30e6608dc0cc930305ce056c80a82a90f5a4c445f88bcd08260e8c5e5827525a6030c13d8bb697e31eb430f862307c64c0c5f88c17265e0e8c60a532f882603243d6919f04ea1e346028c0d1842011c09981ff0f823eac40184550356306c2ee8e85085230725f8c0c902b60a5c30f862307c6188409c8bf10f9a41fc3f18109000e03b41d193311622104c22c932f0f794cc6677919f18692fc609c80c902b60a5c30f862307c6028c04d807b000a003403e81090fca0e8c5f89331266709ec5f953318c3e1884588841308b23d84997c6670cea2e925f8c7250d4e1e6c5f88cef08aa411c24e8cf2a6231c943538bd91a12308c06493110146026c22a807d1a3e2ffc277849d04f61e6a988c1390f9a1f8c08480ed074631048cf8cf8a5a72ee45e18139009207fc7b087e502120e8c0768bcb233e2eea587c0a30f9a1f8c41f8109000e00547d583d30ce2197c58750158c42187c8438ce917920aa430f862307c6337414b86211622116480a8b0717322d8c22a855319c2338c2148e84a02b187c31183e319ba2c4433092d316122d942a9845519c633840ab8bab885215ba22ccb110c3e18845d38b9516162eac36e84350af2115422c9014a5c3221c43e4b118c424c4497083cf16224cae32d8b0ea62319a432e8b0d079e2db254ac6210c3e1b541c38771167e421c3bb859d0c460f8c35793210e660604052819304a20bac988932b264e2a5498a83ad19d23374996862d190d4cb630f862115252a5630f86211992335c642929705a22a4e5498a970cc22a52995cc130e660bac99383ad18214c9e398873304360d1c0328149020a3fc2988c387167e09443579000a61b4c34684840f1a3d425e9889097192d4c8e1689190a10f1c443424b3f8c3e1b541c387770b3a188c1f1859b0d5e4c8435387310e6618841348265030202940c99329167e4acc10c82e70d1601a403a8ff1068a0414180828c984f050409c8c1c967f4c8c9938c9b167e421c66b8c23042e309a59fc6a7025e05040998139183a30142b78565068610a4293871b167d421e84383af181d421e9818c2700ee019c03982171fe215bc6598ccd193a03ac8438cd2984f1cc4399861f0c4a075c16482e7265604147f88065265a03bc0768c26a65b04243ef87eb075e0d1461782ef02314cae1d783a3233e32da994c6af26421cc4399861f0c4218940288e3703ea3f2c7f882e7060a0412993d3030c4218946748cb51992313c6098cdd0412033c10b9291027203bc20982c902121f947b08049008e327c6199325860a07d2991d3030e66187c3128323027e0b9c0eb80231f9601dc03981f71fe215bc07583ad19d232d46098cdd193e338c843c0cf082601248435321807e00ec135531f81924c7603f809aa637187c31291caa46305442b74b8b81a603145fb4aa18c3e18845c5923117092a7e5508a9ea6330b4453d531785ea291a98ad31518260b2c6055315859a0b3c643531399c2178467151a9867e46a41a25311840a07fc640530f807200dc645530d882e104c6805071836a41c2984d3090f794c2e06480d117a147fe3f091fea6131f84087530788ee0f8a982cb4d16a14c0e01a8039182d2cfe35386ad095a2cfc61050bd806a42f2589c7250e6214ec35386ad095a30246398c7118ea4abc5898c78a6030b8494852ff9a3e178469452fd809201145f452fb8dfe091a64dcc9b198607ec6574c9b841207fc64d52a7883e4a9a97cd2f718ea31e42ed8c72a5ef4bdc68c85dd1a394bde2f085df1a4d4bd660e85e118354bce0ab841f0add4bc63f8811a967f18846118c1b181e303437f8c19091618fc59f52ef8e2643a2976cc190a263012975c0ef16e94ba6037806d068d4b9e03a8077068d4b9602780fb1fe12e1e30f862117022e243348b869627122c2878b12a5c730542838ceea5c3187c3108b7116df) (ReplayFast.packedGroup 6 0x41e60a39078a2431d8c890525786ca495aa0bc2b905764042a0ac16902ca3fc27f6cfed0e09504e31186210e621c9429d9411883a0ff2a07c9cb135616bc4eb540d8ebe1be43c987250d6d4b168d780f125890a4e3ea87eb016a003408c428b85261aac145540b8dba400a1adc22f06b550263668776a80f3f04a02c6a50eed0af615e90daa807035c868540189f6171c2c053ff96b619ec5ae53fd8456025272cc1c31cb14fee0b193f98fee1f7a5cdc0ed173548160989204a7ef14d40935387a70a122c9c353f582920c0409253f39ec221d42b053f187ba4ea41df84aca7df44041de8faca7db41fc9d053eb8eb20b3c54353e98f821f6405952078206481a9f3c07d01820272870d0e10fe54f9612686b6a7c70eec9ce51c1836a0782010c081018604cc8e091d70b4a2dfa00ec021003a05442148078a7a7107c03c536f81024dba417c07f0066034409980470f661ef49e987eb0fee41fc08c816302c24c7c04e9053105e40229f0c30506891f2e3e5809ca7bf20040d553dd8bfa06c29edc41d09360fea9ecc4a923a54f5e4288060a7ab114404e53d381a2177c02393d19ec220140d553c381b64f0a9e7d36723a54f3631f81e6a797149c2b250c3883e055429190c2a7931f3404e845107b94f1e03f80cd166a4e8a9e2c22504c94f0e24d80bca783180c136c1550add098e13186a504d94efe2f58564a77b04749ddc82107dd4b167bc8118a3db141c1dd920d258a0f52438c55f23da21c26cacd9503554ee621383e0a76f10841ff53b583a6363c0eb53b3884a15aa9d8c157275f10b42b553ad80fa02ca9d5c02d0772049c28683eaa7530ef420d83dca74f11b427853a5884a159a9d1c0cd08aa02729d0c07f01390c0e09c8302a73f1d3c2e59364a70f218442f884b20fe4e1c9cec40907d52dfe0998b7f02354e6e10f8078a3df055406b81b0973704c48f78b9aa73301f406080b4a72f485c093539582ae0d12189c30d06261cda9c9c41f07f50c0e0768fc485f70c0c17d8736a72308647ce538f8ea21e5a9c6c6f70f314e2e10f8346a71310a4306856ca70f004404e52198096486200fc01d004201e200dc01b003e01e216bc2d70e6d4e16204848b099947fe83f91fea70701b49c0c0710add4dfe21480e509e14df61df83dea6f7012c1dd90f6a6f3087c34542d9822a0b6439b5377827247ca043c08701121ada9bac52726d14dce214814b0a4e159a9b8c63307bd4a1624780b4a3eb109c8fa420d841a4a129b7c48d01691f0e01a87c2a6db00d409e84150f854dae1dd863f07d94da60a5916ea6cf125c24f86b6a6cb1bdc3cd53638b9645728e8c38f23a143262e590c8a6c30e441928f650ef94d7e1c19210a6bb0f041f1535b8b3e060c7c2535984e609fc35b51f78a26046a050c0a123ee46429abc0ef059e04229aac23b013d4d4e0a58527024d4d4640d81e4a69f00bc01583e100ea04529a6c02f03ad4d2e01b8137008e10648bd5349826603c45bf811896f7042c5bd855ca68f14bc07f8126a68b1294855534389520fea7c0c0711f0107260fc81b503914d0610f82170c6d4cfe25490d0a3d304c48f4533d89ee13c436484849f8b06ac7e2810aa677106c25491009f07039c7c15339807210447b05337810202ca99ad2e5074e336a998c51318814cbe1d483a319694c9e71b8275063607d2988d311196a0ec4664531597a217845e95311875a0ebc65952e5875a0e8c665518b99ea178467950bd9a52177469a501581163fc27e3d18b19d12cfe06191c092d731642f08c568fa31abc3e8495792ae26041c6896a92af0e3c1c88956961f24fc1c78954952b334447fc5e119a523ee98a8c8519920b44608483181862fda3e8c26b263609a23b2c6ff18e51166604813d18e90dce36a83870ee21ddc39287310d5e187c3108623046e16742cd83e3152a1f445878c6f06e605f40c98c4504d609a45df9087263601fc3b28c7b05c2026c6398c6901821c5474284ef17ca10a420e849d18ea31c463c853b0eb2143c5504373952a0e1c5878c6b0fa21b543bb859b0b2a16743b88c0908b20dcc16482d1059a318c9488c6888b3187c31183e318de1abc310823702b606041348bbf052e421c63d876518e61c547428b1108b210a49578b650fcf19845b1476588aa03340514373952a2c3c604861f0daa0e1c3bb859d0c460f8c63787710d5e1884622819901de02941b98c7b0d0a1c3c8438c7304ca319c20793290432034c632868b009207ec2168c75027a42f21b9cb0f070e06640528a950c3e1b543bb859d0c460f8c2cd86af26421d94398873306e61f9c0828ff100d201942b747e78aca1a9c35687330c421894027814b0686149c7f8856f18e231e4091807708520d140fa8c73095a0b9c632848b0c7e29b21b9cc45181231bc63587310e66187c11b8c75255e3f1c3f3883106e60d2c63688fb1fe2041447f8c6305d618b453d48ff84a2319c1d58c6911fb085c8cf48fb8c3e188447f88fb0cba23f2587c6d5070e1ddc2cd86af0e6606340c4826b04d24c6c0718f8f05cd1f4654a86d5070e1ddc2cd859d0d5e4c843b8861f0c4208dc3e687c90fc61f543e8901504d609a4843931b161e05dc59f4b0f8592405430f862307c61ccc3108c6f177e311463d817d0826302417392e5004a022c5f280c12622043c58792af08aa)) (q (ReplayFast.packedGroup 6 0x541aa8bc37f057954560aa81b0a8f73b2ca3d8f0aaa270dfc1cbc229072d5316a2a842d2989436e1cc90daaa231304a35550f856a044c19d82e68c9f1bc432751618daa0dcc8b0550d9df21dac79e550b884a0f92a84c6cd0c79541e1cc8fc0aa0b1d3c29d4a4b8666292a853c5a5214d540e39d8976aa03098c0c982eca9ff4b9c87554fd8882120a44ac6e5086e2252a7dc12309fe04122acc1492081155e2ab8558a9f34ea431a45598ab24f42270c48309c21212a7bc6ad0e6d53d620c93f2a9e7111c2c254f19d4a3a4aa77c62d07a553b620a91a4a5c74b8c67a54eb8f622172a6ac05100a6195a752d4d51d4953a684084cca9cf06dc18e46398da218e22dcc58f02da16e2a72c0b529c7420c0d554958e8652523e5c07f01921f2aa70c3a5076238c28c1d1830231537e07781089b2b03bc09c8d948f8f16dc3e3885ca9bb16847ad54db920612b22ddc4470b76161284cc02d005e4262a6cc231045a00c2a4ad49529af1cf44f954d5874e384aa69c4fb0e6d534601783d92915533e16080308cab1d5432a54cd8df6111c35b43e187c211eaa65c6d328d153260688b7ea98f01d4a62c0730d1d530e112901c91870d94461925ea983084414554bfa376066a0e5c2b9039552f6378874d0ca152ee21283dca8bb5174a5641cb844e072aa56c61f0da244c4a5694baa9730a7492b54938d62481c35b823102dd51bea49816e9eb71be41cd8f5a88a7114c38243c1a2624534a3783c12971138627083e0a97744c48a694b9884e0f72a5bc43d090552d6016816ea96725fc1b28938a71705249c554b181be02ba88bc0fb27e90efe1df844ea057166405681a286eb0dd488b4bb58dc240aa5d8c39906b52eb65da8bad0cba2ec25d9c669176552be393858888f3119423c86b68af310d42bc54ad877e1adaa55c3bf07c5501610d8344957f10941f04395a80a0d7215ec39505792a8e1df83dc949f293c5518325157d52563cf9494a9531b542cd8776a94f054408a43f780a60fdc0184e5986da396287ec56b062a43f2a52c14b024d47660f991d8a947087415951718eaa45c2748ce91074a0e9c7084e919d220ea470d4a4f86660cb452754a1a75218d42109498972f039c1594b8d878e14125a2cb97168a16bc5c6549f851a411c14a506b80a241aaa4ec20d2921526e1ee9499a5061a3431a5497a91601dc21381d30c6d090e35f8242a92b1cf44f8549380521412a48c6371ed618f2a47c295291b0364159548b8c7a4a0c0e94fe587223f8a41bd09d0b623f922cbc597106d44561139114a91305240934fc1845e3f02a43c0f3024d52162e090cca907112c7d085830b0a140c2268030889714042258580a90346a417241cb839606faa3fc2b721cd3e1e2738f86a8fb1b1c3b8547ba5ce51e610f868ea4531b7c35c8fe30cd248a2a3bc3630d7251dc3dd925ea6c31b7c1b6829d26c151de0e18223048151d611286cb0d6d51ce7af921524ff10841fd51cb8dae49fc8e5826889db13ac276525f86d2493a3f3c6690fcd40c62169030a39318848e450058c424012358c6b124bd4e1e0669386a7df106c9f74871827a21c29bdc40726f502860fc80a085b3053c16c53298d3e4ca27e2c1391f89476e21091daa177014c85d4fd7886a3f5aa2ec38128b91936205864c931f103c4c75435883250d2010c0f100412dfe0788b7ea3db102c8f6482f81e220baa38c133035548260639208a44b01ac9124d6d843e35b27c4c42d1f1151863639460a88b102ca225079809e41e29abc13b26ad4dbe063936ea6ab032c9aa5285818e4a129b5c41326d551be30f9252a3ef04dc8fb532383f24c8a99ac323266951b609c810aa8d703048ea44cb8816132a8a8c1ff22a1487e101921ea8cf1b3ca33545181be5142295c14b0a5550ee210943aa84710aca115469870a4462a03c379280d4e260aa9388a6e717cc9b95371884e4dc29bfc60d26fd4d8e3a79362a32307e48c851298d9a44a23e8c69f0fa138f60a78e3c8c831b9432051f1883a47c28c6c2152319468e0a491a2915f04c4457489d8dd62272448c21b112122d63a888b481fb011407e49038836240a931c42525510a8e3a682a2a203106c8804495883a12527e6c41b1f993ede01f8fb6a0af0e4c9319056a843088c82b489b9136403292fd207012605ba1cbc39724bd0aee15d9420a00f3fec803816506b9519e2ce9128a8cb1e747c24b7b827a2deaa31c2a922c951861c3879d0ee9517e1c38774a8bb074444f92810456089c01882bb02220baaa2dc4410b2616121c1c3830ee151669d4864ea8af1d5432b5455885a15ba833c21b20cd514e1ef8029015d514610a82510565513e10a81d2a89b10ac389944b843a1a3a326c1370776144c1ea864d0abd14ae2958128a89310a42b55447883a1264200498f819a11541eb898f01455116287848b07d5510e3a98654a883011c09b87c0a87f18d40ea41c783fe18b40da81c6a87b0fac00880b4850f08c4143808ea87719241fe543981b6127486854378df612c28dfc427237d50d6105943382861f02a18c6cb0e3550be01c883f0f82002c1e8542d818201f424785df250a3d9c266542b8d561ad425b5429a0fe4f9aa13d0fb0d093e0e10e8f82a84b024c04886b6a8471c4c8305421857200c2a0fc5230b9d507624e941b81b613c2a0cc6c90d6d) (q (ReplayFast.packedGroup 6 0x571e7db86572b2a1942ae2ce9b0ed63ae281ac7a12069570e00481c4ab83012483855bf9ca21e3472655bd88420ff2a31c6cb28c556ee23e8197090156e635a847cab6f26bc2d889aca213406c88444f5a14e13d43734a6f871629baadac4370dce23147ff857b22b7056c8ad55b387221dfaad8c38f0efd56be0b68588ab5b01c4ad5c075036156a632d89e88f031b7c3c055a781ce13caad2c5991e19568e2238588ab2b108410c868e8dcf1b9c2d9877a96e310dcaca4b6d96ca2dc432e8b6c96df1f9c5b755a18ef25252acfc6610cb62ebaacec5931ee1566e20f83feab33111c2e48580ab2f038c159539b88564e6aacac6e7106d564e14e858ca06f16ac81b5225845a489288ec57707164472916c5d109591c7e38d871f0d8e1ea2838c1f920e1205e3f7881724592cb60d58b2d17e151c62128041009a03648335083818651c48419336ab233af46de85071d551b6e09e80ef0db5563e3f2810cab1b037c159558b86da3b3aac2c43d09ae11f2893c22f224d223644685e2aaf303b43e1554f85f21cf44de554b8b361eb2a9fc61f2af1409e3b19026a9a3104ca7754cd8d9e5342912c761299948262049208a2c3019491245038d8a140a5abc75d22c122ee2ca837f02da2d5c45d55239f3a01e402684ae890f012424344b5864612d2a34c06f0d1d517e1b18a84a84310a427853ff8daa517a327c74d0c9d4b7e25c8482a3bb1e4c7d28796a13f135430c4b5f870a2d7a81cc79f176b166c8794b5f8b361dca28dc04b008e146a5acc595070a552a5abc6a30eed2d5637084c10e012d1e36e870094ef02048eb4a27879619648784a238262208e07691dc8b1b1af45da42f98e7a208c1c98a231fc60be42c689b70efb1b1c3d1859b0ee916363be858d0726288c80690391fc6289c53b8b5d16a616c45a4953f164b1cec5ad4a778b4e16ac5ab8b472a7e1cec5aa4a2796b2169c5af458d8e7a208c51183931fc60be4513858d164a50243d1873b16c9289e411859510460be4aa7477d94460e4c3be86e71331288e39e88c51052414c53b882305f2288c2cd94090e76289a511c82305f24464462882920a629dc7ff87791fa216545118a250ca6283253bc8230daa23147ff82f90ef229dc547935f2aea51a42cd87ad0e761cf484f8b5b15da194c5aa509fa29a1c4484f4a7790461b544628fff05f21cf439f91190eee29742ca859b14ee194c53c43df877a0f7a945c2a90e35495e39e89baa49b1b2c377928aa4931bb4258515989821c12899c4c50d7a1c12281c6e90a0542863769158a0af04dc96f4b19a29a49349244b178d52121256fc4c1098a2b7a52dc4c514b529fe3ae952294fb46eca58844909650e0e36a838290d31bec8b1482b8a9e178a17cc2f910471cf43adc73913751b6e899810c85f30e1417c46538b4e402217cc65306c2088c82b86df05f21cfc39e838514fd0be61c282f90ca71cfcac542f98e7e0d841c9882b10d2208c39e82232842415c82c8f7b0dc6233441a9039065a0ed417c81dd0ca616ac2ee875b0cb20e1453e465386c20e4c41588230e7a1cec19682f903ba495c14b822320ae1b9c37186db0ca62c5c9ff86c70f46428258bcb190cf62c5a329c6c70e321c6c3d18b5b16ba2c5426b865294fb29f4ac28a74ab171cf41c389fcab1308941475587ab06055c30b55858ea61bd432855838c2e512430c5581848a094c35b4443814e110c241557f828a04a2a91c6fb22c152be2e48447295e548aab8c6e92ae153e634e923f090a108c27b43f584363eea1e4c3f50791194e362867b0ca54f5e9eb939c8ca753e432955718d8a55c2abec44728e9427e1129248a13b427c27a909caaf70fe429e55798c421a1469d48b58f3a22d2abbc3850eed55d61c28770aae749ac3549400aae319ec38c551f8ea2547c3ca46ab8d5609a2ab7c6c50c691a5e0f68318889b23047bd869682d705ac2268588aadb07b4a4f556b8d9609a2ab4c5b11381559e29f92f30a892e663348b98aacb1104a00556381ae02f2534ca6914bd55860629336a99f0afca67555f8d963d6c1cd8225055241942e491d304d155767838f110eb23b3a92dd25b07ca108c38d4a8f8b2a4d7a534ca8f097a29a2aadc74f0e6d20768e8881caab31b1c3ce876eaa9b1b0caa65557884612b2aaac58103061622aa2c7972a8a1e6aaa9c4fb0b8e1622aa8c16d1edd3df61fc8f7caa9f1de47e8554d8dce10cc8e6554b8eee1a8ca0055498b2a3f42a3ec79d28f9551e2e49364a4d71d3c93555458dd61ebaaa1d4ff1d9d521e0a29486a05340a43bf554186f20af2a2cc6e928b13f463b98fd10eed3fe67fc9008aa7f19ec8b4553d879e2a32a2cc67b28b218d2a9dc36713bd54e610d9138aa6f373c7a685071e59446636991189f830e2c7e055358dda135c38d4fe18d7e3f82280d0450a02161aa99c3872a392a46a998974905720ac4638696947754d4548836d147554d61b78371140154ce1c789e0aa6327844e685b3133d409e3779026aa5f3c1c77a85071b8554b621392a8a8eb1bbca3a552b884a15baa94c53f0a7a13f41fe55279ca23ba41d88ec2aa4b063c67655238b92412aa90c5810e4e1e6aa8fc6f70b9e1e5aa6cc7510f29140e33d871a8a03140428194d90d6d547615494c2aa37135c21e910caa33108c1f2518381da04c48c1550786f2) (ReplayFast.packedGroup 6 0x59bc2068809ac5a33fa337c733049e0b9c98d4337982e04ec98181fd03ba012464581b5059e078440a87c510162094b36833705360bc43d9866f1a110bc630f8621210e342a165c4052cb24c3214dc1fd00b201548e78c8b036a5a5c65c9333053631bc3e2968903c230d417782f1065a44d40a38cef01e603ec7f48c1718a61764095850d26ae1fa443b85611a0609ec3068bf3018e340214dc809239e322c14d8bf30182031c5e68d0105962aea89ac2ef05ea44d461a4abba66631bc05f8d0b0c221c5491d42cb846e09548c882cb19b90a6e9998c6f10120a6c41291cf191601540fe827b19de0bc41cf833719ba0b3c0c38c168537473c64583331576464461a8237053632e4a268c6f26670e9c061933319dd513605f83230c3e051cb4c8bf3018e3404a268d090eb206c43068d02ad33051c30f8fe92d322f340668d01289a183430892bead3358548dd84d523a5473e8e78cb92d2f033c06583ab18de2f34b4ac18b19b9473e19187330c3e1894127918d263633745e682e7075a03346378d0b1a0205343088fe895770c8c0ee8117239e0cb419981fd191659b40da919103c208dc14d881b19721fccb4a8c6f157634040668bcd2c2a031c5f956158d5a1a7cb0a91ba9577187c310944d1a1219743348d0b0e2a2aeab4ac3ad019233745f88bcd0322305ab49c21d0e221a22b48c13902115a3eb01823701355a36944967f199a5a2e1d88cb8ad1307f417a81e0ac031a9c35796012cf9590606180cf17d54cd6357869f2c814b96972933519915a1e1098796ad0b197432d89ecad0730bc0798c0ea0d71a9c357906a93030e344c0568198220ec460754a38e22528a8c5d18b18d959fe3108625041e07d294fd29f18d1583e01e86250c46022c07a8030a947583ca51567d8c42189410981f4ac0f064c85955c98e66187c31295c905ca0b9c8c69606acf730b4620863f186d4a7e94f8c64867b01d403b833cacf3187c31194cb07c559deb3b8d0caceb59d463851aba356106420b8d18a35746ac69452a38c3e188c95156779a3e18fc653567598ca18fc63d567388a20f8aa18d4311a7559c603a92a8acdf104c20c8d02acdb322c0e48ca2a51318843129288acd733fc3168c8cacd332442838c0aac5f2f345e98507177150c6658863f1a2d4c86305856e85631a7c35793210d4e01e415894312c5e0992b33c21b172d4abe9578c08accb34ec685862d1931598e9648c7aac33586465f56258d5e1cccb1252ef8c3e188421592eeacc310b4a2a80732ba9597e2169658acbb1a9c34f87190e3a4a34b2dc21f0f2d596610e95d4acaf535c4de56558d3e1dc40cb876e8ad31ab434f8568ac07187c3129602aca70ebc66e565198ce08e4635517784aa05fc8bb564f9792337422a8ce0ac9b187c31192a907c61664afc564b84f60c82958d2b1184959265df8c670476318ab23c1d505ba09a2b22cc4b189a0ec46225177a2ee0e22b21cc47189608ec5de5641814a09aab1fc333259d58f621695d4ac770d7c1c4563980de01cc0d8563780e201bcaea56359982324c11d8bd4ac67080c1038c82ac631a9c34f87190c221c6ab17c03f0d5e1a7c13481cf01c201e2836c61f0c4a00fc10a906d03a958b631086230a520ffab15cc810c5a328ab14d41506bd589e21192a8ac4b50541ae56238e4a1ccc18d8275239d4b269648c62ac434c4c635561f8d5e1a7c1548266abb31ab434f95d8a08b18943119044ac3b0b3c648561b9a1a33fc22a8bceac33303c2838cb8ac2f1a7c0c5818d0eed54462629510ac2b063423e56139932331411d8bdaac23326466c82cf1849583e30f862100e201bc34455bd8c42188cade50459f424112b06d29918f5582e37f8cc4ac131c94399827b04ee0c62b03c0f3216558169888c6b18d20eac633424f8c3e18941279603842a07523b2cc7b0eca319ab00c311052157fe67595fd99b20eb463e55fb992618b468255f98d5a187c34f8623084657de24183e2a02b03ec80a55f58a5212b2af9d3832be310a427b4797885657522e0c5c10f2d57be4f989ef0cc227aa834c42920d157b639e89dcabd739447a285df1ea957a621393f09eef533c7bb55e79b3e12447994f399e8e3ce42468da6a4f313ec93c55e58e9e13ec9b255e18dee10f425b5049a09225e2ad7c06900ca15b2aa8c6f10e9a53529c8c06500d215aa816c41f085212b22ddc03f272116e601683fa8b5325ec2d485bb0b7240b29b2c04f00a61512816c9ef13b616b4aa889a48b7716a44f785bb138e16ac4ed45bb8b5225ec0b689ef0b76271c2da89a48b5325ec1cc85a88b77163c2dd45a992f616a40b695e08b534d942d485a1205a276a2d4c5a9138d4d964d285a126ca111c39395aea9cb01f4a7255e3875e0ea4778514f81e6453a9e9c05327a55786aa986a924d5577e0a4916eabbb1eb49ff520b871e497a44dc6e304461b0c44d4ff3887a482a321d00d1fe6190aa7bc41d07fd16263b094f70b11576e393857f0f25515e0f894568ee70e143b955d9814e1212aebc38728c55756310861f0d1556c63639574a4ff21fc46595b0a4eb109493a46518cae19441e1927eaba708640ea55d1842246a2ae7c2eb05ce085c89c513f8ed244fc38155cd810a00c2a69c76129a5572e37e87acab9300fc01e82e8965f2c74597451f8a3e1592802c43d2009))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac65c48a781962aec98e462b89da31bc1648153208113b662982b1179a091c05c907f263e08dc55d8cb906eb086c07382b30e2a342a158cc5301de077412380b90fc20dd4637813902120b249488c8b09da0ac4100820519724bbc68444ed848e1884311840500b2596c6848825081a18ac67f87f107fa1f6c244849b235e2fca0eec04903ba4a24651437586ea32e4276969501de02e43f0810905920b449488c8a89db054c12380e1007602e4405813d0262340c61a84291f4e41e465182171916062c66e823926450dd6123803b01de02e43f0821b06ea042409e81311a0630d4214907886eb189430f918d19160b44b4a42b1848e314c07780b90fc231bc09c810905924a4464582d119ba0ac465c88910e2a0cfcb2a9176856331bc09c8c53006a033c3e087d9260600d46378139019e1f04401803b048e041c39887330c4a188c0268083006204140a492ad1a0e06ac2ec85dd1756340a123c0b9101600d41588ca3009241b44538cb903f6471463781391a0213b41ba87c10fb2091c1d78237157633745e686ad0d3e56ec0bf91bb18a64c0e99b8bf2a38b229c65c80b910160ac4651906d20fe47145e6818d1a09471655d931d18a641ee0bb8d049577187c31282370476471464548a78172202c1588ca320da41fc55d8bf3114e2f3403e930318de026c11b960320f6322a981cabb17e6229c5e6807d0172202c1588ca320da01241ba8d0120fe00d409c968f19164f9c0fc87c110061f6405a84bb0355229e55d8bf30172202c1588ca320da01241ba80350c3e18948c68c8b03f2229c0bf8c530102062c637813927d1229e312861f231a322c55d821b0562328c05c880b0fc2041c35386af0e66337417582d1264608dc981808518a603bc0848131186a229c14a53038d5a1a7ca58847d030206346298c6f25af03bcb48523b85a2042289ac6ad0d3e09540cb847d23752aee1588ca30172202c83690e906ea2aec63781392269473e0c18d04a26b322c0fc827b19de0cdc17782f7186a0524a0250e9809a086c05c907f0c3e189401f929103aa46341648237179a47fc98e813118a6405461a4abb8172202c1588ca319162aec5e6907ba0f6337411f9322a0f7063c6824abb8316585455d8cdca0db340430f862501a6031c06680d119722fcc5e68c6f03164634b0a8cdd19162aee11b932285630dd468082b101a6031c65c827717e50dd6202837485630ac49448305186a04c40ee82ef006a3d843f88bf08563187c31282b10fe21f6c55d8cb904ee2fcc9d680b7179a1224246918d19fe322cade82051a112aee94482ff19de187c1008c8b1f960b741d08cdc85e30bbc5f840b98fda02e4158cabb251102e63f680351946012415880b9186a04c4178862b0f7a41b48748d00a0db02e461a80ed20da1fb4214841d20f6340a874c0d301a232e4a9c8c6ea1c7454431f801707dd41b605c8c350fda03b439287330e5618848368d03258242ec83dd1f719fd41b605c8c350fda055c457850d20e2341c2f985668c5730d43108623080a0dd4b2d8d09081a33fc1ff850d115d0dd630f86210c5502e605c83751971205606093ac817305241588ca3009200d435386af0c42188c14b81fb051e04ac0928025102a41b403880b901ae036c1fe8c6f1a0233fc09c92d6a0db0ac40a486af0d4e0a5c147812b024a009440a8ca303f6012401a861f0c4241b463781390f7a101489a506d82920ac435786a7052e0a3c0928025017a04ac40a8ca303f6012401a8725036216fc8368d0320f604f424d87bd082a3402836c5bf0d4e1ab430695f4902b1c9405f80d3019e02f46808c6f093a126c0d8860d20f518ae9bc930c89db187c31086fd0dfe1a14684437582925014158cca30092205401a87250d4e187c34f862505de18ac027830102920dd43cd8d0b20da342441281ff03ce18fc67f81e1036a322c01f9291042e075416e83730f4e1ea415884ed083e340438d8d03231a04f45e680cd0f7941b63538d0b0d5e187c310908705190dd617788150c3e18841ba805b027204f46378d03218633fc9e68d09085a4de21bac30119de0bbc40a80350c3e1894178906d1a12209414d81e1036a322c01f9291042e075416e837519ba438c5f980c5018243a2871c04f0c42188c80a8c53069625e431f8cff095214d4201506da0da052402782ef00922054871821f0c3e189401f80790f2e101468087bd019a034c874cbcd231a32e2178c1fb03fe32e41788d08a0db0524027861f0c4201c48e781f903f607fc6458cb91a1241b487451cf817e01c4024861f0c421ef489ac82526f23422871d1c1191518ae17787ed0c5541c628686210c46144428a8d032b3633fa55dc30505de18ae5f88c34853701240ff87bc83bb01240238ca3060a30d202ecd0b00ba04bc09f814318de340c3078fe880bb0a6c0ee805d03fa012430f8625066e580c8c68237179a00cc3de87b320fe1f140f0800f01350cde0248c8b261e06d487141dd83ba0bbc17a914f186901760fe861f0c4210146858abb186a0bd4b498abb186a017402c84051a124c34b37840d01ce1c543058cff09ee122424d8bf3016e205c3ec41dd864619bc19b82f5186a305c64582cf02764c0c0fe81dd00920a6c6858abb0f7a41c440582372cda528c3158d089577187c3108405104a5a4c6844825880a) (ReplayFast.packedGroup 6 0x6246378193179a05f4629819519ba017498f907f1002032400485d9035500260038c170c42002461a850d19de340c5f9814501e614d467f804b081634140be81950312064c6298cdd18de2f340a080330192017498f81250f9a21cc3e080230bc234046858247199a4c041828f91212d41c60648b7ea0db1c943988d09809e014c2a04d0780ce01a4aea4cef986a00242938bf29973172c3d44ca3904a277261ac007182e521c5f9cc351a0a001c60b817d0312314c5f98c6e991701348a94bf3826603c40038c17032a064c66e8bcd00fe017498f87cd0f921fbc40687f7023205841778363075a5a346668ca3260246446454b9f82a22aee214856c914f27a44e483e9134d209630f8621173d07760798ff0823b03cc9a9406b8e1e1a12004cd050012001c60b81c500d6341c0038c171a06177408e406b800e305c0ee8d0302fa06540c4819318a633746378bcd028201aa276c04d2c1d0ac6310862329ed07760048007182e07160a88baa8013341c68081c503ba31bc068800918a60ac461a907116fd0ac60ee8c6f000e305c158819519ba0ebc1d1882519710ac60038c1701e600f402780092c0d07760038189182d07166808d07000e305c2ef811d831231ba05cd07f263901ae96c805d846e08fc11e8c8b2c0632e2011c55d0e7a1582004c00702fa305a003c007017233340838207040632e43378c8a800f008c68080b9199a04ec0038c3501da01745e6806b02121f94004880f01a641b465c8ca32c4659fa035c0b9199a187c31282c9059e0b346458cdd04b6076202ec007186a03b402380231a0202e4666813b020e00d430f8625019a002408482c9059e322c33792b303b232e4684930d00d5002607680471a0202e4666813b006a188431187df0fca1fac7b08405261a102467f83ff0a1a047417782f52cfa328a003c0231a0202e4666813b006a013c0ee80090fca01740038bf3008a1ef440582b119160b3c9ab810918a603ac00981c510122f3411f84ec90131894311803b2b990ac60118d0100ba077405c8ccd0276001c5f980090fca041c39982b105920b9c08480ef239e314a158c0b9020e19bc65c8045199a04ec01a861f0c4a4acc0ec8d0900d708dc97d40078046340402e80090fca077402780b9199a04ec01a861f0c4a01ac65c8007191600fc80a8c5301de042416482cd1f964acc0ec8cdd1946342411b825b05362f3483f862a800f00243f2806b1972008c680805d03ba013c05c8ccd027600d416793570212314c0038013202a1ef401d880b179a08ec0e2406b809e02e4666813b020e19bc64582cf26ae042462980eb202a01acb04812480bb02e466680d3018e32e45f9805d056100260118d01101e002406980c720da32e45f982b184ee328a004c0231a02077405c8ccd027600d4353869f1ec2012c024804519fe328c5f98009083e10846818d0904ee1d6465c871b0dfe27b2004c035004634040ee80b9199a04ec7b0804517e6012c67f8009000a203c3e78863020e188431183fd2c5a12242548d031a0e176c2688d050562487c04d8c8b179a19bc0c681972c090ac60228bf30092328c14e82771971077620284150812202468140238172333409d81070e660ac462980ef00460b2417481090cde1f7c65c87d503ba55845f941dd8172041c399802305d219bc65c82e7199a187c31280db076231bc685861103620e0403981d4804702e466681dd18de5a2c0ee8c6f01723334453802317e5229e1d3882584f633ba011c1dd18de0ac462980ef0172333409d802302121f7c3ea868981864cda0eec0b9199a0394344805d194659fcb11814703ba06c2344c82519160ac462980ef0172333409d802302121f943e78cb90d122f3411d862a8d1332e405c8ccd03161a22412c2b118a603bc05c8ccd0276008c08487e50f9e041c30f86250cde076465c82370c562f3412d868987563372315c07f0196026a011c2b118a602e466682470276041c01a87250e621ccc395861f0c42189431182cf059a322c66e803f0cde075c959802303b23f2c12d8cb900ee342411b8ca3179a032c024931d0f9a1f0490c882519fe4b2c85c42b1856241ec63742b1817233341d383b119de32e413a805d1945091e30f862103ee082c1038d0919721c4c2158688817302e41238c6f0562341465c81832ca5155e24483ea89db473c66e437580fa026a19bc2670711091e83d82b083bb184468540b9856202e43f0861f0c4a07745e6803b010a46340bf8c8b19ba0b440b98c6f0272042407580ed1fe2013c61a41dd848e02e483f84ed03ba2fcc03e83750135077627681dd048e4bbc68482b101721f8402690e90116322c102855718de04e408480eb01da3fc461a806b104a049413b82ef066e328a2abc73302a63e5482044ed83ba091c07382b101721f84392873100aa0324060810918de2fcc07580ed02a650e40458c351fd202f4093860d093614ea0eec2b105924a4464582d119ba0774064817518dd077616492911916091c9778d09040a0ac405c907f09da026c006807d17e650e4683904103ba02e43f08035025e055c0a481530216340cb378c3518de1774838855727e513b61238375846e0dd2158c62b09da31bc05c907f18a60ac45e688a71972054c07782470fc2042409e8d030c1a3fa2315c0b920fe314c1588bcd114e)) (q (ReplayFast.packedGroup 6 0x1a7c67784431fe21ccc312861f255201dc356910d03aa0ba4afc8731020a05fc47d8a6d090e34ba536c0a10d4e1a7c38d8a5384f64b923b2c007009a4aa403b8c6f0082028495a81a50d4e1ab430f869f0c4613b41f18483221a064453696251faa091c18d92e504f61c6c3b2861519451d967ea87250e660c743c6839c8637317c68f8c4101625322123c7250e66188431281f5050a0c6a058cd2926623452050c007048e0284058876514a52a7e3088a9d8e2a1eba536c7330c3e189417292a900ee0752529c0d70d4e1ab430f96712552240c21195f923a64f742564a1d95422e1c330865d170520363b587ae8ecb02841238609000e29b405844878c424cb454f96850cd22a72058c0a1048e02c40038bfb0c12294a108c0f120ad028605880070c3e188c5f293b92c4e31ec50e8c63040a00dc02680410c42189463984170eca498c63a80a118ce2b140698487101a510461480f31fe2020cb248b3d04224c9259ecc6523220b247ea448789da31143e68c770c3e188c98383e3177e114403f9354814331cc30f8623014203345a18bbe81432874631827718ca1d949318c7509da31ec6398417040a00dc02680410c4a188c0508bbf010600c407580f3185204dc24340a198ca01246228c7b18e6105c6318205006e187c311807f01421ef483f82dfa7aa0f8a050cc4500fe31949318c75028604dc6348c2919de11447ea82c905be028411f8c6a8ecb31ec6398417181230d45df80cd0eca2cf409d813d18d251c463a4b3d943a318c13b8c65009231ec10280370082187c31187bd20fe2cf4622967327412cf613b8c65009a1894311808b202a00c461480eb090f121c46ec2f704f631b23b2cc73186a2efc0668c0918f6105c50e8c63040a00dc02680410d4e1abc34f87650e36592413388dd167a405461481310c3e188cb398faa967b23745df8c09188a4c743e687c1027a2cf261bcc6d18c609dc63280eb18121cc43998c29020a0bdc0bf907318d61f7c91d4c358c46187c5a1c3e308ee31da59ed26318e92b166348c7b0eb22b1250ecc7b143a31a4105962718e6105c30f86250c46498c63a81430eb22b148c69603177e08dc1f18903019a1144638804b1f552b16353869f0eca1c6c4f64a1d98f6589c639861f0c4a188c10b92912602075416482dd1812498c63a813d143a4c1c01a8237082e1abc34f8bbf04d203348ff829b04ee319250ec6ad221a33ba123c0b1048e31f2270c21f1f75091e0039263000e54b400384e11802287453685f11802091c95485bf09522b14973869f0d4e1c5c95f89ed1a2e34846958d3b15421bfc2898cc5188658248c24a9f8c422a7c9964ac5a55201dc35687330c3e1a7c312862307c6120c88681d51f2529b606b95ab2551287650e869f0d4e1c5c69d8c351945287635386ad0c3e536c12344e1ac4e001a1b5c6a70c3e1a7c31086852cb21c72123cc0123a65932058c0070d4e1ab4399861f0d3e18843128623016212247e6836b25520f8c9dc926300ee108c50e8247186e2b142f885fd09c249c453691b90316075417592e7257e23ec96e4ac5800e294ead692a8943b347c2468d1494370e040ea4569891216b4a98436b8c4212247e68c71091a3412058c0070c3e294c058890318e102c60039627000e187c31193b914d602c435386ad0d5e1ccc30f862118de12c468a856919de11440b980ad0316585c62a8cdf06ba286c67f8b4312f20dac50e4a1b967a286c1b58ac499ff105c063865b29d6133a2b4cc6f1a2a33bc53584170d5a1a9c05884b1018e15a2535c61f12063432529c00714a63414b138a6b14db06140c48cfe94d754b4b138d1f081a0f9c35380b10d5e306c8468a6b02a629b4071829500823e9cb3f842505de0c1468c8c39241a1fb483f907a94db02c435386af052129ae67986ad07ce1a9c05884b119a229ac1d28cbc94d7334460d8d1f0e66187c310866f191e0ba41678a6d14d61974538508d98361ab435380b109621ccc310908d04ea59dc8748cd10cde323c17482cf14d943a6071861f0c460f8c68d85991f1d423601a8d1f008a02c465e8b8b0412498c68c813d0f821f3483dc61f0c460f8c68d845108ee4f9c5e85079826255e27c8c1470361340e30f86211a05342e20594329a0b589c6394d038e264232680c3052511294e0038a5318ee031c30f862307c6114423b91d5177d294e529800694e734942898c3c94a71ab41f386a7016212e42588409018e187c3118a5307c615a667f8177031e0624931861f0c4611442cc856925524ee403a80771a0229cca358bb89a031abc7f4901c94e700d4022861f0c4a07545398c4f1792338c6748c870102027409e8205166929ce39982eb0d5e0d744fd82d128d62f02529c6ad0d5e1ccc30f862502e60634b0b818b030a0d746728c1f19de44348e3861f0c4a076464982d113f7294c539836b13f533fe356861f0d3e188cafb4cef8c3e188c1f14cdd8f1a174a666cd3b2c163482637c61f1205314e7bc88ae987f17f46904b279a5a344428a8c3c96372c6c5934c379a3a12346894c359a4234dc2ed8d2a982f30fc60b850f0a2230da60bcd0f0a2a30ea5f9c14722dd202602780fb10112f363088d30848f123c2488d0c80bb477c04d4009883e58b2003cd050012001c60b818918de01740a08d030c02342a02ec007182e) (ReplayFast.packedGroup 6 0x307401a921917411336003861f1206091c1918a6d170e0b7c5e980a1000e110c9518d1901a246ac66788f908a24aa42668c59182a4e82266c00708864a8c8d582df14da2f4c1238323170e333c47c845101423464068861f0c4a01dc0be8c270f7a41fc051823703aa324411f818326250b7e05084cd035202842668247000e110c95191ab14d6333c62681410c3e188c44180350f7a018483f87e110a20f8c0038443254629ac05085e11a1a4bdc2ec814100821c94398845108ee2f4416f809d27ce15f4006801117ee51b402690150a9215042ab85ce9107028426685e1048e001c22192a3235629ac66781410646187c311930707c633fc5c38bd108a220969f687bc899b001c30f86232ce6001c22192a30142187c3118c6f0886001c95191ab048e313453584cd199e02840a083231a0a23fc5c388250f7a018483f88652742220c60c817d18a9220e951888326024aa467f817d00e201dc269848d188e2f8c37e86ff18960acc13b823711523122441c4891836301c269848d0dfe2f7c8698c0e904b333c050814106462e1c030886510ee220c41248ff91fe001a682c443000e4a8c8d5824714d6333c0508141006a1f045d0c8031a0920960508141000e4a8c3108bd1179e134c9c2848d0dfa1bfc5eb8bb717b62f142f780d904360acc011882506e60fa433b8741174134160d580a0899b333c05081410646001c95180410c3e188c95483e300d211dc9858b870f7a018483f8865099a34345e893a118ae02749f38f8b17ee144c80a8c38970f00d401b8033170e2ee2667c8f71a024b0a637d30726153136003861f1206028400384432546347c06892ff028246ac68a804b14da2f6401993d094db001c22188ff8c3e188c9834247800e110c30f862311fe091c536930717b12e2607787c294db001c22188ff048e0284951861f0c460f8c23b8bd317a22f1c3ac85e10b32277247fc7250d5e1ccc30f869f0c4218940fb8a6d0412082c10281ff1966321464e81d703aa093c337805104ee23fc9934a6d83ee187c310862519ae081c0fe8203198632bc64b805103ea09dc0eb824f0cde588c47fc17d2b91091e12380a114da001c22192a3235623fc6948d1f19ae02840648033000e187c31192a907c6240c038807708a234540258d0b1f56218494c823709a61bf415948ff800e110c95188ff19a2091c05080c9006629b48d58c6f199e012c90c88610c3e188c95483e300e201dc2288fab09a608dc14e86fd056632ca47fc247014203240198a6d000e110c30f862311fe2e2460e83e31206114468792190f9a313267fcc1b02fa315a5c4c75913ba001c30f86230b320f8a47fc2470142025c536800708864a8c8d58c6f11fe1d64b2689dc91ff2e246874247814229b40038443254646ac30f92ff11fe4bd41238cd31712240c6874b89841602840648033000e012c90c87cd00661ef43f0861f0c4a188c95483e300ee114404e8fab001a08dc08481d52c39091e050800708864a8c97f88ff25ea4bdc2ec80c900661c9453691ab00821cc431085e119a21d6410582df0afa29ac686804b24321ef403087cd0fc221dc67f854920f64aa45fb806900ee405412385412cee2e2267fc6a70d5a48142af8c390a1a013c80a84b10b9d29ae637800685bf02840038443254603244b58a6b00fe00cc30f862324321f3416f48ff814203240198a6d000e110c951861f0c460f8c481845102fa25ac03f809d0f9a23fc90c8d0f0bc2343247fcb83041623fa677c21f1ff9313604e93e700fe2fe42768c58986b18843129301212e32340fa8513060a30aa5c3cbc126022f1a5c1c20b040a33449808c8e96d3187c31086690cc224520eec04f03b9110e003861f0c464ee4003962708852b1606780c9178929ce0a08133187523de025804919491d965398d1088871d9430f84430e821d0c5b344438886001c5c192a900ea23dc3b289f091f333bc00347658142110c0038c6f17062b1495a873d0ec923deb3c83468fcf56843d347658c3a188c003861f07c646ac05086210e7623e447b876516ca1f9c6948d1f0282034484288730f82157484b8d0101611d9630f90d50e722da230ed5ed1361110e0038b83158a028495a81a508861d9430e92bf13b92e0e03b92a8958b1ab430f86250c46075488683e2888702844188a6d23564ad4003844317fe2fb45f3820b006e4f440258c6f17e9110e050844314db05044fdc13f19a5110e22180a1106246ac95a80070d5a187c34f862314da27ec0bc95f694db2cf405049fb808a317c6268c47041600dc9e84443814220c48d592b5000e1ab430f869f0c4a33bc6138483221a4aa4481806900ee07545fd8045167a2e0c62d8a6d0e660ba434f800719de110c0208ff101d61ab48868483014220c4a0a817f0eee2b146c389fa970723ec0bf92cc967b538c99b483181a220c2562c7bd212e4b9413a931093f71ab435384b117be30646098c1b091a27ea536c035006e302a3b2c0a1000e0104356861f0c4a0134954807500ee1d9467795f9221a07545369015034a067435386af0e661a7c56288b106be0dfc1cc871b0f4d2b1669781a5033a1ccc17492b50c3e1884562874b16de26e459e8b4396ba19745ad4b3d8d4e1a7c30a91d30b7e04acb04871b136d2b1624383890f462a864ee873d14f129b602680070082))) (q (q (ReplayFast.packedGroup 6 0x279a411cbf917ea1c94398861f10ca2f82408c0c3003a0ca43178bf5000e041c1798bff0c4a187c8c68be70c5a2fa431f88110436189430f918d0d4e1abc3998c010e2a2244b3391a906e60a541cd87a690232fe45ff861f0c422fb43ac8ba68653030c00e862f17ea001c08382f317fe189430f918d17ce18b401d80bf0c4210a41948be10fe62fa431f891520ce588c5f682f5156d0ca62148823000e030c00e862f17ea0eec08382f317fe189430f918d17ce18b401d8059017e1c94310804f0296419c03c8bed041e2fa431f8b370652210ca688451252613cc9b99035109e2ff4b2b85b507dd0ca60da805900ae206c408883d03ca072419486769047030c00e862f020e189430f918d17ce00ec35386ad096e208c9b9803b003a1894083861f231a030c5f3862f1046013c2448bf5000e0bcc5ff862d00b202fc3998bf9115221245f4820f1a0201e45f68145096a2f7a424c007077618b49b588491016204c0e483d50592141c7ea8bde915300ec00e8625020e187c8c680c317ce18bc411880909122fd400382f317fe18b435787330c42136c4548d0111222fa45f7835d26d618fc4248979101607241b481c69153030c00e8bf9000e041c1798bff0c4a187c8c68be70c5a1ccc5f684b517be064c5fd48238912030c5fa8007020e0bcc5ff862d0e4a1cc430f8be1104610a45fc88658a82144c4e1482381862f8400383bb020e0bcc5ff862d00b202fc30f862110462fe4960851307d62e0448288490c7e204c5f483d52cfe083c283962300f2053c5ef482381862f84003862d020e015c05f861f0c421fcc5f4936b0c7e213c48a881b20ce47845f647f380a259fc833962283c7015402c81e28c5f041c061801d0e4a1cc4158841d023e12645fd862f0a7e17fc9238715180118be0618107003a001c1798bff0c4a187c8c68be70c5a107408f849917f62ff4b168bf90bba2fe45ff80070c5e141c0c98bde8c5f187c3108b5b09ba2dbc5b243938936047a00ec01d03020134404803b01063fc4075839310ca30f22abc2d110450e4e0838083208d079e00383cb2cd618fcb15401d8106041c00e9046823f18843119410803b0074026803b01063fc4075810704ee0bcc312861f231a0154003811f188232bc64b81dd184634ec38a81e702121f94407862f0391079e61186250c3e463464b82d1253a2244674411f8c4a041c30f918d05e6020c026803b1fe20074244849d0936155c39987250e62162413b8057000e0f2c35386af0c421fcc13d879b06be595c08f962b0c5a59ac9b58c890c7e213c4bc881b0726079a08fc49b093a013401d80831fe21c94398861f139e16c42d389c313b214ec08f84d520d20a948dd47f38e621ccc08281931879155e0838277000e187c3108cad192a344c69a862d0c7e278a179c42b1a05078e2ab811a822f0eec1f5401d820e020c026803b1fe21cc43998117020a09ec0f180eb020e09dc0268055017e4b1c08c850d0562007417b82f519e2332c8fb821b029e41a467a401d81d6328465282f323ee3274654821b0039078e083827b0322013413b86250c3e463402b87f3103622a40f18ca10746327a0f1c6250c3e463401d8057017e0bdc17a8c89199606d410d92ef029e078c03c8cf9083a18fc67848a9903622a41d18c8923823282454cc9f2382321a441d0e10231219608b805500b2001c244849d09362c9c688811b0776155e3f8884d07d5041e06780d10e621cccb208ac5197a0134041803b1fe2041c08b8cc10302064c082410790ca041c6608cc50c0a26c2083cc2f10121ccc3928731255a1624026803b01063fc4b418107000e0f2cb0c8cc108e217fc2ab4865985e4ab440487330e4a1cc42c485d9198211c42abd1bb06e6167a266c1f70412082c1028883196501ae30f862100d5110e30f862503ee08040eb8c9285bf03249bb8247a2f24e82050c0ef1f89016e2048f60808310347b04007800e498c003952d000e110c95180a1034a187c3128247008207dc02d8d2905be082494881d5197e0b741b9918d0aae518c2ec87af2549016e00384430c3e188c983805a8637187c3128c9b231a425a02dc041099a07fc18d8247000e110c95180a110ca329c2f0805a90cb028418d8041099a081412381f70412220c02b800708864a8c0d2861f0c4a340443285d9254a178464781d5049e0dcca3187ae91071abc30f869f0c4a320cb23929090cb4a24177800704ee155c6058bc118562f9c9d68f7917e1155e30f862503aa093ca31964d1945016e02d805703ee187c3128c0d1786425c94881d5059208dc43244cd8636010402d805703ee091c00384432546028430f862525fe308c266929103aa0b2411b855717b221968ff93de8aaf0c6c61180a10886091c020800725464bfc266929105ba33a430f8625231a0ebc66144cd80b6015c050909725120bbc1828b2d18810c6e0208247000e110c95180a10c3e4c04481909702fa4a2418282df099a4bfc18d44cda602425c944830500ae07dc1028b83186a30ac62385e116fd0b7e694820519210106123800708864a8c8d580a10082187c31182df1a3234a406884cd0aae4c1c98092a907c62f4c0be807100ee114462c882f274230ec3e981dd10ca065499a84d30dfa1bfc1598cbe8aaf0b7c5358d0f099a02840038443254634640688d29184e) (ReplayFast.packedGroup 6 0xf602c80070c3e141c5a5873b10e1004e00e8055000e0f2c357869f007e032c2ae882103c60ac40098cbb18ce30bc65f8513198206240c78c0f2c3209a4076919301322882009c107007e030400e80bf007a004c177967f1f1e30a45f288dd18c9004e01e8107007e030400e80bf002609dc7c78be4802700f441082f30aba078c1588107003a015402c8057017e001c0f38f8f18ea3194b3a8c710776144c1f793bd109e004c9a841e7807a041c00e80bf1f1e30a201ec82105e615740f182b1020e00fc060801d017e1884b11967f096a079c01e8c3b188230c4b3d862e83cf208c634403dac4659fc17981e305621a7c01e881103ce4afc54f818703121dda0f3c61f0c422ae455e8ab303ce02c2411c62118ea31ecb3a862f8eb22af201ed60306e619bcb11967f05e6078c1588621153e4afc55e8ab3234e144c60b8bf5093a00f225ad6232cfe4a7c25a8fe883c71c9439881e30a8112d6b11967f05e601d40a692c10cde0ac44088823000e1ccc30f8c3b188230146158c310c5e12d2411c8231062210c65782f519ad210e30f862f136520c6003861f2cd2141c39e8c2325da18b45c2482399a60bd46544811800e187c31088312cd2208c8d388111a5120c639982e90c3e18845568aaf148e079c94e4823800e141c39e92ed156520862ae8107007e032c06080cd003a02fc003873318e630e45fb8cbd1a3209dc6538f8f19a2588c17a81b1029a306c33782e90a0e323c1678a468abb00fc066855d003a31cc0aa80cb197a041c7f448118c5a2ada2aec0bf020e54542ae462f800e0f2c316962b252e0bd4615455d8852041c01f80cb0182007405f8be518ce157424e84f70e2a31f22aec393003a0bcc13b967518f631c40268c29085202fc00383cb0e4a1cc430f862118f2151428a8b81120e4b2483382150cde05448344107807e0074083855d0c1a17fc63b455d819a0074639860f1a41041e01f80cd003a1c9439881070a8214fc2df811f187e31ca083c03f003a041c31788111042157461486071879208663a86071a49204600383cb0d5a1a7c24286070c0a31f22aec5d90196030400e805500b2001c30f86210c222f946338c7105e609dc1dd85132cea0fbc57b8b81108e0f3c437855c8c2318443038d308c5f041c2ec803f0182033400e800707961a9c356869f090231cc61c8bf71a32346c2f88d1d095a016405f881121a2315a083c5d9007e03040668059000e0f2c356869f0c42188c15893b70806120461c8bf71a32347c2548d1d0a22204462b84ed1836141c982403f803a2efc0838bcf007e20845e880c70c5e2eda410c60d065118be0838bcf007e18bc2ec801d177e0164410860f17b5208600383cb0d5a1a7c1c9848117ae2eec39287310c42188c5e9853f0a224edc5ec8811177a13b4b17930490231444003861f01e2415c4e183cf130d18be00e8831177d0ca615881e3883a4b0201fc01d177e00fc0838bcf0c42188c0f18bd706520ac431784028653001c1e58107179e078c5eb92a72c5e2ee41948bba8c5f12a45e880c7176d0ca628680ed00aa479a0f1c107179e2eec00e8bbf00b202fc39287310b42078ca8a853e83c72ee4076800707961c94399872b0c42188c9db90bb17b2107cb178bd30a222042083cbbb000e1c9439883e70776041c5dc80ed0652168428a85450c5e20844118bb70922078a411c515000e0eec05f90d10912078a410c5150b42001c1dd87250e621ccc2c481e3138216944df462f8a2a2ee40768007077600745df83cb03c6122c5e8860d2c5e47a2194c107003a2efc5eb862f176e20845e880d3178a09dc5e18823065220c62f88bd490472ee45dd800707961ccc0a981550cde2f1cb11962f17820ba41679316865300741948bbe90432f5c00e8bbf0c5e2edc083805500b202fc2fd882108a254545dd8bb901da001c1e5962f2325208624e85fb17762ee407683e7000e0f2c3928731283a4dfc215962f17a615045ec851310232d34438462f97ae041c5dd801d177e02fc06380c517a22f142fd862f03620bcc5ec8bb90e6601d40a98155258219bc5e382e917a64fac5e0462f818e2f445eb801d177e17ec286851317a6055455d4329817e06c2083c01d177e00fe0c48bd4807b013401e800707961c9435687310bf6062499e9045085215042e7401d80b2001c06480c3020e00749858bb705e609dc5ec8bc307262f3c1dd863f06522eec4088bbd01e200fc31783ef10424b1a317c393179e143428a851317ae2f4c2f98b9e807f007406483291776016498580c3176e041c13b8bc305e62f641c98bcf0c7e00fc00383bb009a02fc3998621177218bc2898bd30852419c3378bc705d2588c5e082cf05ea2932408c00707262f3c1dd84ed28722ee45eb85150c5f4eec457432981920074083930b05e62f640618bb704ee2f0c1c98bcf0c7e00fc0269015065100fe003861f0c4200fc317891286530074064810701862edc13b8bc326160bcc5ec8393179e18fc35787330c422ef41948bc906ba25e41a5827b179518be3168bc086530074064810701862edc13b8bc326160bcc5ec8393179e18fc003824f178218b430f862113c50076068801d020e001c41883cb226a338413d83a319e5007631281070c3e4634061800705e600745ff8be70c5a18bc1948bf91022208c6808bed0eb2)) (q (ReplayFast.packedGroup 6 0x86410f82e8968f1af42628b468cf719ecab74b678b5616c45c74a97a36e2a5c3a58b66a08b0b740e9503580fe0582814c21b042e098a812c0c12639405601980cb1ec1404606b933ea00f04dc205851300453ff609b8561211223fa7fdc0cd27413fde1ae91950e660b147914ff18b2a44aa6f5d3a308aa37aa441c051036e34a240bc2b505c9003e0fd88170fb202cc006800f11053f6e06094e310293eb620e849b28352af62d3911a903b25e415e8abc8487088c36f829d103a090a7bccf7927313e9e04380ae9c0b10ac27c46478c8e3e3227bc0e7233a0f6c27b4b35884613ca528c43d1899216e07b94a68dcb18cc702462b86de0d9c52845af85ea460a249c0cb03f62cd431543df87d21b942d7843710b6124a0eec3df03b93e861ef90149f3b0f7ca0a4f8b87be58927c3c3df20893e0e1ef93d29eef0f7c7bb4f6787be44b27b2c3df2a453c8e1ef90a09d4b0f7ca67450187be14021fbc3df07ed361e1ef8f869a8b0f7ca2e4d2987be520a689c3df200d34361ef941685770f7c15d4d0b87be419a11ac3df046934161ef8fa09a070f7c7c14cff87be472267cc3df233133ce1ef90b699e30f7c85c4cd187be42ca665c3df1fed22b61ef88ac99770f7c8084cad87be3fea653c3df1fe132961ef8fa699430f7c7ce403187be00c264bc3df0d9648ba130c40704c132366b2823b1ccd024e049844e99171d7caad42c387be1cbc16282c304524282644c1b704a24634a1f86c528a131c67b3939880b7012c02d4b9f82a62e7a637c04b1a15315e0a68fe8806f00dcae04b2f8bb22cba62ac5a720512cf60258b3c989b1d8c89345698ef215a24c0c39113011946354865091a304c44684c4781de4b4a08bc407022d025622480948b831d3c2e043c989fa0f22160c2c129f530fe2e395e498771aa4a7c4c39a5523eb261bc6c528b1090635f8240986b538475246b18d5a1ac2617c03926f52c46588800698570f7c216821d20f9307694285df29c52346076810880231154a1787cd013a001400888d098374d1c9434c15860a43ba02dc0d100b5303e22a8a20981704c40768515180f2bdc9784c05879e2952600d4b306ce0dc44914bf19c5a0e9c767431986420c6407f948891af0f7c357962891a7235c39e88d297db0dfca044be9887a50da5f3c6cd2aed2f8e032806303612f86499892707d224aa5e9c4d70d9210f423e83cb000e409a427c14b083e213a186c30d0e6d02660da8098977712ac25286b6976f020406187df0fc21f543fb8801235e058c2d281aa9743149c8a14b9fa5d206c25bccb7900452e2e5c5873d13ba15244e44b8b936226b42a789b88a6f035c7c7412b82924d1c8fd8125025614dc90b4b8787be3f3c8124b83a15a02f427b84f1011a1bbca0c4b81891215a4a9885a513ad2d961ef939a96b70acc11b9222969b14545bf4b4b81b202f421e9358967b1034489482580662092050c0c301412cb60618b3c95ef1f6c426943c95a718b42838a7a958b0eec20383d4957300cc06687be956f085c17092731c792ace207803901a204fc3de4aaf82a254aa556d51f0ba1155602585550a924f5a536c7570ba614ea535c3df1f061c4c3434a4d8b6a26fa510c0c92741276620784171e45273e01a80331a8920ae26290cf0b46406c444882a938710441e84913806e45ea483c73d2bda152456948ff826e046a04ac2310176025247cc6d504c609a40dc81d691bb0f7c7c3910c91ab0f7c027908a91a300e422a840f21ed22a60c18ec291233a846ad823f1cbd219621b8fdb214d1dee2d5877a909f14a42b3484987220a747b28fe48e071b7c38148438b4e49fc32948318dbe3fd2411c04720f1208602390d690231b1431e45578aae12123f9c6bb0ecd18be0c18f6e8abb08bc45d4557887a13da25ac43114fd017603e80c100ba4eb21f5c757056a534a03cc07907bf234439e88d486534f9c24694e884c30eec030885123fa0faa0f1c0db03c5079e20d83de83c7107424d84f2820f00cc02292da8133487c8f1935680af066c0ce8261015d00ee3a8909480270074009803b1852063461e4055998203145fd403f800e0f2c958403d8932047a01dc013003a00ec0c2819318ed00ee009801d007605cc0c08c76807700f4009803b003a015405f800707961cc4399861f0c4a041401f805718122f9407680c7018a31cc6338429231a0bcc3f98c632cc6319404c819718d60b4408491e30391026600e8c7680af1cc43998105007a004c02a861f0c4a05540c6818b00ae031c0628d1b0c1a10a42b3850d1982463460f8ce50aae324a02bc18d007e2fea01ec01300ae0264083818d17f61ccc00980570132041c0c5818d0c4a187c8c68f93018e346c69286250026187c8c681e305620bcc60f80070796187c283803d1a2a337c646966b263100f6076803c820f007402a800718ea30245f2850701da031c0858c730fbe078c15887eb23ee31c204cc6250026187c8c6801d00aa1cc4399803f020a05cc13d8c3680af007402b8c6718ea302406280d301da2f94639839303c631c401ec5130079015e00987310e6606340b98105007e015c0838bf90a260262083c50d018e031465e8cbf0562144c65d405780ae02640628cc081332fac5fa83291715015e398872507ce150466080c517be03b401e8bf8807f00ec31286231915) (q (ReplayFast.packedGroup 6 0x1bf434289e3125e3d4c7a142c786ae1cda0dec1bd06160b1a7a9c5df1ea548ee214855687ff12bc20f83fe9987598cb2489309907001c1318bc5196a330c11f8c829497292c4ee49e3a476279c33089e293b3107c862466b88122762331c66b0ce6198c5d3523b8cd256a2917c02b02dd487e35295b8820b041465350998c464262497c9dd1292487c14e892ea45b384c37f8e4e9af3011c6bc51cfa39e3b241d78e8ea447249c4d38943053a487e1998e92a3cf479c25e898ca41b264c39c8994a40b1a3434282192a1144b6707912d1c310ffe37b84b3095e11141ff51fd81a206ac40188050f82016c4ec4ddb808e376a4c6c9930e7626328f3c9a90e8226828bbc2a30df23d6c86f4dad827236b275dc4130c5a3aec8bb4e65841208041038d931cc9478e14e805c9cbb364c72e51e1a84a00c28efc6250e6d364e0fb8d931ce13976101820b1cb9475611c8930a39f0eb41d88e98a39b0f0c1fd51c980923eaa8e3c169006116be16785ae9bb7012c0248dda9af301240228d78a38b0954ac683890df2083c11783990529470606b8f909d7747043e64def8bbe178475d4091812205ba597cb2f1bdd470641f83d69e2b0e8c78a4ee5827604f477251a7819a03046cf5197806a4c22704c6fd234e2e665cc89dc9baf04ec09c81311bad381e7038e089aff331c66287368ceb35fc6dd466d8cea19b43328ba686eb35ac1ba8d9ea1430d2c7534fa5809a4282751cdf51ab6303c755401b803602ba739c6f929253586a888fda9abb35840208d5c9bbb385c75083ad1d2d36067d291969aff3a3c6ee85af1ce535666ac8f49081a3cca6acc41708123cea6a8cd8d28d6356a6a0cd41019203446ac4d419aa203347074d3f9a7e35fc0608d509a7b350469e8d809307131426089829a7b03340638d3c9b03354c0608d809a83032406880c31a8136e674783a71d451f1620687c4991b32346dc44c79baa37a46be936f1bc9130e26384c3130536b609f81331b5946e675f85df1d6146ae02680d500f12e663308b98a34f33fc3348ade967b043c59e87e49a7f03240618d3e8e1306b40d780788e0f10b42b646918e121a4438345578aae13e28ccc29d126d42c614b90b1075e0eac7114ee19dc20ec4722408f8462023c14751938d1a554403c519180a6106c03c517b870a1eba8bcc3af1dfd44de0289136947f19a432d8a3ea2ef08ec051516f9166450a6bdc0451af541ee11d907aa2a703140658d3ca26f0aec01881b705d501060258040a26b036c513512d875638926a5c0fb025135266a68d490c16352a893c0e109f12ace3f08ab281230244147511b8d925612886c13926ee2e243f2800b10820f4263fc14b0ad91ace2ec875d0ebe1acc3d48c7ea1ef00e487b4a598a262422359d11b0d66296469c4d2382aa4e9252cc7610bb2348a359c6b322364432391cf8d05291ace88d8d3303121acc699818d0bb21c8c7f48a588d6734cc0c683610d661a842ec91c304d21d8c3ae8c0094b30d8435986a104d21cbc1738a58a23717643af875d0f514436a928d328e471cb4391814702aa14fa691c75f211931fe6918c7f0bbe34e2877c40f278d37ae20783bb1bd543a63c687a8a1c714342b24e7d8d3e1ab424047dd891a4dbc3ee81169cf70b6c39b4e7584a252c2738ce751ce208240fd8e7a9ce339d473881ff1d2939d60fe820b040e39d2710ce7d03f63a5a703c1ff0416381a704ce0903fa3882853c07d1bd533fe4f684c509822b8a1acc6f30ec60d6467f872929a9302e7af9473220200bca45430d8a420c325bac491181500565ba8507001a00546f54ae195c22c148538afea1c304ec3e150b7892242da84acf451ae211547964d999b1a12347564d579e72123c2458d98991b35dc2468dc48023103c00848919122355c6464db99b7e35dc6d88daf1b7204d484a47bb84460d9482987bb048121261968848944f108c27c47018d7a221c42b845b144e1c0286bc6210eaa494a5b2c15301ca2d9286ac61f0da21ada85cc6f516ad0e0e3ce8382a16f03046054ffd9eb61eb27e4c24d037306e40e9421181e21054108873d1ff932b6105803502764862258c6ad0d4e12c21f8c513026e012c01980cd1f464fcc7e488470cc20fc2000c047052602d400087b290a3014c21084e08f8b1f1442390e28fa7038421193a68c6721443e9442781ce1c4c21584f284f306dc13c8051084e18cc7db9581195a4df2859c0ed258d40de28980ed10e13dce2a490370b563dca51cc6fb245928de0de81f4946b1a7c3b74a2f8ef228b45178a36945b28d42d385ab145928d651c85a31469428606c8078a12b0bd4962508d937e27344f0508b809e014418b508991121792842c051042601e283ecef52a323c02779c1e72aae0f923c0cf730f0115a62ec8568945f16c451749cdaad227326f7cdef1e8d37067798dc10a0e3c1211fc23f20f718b449849d784ee39fa4e5cdf51bfa1bfc70149bf937e275c2d189ca937f16ac2d389be9723367c40a8d6a965f177c2ee8f3e963b0b445694b1b963a2c6a2b4c5690b4e267258dcb1b165e2e4283cc62d08264682141c283215a1ada1cac2b706f20e5215cc2b903a915ee21a857a904f179c41387668e431e8c39050738d7a131438444538dbe088c14e838f06ca474412191cd1142114a0f2c01703c941a603a9136a0cf) (ReplayFast.packedGroup 6 0x542c6db825902fe170c2ec8d590eb603f43c7801f26ea1d7c13a8899098639ca453c24921aa473431c468f8aca17cc2e1875b20b6097425ecda51eae3d1479b848d114e19844d14329803e0ca42b285c317c10ca625e801f0eb61bf43588329085a451491b905b03460d5470591450e9a1bc4310875f08f63a2c347898d0b864402745c6cf29fa524a194c4bd0d620ca4705c5f30ac91ac62cc856486531d6c00f84bd08a21ac470585650bb211ec2e191010c9e34f46ac89e31e9235d46d483291e75382e91b81770e47109423d46b1897a007c3ad86cf0aca428c2de85c30bee17cc2f5921f03463a2c91f84830e461e3c1aa86b0932b22cc0fa47238dfa22cc3919490931b10b4a1344bd803e1bf496085650b7a17ac25e8357132a40e43ad94bb1319379609c8dd6932b15942f585c3003e12f42de83570dfa4b043ad94bb132912f62b285eb0bee170c00f81a306fe12f45f0c06d21a112f62fb86fd258234f43ad85eb0bb2007c9ba920d1ca236946b88f451bda12f409994e48987130c6904939818603246a1457f85ea379216dc57f28dd003e70b8d851da237640078e0a85ab0b541c4401fa32615942de85c30be617ac00f815112721e3c3c893af02a21d6c3af86fd214601b418a90fd0ad6498c212847b032202b4159915713c6216c16d8ec71e2239bc5f08f3a9f2f037c05682b29baf47f49e88e8f1bad3b467118dd905ea382a49cc565003e05442f585f30bee170c8c9893923a62cb69d9847a92731bf43ad905b228a521c0a885d90ad60f6c055c9e31b52380c72a90831be1007e3ad91930aca17642fb85f325ee170c8e990a30dfa02b4ac680ab0b423b4449c93530296007c21692f092731bf405685d923a6428cac6875b25e24ec48b3840120722cb414e89290e8624e2596cf971bea2cb46c652f193963e6c9518139165a367c9788d8c9da31d6c8c9856525ee170c8e990a30dfa02b4ac6905b11663b4297dc34921494bde2b285eb0bee066a978c6ff1b5145062209140a5df0c943f192d6a5db1ccc3988cf0a2a7033c8a951dfa3be067296ecdf11bbe1bfc6f451df833602b41c44b178d3a2c5a8c9c6fd23264b042b285f70bd606740cf815123bd18e61288638a3bf1d6c2b5842d255243fc03690a30ebe1bf415986f923be4b32261c4c31cd639446f68e8903f204cc9e852db85a2397a5f0c23917c14b2e4cf8e451e020ebc75b4ddda16237728c9c6fd2596428c8c981510ad601b43ad92c10aca17ac216842503220acc9ff838125a6363c4c6d09513194b4e41c8388a59b278c7ab52cba32605449d785650bd61bf496092c98eb64aa2961cd5b1aea1bfc6b55193a77e464a951d2a31b79464e37e91930aca428c2fb819b1b7656328c9c6fd258215942e185f70aca176403690a30eb61bf40cd91d3255210b48c9812f1ca236945968dfea46f17dc91b52c1885217cc95ad0690ad94a8e6e986ff1b95265684a8f4525461d0c4ca52a99e8a3b0c37f8f56a547266425e8984a53310a427c4dbf8df22d5a5d9cdb5076236fa33acbb30ce93e6e7cd8e168eb74a8c94c875aa5474a6494fc6fd0f5d4a762e18564a5331e7c2b24c3988f63a2c21e842518720ef425652978da6120a943cddb1ce24f4223cc6cf0c6e455c7e48478a50b1ce44dc409181220a3c1168d2881230a3c04886af240d49fe04280aea4c7498c23e45058afa167a16dc0f705b6075439b802f0a0949ce23e81931cf92036300880ca4d33e3451b82e888fb1a7c356847c890b1a7c356848485730b9c15c82eca43f193c3259101243d04163998731020948be15d82e6a45b03ccabf51dfa8a2092431c8ed5a39a43524cfc9831daa12f44cf465184ea19428e7c79f0eb71de4a4a875b137135ee0238d7a9d1f47f474793d0a39b109455150a380ee428a036c07100da15aa8a2c42d0d1a428e039856a8897112c1ab4d4b8296352a769d4f1186a0ea476949d993b244b274ace351f55399613a827b297a0ffa72bd23b08f5095e12b90a29aa7354c7328e57040a3a524eccc3513b23b72896d22d1c7d12fe25f84c9133d30660038c19182204fc61750e19c6a31a48708c08a1bf1b44a4c503fa54e12c2717d1cf22592cc66d98e2e92c7258c32d8960841f083c51b4b038d3e1abc1354adf95be2cc456f84bd160536b634f86af04d136ae35191448d571a743554b078cd21984583464ba1fe192a200cdad1b55097620f84008497092c12e4e5993c6393a56bc2cf006d2aae1928aaa8c971d7ca5e864f239a192a504c9f706c62b5c72c8a089ea71be41474f1f9a3e323c11f8bd09da31be486f425f84be4f9267fccff13b93a3e209840d1e3d36ce6d98ed107463b224ecc9d929e136e69348e8f1b71276637f89d89d1f0ec41d48ed09cb7212c08b4dbb833609540ce4bb39b763a3c1678e5a9753567c5d98ba8971304e45c44d89809601240228d889e87009c9174f31885a40fa794d0f1085a4812777c6cd2915351e01a80390066351a6a0d3b52406477a497cd41125d19ae331866b1baf3cc42038f289b670e9c1d68eee9af7012c6bd4dab9bae36ac09a8db29dab260c4c54a5b8dfa29a42608a5a93b30ea41d88ed48d1f10b4347942700e6276272ed221172d38be7178e19073e38926a9ce651cb935060678d40925f350406980cb1aa50d5e01494b48617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba02bc4e70eb6007c036835500da007c3ad800f0076037c273910f0dfa02ac30c942300ae021493f8e7522064b3202bc03b003e1d6c03684e70dfa02ac02b8618815706cc2c5406d801e00ec273875b003e01b40b780ab0c3105be036800f00761bf49228f968157118c23990cb04e25032036c75b003e00ec27386fd02de34fa01dc4e7001e1d6c00f803b032e02ac8258751214601b2055c6fd00761ac4453800f032e139c3ad801f221e09748e980ab018b166c32540ab8dfa1ac445392ca8077139c3ad801f018a0d5400784e7018a0f7c214801f0eb6412c39286f7271a00ec887875f00ae05fc93f825b201e02ac141903d0da2112c950425b8eb6007c88786fd21be451496640ab8dee443c3af86fd096e50ac9098f31017a4b3202bc01f0eb6412c39286f7271a003c273803b0ebe02ac0418057050502ae00f875b09ce067437e81b30bb210a437b800f0076443c7b180af00ae096c8a2863701550f7e00f875b221e1bf430c8f89255103163ad801f001e139c88785470dfa0974062914509e612e423680ad23a60f7c0bf90c709aa40f460043dfa21e516c331892b1266249c1ef892c89e71d6c6cd40c58eb6007c00784e700761bf4062842909e5031600791d30eb6007c887825d09ce1bf430c8f89133e0314951464b8afe2f8231ec4710d1d18e645993948b17443c125938c89cf1bf43ad801f02aa003c273818d221e428c8a2856b2b1a109431c92cc8aff355caf38f3889cf003c06e818d2a2a18343ad801f221e1bf48a292c889ab3c446c88e2d1b86378c7878ef70c96030c5ba4355a13e1592159c1cd0c7903166ac8d9f1e6637a47a38eb7018a2dd2045c0c701a63632036d3951bb900ee7c080e10c31003e007814b007651242b584250d6211ea007c03b0d62003c2bf86fd0eb6007c887803b228a1594851806d0c320acc86582710dae09eca06845f22ae114488786fd13c639546d48d7501862d6a007c03b0d6215fc37e875b003e443c01d91450a8e159430c84d504ba428c30c819b09720d5488785d90c32135427390d10e4635ecac39583025e40f445991dd0e4e162c7a189951ce2003c0d593d11b42200c7ed808b1ae915fe01d8155271238043018b2c86ab00d40198d488543103480a408ba43219cc76c857f12cd00ee3ad916f00762b5c3ad801f221e1bf4045938d0dee092c21488a7284609ec0d1819b06aa112cacd84b70d46526c966424b84f60ffa045c03b15ae1d6c00f910f0ebe1bf412e913b0aca428c03691450566432c37c8271017a05bc30c859b011505be21495a6817b3b546c7408ba3ce1e3a01dcad70dfa00ec4538ae50dfa00ec0d988a715ae1d6c00f910f0ebe02f4825938d0dee1c9c39295990cd6126c24b8283228a560cac3812f0346066c0458355050a112c0b794bb01d6351c1258387176643cc1508663853a3b0a150ca3f1261092e37e8ae30db208dc1258bb30cc63b0c150879095c7376c7388d8f07120b245718bb39dda43047634ae38c963b0c15087bd0fc204245d9466b8dfa00ec45380bd003e1d6c82587272b324e3456b910f2146068c0cd835508963d0cacd899528563d4a0d9c429256902f637e803b085201b4279403b8eb645bc3ad801f221e1bf48a2875b15ae2b8c6db8565017a007c88790a30076566c81e858f06ae06cc0cc403b80764e547cd92a302724b0c01986f7271a1764497910f095a1a8c8e68635050a19ac94343298306377205ec75b003e443c37e91450eb6007c887825d15ae2b8c2b285d9125e3e6c96192a3006604e4851806d017a00a445990cb050a52ec9ca8e71065136de3ad8ad71b37007c69fc6190ac92b8e56b892f0eb6007c88786fd07fe0974571814b22864ecc9c783011a8e0c446c48565228a17647cd92a31ce23792571c75b003e443c37e914515c61d6c00f910f07fe09742b2878f1aae166c5f0c9a90e72269a571c75b003e443c1ff825d15ae1bf430c8f8915c62b969b4819a95c718644cf878e95af1d6c00f910f0dfa05549c48e010c06428c8a2856b062a10944c695971166432c13d93ff228639943c790951aae2b9439c8ae2931b4e243ad86fd003e443c8a28e010c064aa22e1c0cb019a3ada0d9c5d90c324b0c951892f1f36166c0c18139139603bc0d982c90b85229e21485ff25691e467748e6b1b9e3a2409d8ad68f1f35646f48d6b1b963ccc7a390b71b3d06ce0d98d948aff15fc7404723a2a634fa347c5ff09dd194609c81331b5d192e209840d1e49170e03f92d9035608dc3ff92fb071112f62488d9a8653376c6eb401f803e0ca40bc84bd003e0ca40be81510ad6512439144c3885211ea25ec329003e05442b5842d21fe1d6c0be85650b8601b486883150dfa4b0425e43298652130c94e91d28987007c19481810dfa1d6c00f84c3085a48dc19490a300da4ec40bf864b015a0acc8588ec28c971bf426191450e9a1bc43ad905b2146459c2b285c300da007c194875f24fe192c124865121a9192e26193b1003e0ca43ad817f085a48dc6ee41b983721ada261c01f0652060426145bd85760baa261c3290dfa130c851958d0aca17cc96444c3898602b419444c3803e0ca404284c300da02ba261c75b065215942f985c32552092412c84c30c960972261c329003e02143ad85650b7a17dc2f992a91cea1d7c3478791114e) (ReplayFast.packedGroup 6 0x5154039868d0ea6052ca6293832be64a648ed900b0d9e112c10985450e5a0a047d7444b8dfa57cc9c19299061a1144a2a848902ae112a263c6510faa1fac263811b115e03c46d843db9bbe37d46ad8dbd07b63ada406c0db25311c0e1dd840707dd1bfe6fc93a11acd1b963ea88148ceb177c0d546738ffe20043f5907f0ce64f9c23c8d7c8ce735344578d4e87ff35ac6f48e451d6e0ffc6fe466b908e0fba185cdb51aaa37cc1858dd88b173edc1c08fca89e715a472944018b4a49b21efc401139e391470b8db51c4635546f98dd91ff6081c02387cd21de1f8c71c93570dc90c361868639010e1bf4214938309f211a4228856f0296055c09795f309124f04918924707be112e2258d5087bf11448b4850d09360f7c8ab89e287bf3b1c6f88e551ba6033c2c5430d810e063c0cb86fd010e2034961830d032a4a8c01a852707be213c7cd892f02723e6c30e85df1d6e13cc7a4430d810e065c31c830c8cc74e646c6430d810e4b0c0c1818f061918e604386fd101918be4578af70fe1098602582608a3f18bc2cf44f384121bfc79992190f9a0a741d48ee1263e3c5c88b89ca897b11dc9d444798ffe20043f5907f23d6046a1ffc0f1258e1fb483f829d263d0c367cd850d13960c3496e813301e2046c3f6907f0e064c7a186d2dd026641c4078830d02350f6e83888af061b1314335430b915e41d49d0425d81e24b1a048c9d513e9021e04880870c3e188437e89e32a7d084e24e8638812302440a58213010e51549544213812206f60a58baa82cf01fc8eb4091a27a021c048945502ae549a048c091010e4aa207cc4fb1ee9024637e842924820244834856e812310a491886fd012203e4367816702fe10a4043850d270657cc2b78e5700e63dac80584890ce634cc14093668123059c0bf84510852021c37e850d2be615bc0978157091219cc7288dcf1d86024424d80cf09e5059e04386fd0852066c91e84730a1a15bc0ab84890ce634cc24f828307fd03e634291672442084c80540919b9e22bc6f64087810e1bf48bd94ff2706545431086fd0c3e1a144f1960c810f1bf4043876109f63dc48bd87ad0e9e500461f95730b8e4e0c35480f92156059c0b68c8b037a0242043d13d0dfa1eb412e939f0e9e2654043817f27061bf43d6875f22f61ebca7f837f0ed236e4a498c3b133d021e37e87ad04ba2654185842d28aa5314039806502a2055c346819b0de20a8c28e861d0dfa1eb49cf93830ebe45ec3d78fbd06fe0e1c3b491051f4e021c9408f771b7213044d3892712de52e44ad430b8dfa45eca7f89d884bb1bf43d6917b132a1e343c587af0ed20c343af838727061d3c42d837f2926066c7d3808729fe1bf430e830b085a5154a62807300ca5334346900524460974679851f03de40c212ec4c10e9e322c2a291052876097433a85a523321cf44d7430b870e4e0c42d837f2926066c7d383db06150c363a7875f02960c32185c61d070e53fc37e8663061644b4ae384bd23710f6e1ed914708f10c2e1858e58932b1bf4214917b0f5a1d7c3a7856f2be601cc0a8815520d2055c9cf85cb0dee10f43d7837f070e1da4a4982830d6e066caf08fc925360fe48ed863b13c6393c25e8ec0861b485c18681248ad32e04a98856913550b0e39982c280230334008498d81a2307218cc735063124ce866916e88a71af4229492d8b66293223fc13108fd240e81f863491af085c82248a78e66235a412c1471fd11e460268fa0879311141e4478fa1162e1a36dc0350db51d6e06488248a031d8428047238d6a344a339c673030e062c26a46739b4a37b43398e5102fe2cfc6ff4703853a3ada36cc4af0c6e12cc0298d0c8d7326244cb85a713151a8e35686a70d464bb2358c3b11bc11a8e29484b68d430e1c8dd468f82a25152339cda51d86478c6b8466ba0ea2882331cabf120613f42a2464ba2224ea42a2463d884a4fc226acd711b9e369431e8dec88971354225463d9ef222ba31cc0db2be118de257909b0c6b1ab435384b28b6b364c6a945af80064b1a2c5c8af09e700d43f687f120fe0a7c14e83b122be3572273d4b7247e1a8461c44d59b420ec4a358d62897b0a741d889311dae3b9c3168e6288973614a358d5487ff3ba476183a51e39091e066824687bf3d1c9138ec486ab28bc5168a3c857304e46b0425d9dbe3a0c6e48e690b5e379a055cb070155096e5a2825b0b6616c4590425b965616d45bb424b9fc63fac38141db8d3a1a9414641b39dfa3b7c1d68e4082df0a9c152807881bf03940c5923a818b03440618d9c815f11249fe40858d721afc498401f8572076a007c75b003e02142b280c50c06003c0be81510ad6109437e910f228a1bdc81686a30c6a0c54a2483ff0bb24e34a4389e304f602ba062c75b003e021400781510ad6109437e910f228a1bdc81686a30c6a4b32057ce551d8e3d646f88e031e76033c5a640aba6562c2a042c75b003e003c2b28151010a560ca24910f015644ec12e80c4810b1594301875b003e02ac37e800f02a215ac21290a3221e0214acb8d8f259902ae2b2801f0eb6003c0a8898d2b06428c0ca86391bb9015e25e8f2e8077267c7a2400f8eb645bc02b86b100ae00ec3ad801f221e1bf4007938d114e092a042c42d20c1003e37e800f00ae18f43ad801f007644ec887825d018a1592036d1bb1ec6)) (q (ReplayFast.packedGroup 6 0x14947aa44d788a242342ab851f1e0638a478481410b9a122426b94ed1df5147e2ab851f2a3a0dc43a18a248aaf42342ab8f031c523c242f085cd09ae3bea2abc4fb211a155c2e885248aaf2f4c2e68f548a4b3d2c72685e1075e3d0438a8ebe8a3f2df45d18b67171e13ec2928a3b0a3e56d45994525aa3602b4599819f02b610dc43d86e68a3f1b2452844fb8992130a273c7a91e1913263d48e511e9a17742e88f54898f030ca7191ae8987130c3d4908d0ba23c3a261d53b12e912fe06d94208967328ca9f41c9800e0f2c64c8cb12c2259940e444ab859e08ec4fc44a5986a3b4c70e4483a5722c2a225c6a70d3e0dac38b43ff800e0f2c056848487c3036c5c143df82ae41021abcf4306ae03ec8f04375881a104c7904353885a10a438d430f8dda12da185c42928390bde21284c285ab001c20984071a290ab60038bd718f2308462e8d1d0557115416f4281865a0ccc522427fabda2d82130c8f5121e0f3c4734257886a226a0dec2ab055a01e20bfc6c10976209a0b5c6c92a69059e8848888810b264425d89a480430084042837302d5021e00383cb261a31ec68f8bd918be20bc620408580421ab434f8085000e0f2cadd861f0c421bf404387af2a7e43247048d2081bf554c2cf40878c3e188437e87ab1a42059ca9f40858dfa021c010808506e610fa042c08701ce10a401087250e621bf481d80850b964d946858e85000e0f2c12787330d3e06f42ab80df02fe0644174936323bd06f604380210dfa10a43928731207602142e59365273e1cac0c18195032e09ec351419b978e2ef45dc8bc101322f0a042c361010e00840cd86fd085240ec742848905e6039c25c800707961ab430f869f052e595c3d586df06e606f42ce8085172e155c06f95d90e0a019c0fb817f0322329c45081050582230400482570c3e18847f2896284af098463d419b8dfa10a481d8e8505e612e430f8621052e432485f96570dbe34ec1ff8ba882f750c448a4101a1564d62010c021010e1bf41c3843e81230f842414021810e024408086fd00424e7c3d5817b0a4a12ac25282770a4e05ac1bd82570e5e33f4190895682d7021c37e843e812300840bd85c50a46149c080939f0dfa1eac04382b901221434244816a82f70084080939f0dfa1eac048817b02fe060c2738f710df618f47aa90950d7105ee0cd802102024e7c37e87ab010e0ae4048817b04ee09fcaf58f451ca23a246ff8f1d1bda034417b934884ff008404886fd010e3dbc2cf843f0c3a1acc907417b80423dbc080939f0dfa1eac04382b9012214a437d84ad087a05ea0cdc02101221bf4080939f0f56021c15c8ff30a3d040604382b90042122404886fd0a1a040429385230b9617143d5827b02d750dc5f491cd0b3e36947a28ded1ca23cb479b80c7081e2bdc90487f1258d0406043827b0dfa0244010827f0f561d3c3af878b010e0ae40b588b9061e12cc31b91c510b6167c1a98101033509fe04382b90df609ec1878ff302f7167c31c416b8f561e2c3af86d882cf2e6426280aa807736eca5f40218dfa1ebc16a827f012213ec2b88087057214344cf8e450042149c6f481330076059c06c90d32156161a0b3cde91b3e29dc6fe817f02f60a0201dc183032e37f40b38d6a8043021c15c899f1c8a13ec2b8816b0992411c8e68f2b0076367c7a3850d030606546fe8dcb010200840778de902c614a43fd8f330afe396a16ac27f01221bf43d7859f007509fe04380910dfa143413f82d509f6559422092790b0e1eac293852302fe434c0bd844a85ab1bf43d7827f010e0ae4048850d05aa168429385250a46174c37c879504f63d146d295bf1bda3cdc25f80c7026612349048c0685ab43341ef42b982aa3fa213fd29f032e06540c18087031e1144048850d04fe1d7c3a790cd10721be428e85270a461e5413d82751a7a0dd4140830b046e131c32892d30fbe0b24346873705aa323213fc593010e0ae406c827f2156174c37e85691a7248d421f42b98b2606540cb818f0122174c2b48e531e8e369c6b982b91ba110fe3439383209a15ba1bacd3d0616194426386730f9206ac1ba86fe87c310fc1f0468d9446537c6ea437586ea028c20484c11a9a353c3178d428a3f147c31cd5eb09ab277c3a189b0899313ecaaa444b9b4a3cdc7a2848d09a90f7e2b48f5484e31aec7f787f281231bf4043842920763a1421e8091037a15ba12ac27104fa1ada0deca7f0d0d024637e8087085240ec12a939f037a039c25c83610122168429282970a8e0f7c46d89f513be342c3c08391071e25a48be897e81231bf4043842920763a14ace924104aa4e7c07384b9089613241b08090899309dc805444bab3a4e7c21e808706c23df4048c30d0dfa1eac14b854708960ffc46d80911a16394c1d38eea84ab1bf40438429207612247428451253e2eac343827b04aa483c5ee946b1805112e18683ff012227d43c089de87ff1aec7f687f287bf1aec3b388bd117e221c3db87050bc61b7c4f0430d8dbe1b744f54261803a001c01c8c231a2a04e41304213ab76167a043c087031e084a140cdcb1722314c6f44213810e060c31c8087032e0c3421692310dfa5154a62812f02ae052c109828087b7277439e8aea8503143430e83ff098a0f7c1ed86b1008e24bc1ff84c9053a0a7c1d88fab1ac5084e37e830d085a) (ReplayFast.packedGroup 6 0x1c1e58bc12c5e2ee45e78b3d17b12b9e00e8c6701962efa572c50705bd2b8ea098b1a940b281462e4ad78a0a060445c4a51800e0f2c356869f14a1011698a8bbe8003011400380390f661f54000918e959f2f945fb85e117f12afe80e859e9577001c1e5869f0c4a085ca1f48f1803a31cc0698c66866f1abc34f9291066d238e003861f11c623c41e78904940b001c69392eb1841276e4ed800686bb1abc399835d1faa27dc5228ab493ef27dc8de8a04956b001c1e58c6b2c9e2f243e58c4e83f332640fc8cb09557200451f907f178a32f46078c4a954b31ac0a08ce294e7326401b8cb09493321c01b8c9e9413001c1e58cf725c656da087c7e1000e0f2c8ff962f021d155e39982eb0d5e187c34f826513ee28142ab8a09075e298a523ca472c6608046424a4594e629124fdca4913f631d2545ca7d150f001c01c93d0950b012c0228bf49503187c31292b30702574a53ec007081e104468c4a778e4a1cac02882771a024bb222ccc2708b129c68aa8388802b103c00a4a6984f64bb2531c00707964aba52dcd2d1a36177c63b4a518ed6084a527cbd11a3e323c11f8ce0949b318c6358bbf047e31ea525c6a70d3e4a2a524c143028231a2523d6331965291663a8137185129060248047185928fe10081fb190128f6034806309f128ce4ee873d168503162b280c494571c7c0748ca12491244631f8908921f2774487865d1221287eb32961312612866353869f1455283e353869f141e1c6209aca1918d204d46144a19826604fc6184a0facb61c720bfca1f0a9e283c519817f1431287e5208a1f02fe285a383c14b15761c1a4cfc085133d11fe8c0847e947712742774a2b8a4e28aa517d1870f1a45ca45fc8bf1c4103e62e980f90ba928b644d893d065a2542515c35318fd281e0728f9e940310241f6910b09a127fe20e89f988e24a4a4edc4070822343a3b0c6210ec2111c8bf499f933e276a010c021001d25a67da83fc924707fc02048858406082c73742819246292c2d282808b6f16dc4b4888493d754fcb08848693bf277c75b49e180ee01bc27849df9d5a363475587dd1be9276620584111e49275610582051cc1265e3f788fe88cb11941df45b38d9e16cc6e049399c4e265c49c4995a566097a4b7c53d00a633e2367c96f132a2a022d9c5b3124516be02387ff10061fac2d787c080af275402b45b3850216cc52742818d9e0a0455549d58916123c6cb428ba2c63f4c14549cf841253d24e5ca071402169c4ff49bfa92a2a12355c3730d5526b608f88b8934b169471549978bba176c712497f92fe29a24cac32d148d1aae11486d50d5636ac35b497f8bb2296c53146cf850229c20dcd25d04321b3c0dc497395fe12ec594496f864a0ccc55849698fb64e62226c333071e1134915492b86fa24aa4b1d10921112576a868f3e92733bf42f08e2a925f0134029830e925729fc1198cba9247248c524832d1515248e1998922924f19a4498492395160c9455a476f8d8e1e8c3b74921a4b21c1404b843125bd24565d48bac91eb52ac77948e78786024a46dcf071bc6144478744a389463d72383c7070e2d22fe0fe82071ced22f649c80c11b0922e600383cb1cf9226e199832512cd220e4db89b912e224a4a5c895c85b741a491c410382060b6a43dc923071a2482427c3bd26e1074e10b81d290731cccb0182ea8aa71a342a94827959a153c563455395ce154c57c48079b8e3b741668efa8fe71fcc2a98549150d1fce53a854f15010b0e161836706de24fa042c98301091e5681482630f170b841a346b98f162cbc35c478b965e392a3c0c36526391cbe341868100f11cb62118aa28e1b42b438693588e2703947c746ff8d8e1dd2373c2b505cd1b667af8aa48d834f0c01493da8d77039c3898e048d73394c2ed8e448d6704f408446b181de4feca6f46a39cea0944013944e8d1b153c2a48af287c7578c75083a31d4d0ace076905685271b44159400387ca0f8c03b934c80030a4c00087b30fb2000c8d644dfa8124d7c47c44db89b6137c7dd46739d7e3ae42ee8e128c7b18f478d44418882111c27744f789ee13ba328c07128d10c5e0f983168c7b3c642ee8e308a0326b439e89c889931bbc28044c39e323c4c2f08e30818b03147c5863d0992031434f877709851326062869f0eee132431ecf87018918e636f909c8c6f13147b945c592e6271c4c384531255161e4b88977079e25b22bfc3ab1c2115a63d68774818b3f44062455794560d9456740c5818a1eac5c58f4c858725fc1b18952818b03147b382c289cf3c0c71485dd1e110b0e27382c3180113ee2ab84fb0bba177c79e45579c8e39342ed8e3e86ab081483c42c3818a1d841aa86ef05520894a31947524260b0c8e98883051d0d56062876106a9147e113803089f73d042f08f4a89af39447a685dd1ea90d56abe85d485871d8480940c5818a1eac2e8908d1ea9031606285d1211a3c22062c51f09ae03141aa82c30b9a1ea47aa42c38ba20b0a1aac35506e23f0a161cf4b1eaa393437684890dfa0e8c1d78f1b1d7e1c547a08a7d04f6034420a84d11ade31c46d140c5818a2c6c2e68e4d075e0aa475f40c589f6147c2e886cb05864494244908d1e963d5472681410dfa0ebc75f871504f63d0406284150a4b201c268451f8a3e3c0c71485dd0ba23c2228fc9bf0ba2))) (q (q (ReplayFast.packedGroup 6 0x2824a9f45578c3e1884342946303f1043e0878557177201f45ef4557a0fe043c04d8bb887470e8c67d42ad8d5e1a7c13487330c3e189415682e703b20dae4fb84aa855b1abc34f82690d4e07e438d8abb0aae30820fcc7330c3e1894ae9819b85d64b52043c2ad049e060c22c82170b36176400387330c3e18840fc85ef210e021c174819b05520e24453827517c224641b58b5a9233001c30f8049195e3274640891919510dae00e84591515066e127873305d2188430f90870e4a1a9c3d387790f3609d40cd8237055745741c4419b97c21164003819b05562d9a043c6210c3e0ab42cd8217030607e484385ef049e116453e85d9000e29dc84b808706d60b245438b5b98e62d845df4a87803a2a1c0248c0d1b2a3122543c01d150d29c610d87250e621ccc395919f04f633c21b5ca71067d021e1278a77212e1164003803907961c9439887330e5618841c0855925ce004c29f8a41010e42ec7478b1283f3093c35387330d3e07e4174836b11af1c5c4f5436b849e0dac2108b8083f3093c22c81f8855b060c10b858f0b361a9c34f8c030bde0ab460388f114fa2a0452388d715571ccc174928f16ed235eb2288f114fa001c1e5968116b6586465e8bc508aa4432156cc031852001c1e586a70c3e1a7c31288d7055a1c6c66187a70ef20aaea4a80071412347c6118bd90556317a504c61f0c422db2156c5d90c3e1884342937908421e844e29657000e0f2c58987250e6214ec55582ff14120ab41d496189557333c00383cb162623c422c8a7d007206ac55593d0855b56dc1564c298d4e1abc399869f21ce0e0413392b3066e301e38d87a70ef2187c310960d292a2db65b78b6c98071a9c30f869f0c421c746018c058d0a299e16e8a1e842f16642cd8a7d0bb2065c0c98181042e18ae399861f0c4a46341758f8b0c5646ec4fb8bee8c571ccc30f8625231a0bac7c58007046e0294082855911f6299c1cf8275180e18ac83b83671809085e2cd8599032e064c0c085d91f161ccc30f8625042e46ec5f7855713ee574c613cabb05cd085e357869f014a099408293292c0a1a9c3578217233e0a325f7c00718d6338c6098c4f17de141c0504a4985d62ecc399861f0c4a46341758237014a04142ac88fb2bfa0e7c13a8a4897ff01d4225868683f329dc00383cb256207e25e4c007079631ac6708bc92c9e2fbca168ce6931b31ec68f8d35131a2ffa610c8b9000e0f2c30f86212c9e18b46748c1d81562c22603caa5149331ac00e8a4896db187c3108b6c83f3001c6908bdb03f200425c7c00700722e3c63e4c038d4e187c34f86210e3a1a1466692bf13d92fe68368053009e17c42cc8bf5982e238a04ccce5198233546558c93183e316c11c809897af08fc6734a9984ca2eca541cce519aa0eac6604a67800e187c5418a67079e2a62255c73305ce1f4445c8007079632d46098c871792593c2558cc8963b001c399861f0c4a46340c28f9319262c7460f423f800e187c69a8bd7047e32525f5c8b90b3d2fa6357861f0d3e099cb1a89308c5b001c643862d19d12f865f0820b03fe32725f0ccd703fa32ba559c00719d22f2462784130eb5275600383cb0d5a1a7c240866f0e660ba43578f8b113e029c0c089f70012313c6358c131992321c6748ce113aa203c559439fa5ca31b4634839f18d504d67c5866f11f61ccc17480070072004c09a9623020a59fc052909713ee3d846358c13189e1f9496b40a7814e2f760c0810497a73e2c4fb417b800e0f2c30f86212cca05ea5e8d30103262f3e5818bc7800e187c6758d3b17b608fc64c4bc399d630941688c9897831a7c3b880070796187c6758c251932599483b82d115312ece4fb8cea975b1abc34f8265000e0f2c30f8ce5198234bc64995fb23a92ea664189f7165529e6003861f14f254f452f4b1b963631f25d1c239047a2f025ccc6250c46167c682819897230d9c6754b8f83f24f4250dc00707961c94398872b0c3e189450d8d40970f001c1e580ef171243825c1c139027e30425c0c80f16fb001c63e8d21193230946308cd904062ace5599356943f1abc34f8267000e0f2c30f8a1e952b31f46128b8918c12a1622a8bd8875b33541d68ce494a71f440888a5319a1203e542827711ed042653e80070072007497a896b165e03bc08487e50fc2203c5be820315292df6ae187bc96ef31d46048c4514c6237c36d4b6798e62d86531801096b723c453e8007079659141d88c1119a64b3c283910c969b276c52280131a4a324c6978c3d1a22244c3f891f6968b318cb31965112612d0e6418b2b075e2932249c21b0e2a2e5a11dc0070072338c6278aa51792321c65a8c9f082208ec0248492967b4bfc599c23f165d293658180070c3e2932597cc910bc2323a16ec00707961c94398872b0c3e085c16e8d40965b320c1d78b2b800e187c5e48c8720f633a2497c1810c3e320c00e8b2d16561ab431286230b3e1414682892f00d2018c2784b2d8302187c641801d165a2cae22883af16552cb631286230b3e28f46824b2b800e338c6098bc9190e33a42838eba96372c6c6624b29a65e0ebc66d4b21803a00045f583af17dd2c6e1d78cea960f007400380390796333c4ed87bd1f561f84b178bb926ee2ef2572c0071842349c62e8ae517ad2be60038039199e276c3de907f15f2028c3ad964295f3) (ReplayFast.packedGroup 6 0x45240ea82eb29fe5812084c0730002021c3b5838529fe4a32039c001010e1c9439887330e5604240398f8b02ee06340bf8a1923de33c20bfc6af0d3e063413487330c3e1884342836b05d62ea2084c001010e01cc084835f143205fc1b58dad014a2f721b5c7330c3e189461381d882ff0004043835f0d3e1a9c084871b06a605fc0398f8b0d5e1ccc30f82eb04ca2ea44fc960502ae32e42b6435f82fe021c3d7417f80e6581408480731f160004043817f157636b40528181279604120bfc69f0e660bac3578a98821301cc000861f0c4210b49bc960480e700040438073021201cc043800102fe0d7c0cb81830b1d0d7e00080870d4e1a7c0ab87af06a615ba0bfc197143e04268a48a1a80e7021cb308001810e1abc399861f0d3e18940bf80731f1600040c68269021207e417381d911f6085c6418b2b07560cee003861f19a6304466b8ad31909085e30f86212c7256b434541f98e66085c5cf8abb05d50426357869f04d21ccc30f862502120b9c0ec8ba90c4a1abc34f82690c3e1ccc17381d900d60daa084c6a70d3e1ebc0fc87130e3500060bf9605021205fc0438217067600f4399837315760bac2ce861f067e4ba497384f909e25074244800103022d0a000c9db08b21abc000906286bb4cbc5948cb680030bbc18082ff0026326c0008b2117c90cee0bf810906e601cc10b859d010e1a7c353871b15761abc52292bb23760a4210bc37303f104260bf9605021205fc04386af0d3e085c0c08ad704d22aec4978a4c842f04240bf8073010e066439286a70d5e1a7c87487a90f5e1c6c238859f2a8e474c831410988b201cc0bf8087000e0f2c399806b14fa23c456b821705ce4acc47d8a4715562a840849313165e0dc44b5823901de586446f87c2842f01cc043817f0c3e18849bc86850d5e1ea40fc89c5203a557c2cf411f98d64c4c5f740738d4e1a7c1ae869f010e1a9c30f86210d0a1c743cb806f00e606c408f417f810e085c0bf8635007a276c0cb818f15ce11640c1876b000e00e435787330c3e43a43d7835f12be167c22884e309d20cdc2c7858b1ce223dc03087bd106641fc315833b18ea2efc7368c088677276c00396451d225a042838b86866f2b9c22c800707961abc30f869f05ba0cdc1338cc305922be40fb8c9b00f20cec944495f8f5243a439286a70e62448c935954712be163c4f08a1a8b1f1abc399869f04ce163a4afc6af000e0f2c30f869f05ba099c66186b1971632fc1d48cf48c6b1dac353869f0e361eba315cbcb274231420bfc2170ed6021c35787330d3e01ac528857d032e063c540826702fe163e17485578d5e1ccc874963a82ff1164540806b000e0f2c356869f2b7615c41b085a10e4a1a9c96a90e90f520b2493595470c3a01141b885570d5e1a7c1338c752c9205fa2abc96b09d701fc3584371a5ea302210bc6a70d3e085c1aec7191231085e0c7811f8c42187cb2e8684810f085c08f808706ba039c17986a70c0a1c942f687930bfe181c34f837109d642441fa9413257e163c2ab43718d3e1dc4003861f0c4231f46958ceb1a76007420881412bfa0e8c48a930104ea0dbc1b88a72842f065408fc0870c0a1a7c4af87710bfe17b41ae82f3042e1ccc08f8f8b0c5619bc1748bc08c573e2c31a411f810e181434f895f0ee217fc1ae82f3042e424408f89db0d4e49c430385d9030218aa4afc35d049e021c30282f30d4e085c0cb85ff0bda1a7c8489413023e13ac07387250f26181c2ec858f0306257c95f825b1409257e40789db08b2086c53b88d500262e3a1aec08706ba181430381951635155e12d8d3686bb021c30286072cba085e2ff86051231021e10b88b90d4e021c30080070c3e1a7c310835d2cbe1c5c69d8d2117b62c4422a8c1c86bb085c35380870c02180c34f895f16364a34310861f1809085e0c980870c021a9c34f8197042e187c312918d0e660bacb2f871707be27aa10bc0870c02065c3018b1a821f1ccc17489ea810f1a9c399869f0b36021c304818f031206347c589190e2e155c17387d11765021e087808702fa065410b85990b3629f42ec800715162a944fd835d046e1f440888cd104ee2f845298c73177e319406684552391294e2ec859b042e021c0ca817d021e16645458aa514a60d76399960305ca0d72552cf8b2602053c8208b030222334413b90971802293400383cb0c3e593c552862d11d22aca545c5d90c3e18848438a8b13f657f455a4a8bacb2188430f90871f164c049738b030222334413d8a8b180231aa545c3a319d5043e0438195042e1abc34f82691f1605f42cd85d906ba043c5228a87a6025812522c69f0d4e1c6c3578269000e0f2c30f8c8319860ebc610410f8d5e1a7c13485d90e4a1a9c39887330c3e188431286852ba61c7417285ef26f2108429d86af0d3e09a4a438a4518022ad2043c59b0b32085c0438f8b055a001c1e58733021e0b9c33787d113ee23ec671964f1826141c52e410f8b36085c0438f8b03320ab42ec8557150e17bc0878635a8c6001c39287310e661cac31088392c061564973833f13ee18b429f90bb05de338c6098cdf23da30ca087c459000e0f2c39286a70e62188431187a70f36445c13d80130a7e18d42018b1327be043c41c9042821f08dc3e882c9021d2a1e353869f0e2e2462542ca851a3d246600383cb2562)) (q (ReplayFast.packedGroup 6 0xcfa09ac2ab0c4a066c30f81d90592047c2c58c9b143604d40cb8ae703061ab400087312aaa021c039876b0f5e167c8a4845102d627ec4d682d511ee0b746228c0918ea298c36d42dd800e0f2c57282dd2bda58bc2ee875b18b10b768cb8c18855701cc043876b0f52066c09a80010e4a1ccc17482aa833704d40cb81830d5a000439895550d3e047c04380730ed61ebc00383cb0e4a1abc395861f046e0e041338d411f9616d457380070796167c8a4845102d627ec4d682d511ee3eacb1784ea826b1a7c353811f010e0004039876b0f5e1c6c39287a92a8a04d46808301233e1abc39892671ea60e4c8a49504826b1c9400087310d3e1a9c08f808700e61dac3d7871b0306065c39592ed0726151406d86af05ba099c3d4813506ee1ab4aaa859f0aca11442718336826b1a9c1c4927d067d047e08f819b0c4a187c357869f04d2574c09a419b823e000404387250e621abc399861f0c4a06042c4819b2ba609fe1b98abe8337047c09ad6050e66066a08fc07300d6000404386ad0e62555452840738002021c353869f00e6047c09a871904fe0dac6d680e108e24a6448c41358e4a1cc4399965b1afe33ac1d58cd8823f047c0cb8a672519047e043800100e61ab439887332cb61e5c83382192aaa065c06fc6af0d3e099c35387250f2634dcb089613139501ce353869f0e3a12cc69b8d210bbe31f2000c0870002037c0398189031e063407491c30cde2c0c1798bc680e7047c00080df010e03a403981952bfd03a638a8a9d06e616748274073823e000433780df05e601cc5e78087023e0004337869f00e61dc408780df05e600f416a880f0d4e060409a80e90a4e1c1a074c66f021e1bf41b84073823e037c00080870e4a1cc4399872b032e060c07483730b3a0e8c18580728747413c37e866f05e600f416a880f06e34afc4fd800700720f2c63e8cd91a76599400e8885234103a60c18197023e0004337873305d2021c1b88389114e03a4000811f0cde1ccc17483710712229c13a810f030622c484780070796336495886ce86e3047c000866f0552043a08fc00101be0bcc043811f07422a745e8837087431a7c24943718002037c1a2811f05e6021c54e8371074220e4a31891887434c6c1d04371810e000406f8a9d068a116408f8f8b05e600f416a87330c3e18948c681811491047e06f8001010e06540cb8183023e0e142b6411f94ee0d1412782f3007a001c1e5861f0c422a74b3292b128622d8a06fc0df031e06340c48001010e05dc8e1866f160622e47c580e30e4a1cac41281b12c72565c08292ed17fe1c4404a827b090622742ca85d281bf000406f8371023e1a7c3b885951f16021c1cf878d0ba609ec1ce85d1096214d4b11411f81be16541b98001010e1c9431286230436047c0c9817d029e4104088803119a209eca46889d012a174a08fc3710d3e037c3b8800106e6580c310861f210e16542ce8f8b000e021c41c904107be1564821812f0f3a047c52684e90c39047eb0180070c3e06048dd811f074618742c385cd0696462a1d1c013000e0f2c165803904ea425c52085d30c3a1ecc24485cd0f622b3a06fc0df06e23e2c00080870aae0e8c874839e8907001c1e587330c3e0b9458189f70c5a593c2418cc88aaf001c1e5861f0c42597c84392a50aae064c93983db25a234822abc7330cde0b9c47d8aa084ff34ec00383cb0e66187c310966505d62f0c54940df810e00041b88f8b04fe001c1e586ad07461ea42ab819302fa49cc55280df0ac9155e30f86250aae463456b81988aaf09fc1d190e90f5e086c39286af0e6646a417583df0ab20c8456b900104ee27dc08f43a38d4e187c34f86210e2e33ac63e8d3b122a328c95283a306ce4a9c13a943112f109fe30f86212cbe421c95295ed04fe2e4456443718002021c00383cb0d4e1ab434f81972b760dc41b9876b070a2ffc8208557254a515438b843e8aaf001c1e589dd14f258fc1ed43718002021c1b88195049e060c315873305d218d42ab82a90f5d18d639982e90d4e1a7c46b462b8c3e1884b2f9087254a57b44798b7c86e3060c0cb8001032a021c3928733043629dc2b682c914e20dc49ca93cb064113ae5df8bbd177200745c44371800e0f2c356869f0306065c0ca8459042615c430e804506e213ac2e6c96b1889163e10d86a70d5e1a7c38b948e8adb29dc39287330e560cfc2ac964b25d9124e1b984930ee113a6b108b3d00890e863e88bc6868b039c2148d0a81d31c9439593cb14d101ce9e58cf0800300040398193032a0624074960506e613a2074c001032a01cc34f87710312064c2ca8373010e187c310868500d651f4b0286250c3e574c00383cb0c42188c6b692d501d204442e980bb006103a607486210c3e1a1435386ad0e62053c10f834510a228ac53685cc80e700040c48001010e001c1e586a70d5a1abc34f862500e6064c0be8269074207142b2923124e601dc21683530b3e50fcaa987a5143d0e860399605010e000403981931f160e84357869f04d213a630f930116850e86357869f032609a40be87330c3e1894ae983a12cb65a1c172823b93ee08ea1d0c69f0c3e188434286a70e3a0d7e874835d18da319c1d08c6a82ff1abc34f8265000e0f2c30f8b448213087c8d84073832a00060438001227a01cc1b98001010e1ccc30f86250212) (q (ReplayFast.packedGroup 6 0x6e000806500d201cc2b780011a0e019c312861f010e0dcc0ea807300a6013c032806300d2001c83680df0ed6167413088e3003602c45268045147a1c545964045800e187cb108b330089021e000807300ca01a42b78073010e037c54e800100e6029c06f835f0129037e000906d1a0e014c028804f0c4234ac621943114b2345a053c087000201cc6838067032e286c0538a9d1a0e41b404a800707961abc30f869f04ce330c87486b0814f00040288d0700ce286c029817a810f00040398087012a43a483540959a0e014c028804f0e4a1cc430f862126ca56bc60b890d12022414484865d217a59d2043cd0700a6013c30f862120da4a94480890f016101ce0008053009e1c94398859900e64d949c88bf480e716640008d0700a6013c034861f0bde17ac2f6844b20da00fc47180b100db2da4588891a807f41b46838053009e187c310890b122e2474b4280b080031c9439887330c3e1a7c3108087000200fc0368193032a05f40c48f8b0b1202541b987710b3a580c8438a4d01d20dcc5eb80070e4a187c05391f900e6177c5274073acae188403940a7800e187c61080a70bbe3c7a053c00719462a141ed40958e661cc40008725007e05f42c48189032a064c0368087012a071454e82f30e4a1a9c3c980df014e0bcc10d930109b62c0c5718bd681bf047c2594095807e064c04a40a7a57e047c4ee406d807e062401f806d0326029a036c06d06e600fc00080870e4a187c34f86210d0a47e4b2b868f0b3a16540ca8f8b0ee201ac97c807393ba1cf45488ac907b62d4c512825716b901b601f818900e600fc03680a7832a2a1c357869f04d2187c5a1407380da02540358072812b1ccc39880010e4a00fc0be8589010e2faa039c06d0d5e1a7c01f819504d2189430f95d30c421a147c5817d010e1a9c3998a0f0e3a0b94b4381c5047501b60c9803f8002021c01f806d00e606342ca818f02ee0dccb0191c311f61a7c3b886210c3e421c41c800707961c947f482b9028e1a1c19d9623020a47e404a8281047e16ca039c06d007e021c03980df031e3e2c8e1866f014e2a7c0b540df80e601b401f8001010e1c94398873305e622e40bb85890b3d01b601f80870e66187c03680df06e60634087836b19060bac5958ba3026a23ec501873d13f904d61b981f8821f021c10b803e81bf01b435787330c3e1a7c039826901be0dac64182eb17a62caa06fc06d0d5e1a7c0398269007e1ccc30f86252ba60bac06f806b24f62f4c25540df80da1ccc357869f00e609a4312861f2ba60bac3108685007e000404387250e62283c0bb858901bd01ce0c6803e80db063c01fc001010e1a7c0368073021e00fc09a83730ee2580c41c817f11f63e2c0008087000e0f2c074893f05960e7c13d891f06ca2f220bfc3731072580c30f862107420f7c97c8a331f8e2a820b5c8b9090504d6043800100da01cc01f86250c4606646828135153a22e45cc4135821e029c35387250f26043c00380391a6e31f46128d3b17b6423400e8139082614345e7931b2c060b2411b91ff0fda0a6c8598cb11a02310a053c66f179d00fe043800100da01cc087800707961c9435386ad0e621ccc30f824f007e0ba4aaa80a70ed61e4c69b96572cca584454685a71511029e35680010e625554036824f0e6600fc17480a7010e01cc0878389114e09d409a80e914a104d6003803918fa34ec65881c9003a2e0c209880b053500fe053806d049e021c0008073021e1c94399818314e229dc84b803f070a0cfc2ac8320807f1c94353879b000e1ea42c78c7d1a7632c41a2801d0826012401f8a94821f001c1e587250d4e1ab439886212cbe0bccb2c92f9117210844ee873d16ba0f6c29d84ad2c362d241f48b14814f01b41278073010e029c09a80e92c3e043a09ac08706e61ab400087312aaa001c1e5869f0425029e1b9823700da093c0398001010e1c9435687310e661cac31080a72aaa060c1c08a7707be1564973909708b2004cab38a410b3e42ec22882d51f562c1c5df411f9a6e31f42ee8d2a814f0e0496a407380da000404387250e621ccc34f81970302162408f813500e61c5423887710b3d01ce036861f0c4a46340cb80a711f6021c0008181023e04d439987310e4a16247c5807305d6001c1e582cb02d647e42ce91bb29622a841cf807b04ea2f8497e817f18f231acb3189cb06ca295a0bfc007007200745c187b30faa02cc5fe85df17ed05ae043800100da187c312918d032e01cc0c080a711f61ccc39887250b120bac2cf8aa113aa4be2053c7330e62000439281810b12065c0368087014e11c41d0859e814f021c000806d032e060408f861f0c4a4634039873305d618842ac9041014e04140978157237601ec97c8a33131904d630f8625231a01cc39982eb026a23ec2438ce9173a31ea09ac61f0c4a463439982eb2085047e399873100021c940c08589010e01b430f8625231a065c3578373113e167a039c73305d6187c310965f210e0bcc97c8bc3154101b6357861f0d3e047c09a806d04d20dac5a1406d826a581409a811f0002021c39287310d5e1ccc0c0858900da09fc1b5406d8d5e1a7c09a82650d4e047c039871b08e2038439982eb02fe0004043862125ce27e4036833f0e6200043928135010e559c180835c80e701cc09a873305d6000404387ad1eb6) (ReplayFast.packedGroup 6 0x10e30f8aed0e762bca01ec00105e6596c3cb96870432026200ec0011a5e001c1e5848508fa114469280090d5a1a7c3108623183e0114283813d223625a4688801b0e2a01b402a80832ac5004e027800100a2176400480071a4a10440098d2f003a1bf4b18805317aa010c0b88c5b00fe00f422a80cd274642042694053801200040c58b1d19c9007600080131a5e002434f80451412061c3bb87e71a61004e00380011a4a10442ec80090c3e188434280130dfa346c0298bd508aa0334269886110be20fc83f801c80a7188400380011a4a104400485d90c4606140b98c1f18b6141c0778b7b0a1a4edc688850f1a5a17f400d40518012000400383cb0c2211f2027c0090c1e006a021c0011a4a00240038c1f0a0e00ec22a803d979a346a00ece6d2746307c03f817118b5004e3088009800231dc00e8009007e004c28695ae8027341c02982d5009e004c02880430002001c01c8c3d19563444697813303fe0eec31f866b0f6500de0008007079657ec5f4401d800231dc00e80370012001c1e5861f0c4215949c191490a1a58f46978a33007a01e47c184291a22346c52d804b07764f2c61e813300ce11f402b40678096001c0008d2f082600e41e584bb08aa045c5ea88470f660824102831b198232246494057800e00046978c77003a0f2c34f862500c6015c525943e80af001c209800100720f2cafd8c9307a6081487a403d800e0004b1e8d2f082600e43108625025e05440ab814b183e335461e80ed0416208417782f503ea32aa01bc0070796000403384510012188430f805714664adc69880370c4a31dc692801d02821774696803d1a22012c0368507183e0ffcaec8ca703ba03ac08881d9169901b60008007141230bc38a82091981019e00080090c42187c02b8a33256e00dc00387250e621a7c63b8d250bba34b401e806700da0dcc04385490a0e1cf41e78c1f170a01cc2a04087800e000400486210c3e28cc95b8c771a4a1774696803d1a220eec0258141003a34c420980390796282438a8cc10412018441983d52bf62aec94a406d8c3e001c036873d079e1d0c5d7406d80ae001c00080090c42187c51992b718ee34942ee8d2d007a34441dd8413009600740a080391a62282438a8cc104120184419862907a9019e00080090c42187c51992b718ee34942ee8d2d007a34440258141003a001c01c87250e6200ec05585530a0e1cf42a08c1f06aa3f54649930105c60eb202bc037000234ba01bc001006e01ac698403780024adc00489dd0e7a187c59240098e4a1cc40048037007e17cc02b403fa0da341c0298051009e00043108d2f195634443b28910806f002468387250d4e1cc434f80370e2e00fc2fa8057a6ca4e4201fc001000e0f2c23e8053009e41b43b288e2806f00240008007079611f401f8009009a014c258804f00021c94398806d1a5a2c9c02b936511dd00260008009146a1dbc01b85f90c16000439287310d3e011403382b10a7e01ceabb8fd4806f002401b8001146a17d400383cb08fa188430f876f0d0a1a7c3bb8d1b1a5a34bc031845517aa1a845fd8903091e2c4430f8621166e2cec3308b38806f0004004876f0d3e1ddc0008007079611f4310861f0d0a346c697804500c611540c88bd4801300dc004860b0035018e310861f01562c24b428b0c8013000401b85d90c42188c63b8d1b003a018c697806d00e6566c20f800907fa143461e8489026606ac0998007081e007430f8621100a16bc431866d09a101ce0008d2d0d5a34bc0038d1b081e1764353869f1a2212b41dd848b00e61bf438d84d11402217431f87d5195609dc05b8bfa80e7000468d848b1a5e001c1e5847d0bb2187c310891500e602ac5b783cf0e722cea039c0070776187c4f68a010cba2ce2036c0010bea34c2031c0010c3e1884b2f842d19824de41d88cd48077187c3108aee806f006c03187a12cae00043568731006e17e426e85811a5a504c12d8739164500de0008c771a4a0504003841100c61bf42ec83cb0d4e1a7c23e8d1b0c2a00dc036807508421c6c01d8073187a03cc9fb4073803a000400386210c4601cc201850d16fe316c0bc8bd508aa11e40d54073803a1224292403b800231dc00e8007183e141c01d8303187a03ec9fb406d8e4a1ccc39586210c4642ec2df83fc806f000430a8c771a4a050400384110036018c3d085d907961a9c34f806d00e605147ea82c9006e1c6c21781bc806f0074000861f0c42421c66083b119aa04249808d0119ca324c6558239006d01ce0008f87003a1c943988c3d0eca15045bf8c5b09da12c42eb406d800e000468883bb1a360f2c23e8d250822006c03186fd0bb21a9c34f8c1f0a0e01cc38d806d00761e444048bfb214e2f5201dc001183e31dc62d803b01422fea039c0011a4a001c60f85071a22012c68d8c770282104401c861f0c42421c660806d00e63e743c88809055a2fecb008a81147e3f62039c001183e31dc00e819d18b62a045c48201192501b60008d25000e141c2088c3d0eca0aca033c0011a5a188430f86851a5e349439287310a7634442878a1c80c7006c00086210c3e1a1469787e714110116310861f0d0a00040038d251a5e307c2838a08803734c4000c00100d2006c9e0801b008a2f8c000403f809e014c683906d11c602c430f806d007d011600d8bf90001))))) (q (q (q (ReplayFast.packedGroup 6 0x264c334873d15d9057e4c385ab0bb2057437e801906fe1de43d6868d0aca3d3c2e888bb0b2a1a943ba415d80320d241b88987132205742cd859507b616ac346877f118e2314465886d1ffe1edc2f285e30352069c5748af30a32057c20491b4834f00644c38371132205742cd83db0b561a343bf88cb0f6e17940d485e3118a3ffc463886d0b2a0d2480b8f7f081226240afc5ab0aea2dc482880f1099e10ec852885c82bb0dfc3638776803325b41c4837707020e4c1c48371130e0dcc36395750f460f6c2d5868d0efe232c3db836b0352069c00c8ae90e7a2c0200cc5ab0efe232c3db85e3118a3ffc463886d0ef215d45b8851920a2146c28b815f02ba10e420484cf10c2212c3f783ed0232190c0ef954f11d600621b9c38906e2261c57f85b10efe2314414837326be28541b2924e86e70dc44c38aff0b621dfc46587b7118a3ffc463886d0ef2166c2b98af1160a2b8421885491efe178c1f3837287270e241b889870cb226141c983ad229a1d1c1db43ad8cb20b241d686c72aea1e8caf685ab0a921dfc46388c50e8e21144368829202e0edcab7873d0796285c285905323050ede39e8b0a875b2bfc50a85b1073f0d941118f6d0efd0e4e1c483818b2a55dc363899086ef25b41c48371130e1b7c7f188c9118a233440f888710521ee41cf837711c209045068a8f15d22dc41c0437787120dc44c38377075a2a3c1c943ad9fc623343dc88c510522324443881f075a166c5f383b7124e285a1dbcfe3119a1ee44628829118e21b44648887103e0d9414e8241076623b43ac851a875b284c472824087273f8c1c2935f0b360e4a1bbc98706e23f8c46687b9118a20a4463886d1192221c40f8389070a1de42ec85490a3609041d18393130e16ac7f188c710da3dfc1f385d9118a3ffc1bb43a3870a55221cfc98706e23f8c4648887071220c41cf83a1941a1cf450b43778ef2284427a905114160ddc7b9439f9fc623147ff838526be2a3c2cd839315d62ba45b89051096a2b621c9c8c51ffe0e4c57d85b116e215cc25a8adc872708944628fff1192221c36f86fd0eba3dcc3a3839320a21a4c2188b1914fe2b7a1c9c22506b22bf437d94ac84831b7c35f83650446015414e835104820ecc38283b70406105c09f875a87130df44a0438195b212d441b437d8e961cfc579437788620dce25c8a3886e30e3c1c8896d2a2e25621b5c5530bc90d7e2d3896286bb19a434d435992e613142608ada86170c2c4f743578dc2400a1aaca6108a62a6a1a9c241038244fa1a2c22b0a3d0cee235845f01410cde063848d15ed0c6e04a89ae86334e4c77b4313a90e0662185c9c70b62274217dc2051ccd0aaea0782ab281e24b42d8899a85e708a41bd90e7030255aa174c74b12a5013ea3182a90dde1b2c8e9804f2b123f2c71b867b146d0b8e0c590ad20c90b7616a859b0559006e00d89b6817705948e340af814a02ec05742d98de6444c93283f928ae13fc65d42d7a2d2269a16ac74325090b2e8388d5a858f42bc05042b98e7a264a159c755186d0ac6928845c855b495c4f842ab925a2672143c31d02b242120dcc0db21a1000600081b885070004189427f80021c3213cc0011cf5099e000922484c30004929425f80020d5a12ac00104a9096e000939684af000412f424f80023602047c001011d090e0008282847f000413c423d80023e9a11dc00110b508e60008c1a82570004095421980022d2a10bc0011775084e0008c4c83f300043c741f580020f820eec00123f5076600083ea83ab00047bb41c980023c8a0e2c0011fcd06f6000902683370004a1241918002483a0c5c00128e9061e0008286830b0004890417f80024d9a0bdc00126b105e6000920682e700049f7416b80024f3a09ac00105ad047e00082fa821f000416c4109800214e2082c001242d0406000926081f7000492a40f78002119a074c0012311037e00080f681b300047e740b7800214ca058c0011f61029e0008e3a8143000435b409980021cda04ac73d13a502263a189b8810f1f1c268407380021d7c3c382c680db053c170904080d727148724069800203640804067a42a25e2032c3630899018e1be8a2e80af025c45e405586ca090a029c727063101462ff81c4809f022423240458c1a490201fc45f0e5900f62048554807710241f8403782822de200ec23306b1004e01a90ee80231d8c7fb40098b322372003c40b206d0006000806900ca004c2b7803f0003004c008800100120554353869f0ade3fa41a94001acc200046978ca30012055400383cb0ade2824214847d1a36018c262801b8e7a27b2008c0090002001c1e5801108fa12140c28173031600f400e40118002004c00480111a5e006c0c3818518ae000401b93011505006e0098001002234bc0038d250822307c02285070076013c5ea84551a36006c38a8cc1099a032c4118c3d0012051c0099238809f000469280451a5e004c00486a70d3e05cc0c580530e362eb41b580a5020a010e0a392388023000400480070d5e187c34f86210022061c0c28ce517aa013c68d84551a62421c0218cc104d21cf411e8a16809f0004179965b150500460008d25000e187c34f8621183e141c09e804f17aa006c03590871a36330422a801115da110cabb874115e9013e004818b0036188430f908700022a0cb1b8f8f0011) (ReplayFast.packedGroup 6 0x6ac40087e10a22377ca438dbd0a8e062c6fa93772b2212f4761403781a2030c75b86c11b19008e76285dd035a0164756840b006e008c06880c9018621bc75b8d5b1b1a211c05391d31d56122408b40599d8a177476181ad034a0c7c1658ddf00b237d40c180e080b30b344e081ad063e0b2c6ef853101d236f42a380ef0506356c037805901a22dec75b80a72b2101be2a382cd138206b418f82cb1bbe14c407482831ab636f407780371f8a017cac8806f27510a0e6de80ef035a03243e58fc508a24ea4ac840e9859a331c8a7819502fa03a41418ea11bea42844ba42cb85960bf218fc7f50fd621dc3ff83e900450bf64578dbc85ef04cc8d9408b9b1a122424c91af01163ada174c429084a107c4ef42118a22176c10842cf85920dda155c2cd0add01be228847108ee064c75b8eab2b2236f40688ea92219010602581f700de01dc16680411ec23b1c205840708123af47558eb72a161a0c27c427d809600e420393d0814f0b343e9929b0dda029a11ec49d03e902ce03e8ddf01e203b413e8df480fb01f411e8df480fb051c16691c100fa3e4403892391d6e02cc14d8dbd2c72467c74b813b017e36348d787d90fc63b0c16782aa81673634244848f1b323b149fb85350b7101f616691c11b1a3a9c14d8dbd028e0b340d880bf01ba356c03e823d1bea03bc0598ea1031e3b0a059c34b02c21ff43ed80b2821f148408742d184160102167d4df188e0b4474b88fd1cbd0b3616e8ec2859705f40c982cb1be90b160d58fc510021f843a588d08557063c750429b83123b0a142c07703ee0fec1dc90f684fb05c46de423d82ee3b0a11ad3c31d59026e24c9100801b05046ad80c90356200c43990071d5a1ffc3ea841b077a0034286910126861224331400d8282356c06481ab100621cc8038ead100241fc3ff87eb006e11e447f841908a20034763884f1122026a10fc1570bd6515210cc1ff050a39da0e2c4150812103c75e8ead1d5612a429191008377034406480c31d6e356c9568d8c835f0a1445f41ad998e050409f813302723af474b8ddf1b7a453ca43830905fa148404c418b83023b0a070cddd016f445c1f140a788da108c5518cc701c211b4211818b047a1b14a2940a3a15a062c8dd409181da0c7c167958e80af087c650403b8bc23b8a017c5df0bba3b6a004c37b046a002413e81c5004e08a48ca80bb0dae029c017803b203e02b43b1805708c20cec0d191c3008a417438a95371b9e3ba478682cd1289015e1bd8235001209f40e280270452465405d86d7014e00bc01d889f039a407c05680570346024403a8fe880af028c1bd8009232a08d413e81c5005e08cc2ce8177016e015c0e281ad0ba613ca0d6c397145a388a02bc37b19ba135402b89bb128a26644d7836f134902de1bd8009232a05dc13e859d046a00bc11984d5016e0714a7f86b90732174a05bc39906f602da051c1a5015a1b5c1bd8009232a009c11480bb04fa029c11a81c5005e00ec0d1859d113e073405140b7aa3a1eaa051c05713761d044d940578e860ba201dc6d706f64654013901f0ec60864114889f036e07340dd80ad08a202ec11b8fd502e205f408a814f269e529c03a812f08f640ec8ce87150c3a135c2e99141072e02dc01d8a2d1abd00ee6bc803b1c0e38d402b8faa807700cc06480a320fe28b47738e7906ea0a6a017c009004e08a41bd919501761b5c13e80a7038a407c3b182190466227c0db81cd005e08d405684510b3200ec8158fd5022a053c9a794a708f61394a638075035a0fec8a58494835b04bc6bc85d9046e0e640d685f90a7a0aac6b781af014641fc40081ab1c0e3a520d7c0c90182360a0d6c5d9046e0f542eb850d1ae2015c05187c9035a3a1c79a87c51ea106b602b80a320fe20043e6887313b215840d590d880770dec114889f0012166411986d7232a009c80f8763043206dc0178215015a06b40b887091b0e11ec8fa839906f654740d781ad06f608a444f901f042a02b42cc847b23220bdc2028451017608dc15e833d024a44646c485d90f4e00ec1ec8e8880770b1401d8dae87b307f40ff8eec80770b146e28dd31aee37346e58d4d091a00ea162cee51ae2469c7d5427d86f6002480f827d0465002600480bb858a0594873400986f61c8c80f86d70ec6002412a8f68801302b41bd822923960024391901f0dae1d8c0b480312a3a06441ec84f7090100261bd87231fba08a444f901f042a02b40048599035a2c5c0cf83d9017506f636381bc87e31b1c3ce957487d709d46ee43e980b206aa1f0c78120690f7e37d86f51f990f6e37b94af2bb656621eac2dd0c2d0f4e24c9410876f198432d8ad4875b3a1421583a1883a193a1c9ca570e8e29521c4c42926410e0616e861486ef11fc457437388a20f2c9d4845b086212dc89a84ac86e3072c0db921d226d0906229824086d7147400743538736476207cd45b0b2603e20efc81f110e0d4a0d3c2b91309057e1bf8bed02bb552c7c2401982ba00640af859b17da069c554873b154d069ea8b801882bf057c4c5415d82be05741b88fe3118a3ffc00c81a7045222ec0ef935f28fe166c0ad8afb139a15d20efc1df0e7a1d2c53241df95d629742cd874917da2bb20d3c15f130e057400c81a717da166c2ca83a115f64d8431c915b14bd069e0ae83711fc6232444383a11062)) (q (ReplayFast.packedGroup 6 0x26615d809883073a7c74d85dd1c19058e1a58dfa829f1b2c1549589036e0992087c5a710fa15ca084c6df0d7e0a7411191d100aa228449040e9881a18fc0f283ee81c30adc1bc911e81bb1d5c68481d4816f0e344bd40b38eba1b1c0e440a78dbe0e3c1208ff4811704242a1407d883e17ac862406f81e604a4295810e80b30b241a3404d85ce1b9c394910724d1005602490dc800b3b0c0028e1700fa377c00a8ebd00de144c75680591d8a05dc6fa804d0116029c3eb404d800a385c0c68d5b02ee37d403f807d1bbe005475e806f0a263ab428680591d8a01346de80b3026e0b342e791010ae256440b193f90215022e254808a814f001470b818d1ab6063c75081771bea01346de80b3002a3af43f087f90d660d8c81a406f809a36f40028e17016601f46ef82cd115e288c3f68ec302ee41fc3f087f9031e06346fa8ea11ab6311c81a8e9706d214dc8128d8c80b301346de80151d7a001470b807d1bbe0b3428888af0fda3b0c3f08177031e37d47508c4704223a5c3898eb6809b001414d8e16802b001470b8155059a48e476180051c2e06346ad81771bea06246de818f1d42005474b8c470fca1f3c3ef87f70166170c1f0402381ba545200ac0051c2e055416693811f1d00362ef861c800b3b0c0538ddf000a37d40be8dbd002a3a84006850d05a6288a006c00d1d7a0b342b2401581d200160ad800d1d7a06b41668005002a055c0538ddf01e215942b7952b25e614342148eab1d5a0ba408d8eb70776474c3f88489109a4e7200ac0051d86065c1414005998e003475e80050082377c0788d5b1d860b340ca8ea10046438c9634005809a356c0ad800d1d7a06b46de80ef014e377c0028015080a10a475b8ea3105e1f343f7806f023100560068ebd02ae0aaa002c0a71bbe36f4077804d1d56356c03f80331d860054002815b001a3af40d681a5059a331c74b83a7016e3a9c0cc80591d464e8475b8451079a038440187d90ff6058c2b881ab0802167c9c191af0eda4a642788d8d0dda090a070c04701de1f8c3f787c125ae0c9c08c40598f9a01643f782f6816f00540ad800d1d7a10a4216841f1d6e3b1c7568ea3195a1f32053c00d1d7a052c166861d0ade4f2c214921a809b003475e82cd009a49d46ef404d801a3af42128005059a48c42b28dbd0a1a013202cd2ef0f9901363a58a22802b003475e82cd198e0052002c00d1d7a0b346638005002b034406480c31d6e356c6c68429002a3b0a020c151290e453c0798fd51f7e1484130402381c21fb2002c005001a3af416680231d6e3b0c4d885df1d8a04746ef80f10326356c0ca8ea1008211545578eaa808328844c287c90b3a1fdc4dd83672069008e0068ebd00a23b0a002c00d1d7a06b41668cc71b7a00d407793771f8a1f7c3f287f71d8600147628bb70bbe363475b804d01b610a40fa849b1d5a00546ad807f05be058c22885a3008247a403c814b1bbd005623880a3248d00160d28dbd01de4ddc3ef87d50fd61fdc76187e5006a003475e80151d6e0164011800500fe02046ad8d8d01aa01340e2819717120f8c6ee81f702ae086403c842d1d8d008e0068ebd035a0b340b18571004636342e784a91d5a016c03782f71bbe2e8455691a3035d01be0fb82ef06564e5474b4059801a3af4286852723d2377a011c00d1d7a0b349b780b51d5a1224a0f4015801a3af41668cc7085208f43448d8c801b060c16689dd001a053c03781a50bc23adc00a80a7033100560068df505fa053c6de80ef0596060c01181bb0a8e3aacac8841110e214348d180591bbe01ec0408513046a3632006c18b0596053c03781a50346008c2be814f1b7a01bc750800d1d6e0b0c05b92db066900366ad814f1b7a060c03780230bc200541f18eab222e00346ef40b7804615f40a78dbd0a8e0b341618335059202dc6ef91e92b2211a49ad8002816f01bc05b4335829e36f40378a23016e377a161c2cd0a1a577c2e78ddf0932144c756414f829e0cec6fa414f9d8601bc75081ad034a0b340a781931ab64b6444882c305c23772161d2d906da25220a7c5e11d6e01bc0d28193029e37746ad82fd00de0ca41708ddf04c62244078931f12521f342a48996829f064c6ad82fd00de06b40d28ddd029e0ca46ef80f105860d2481a87fb0ffa1fbc3e78119263e0bbc7cc88908587064c75082c30b3a3e14a8c8ab71d56098c448858706c6247a0c1c06f0596060c6fa833507c5060e0c18dbd067705f47614335830636f4166873d0652377c4d880f1030636f40378ea10a9e3b0c47f81930fda356c070d07f0ff20382194c0f327e9060e39e80230376331c16582fd030637d40778fc50a9e47a40958dde85fb01bc1f141838e7a0b2c88b8182859701bc141c1a51bb9038606483e080df01bc0ca8ec280df36f428489b900de356c06480e10307377c07691e90a9e3f12070c06f1ab603240708fc501de03a64548df481c301bc6ad80c9004617842ad8eb71d86060c6fa807f26ee0164070853500963ab2070c06f1ab603240198023035a331c3f28f61066a04ac74b406f832e3b0a02cc023059a03bc9bb87df0faa1fdc0b185710b9e122424e91af1b1900de32284a72485008e011850d1d8a14446ef94870a1e3ab42ee8547034a00dc6ad82831bea577c1948ec2806f3b142ee81ad004614342878ead006e) (q (ReplayFast.packedGroup 6 0x531c8ce84c1022a201a017d1b70146006c22884350d7a13140908123114622ac42a87b708ba116c04b83cb13ce0e1c36a9165054e0a944a880a30bb215c400d86fd0eba3e1402781cd21e21be435d8b5702b21d3433e815d01be0aec01782cb0126239c7af9098805f17640cc823b05562cc495d839b113600ba06fc0df02f206620aec5d9034a44f441285e70bd216842d28b8b2af6269a0acc5d921e21aec02783871f0a0a9c2b8801b0dfa1b54a5092051e5201d497381b1029f176459892bb073609ec0d9802f095e0a02091c0a300361af409084c5086a11448db82250bb21bf41c386d516aa41cc5a3829722ca025c054845d10a6406c86781232252013c0c689e906a6065c19f8e2e82473f2c59d8ba720162e12090c22500360e1c36a889f04d6099404b8297132610d426282b120e5028e051801b0dfa0e1c30e859b27fe44a43cf9495137e2dac1fa8b730cd20ccca3d410f8ca2531c2dd842102de0992062c59b0f3e4ffa059c88710ae1af422e8705012e0a5c8b240a3814625f405189511fe2006c36f80b30c3a03140908435021e0f8454b412180361de437e95dd0b3a264a062c9af003618743bc86fd070e0d8c02795dd0f5a2e542ce8993098a0f3c83e40b3870e52a2051c73b0e7a1de4027873f14f5013e00d86fd070e0574894403b8e76279200dc3872952187400d86ef0076006c926803b009e006c2ec86d50eba1e7405182af0e3e02cc12181e92b1102ce3ce85d9055e02cc38f40a38036013c01d879d0bb21d7406280a305520b8c38f40dd8696161a059c75d05c5028ea99879d070e1b543ae822516ae0aa4132871f014600fc0a7958921e2075c17f80b322550316aeb801a8077013c00d85d9070e1b54179879d0e2200ec2b29149227a51540a581510eae543c0ab812101ba137c06281988243089c15f94e704c9037605280ad0aca1d5c8a4875d059a03740168ff102424ea41fb83c3257a265440841218a8a0fbc2e940dd859a1d740ea403b80360bcc388804f070e1b543ae803b2a1e445406e811f07d2048c27e82cd014a0cea08fc2b5290e096c18482e681bb1c4436a9577056a0e1c88a83392a1e2a3c387879d0eba02cc0ac82eb28c6176405480a5031a095c6508121023e0b3406e41218bb241949a289390a7a423409040dd9716174484680dd1e0905660c9879481671b9c0c99462807744ac00d804f05e61e7438787110076079405980c5870e0604a3140b38bb20e1ca8b80b3018a518c1c3818d242103162ec80c50b2a17440d1893881670e1c3ab80b300ee1a0421088f90a82029439a82cd03da0c72059d12b0b3a0e1c05994632256064c05280a9070e05641f292110eae16540c685d3050e0f2417e4159815244a41bb818d02b102ce3ab83870a7a14fc88c912b078a1cd427f8345063a55ac6c5819301650796388870f0f3a17641c386d50eba2e7c97392e9064e3fc412f819d0332167405281e51272545c0d187570a7a14fc059896f078a362c9bc82272016113c05041a38bb2423406e87f306c6068a059c2b30eae0b04059952883cb029419383870ba2174c16081e5044a1b541ff826483cb174c2e883e526f20f240f281f10061097e1c38225051e55aa090cb8b01bb0a6c724403ba7163fc400d82f30e2217641c3803b028e06c405482252ad500ee3ae86d505e63f541c1825f00361c44387879d009e17641c3819d0332167405480a501ba24e401783ab02420ec401d40b38daa57a4941829310223f2405943ab8afe0eac70a85db1c1d04862f085dd07563aca06ec5d10ba60484297837701ba496c1e4402f805e386c70c85db1c3d0e0ea8b804e85e70e1c8b5404f87061de400d83870daa0894a3183f907fa013c008828f83024842027c55d070e0aa43778b572426518c112804f23a60bcc14791291f950fe61c3946301520aa43778b57242608942ec86d50eba0e7481982e322c638dc7c681b70e36474c9a2876107f219fc059864722563f2c7b29233031a055c8b08939211a2e2c4ab829b1c650e0e00d83872cae1e741c19461067e0aa4a31818d1bb90ffe0e680b287fb1b54abb82b705520bca1fcc6e90cf62d5c154803f0a050ce619c81cf102d0fd6a2f8ad086e30e1c36a875d2aee0fa427f837105990fbe11280b287d31d5c13041a38bb2068a1f1c73f14a9084636f821087c310d4262870085d3089417443818bde1814304860107010f662b284fa879b1b1c3ce9575074326e439f89448133234c04c400991a60022059c8d301650d16469834485b3234c16c439791a62d92062c8d301890dee469892a86ef234c397437591a613221b7c8d307e9097e469825e82df234c0b7436991a648ba1b3c8d30b7900464698010867b234c677433b91a6325a19ac8d318550cae4698a6a864f234c27041d591a6075217ec8d31d490ba64698d4485bf234c69442d391a6340a166c8d319e50b2e4698cca8587234c45642bb91a632ea155c8d31f7500c6469803080f3234c03c429b875e00ee6f78eae805f00bc01d8ede8507433c262887882cf059c2f142418e96254211ac6d302110866450913284234744450883083cb174c80585d08393111c2c081772b4507163709158837725440d7c73d128906b64cc87471341068e4838826832f13e470283a0832b532c4a8418f871a230a0c5c38d1d19) (ReplayFast.packedGroup 6 0x39fc786810702ee37da083c7db26de09dc6c84105a7323642080d3a101eb37dc04fc1771e19002e42087cf019a370c202841f08363c1c77a952f027a115444b83d71386027c313800b046e4ce47db81ff1cfd038642080cd0586101410280df1e0e04f408389131b2201244eb40df880a107c2128ef71dea0eec22a94ee818b0cac35d8191233902ee12986312ba502c620584111dee0ef477a40af8796085467680e3066a3c1c0588dc32a5e02bc767815300ae3bdc05d81051bc6144c05ec2cf068d02ee183864681630cd478380e3029a03cc07a85bb05a6378c6fb8ef71e0209dc28987dd1b2102be19a8f0702860c8c20880eb004a00b40db83cb042a370c1b4952f041a075c1288627015e3c0405884510d7602ce3038f0c81632c7c1eb40af9aca06dc0eb8627041a08dc4c740ad848e47ca054c3bb080e0f42052d4430caa48b2051d1f5005a08fa049c21b0846039c46a408588524802039c0d10ce901a613f8a3b093a11bc0344071871e088caa6406b838a228421b835680c702e43de405d83c2206c55c404d8dc20d72008c01106f20174a3e89bd0022017439089b106f226bc026887f1f822af2026c9af00220174390804d0aea056c070405d80ba26da008c05d136e018c4de837f057a26bc3be89b10b4e1b3c19f81bd045e1b1c03180110ba63b344a2800906da24a2008c9b10b4e10c400884450892056c0b28031223a08ca031c05d06fe00244db879d116a1b3c19f89452b1624a202ec00900d6541c02e806b00c626c44d7839906fe0d6c810823302b6168488c89850d7a10d4262857710fa215c22d83cb1dde26ca035c05d0dfa057c4d940638f3e0dfc44c405d8e7626e2027c73d0e7e1cec53d404d8b4e1872017c59507b500764be873d12e1006e1c7897c8013007436a80092aee166caba95cb0035007636a80092aee0e1c0268729003a073c92582eb032640a200ec0090daa0e1c00e804d0ea201c40e595770b36187400d94cb0e9e069c26285652aea1e0c3c38729151e1bf4a4081d10d0a08945ab828d052a10c4a559451054e128c02782e7138a44e403984f902b601745b7873d005e15e43a3887d174e1b74059404f822604440b782bb09de10ba026c6f9070e007400d86fd0eba0024a6586d5009a01c41e08685044a0984abb859b151e02841e3806b009e0dc45c6802b2466040403182ff28a221a410b8f5a80d7098411280a1078e0f049ae950f0dfa13bc035844f014a09a47ad816f06d614b421740719f1a08941328e37041e5202035c261044a0b1a02eceff1e2a390a026c6d5070e006c37e8009003a013403894cb2aee166c0358a8f2aea08dc6df8dab010a4aec13d861d063601742d281ac810b1aa43cd8dab054e1aa435a9345052901c68a681d129220874131406b8012072c02683870daa55dc2cd875d14fe018e6d580630575013e11584490141013600486d52aee166c30e94cb0036013426281a6809b0e1c00e801b0dfa002402681d10d0a0934a2886d52aee06343ae804f0df23d4c146824313c645e4721404f8dfa1a1437c8f53051a090c4f18eb4809b1b5400495770326025c0e5801d0b360e1c30e94cb00361bf43ae810105d60bb415a806b229a013414b86f916ae10c415d81a70d7a131422e885911561634348913316de1b7439e8b40809b1b541c393c4803b0e1c36a80092aee532c00d86fd0e9a1bc400e94bd0cae4ea4210913128f2512caca9500805f1d1c5ca401d803a0a8c2d086f10e9a1b5400495770b360e1c30e8a8f2996006c37e875d044a0ba485c81f303de10c4017804f04d601340388025033602bc04281a50126131467f80998e7a2612049c5e706361ed44454085852e10c415185a10e9a1bf40cc811304f205bc5c683f3220e196418d80850ae64b84348407385c22714161819880e300c4031d2332386037a026c6fd0b36532c1d6829703d60a8c2d0874d0eba0f1c1e18279026a013432c859b0c3a069c262907311561edc6d985e6809f02940c9945106ce0bb41e189c521f500be85c8225003a0a8c36a838722ca099414580a926890076378874d0daa0024abb859b070e187454794cb00361bf43ae822505d242e41cd801d03de09d48b28097015202940c68197005e193c1e18099059a069c18d85010d7a13142d18fd6805f166c30e94cb0dfa43e44e281a7098a38ba00ec6f10e9a52f40878656801344ac36a802f009e01c437880b1070e544c19f80c50c3a002411480bb0aba006c37e875d00e61684031815b02d205dc0c086ab04d60a5c1d68215073245b400e9203077e43c432c80a310fa15d404940a38dfa221c042869081270d645984073805e013c1c3902080e300bc027838704521b54895807104d606045d84071805e013c1c390db005e013ca898f8d045202ec1c386d50eba1cd43b8807100e6060435586f906f6434c14a4071870e013c5d8802e809f0e1ca54801b0dfa1eb4027405d8dfa13bc30e89831ad201746ce404fa2e600be017912b0b2a0c6a017c02f0e7a0e82017d1b713ce00bc32c8225014617642b8801b0dfa0e1c3ae94671f0a013c87886f927522d5c05e8aa3007e01c403a92e7132613140d8814f1c5d00be8db80a3005e024ca3389928127254411285d900361bf41c3875d15aa2c2c1b1859d015a530c0c891cb28f63c2c59d802b0646)))) (q (q (ReplayFast.packedGroup 6 0x2cc00a8f07290e370c09e8035230a49bc07f8bf31bee000c7878ced1e02105400980fd1b220204063848f016a1f643e081dd015d004e00180491de201148c280150c263c046768147023e166c0c68d650026233c3a288d880270334022918517e649bc01295630912005478384150bb2521c6e1813d006a37dc0098005074a018c767906f060a07ec73f4013a4de0094ab191850df6521c6e18ced028e047c1778bf31bee005478380031e1e09dc1398e7f002607dc1a380ae8027105409e8ced00263e8c02e8ef5108e005c0b994451ded018e14f829d00c501265f9926f008a0094ab18489230a000c00a8f071e02105430985d9290e370c09e80351bee468c188827b015e39fc002804901a6063483787bd1aca0a7405c4045802a3c1c0018f0f00863c042ed861c807f54bc01f842308d2289c27893a9061d005600a802b8c063c32011c18d1ac90056011802b013e37dc6b2807f002a14a477b850d00063c3c24580451dea045c31993a2808b051ca95402b808a3c0200ac147024e2fcc6fb814700063c3c676802501fe03cc6e180232286047c00a95631266072484640159aca00b46c88015273212242488318802b35946c880c101fa00ac3ec87d7002a41fc767931d238608dc0e98890802b00d4191813b015e1f042028566800700540898ecf015237dc00185f70a4e04749a98dc30276430c77b804b26e63c04057809d00463592057cecf03fa081c1058203014639fc7508f111cce02bc77a409d8026348c77a4003802a000c04e8d65019a3c042fd80428007000c6b2809d81aa0052001c1131d9e3c1c0a180a91bee00540a380031dee14d405893f7290e00b40758dc323e23c0404e80ad08aa3bd407080a30f8502760198ecf1e0e050ca9780e12676028c9d48d910f7a1144a144003815237dc03f803302263b3c7838143002a051c9a38ced0096102c05e8c6f1ec21efc3e687e5107a4c7404e823708a2037c0838dc32a5e4d5ca6f8e67059246fc001820d0e7a3c443138e7f0c7e19da083d487020e453a06fc1131d9e3c1c0a1840b0066012c05e8f610fca02a46fb801523e6037a05ec0a91bee01fc0898ecf002a051c103820b017a028c7508f1101260b4c780410f81aa3592054c09f0029024e77a952f1bd500567168111015204842ec810f1e0e42d478680610246577c8d18df71de200549568312802b05240a08d9107523a8410d809305a63bd47888039266e1f6400a93e11cfd048e0918df71d9e38b409085d9021e42d47838f0d00c205040548111290e370c0cc92ad08e203f41d88ea1025e1aec2a48f1104162e22091c1211e1a1764054812d0afa22cc2e8410f824217649e540a39d9e080c05140a99c5a044428685270a6a3bdc08781130246359405481208147028c73340a99e0e102c0258e2d028233b42ec90b51e1a3774034812f1b22114423493e71dea54bc3e6883f015104be7678dc3006a3c1c35d80e71e22557410587bf22ea20f4a979519144e189c37e86788247044c767810f1b8600d42938f070a6a3bdc205804b1c5a143408881210bb242d49568f0d1b2211c40c08df701de0ec475086bb1e225574a1a88710fb254bc8d784890fa50486786811985ba187208ac1811e19044e676812a8223034406480c31e0235949568d90821f0514079852f19da0494083c3e91fa902f60a280f319da07f411c8e7e8163105405891f11e0101862088419081602c42ee8ef51e223bdc787846903ce12641e986bb2ae213ba003c1370a263bd4788840d0066011c05e8ea1000e2b14326883b1066211c381863f0cce39fc0838060800f011c7888ef50a2604dc05e8ea1081a00cc087884710de157c33887b3019238b40368006821f02f4750840d00661c0c31f865d0cbe39fc8ba810784ee03046c840bd881a00cc06582090f7a1ecc8ba8813108e2b1432e8702800f041c28985471b8654bc003821b0179001e2a3955d000d041e2a38153029a55746e1952f000d040607284f901063594019849b1dee12747878515093e011c67680f102361fc40808ecf04fe001408380cb1de20b44121870b1e21041e1d2800482030e5c1618f11000a08241504083a376041c34e86d123a6127447a8ef5010638b406ac18d1e19020e08391d3020200140418fa91cce08048dd86cb01aa127478781e31dee00141d88ecf021e187440685dd1e0d043e00280cf0bb2136413e812f026604e46528de31b860ca40ed4107a3760894676816a820346ec11b808301aa33b473a824904b2399c0bf8427055209dc7888b3503c639fc77a8ef7036a071c8f2915081ef118c239817a81d3085435194511f921bbc07b40e391a2378c7168ecf027e0c9408c40a39d9e33b40fe8207041639fc75080a31e21038602580fd26763bda02bd0eb0be63c0420b84091e223bdc29193b080173c046b2815301c621040058f1100ae0cf419a8ef71dea3c1c22a84cb01bf370c036c1891e19002e420884d0fb620647808d65019a0b0c10d800b1cce081406f80e11e0e370c9a58de301e6467c0b88ef11bee01fc0368ef508363bdc9b78d91290e47041ad850d0b8230544c080e91cfd01b63e793a28017359478081530586086c036878b001501b63e78f011aca0334161806d084a3bd422a810080db3bdc083806d1b85041e7838f011aca0334019813d1246) (ReplayFast.packedGroup 6 0x1f8401182d11d9e0164468400b831a002a011c0d1019a008c716400d84da3c3401c8df700663c0471680d10006378c00a8dc301da06046b2800d0afa01045f88ddd1de209ec6c880430b9e12249cc87d90fc61fbc07140438006378c00a8dc301da04c4286852302363bdc3f88409066d01060198f010006378c00a8dc301da04c401a804702ae43b410f805700fa14347888ef702361fc47b0833703ee08246c88fa51d4100360198f01001a3c3a01cc01502b6067400a815b033238b400a8dc300663c0406880031bc603b409880350072143408d8a2316fe1fc416485df1e1e148c77b805b0662550a01cc0151b86000c6f18ced21da00e48c18ddd059203a485440398006378c7168ecf074e010a019c0031bc600546e18131085200cc6fb8039008206940cc89f908e212240418d91018646bc59f92c50fb214343f192d7064a43b47674041885209b4716403980660054920819c806715942868033007204546b2403988a2000c6f180151b8603b4098811b0fe221343f6907f27ce364406d8f0d08d23bd486884890936045c77b40338aca14340018de3002a370c076813102361fc442687db006610a425c8ced007204546b288151b2250e47d684bf205e3bdc2448497022e3c3477a907d0b3e192c362816d0eae255c1278ef0807310a489384ef101a359424481048067431c2b2850d0006378c00a8dc301da04c4214856f02aa046c3f58a2302ae3b3c71693831f0a12e401a804719da4a6483e86ff030235940648ddd066203143d984131e2100b6234810109e100560368014802f026c77a4015802a0b7478640159c5a00e400a8df71e1a000c6f18f070266011c0c98d650066032403f861d216a018400b825d23ae1fb43f8857120fe3d84510931f03ee114411b82990b3e3a847c28b970d7656c4788909305f5005e7168017007200546fb8f0d0326359430e8f07216a01840018de30266011c28685131dee126420e83fb005a0104073836f233a13c47678f1108a2082c3ad4041800a0ec47678e3d1122098c5184039802e00e42f58f0c8073187478685651c5a000c6f1817d1bee03c400b815100fa3bdc2a385a10266143412e87ed0fe2064c83f87f9109a359403f8a21263e475c0b084510d8615c4111859f1f0a542c77a81170e06303c44a888c802f38b47878017008200e42868f0f0006378c28a8ef702a20c5201cc0031bc638b40128b7f0071010e17a8ef107d639fa020c00311b63c1c71680031bc604cc18f825d007337dc00ac17d1e19004e0128e2c800701040098e2d00063c3c00a85df0bba3c047868f070296021200ac61d008a3c1c1a180131c5a00940228f070296010400a80031dee012c0288f010c32102401c922d1a9604a40218dc31bee00b40d591a5006a131c3ff880508a24f446c8884710c652ec0fb84d11dea0eec22a83ed1aca19948d5842d1e2100e677b84090096004c71680250296010400a856b276610b477a8f1100720eec02493d1027e04e47678dc3060a03cc73f80a50b32064c71e863f1aca18ec50084550155012610581ff009101460228f0702960104a2440499d9e0c1473f402581a2009478040458026000c2a383d50c3901060018f0f002638b40208f070bba0112020c14b0082004c71680031e1e01142ef8bab1e01011630e8041802638b40208dc30272000c022861b0a523bdc78085d90a1a102400a80131c5a000c7878073234a1ffc228884727c64e7477a83b92975010602280030026186c6768040808b004c00183d50bfe3c32021c14b002638b4676813f02723b3c0378dc2802b0054009804300060f5200ac015008a0124021848900063c3c29485ff1dee12446c891d303720682024c0430912004c0018f0f07aa5294024802d1e024e4c2458ef680930054009804326d217fc0ce40458026010c0018f0f1e02186c24583431ded010e02180150912004c71680031e1e18742ef85dd1e023c34783842913f24da40cc4043802638b40018f0f00863c1c2ee861c808712240018f0f19da14a477b848b09223c046c8842903e9009667680cf0192030c7508d651b2203dc04140178bbe17747808f0d00a23c1a00ac0131c5a000c7878ced002a17740208f06802b33b4a43848900063c3c00a8f01002e36442488ef70a62041a00bc01323a606e408c819e802b521c00980031e1e12e42458ef70a52186c30e401380da370c00a8f07002e3c0420a80031e1e176c009850d0086184c0228df701de2deca9785990b3606346b280171e02033407780490ff601fc01281608093000c78780171e020054783841527523bdc245804b027a00d40a3884b0fc61f049d594df01460f7416492e6804b000c0d280151e0e004c28680171e02105478785db2752012477b938708ae122c02580cd027a00d41a48025219201747788957071e0b6404389f50dfa018c18695ef04e1017600990c927523bdc02580151e0e04f401a80031e1e005c78085db0a1a0e74144827b060257a4002955d139e3c42012c1471352558c3b38025290a22dc09289ab11823d7c1c7900d134501267878f011dee122c03f80ef027a10542ed8d910b6e0cdc3f288750ffa537c2b0806502c1011600a8003002e010c0bb86128087005400b8003002603d47838dc30a1a3c0420a8f0f0bb603bcaf68b7a802f02cc0214013808a)) (q (ReplayFast.packedGroup 6 0x24dc01989dd000a264c262801313e61b7c2298fe112fa2284aa088c11fca259a009c009126e0a7401989dd000a264c26286bd070a004c1b28223000200dc5ac803113a600544d340378dfa2e2c2b2895d209e5712018c6f7001224dc01989dd000a26e44c984c50d7a1bf42e58f5b12ce1eec82981c1105a215c3a383732a12279a009d50712f90016004859d126e0a74369875d00661bf400287ad002600c47fe8967087e1a1c7f489dd09f6397421e821304aa25f41c6863c8063532c14e803313ba25441b68e9d004219cc5cf8e931eb6226a009c033299600dc4a886fd126e0a7400292bb0f5a1e143c486d30eba44641bf897d007a00e4a66801300620bf4095934122e25274190403d92a2259c44d833f031500de37e8687006624dc14e800525761eb43c287890da61d744a89041152e2fb4a66897d0062259c44d818e8063003406c81f9046200c2002c9370ee643cc002895113ce424c0e18e6a806700dc01e89f1070200cc4f9804113261b4c00494cb126e25440849361007e25f2020c037007a27c41c0803313e61b7c004893708a625f45f6855d13a610d441b89c9008223244438ff52b26196416b89e2808300f44f8803313e6002449b845312fa3f9401fd51712cd00f637e80370066408a01bc03d12a22d7c01b403d807a00fc1bf800900020db449b403f807a00cc2cd89f3003625f487989e728ee002449b403d8e8a27c201cc74913cd00ce8e78033006f02244f8403586fe25f2019cb5f2072000a016c6f912ad00ae35e8433009900a62d589c8804b19641db806680470adc17295d1037e05a41664017868e4104a6040158dc22192009c231011e061c148400d857e1a5a005c5a90615001e2ce81a68007013c54b40018002004c00080bf001a3c1c0018de3000e236c2898ef7002a364499f93d90015005600080c1021d002e000801519da35940d080cd019617c478080691d41001e00080bf001a000c6f180151b8604c48f48f0d2a5e05dc0c68df71aca03340608f011b22181c211802c8003003478380031bc600546e180ed002e001c6c880011e0242d4786800b0a9205dc0c68df71aca23fc3f687f120fe1f6c7fd84bb2731002e0018de3002a370c07681310216003478380031bc6008c2898ef70a1a005c0008f010bb63c3c20a80151b8604c401a804719da1f947b0800b1d9e02440fe82070416399c73f8ea11e2206dc324803701763ecc13780a08017000c6f18047002a370c01a8131001a3c1c0008f01082a1f947b087df0fd6008c2898ef70a1a005c78690b50016001410481fb1e2239fc1788fb88003001c00b85d9001a3c1c0018de3002a370c014803d1dee00940038d91002e17640018de3002a370c076802b000238b4a368f0d0fbe27fc0194001802e1764012802b007a3bdc20e800d1e0e000c6f180151b8603b4098804719da039450384f10d92114401c850d0a9a44041fd944709423bd41dc86e9050a43dc1e880a100f220cc0a987e91d9e0434103820b059242a47508f11048a000201cc025002e176401c403d804a001c6c880170bb2003478380031bc600546e1840b0a262dd47878039804600ae25c800d1e0e00546e1952f0a0e108c3e98f0d08d213c483e80e51f0a14140cc4025800e36440068f070006378c00a8dc3091200940158ef70a2618ba015c007002e17640068f070006378c00a8dc3093200a678788db0bba38b478680e5007e47a2012c017001a3c1c00a8dc3000600946f14007801a3c1c00b80071e1e176c78080db0bba38b400188db1bc600546e180ed026200d402388ff0fda1fc43f080291ec200aca97810a8057108c0214029801a3c1c0018de3002a370c07681310aa2042a003c017001a3c1c00a8dc30006378c00380258a9a15448f44007802e00340128ef7000e3c0485a8f0d02ee035c6fb8029091206346b280390056005c0068f07002a370c0018de3008603b40988035008e01fc3e18041077200f2014c0d7001a3c1c0018de3002a370cab191d3005201ec6b2809300720104021c1f70146054c03c4041806a51049e4403981ae005c2ec95aa800f003478380031bc6176400a8ced093a474c11e8d65084610aca978006804b005c2ec800d002a370c0018de30952009401c90b501b610742788f0d08d254bc8f44039802e12a42ec8ced01ae4f648089563268a35946fb808d0072107411e403999da3c04786802b07be028423a93a8805700340018de3002a370c0988ef52a5e11540564025895217640068f070006378c00a8dc301da04c4286854926763bd408587e50f9e21040128f01216a4f64ab18d6500f64e8a012c0db083a4f6c27883b908a2270a00bc00d1e0e00546e180170a12008e0018de3002a47a46e14017801a3c1c0018de3002a370c0768131008e143446d85131dee009408587e500464db499c80171e01008e0018de3002a370c0768131004a042c3f48877001a3c1c02f8563004638b45cd81f705de0cbc89c8ece8047008c012c00d1e0e152c4ee800d1e0e000c6f185131dee0054a9795a5275100360018de3002a370c0768131001a17640158e2d004a0b12015c02b001900ce3728d648047000c6f180150606370a006c0330006378c00a8dc3001a01d403b841f085a3bdc786802321c622ba011cf111e02000c6f180151b8604c401a87ed0fe2) (q (ReplayFast.packedGroup 6 0x9e0128950803f16ac3bf88c510523ffc82886990699005601a85ab001200541c7877f118a20a49058749126100563a5800b00221cfc566401390d621b47ff88c720a21a543bd400f87c62b32005c0130376165400780030c3a002c00a877329962d64aac84ef133e007c7008b8b1e79007e001801f0f1a1594261401f80060f62009c00f0e7e00142ca9558801f003c1c2919b002a003c1c280130aba0024001861d001616b444788c51052006c48f893f00e20d444a0815b01f1006e39f893724be25f2009c9a70e7e250a007c0032a91002e005801f003600fa005c00f0b8e007c0058015000600242ca83852ab21874002873f129e24fc4a38943123e1b84260838d0e763f8449e894b114a004c3668c0b112619044a64005800a27b200fc37f0017002c2c8800f002a000c2ae85952aee0e8c5f38b590d8e007c07d810326ba1594277899f17163be46fd80dd1e4d007e2ae8009002a000c4cf887b003a0e34111896512c2259c4ad802b12b1006e0078015000617540ec89568017157400d8003002a002c2c8855d007e51f4277800f0b8e15942ca861d003e25fc3f981631df1007ea04855d0725002e007857d28121574005801b8e7e006c002947d13d9003e007801f28fa1b1c1c5855d0b2a0b7c4ab80270dde00ca00fc00f07160054001855d003e255c2ca82df0ad2009c0f6822d0d3a527a00fc00f00060e2c30e80150b2213bc004859520aa55cc2b284fb2c72500cacb9176801f0dfc007801f0716255c014876b005a5482014d1dd0e4e5552007c37f0d52007c1c5800312ae1e6c3cc926b0e4e1dac3ce8583088205d401a84fb001e02dc4b2401f9eb60dfc00d8385161d00562ca80450aba005449f897d17ce540a00ac55d1ee2005400f80292aee000c30e86c72996002449a893b124a171431b8030805300540228009123d007e0048f71008a111c2e4802f2b3216143ce891f0e6a000c30e800914621594a658385003e13ec827867309ce0ebc723401f870a05c47ad95ce802b00247b88045088e000c1b280150b92566482f861d0aca161439a838b02b60d447bd883503762f9c1c284e7034a58e47ca8171076a0c8c00f4015888e0054363957700520dd200acf71008a000c023801507462552023c04500060e8c4a7404580861cfc4f680450f3a00ba022c04506c2111c021873f13da1b1c3ae86ed014208842ca855d059200a401f94f30b4225f41a69059119a1dfc4f9404580861cfc4f686c70b2a1dda021c73f000900a62ae8029007f2c3c00dc73f003500a601a8009007e1cfc02089f30e7e056c2ca8f710aba00a41b6877f118a20a41a7897c80831d2c514403f82b600d42ca8f7100060e8c2ae8009123e255401f85ab128d00fe3bf88c510520d4449f401b803627ca01ec6dd2816086201dc8cb209100d6001861c8067099c116956c80431d244f3873d1365002e4a587471289000e0058021000500c64db897108a624a2011c73f13e5002e0058b5e80432ed4005c00b292a473c4de400b80161e8c01989ec802b114c11a80188017002400540138cb2198490a894c8017002c39e8928801700c41bf80310042004c00a82370f460e048e79409006a44bc1ca85970d3a1a9401d8023280e0e541c5815b00161dfc4628fff132215742bd89d080471d4c0c295c7004500ee39d87a3070200c401a940707160e540ad8597281200845d28b09201a23147ff855d0af22e4a01ac7a3002a00844b2833f070200d201cc55d002100d6196894f06da3b2a018c0130f4625ec010c01307020084424873b06c25024012873d159500962ae873d00210086010838b002a0e048e7873f12ae501c49e4021853a004c00a87a30702473c7f19229119a25843dc86cd28120d841d9833302be55dc5214013802a0e048e7954f071e088c01086df053a3f8c91488c912c2004ca044021a39e553c00a87a312c9005600a87a300420e045f3803a804300543d1873f129d00561c0801528120dfc1c0801528121afc14e86df00423f8c12588c90cb21984009822300cd00861c780210e7e24fa010c38117ce005200bc2b521ae3d7c0f9808b00a5005639d8017002a1afc14e86df070200840188fe30496232446288cd103e221c41487b91fc212e4012805504460d04053809708624a5c4744031871e532c560402188a625da00bd541002b545c1c091cf0e7a005c39f8014802f1cfc334821114a9005652b823506a9004e35f836103bd003616a82ac800b002449b829d0026254400a803512fa00144598967145a063a002c013006627740028993002a002449b829d098a1bf401880210ed6003475884ef20d20b6c33992bb093a005c252400d80621dac3b48033002a008400989dd000a00d44be80090eba1bf4343904f20823fa427d878525762a5c261838d12ce003406c944f292e3f7c8308f5f27ee0c5a018c01312a200cc4ee800513260054004893706da0a7426286fd00623a6434390411fd23b24598839b113500c60048937002625441b6803512fa005414e803313ba00144c984c50dfa13bc0188036806b00540048937002625441b6829d006627740028993098a1bf41bf8001006a3a64277906905b60e2401b85cb030500d6343904f20820e647f48b30802b002449b801312a20db4019800513261bf44f987ad08a600d400040138012) (ReplayFast.packedGroup 5 0x340008009000a24a2000c005002626f40028007001e002c0088ac706ca000c4d8800916a21cfc53a94cb070a26141f88001169e0a742628036801f002c00280111372007439f83cd001e088c4db86bf053a002c4d78003136201ac4cc400f801e26dc004800f0446002c4d78011000626c435f829d128a220ca659019130a26d421a803c802700141d08005299626140058005002200d44d7884312e1003e2e59276800b0014a65800e800b00140058094800b0014a8b8012800b0ae40028035002a005c01f8c54802b0ae40098035002a005e00294d6802b1d7462a85a70ca60e2c1c7887f002e00ea002c013057210d4a6e85731102416439e80050ea2002444e83f10716006c4a84013857200d400780152cae0fc400940158ef231545378956801f1d2c00740138e7a0012007c73d12a1001e01a800f000e005400980230f3a42fc1be40138e7e00240208013219e220482c873f00461e74375802128ca0dfc00e925f20a60e2ca6c874b15610056003873f008627b2003c01912a200d4009801f0a92006400a85a300120e14012947d004e00ac4f68029000e285c7818f4b06ca1e34a038ac2805700d40098019003e00941c2947d0ee627b400380298a92168c14140278a1a000c2b240258032003c4f9401f806a003c00c8015003e14340018b8a803f004c4c290cf20362224009898516e6168c2f184c5128a0e1400f4019802a00d40078019035e0e1439e89bd003f51f44db4019802620ac04c4015832a532c0d7401380520062007c035002a009c009801f001d006600589d2801f254400c859d17da1d2c00740198a1a00643a58024803f00d42d5850d071e1dfc4628fff0056402400c911906c2007a015c00b135e004c013824080271cf400589af006a16ac00a80270a1a00ac00c859d17da00b44628fff0ef2000c85f87ad0dfa153c2d58b7100260d7c0b391b50a3206a420484cf10c221743f787f70ae64aac21d80f105ee0be40b0402d8ef200fc3bf402b8b561de439e80390052402443f803f157900a639e800b135d009e01a850d29960064013873d0b56002c00889af201210d4009887f106e46d44658abd0dc60f9cad9838f0db225e2013c0150a1a532c00c83850d9a55d416480350ef2002c00187ad004a274c2a485ab2212004c62a8ff910ce14641c7839123061b8c285881d079619ea012c00b0051005601a850d00160054a658019004a009c3a38029802226bc4218acc804f279c012c73b004a1434a65801900161cf44d788431595005600a8951006a16ac00480270e7624c452b838f073d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34779 : (runProg 6 (evenMask 217) (s34779,get4 s34779 0) p34779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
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
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h58 h64 h78 h79 h87 h96 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s34779 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z5081,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,(R Z6098 u64 64),Z1816,Z1816⟩,⟨Z2492,(R Z7396 u64 64),Z2492,Z2492⟩⟩,⟨⟨(R u1 Z186 1),Z3741,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1167 87),(R (R Z5379 u106 106) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨Z2704,(R Z7617 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5684 u124 124),Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2880 u64 64),(R Z7758 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4978 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1543 78),Z5802,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2342,Z6940,Z2342,Z2342⟩,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5148 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6158,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z253 u14 14),Z3826,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5412 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2014,Z6414,Z2014,Z2014⟩,⟨(R u117 Z2739 117),(R Z7651 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z529,(R (R Z4906 u15 15) u79 79),Z529,Z529⟩,⟨Z1393,(R Z5722 u124 124),Z1393,Z1393⟩,⟨Z2219,(R Z6670 u64 64),Z2219,Z2219⟩,⟨Z2911,(R Z7799 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5006 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1608 32),Z5845,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2401,(R Z7030 u64 64),Z2401,Z2401⟩,Z3298⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5190 u124 124),Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z6226,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2634 u49 49) u59 59),Z7476,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z5526,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,(R Z6478 u46 46),Z2038,Z2038⟩,⟨(R u53 Z2761 53),(R Z7683 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4940 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5744 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,⟨(R u58 (R u57 Z2951 57) 58),(R Z7837 u46 46),(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨Z864,(R (R Z5022 u15 15) u79 79),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,Z7134,Z2433,Z2433⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,Z5357,Z1122,Z1122⟩,⟨Z1952,(R Z6290 u64 64),Z1952,Z1952⟩,⟨Z2671,Z7512,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z373 68),(R Z4475 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5659,Z1328,Z1328⟩,⟨Z2067,Z6546,Z2067,Z2067⟩,⟨(R u53 Z2809 53),(R Z7722 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4960 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,(R Z5772 u106 106),Z1500,Z1500⟩,⟨Z2267,Z6837,Z2267,Z2267⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z938 u23 23),(R (R Z5041 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1762 u106 106),Z6034,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2472,(R Z7247 u64 64),Z2472,Z2472⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),Z5113,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2496,Z7421,Z2496,Z2496⟩⟩,⟨⟨(R u65 Z208 65),Z3758,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1175 87),Z5391,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨Z2715,(R (R Z7629 u46 46) u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z461 u14 14),Z4604,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1377,Z5694,Z1377,Z1377⟩,⟨(R u58 Z2152 58),Z6622,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R Z2885 u64 64),(R Z7763 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4994 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1548 u96 96),(R Z5808 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2347,Z6964,Z2347,Z2347⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z6174,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u58 Z2574 58),(R Z7449 u46 46),(R u58 Z2574 58),(R u58 Z2574 58)⟩⟩,⟨⟨(R u78 Z268 78),Z3830,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1212 87),(R Z5451 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2021,Z6430,Z2021,Z2021⟩,⟨(R u117 Z2744 117),Z7662,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z543,(R (R (R Z4911 u15 15) u79 79) u106 106),Z543,Z543⟩,⟨Z1398,Z5728,Z1398,Z1398⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z7806,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5010 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1614 32),Z5855,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2406,(R Z7036 u64 64),Z2406,Z2406⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z5319,Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6242,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2649,Z7480,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3884,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5544 u106 106),Z1288,Z1288⟩,⟨Z2047,Z6494,Z2047,Z2047⟩,⟨(R u117 Z2782 117),Z7691,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4945 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5754 u106 106),Z1447,Z1447⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨(R u58 (R u57 Z2955 57) 58),(R Z7842 u64 64),(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨Z888,(R (R (R Z5026 u15 15) u79 79) u124 124),Z888,Z888⟩,⟨Z1706,Z5990,Z1706,Z1706⟩,⟨Z2441,Z7160,Z2441,Z2441⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z5366,Z1126,Z1126⟩,⟨Z1961,Z6306,Z1961,Z1961⟩,⟨Z2677,Z7554,Z2677,Z2677⟩⟩,⟨⟨Z384,Z4491,Z384,Z384⟩,⟨(R Z1338 u122 122),(R Z5664 u106 106),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2072,Z6562,Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4964 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,(R Z5777 u106 106),Z1505,Z1505⟩,⟨(R (R Z2291 u106 106) u124 124),Z6871,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3199⟩,⟨⟨(R u87 Z948 87),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7282 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2500,Z7429,Z2500,Z2500⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1179 87),Z5401,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1995,Z6382,Z1995,Z1995⟩,⟨(R u53 Z2721 53),Z7638,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4656,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1384,(R Z5702 u124 124),Z1384,Z1384⟩,⟨Z2196,(R Z6638 u46 46),Z2196,Z2196⟩,⟨Z2903,(R Z7768 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4998 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1560 32),Z5822,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2382,(R Z7000 u64 64),Z2382,Z2382⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5162 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,⟨Z2599,(R Z7457 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1224,(R (R Z5470 u106 106) u124 124),Z1224,Z1224⟩,⟨Z2026,(R Z6446 u64 64),Z2026,Z2026⟩,⟨(R u117 Z2749 117),(R Z7674 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4915 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1405 32),Z5732,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,(R (R Z6698 u46 46) u64 64),Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z7821,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1623 32),Z5864,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2413,(R Z7067 u64 64),Z2413,Z2413⟩,Z3318⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,Z5328,Z1114,Z1114⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨Z2661,(R (R Z7485 u46 46) u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z5550 u106 106),Z1305,Z1305⟩,⟨Z2055,Z6510,Z2055,Z2055⟩,⟨(R u117 Z2786 117),Z7699,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u61 61),(R (R Z5758 u106 106) u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2253,Z6781,Z2253,Z2253⟩,⟨(R u121 Z3038 121),(R Z7848 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z908,(R (R Z5032 u15 15) u79 79),Z908,Z908⟩,⟨Z1734,Z6006,Z1734,Z1734⟩,⟨(R Z2450 u79 79),(R Z7171 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1157 87),(R Z5370 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1965,Z6322,Z1965,Z1965⟩,⟨Z2681,Z7567,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),(R Z4556 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5668 u106 106),Z1346,Z1346⟩,⟨Z2078,Z6574,Z2078,Z2078⟩,⟨(R u117 Z2843 117),(R Z7740 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1515 32),(R (R Z5783 u106 106) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2295,(R (R Z6880 u46 46) u64 64),Z2295,Z2295⟩,(R Z3206 u122 122)⟩,⟨⟨Z958,(R (R (R Z5054 u15 15) u79 79) u124 124),Z958,Z958⟩,⟨Z1790,Z6066,Z1790,Z1790⟩,⟨Z2484,(R Z7292 u64 64),Z2484,Z2484⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z5139,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6142,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2504,Z7438,Z2504,Z2504⟩⟩,⟨⟨Z244,Z3801,Z244,Z244⟩,⟨(R u32 Z1193 32),Z5406,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2008,(R Z6398 u64 64),Z2008,Z2008⟩,⟨(R u53 Z2735 53),Z7646,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4683 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1389,(R Z5712 u106 106),Z1389,Z1389⟩,⟨(R (R Z2212 u41 41) u59 59),Z6654,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z2907,(R Z7787 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1594 87),Z5838,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u78 Z2389 78),(R Z7021 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3261⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z5171,Z1087,Z1087⟩,⟨(R u53 Z1888 53),Z6210,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2609,(R Z7467 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u87 Z317 87),Z3874,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1270 121),(R Z5496 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨(R u53 Z2754 53),(R Z7678 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4919 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1422,Z5739,Z1422,Z1422⟩,⟨Z2235,(R Z6708 u64 64),Z2235,Z2235⟩,⟨(R u58 (R u57 Z2947 57) 58),(R Z7831 u64 64),(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2428,(R Z7106 u64 64),Z2428,Z2428⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3677,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨Z1943,Z6274,Z1943,Z1943⟩,⟨Z2666,Z7502,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4115 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R Z5653 u106 106),Z1317,Z1317⟩,⟨Z2061,(R Z6530 u64 64),Z2061,Z2061⟩,⟨Z2805,(R Z7717 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z595,(R (R Z4954 u15 15) u79 79),Z595,Z595⟩,⟨Z1495,(R Z5764 u106 106),Z1495,Z1495⟩,⟨Z2258,Z6823,Z2258,Z2258⟩,⟨Z3072,(R Z7852 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z915,(R (R Z5036 u15 15) u79 79),Z915,Z915⟩,⟨Z1744,Z6022,Z1744,Z1744⟩,⟨Z2454,(R Z7201 u64 64),Z2454,Z2454⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3733,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1162 87),(R Z5375 u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1969,Z6338,Z1969,Z1969⟩,⟨Z2692,(R Z7584 u46 46),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z422 65),(R Z4567 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z5677 u124 124),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z2082,Z6594,Z2082,Z2082⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7754,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4974 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1533,Z5794,Z1533,Z1533⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6904,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3211⟩,⟨⟨(R u4 Z973 4),Z5076,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z6082,Z1808,Z1808⟩,⟨Z2488,(R Z7382 u64 64),Z2488,Z2488⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z5085 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z6100 u64 64),Z1817,Z1817⟩,⟨Z2493,(R Z7397 u64 64),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z202 65),Z3750,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1169 87),(R Z5380 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1974,Z6354,Z1974,Z1974⟩,⟨Z2705,Z7620,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z431 65),Z4599,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,Z5687,Z1374,Z1374⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2881 u64 64),(R Z7759 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4991 u15 15) u79 79),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1544,Z5803,Z1544,Z1544⟩,⟨Z2344,Z6943,Z2344,Z2344⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R Z5149 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3827,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1205 u23 23),(R Z5416 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2016,Z6418,Z2016,Z2016⟩,⟨(R u117 Z2740 117),Z7654,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z535,(R (R Z4907 u15 15) u79 79),Z535,Z535⟩,⟨Z1394,Z5723,Z1394,Z1394⟩,⟨Z2220,(R Z6672 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z7801,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5007 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1609 32),Z5852,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2402,(R Z7031 u46 46),Z2402,Z2402⟩,Z3304⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1100,Z5313,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z6230 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2635 u49 49) u59 59),Z7477,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5529 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2040,Z6486,Z2040,Z2040⟩,⟨(R u53 Z2763 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4941 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1444 u124 124),Z5745,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2240,(R Z6730 u64 64),Z2240,Z2240⟩,⟨(R u58 (R u57 Z2952 57) 58),(R Z7838 u46 46),(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨Z882,(R (R Z5023 u15 15) u79 79),Z882,Z882⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,(R Z7136 u64 64),Z2435,Z2435⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,Z5359,Z1123,Z1123⟩,⟨Z1954,Z6294,Z1954,Z1954⟩,⟨Z2672,(R Z7518 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z377 68),Z4480,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z5660 u124 124),Z1331,Z1331⟩,⟨Z2068,Z6550,Z2068,Z2068⟩,⟨(R u53 Z2817 53),Z7724,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4961 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1501 32),(R Z5774 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2268,(R Z6838 u64 64),Z2268,Z2268⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z940 u23 23),(R (R Z5042 u15 15) u79 79),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1763 u106 106),Z6038,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7256 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z5127,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2497,(R Z7422 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z212 65),Z3759,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1176 87),(R Z5394 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1982,Z6370,Z1982,Z1982⟩,⟨(R Z2716 u124 124),(R Z7631 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4608,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1378,(R Z5695 u124 124),Z1378,Z1378⟩,⟨(R (R Z2158 u41 41) u46 46),(R Z6626 u64 64),(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨Z2897,(R Z7764 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4995 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z5811 u124 124),Z1553,Z1553⟩,⟨Z2376,(R Z6970 u64 64),Z2376,Z2376⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R Z5155 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z6178,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u58 Z2575 58),Z7450,(R u58 Z2575 58),(R u58 Z2575 58)⟩⟩,⟨⟨(R u78 Z269 78),Z3831,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1215 87),(R Z5461 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2023,(R Z6434 u46 46),Z2023,Z2023⟩,⟨(R u117 Z2745 117),(R Z7666 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4912 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1399 32),(R Z5729 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2225,(R Z6686 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2939 121),(R Z7807 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5011 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1617 32),(R Z5857 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2407,Z7038,Z2407,Z2407⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,Z5320,Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z6246,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,(R Z7482 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3885,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R Z5545 u106 106),Z1299,Z1299⟩,⟨Z2050,Z6498,Z2050,Z2050⟩,⟨(R u117 Z2783 117),(R Z7693 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4946 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,(R Z5755 u106 106),Z1450,Z1450⟩,⟨Z2245,Z6743,Z2245,Z2245⟩,⟨(R u58 (R u57 Z2956 57) 58),(R Z7843 u46 46),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨Z895,(R (R Z5028 u15 15) u79 79),Z895,Z895⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2444,(R Z7162 u64 64),Z2444,Z2444⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3718,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,Z5367,Z1127,Z1127⟩,⟨Z1962,Z6310,Z1962,Z1962⟩,⟨Z2678,(R (R Z7563 u46 46) u64 64),Z2678,Z2678⟩⟩,⟨⟨Z387,(R Z4501 u124 124),Z387,Z387⟩,⟨(R Z1339 u122 122),(R Z5665 u106 106),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2073,(R Z6566 u64 64),Z2073,Z2073⟩,⟨(R u117 Z2834 117),(R Z7731 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4965 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1509,(R Z5778 u106 106),Z1509,Z1509⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6873 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3200⟩,⟨⟨(R u87 Z950 87),(R (R Z5050 u15 15) u79 79),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1787,Z6054,Z1787,Z1787⟩,⟨Z2481,(R Z7286 u64 64),Z2481,Z2481⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z5131,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6130,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2501,(R Z7430 u46 46),Z2501,Z2501⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1180 87),Z5403,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1998,(R Z6386 u46 46),Z1998,Z1998⟩,⟨(R u53 Z2724 53),(R Z7639 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4674,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1386,(R Z5708 u106 106),Z1386,Z1386⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,⟨Z2904,(R Z7783 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1566,Z5824,Z1566,Z1566⟩,⟨(R u78 Z2383 78),(R Z7008 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3258⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z5163,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z6194,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2602,Z7458,Z2602,Z2602⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3866,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),(R Z5478 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2027,Z6450,Z2027,Z2027⟩,⟨(R u117 Z2750 117),Z7675,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4916 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1407 32),Z5736,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2232,(R (R Z6700 u46 46) u64 64),Z2232,Z2232⟩,⟨(R u121 Z2943 121),(R Z7822 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z811,(R (R (R Z5015 u15 15) u79 79) u106 106),Z811,Z811⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5866 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2415,Z7071,Z2415,Z2415⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,Z5329,Z1115,Z1115⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨Z2662,(R Z7487 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u58 Z1307 58),(R Z5556 u124 124),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2056,Z6514,Z2056,Z2056⟩,⟨(R u117 Z2787 117),(R Z7701 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4950 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,(R Z5761 u106 106),Z1474,Z1474⟩,⟨Z2254,Z6787,Z2254,Z2254⟩,⟨(R u121 Z3039 121),(R Z7849 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z911,(R (R (R Z5033 u15 15) u79 79) u124 124),Z911,Z911⟩,⟨Z1735,Z6010,Z1735,Z1735⟩,⟨(R Z2451 u79 79),(R Z7172 u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1158 87),Z5371,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1966,Z6326,Z1966,Z1966⟩,⟨Z2683,Z7572,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),(R Z4563 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R (R Z5669 u106 106) u124 124),Z1347,Z1347⟩,⟨Z2079,Z6578,Z2079,Z2079⟩,⟨(R u117 Z2844 117),Z7745,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4970 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1525 u14 14),(R (R Z5787 u106 106) u124 124),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z6882 u64 64),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u87 Z961 87),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨Z2485,(R Z7306 u64 64),Z2485,Z2485⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z5142,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z6146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2505,Z7439,Z2505,Z2505⟩⟩,⟨⟨(R Z249 u14 14),Z3803,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),Z5407,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2010,Z6402,Z2010,Z2010⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z7647,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4684 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1390,Z5717,Z1390,Z1390⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6658 u46 46),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z2908,(R Z7791 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5003 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1597 87),Z5839,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u78 Z2390 78),(R Z7023 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5176,Z1088,Z1088⟩,⟨(R u53 Z1891 53),Z6214,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2610 u122 122),Z7472,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u87 Z323 87),Z3875,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1271 121),Z5499,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2032,Z6466,Z2032,Z2032⟩,⟨(R u53 Z2755 53),Z7679,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4920 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1423,(R Z5740 u124 124),Z1423,Z1423⟩,⟨Z2236,(R Z6710 u64 64),Z2236,Z2236⟩,⟨(R u58 (R u57 Z2948 57) 58),(R Z7832 u64 64),(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7112,Z2429,Z2429⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3683,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,Z5352,Z1119,Z1119⟩,⟨(R Z1945 u46 46),(R Z6278 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2667,Z7506,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4116 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z5655,Z1322,Z1322⟩,⟨Z2062,Z6534,Z2062,Z2062⟩,⟨Z2806,Z7718,Z2806,Z2806⟩⟩,⟨⟨Z599,(R (R Z4955 u15 15) u79 79),Z599,Z599⟩,⟨Z1497,(R Z5768 u106 106),Z1497,Z1497⟩,⟨Z2259,(R Z6828 u64 64),Z2259,Z2259⟩,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z916,(R (R Z5038 u15 15) u79 79),Z916,Z916⟩,⟨Z1750,(R Z6026 u64 64),Z1750,Z1750⟩,⟨Z2459,Z7220,Z2459,Z2459⟩,Z3386⟩⟩,⟨⟨⟨Z175,Z3735,Z175,Z175⟩,⟨(R u87 Z1163 87),(R Z5376 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1970,Z6342,Z1970,Z1970⟩,⟨Z2693,Z7586,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),(R Z4568 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z5680,Z1368,Z1368⟩,⟨(R u121 Z2121 121),(R Z6598 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7755 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4975 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1534 78),Z5795,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2321 u41 41) u61 61),Z6910,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z976 4),Z5077,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,(R Z6086 u46 46),Z1813,Z1813⟩,⟨Z2489,Z7383,Z2489,Z2489⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z5086,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨Z2494,(R Z7410 u64 64),Z2494,Z2494⟩⟩,⟨⟨(R u65 Z206 65),Z3754,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1172 87),(R Z5381 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R Z2713 u124 124),(R Z7622 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z436,Z4600,Z436,Z436⟩,⟨Z1375,Z5689,Z1375,Z1375⟩,⟨(R Z2131 u106 106),(R Z6614 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2883 u64 64),Z7760,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1545 78),(R Z5804 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2345,(R Z6945 u64 64),Z2345,Z2345⟩,Z3243⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5150 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1859 68),(R Z6166 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7447,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3828,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1209 87),(R Z5421 u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨(R u117 Z2741 117),(R Z7656 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4909 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1395 32),Z5724,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2221,(R Z6674 u46 46),Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R Z7802 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z758,(R (R Z5008 u15 15) u79 79),Z758,Z758⟩,⟨(R u32 Z1611 32),Z5853,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2403,(R (R Z7033 u46 46) u64 64),Z2403,Z2403⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,Z5316,Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z6234,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R Z7478 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z340 4),Z3882,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5536,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z6490 u64 64),Z2044,Z2044⟩,⟨(R u117 Z2780 117),(R Z7686 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5751 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2241,Z6733,Z2241,Z2241⟩,⟨(R u58 (R u57 Z2953 57) 58),(R (R Z7839 u46 46) u64 64),(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨Z885,(R (R Z5024 u15 15) u79 79),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,(R Z7157 u64 64),Z2438,Z2438⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R Z5360 u124 124),Z1124,Z1124⟩,⟨Z1957,Z6298,Z1957,Z1957⟩,⟨Z2673,Z7520,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z378 68),Z4487,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1336 u122 122),Z5661,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2070,(R Z6554 u46 46),Z2070,Z2070⟩,⟨(R u53 Z2818 53),(R Z7726 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4962 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1502 32),(R Z5775 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6847 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3158⟩,⟨⟨Z941,(R (R Z5043 u15 15) u79 79),Z941,Z941⟩,⟨(R Z1764 u106 106),Z6042,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7277 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z5128 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2498,Z7424,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z213 65),Z3761,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1177 87),Z5397,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,Z6374,Z1984,Z1984⟩,⟨(R Z2717 u124 124),Z7634,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z464,(R Z4612 u124 124),Z464,Z464⟩,⟨Z1379,Z5698,Z1379,Z1379⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨Z2901,(R (R Z7765 u46 46) u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4996 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1554 32),(R Z5815 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2377,(R Z6981 u64 64),Z2377,Z2377⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5157,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2576,(R Z7452 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z274 78),Z3854,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1218 87),(R Z5467 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2024,Z6438,Z2024,Z2024⟩,⟨(R u117 Z2747 117),(R Z7672 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4913 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1401 32),Z5730,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2226,(R Z6690 u46 46),Z2226,Z2226⟩,⟨(R u121 Z2940 121),(R (R Z7814 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1618 32),Z5858,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2409,Z7042,Z2409,Z2409⟩,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z5322,Z1108,Z1108⟩,⟨(R u117 Z1917 117),Z6250,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2659,(R Z7483 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z347 4),Z3886,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,(R (R Z5548 u106 106) u124 124),Z1300,Z1300⟩,⟨Z2052,Z6502,Z2052,Z2052⟩,⟨(R u117 Z2784 117),Z7694,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4947 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z5756 u106 106),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2247,(R Z6747 u64 64),Z2247,Z2247⟩,⟨(R u121 Z3036 121),(R (R Z7845 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z897,(R (R Z5029 u15 15) u79 79),Z897,Z897⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨Z2448,(R Z7166 u64 64),Z2448,Z2448⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z5368,Z1128,Z1128⟩,⟨Z1963,Z6314,Z1963,Z1963⟩,⟨Z2679,(R Z7565 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),(R Z4503 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u122 122),(R Z5666 u106 106),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2076,(R Z6568 u64 64),Z2076,Z2076⟩,⟨(R u117 Z2835 117),(R Z7732 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4967 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1511 32),(R Z5779 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2293 u124 124),(R Z6877 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3204⟩,⟨⟨(R u87 Z954 87),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1788,Z6058,Z1788,Z1788⟩,⟨Z2482,(R (R Z7289 u46 46) u64 64),Z2482,Z2482⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z5134,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z6134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2502,Z7431,Z2502,Z2502⟩⟩,⟨⟨Z225,Z3799,Z225,Z225⟩,⟨(R u87 Z1181 87),Z5404,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2004,Z6390,Z2004,Z2004⟩,⟨(R u53 Z2728 53),Z7641,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4676,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,(R Z5710 u106 106),Z1387,Z1387⟩,⟨Z2207,Z6646,Z2207,Z2207⟩,⟨Z2905,Z7785,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5000 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1590 87),(R Z5825 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u78 Z2384 78),(R Z7015 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3259⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z5164,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z6202,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2607 u122 122),Z7461,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z303 u15 15),Z3868,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5485 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2028,Z6454,Z2028,Z2028⟩,⟨(R u117 Z2751 117),Z7676,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4917 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),Z5737,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2233,Z6702,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z7826 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5869 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2418,(R Z7081 u64 64),Z2418,Z2418⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3672,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R Z5330 u106 106),Z1116,Z1116⟩,⟨Z1937,Z6266,Z1937,Z1937⟩,⟨Z2663,(R Z7488 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,(R Z5574 u124 124),Z1315,Z1315⟩,⟨Z2058,(R Z6518 u46 46),Z2058,Z2058⟩,⟨(R u117 Z2788 117),Z7703,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4951 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R Z5762 u106 106),Z1476,Z1476⟩,⟨Z2255,(R Z6792 u64 64),Z2255,Z2255⟩,⟨(R u121 Z3040 121),(R (R Z7850 u46 46) u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z913,(R (R Z5034 u15 15) u79 79),Z913,Z913⟩,⟨Z1736,(R Z6014 u46 46),Z1736,Z1736⟩,⟨(R Z2452 u79 79),(R Z7187 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1160 87),(R Z5373 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1967,Z6330,Z1967,Z1967⟩,⟨Z2684,Z7576,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),(R Z4564 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R Z5670 u106 106),Z1349,Z1349⟩,⟨Z2080,Z6582,Z2080,Z2080⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7747 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4972 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1531,Z5789,Z1531,Z1531⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z6883 u64 64),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3208⟩,⟨⟨Z967,(R (R Z5056 u15 15) u79 79),Z967,Z967⟩,⟨Z1802,Z6074,Z1802,Z1802⟩,⟨Z2486,(R Z7342 u64 64),Z2486,Z2486⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z5143,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z6150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2506,(R Z7440 u46 46),Z2506,Z2506⟩⟩,⟨⟨(R Z250 u14 14),Z3806,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),Z5408,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2012,Z6406,Z2012,Z2012⟩,⟨(R u117 Z2737 117),(R Z7648 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z4696,Z517,Z517⟩,⟨Z1391,Z5718,Z1391,Z1391⟩,⟨Z2216,Z6662,Z2216,Z2216⟩,⟨Z2909,(R (R Z7793 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5004 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5840 u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u78 Z2394 78),Z7024,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3292⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z5177,Z1090,Z1090⟩,⟨(R u117 Z1900 117),(R Z6218 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2611 u122 122),(R Z7473 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z329 u79 79),Z3877,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),(R Z5500 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z6470,Z2033,Z2033⟩,⟨(R u53 Z2756 53),(R Z7681 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4937 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1441 u96 96),Z5741,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2237,Z6716,Z2237,Z2237⟩,⟨(R u58 (R u57 Z2949 57) 58),(R Z7833 u46 46),(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,(R Z7117 u64 64),Z2430,Z2430⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1120,(R Z5353 u106 106),Z1120,Z1120⟩,⟨(R Z1948 u46 46),Z6282,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2668,Z7510,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z4175,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,Z5656,Z1325,Z1325⟩,⟨Z2064,Z6538,Z2064,Z2064⟩,⟨(R u53 Z2807 53),(R Z7719 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z618,(R (R (R Z4956 u15 15) u79 79) u106 106),Z618,Z618⟩,⟨Z1498,(R Z5769 u106 106),Z1498,Z1498⟩,⟨Z2264,Z6832,Z2264,Z2264⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z917,(R (R (R Z5039 u15 15) u79 79) u124 124),Z917,Z917⟩,⟨(R Z1760 u106 106),(R Z6028 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2461,Z7232,Z2461,Z2461⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3738,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1164 87),(R Z5377 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1971,(R Z6346 u64 64),Z1971,Z1971⟩,⟨Z2695,(R Z7587 u64 64),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),(R Z4572 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5681,Z1370,Z1370⟩,⟨(R u121 Z2123 121),(R Z6600 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z7756,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1535,Z5800,Z1535,Z1535⟩,⟨Z2325,(R Z6916 u64 64),Z2325,Z2325⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z978 4),(R Z5078 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z6090,Z1814,Z1814⟩,⟨Z2490,(R Z7387 u64 64),Z2490,Z2490⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2495,Z7412,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1174 87),(R Z5387 u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,⟨(R Z2714 u124 124),(R Z7626 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z440,Z4602,Z440,Z440⟩,⟨Z1376,Z5693,Z1376,Z1376⟩,⟨Z2151,Z6618,Z2151,Z2151⟩,⟨(R Z2884 u64 64),(R Z7762 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4993 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1546 78),Z5807,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2346,(R Z6958 u64 64),Z2346,Z2346⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R Z5151 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z6170,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2560,Z7448,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z263 78),Z3829,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1211 87),Z5448,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2020,Z6426,Z2020,Z2020⟩,⟨(R u117 Z2742 117),(R Z7659 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4910 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1396,Z5725,Z1396,Z1396⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z7803,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1612 32),(R Z5854 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2404,(R Z7035 u64 64),Z2404,Z2404⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R Z5317 u106 106),Z1104,Z1104⟩,⟨(R u117 Z1911 117),Z6238,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2648,(R Z7479 u46 46),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z341 4),Z3883,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1282,(R Z5542 u106 106),Z1282,Z1282⟩,⟨Z2046,(R Z6492 u64 64),Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z7687 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4943 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5753 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨(R u58 (R u57 Z2954 57) 58),(R Z7841 u64 64),(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨Z887,(R (R Z5025 u15 15) u79 79),Z887,Z887⟩,⟨(R u65 Z1703 65),Z5986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R Z7159 u46 46),Z2439,Z2439⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3707,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z5361,Z1125,Z1125⟩,⟨Z1959,Z6302,Z1959,Z1959⟩,⟨Z2675,(R Z7530 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z379 68),Z4488,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u122 122),(R Z5663 u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2071,Z6558,Z2071,Z2071⟩,⟨(R u53 Z2820 53),(R Z7728 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1504 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2290 u106 106),(R Z6868 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5044 u15 15) u79 79) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R (R Z2478 u46 46) u64 64),Z7280,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z5129,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2499,Z7428,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z214 65),Z3762,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1178 87),Z5399,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,Z6378,Z1986,Z1986⟩,⟨(R Z2718 u124 124),Z7637,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4652,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1381,(R Z5699 u124 124),Z1381,Z1381⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,⟨Z2902,(R Z7767 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4997 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1557 32),Z5821,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2378 78),(R Z6991 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5158,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1865,Z6186,Z1865,Z1865⟩,⟨(R u58 Z2580 58),Z7455,(R u58 Z2580 58),(R u58 Z2580 58)⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨Z1221,(R Z5468 u106 106),Z1221,Z1221⟩,⟨Z2025,Z6442,Z2025,Z2025⟩,⟨(R u117 Z2748 117),Z7673,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z546,(R (R Z4914 u15 15) u79 79),Z546,Z546⟩,⟨Z1403,Z5731,Z1403,Z1403⟩,⟨Z2228,(R Z6694 u46 46),Z2228,Z2228⟩,⟨(R u121 Z2941 121),(R Z7819 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1620 32),(R Z5860 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2412,(R Z7052 u64 64),Z2412,Z2412⟩,(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,Z5326,Z1113,Z1113⟩,⟨Z1919,Z6254,Z1919,Z1919⟩,⟨Z2660,(R Z7484 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4059 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z5549 u106 106),Z1302,Z1302⟩,⟨Z2053,Z6506,Z2053,Z2053⟩,⟨(R u117 Z2785 117),(R Z7696 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4948 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z5757 u106 106),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2248,(R Z6763 u64 64),Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R Z7847 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z901,(R (R Z5030 u15 15) u79 79),Z901,Z901⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨(R Z2449 u79 79),(R (R Z7169 u46 46) u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1156 87),Z5369,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1964,Z6318,Z1964,Z1964⟩,⟨Z2680,(R Z7566 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5667 u106 106),Z1341,Z1341⟩,⟨Z2077,Z6570,Z2077,Z2077⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7735,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4968 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1513 32),(R (R Z5780 u106 106) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6878 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u87 Z956 87),(R (R Z5053 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1789,Z6062,Z1789,Z1789⟩,⟨Z2483,(R Z7291 u64 64),Z2483,Z2483⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R Z5135 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z6138,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2503,(R Z7433 u64 64),Z2503,Z2503⟩⟩,⟨⟨Z228,Z3800,Z228,Z228⟩,⟨Z1182,(R Z5405 u124 124),Z1182,Z1182⟩,⟨Z2007,Z6394,Z2007,Z2007⟩,⟨(R u53 Z2729 53),(R Z7642 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z4680,Z493,Z493⟩,⟨Z1388,(R Z5711 u106 106),Z1388,Z1388⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6650 u64 64),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z2906,(R Z7786 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5001 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1592,(R Z5836 u124 124),Z1592,Z1592⟩,⟨Z2388,(R Z7018 u46 46),Z2388,Z2388⟩,Z3260⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2608 u122 122),Z7466,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3873,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),Z5494,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2029,Z6458,Z2029,Z2029⟩,⟨(R u117 Z2752 117),(R Z7677 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1418,Z5738,Z1418,Z1418⟩,⟨Z2234,(R Z6706 u64 64),Z2234,Z2234⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7829 u46 46) u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5954,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2426 u15 15),Z7087,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,Z5334,Z1117,Z1117⟩,⟨Z1940,Z6270,Z1940,Z1940⟩,⟨Z2665,Z7501,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5575,Z1316,Z1316⟩,⟨Z2059,Z6526,Z2059,Z2059⟩,⟨(R u117 Z2789 117),(R Z7708 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4952 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R Z5763 u106 106),Z1485,Z1485⟩,⟨Z2256,(R Z6805 u64 64),Z2256,Z2256⟩,⟨(R u121 Z3041 121),(R (R Z7851 u46 46) u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z914,(R (R Z5035 u15 15) u79 79),Z914,Z914⟩,⟨Z1738,Z6018,Z1738,Z1738⟩,⟨(R Z2453 u79 79),Z7191,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3732,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1161 87),(R Z5374 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1968,(R Z6334 u46 46),Z1968,Z1968⟩,⟨Z2690,(R Z7577 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z421 65),(R Z4565 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5675,Z1358,Z1358⟩,⟨Z2081,Z6590,Z2081,Z2081⟩,⟨(R u117 Z2846 117),(R Z7753 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4973 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1532 78),(R Z5793 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6900 u64 64),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R Z3209 u122 122)⟩,⟨⟨Z970,Z5074,Z970,Z970⟩,⟨Z1805,Z6078,Z1805,Z1805⟩,⟨Z2487,(R Z7361 u64 64),Z2487,Z2487⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5145 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z6154 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7441,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3823,Z251,Z251⟩,⟨(R u32 Z1200 32),(R Z5409 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,Z6410,Z2013,Z2013⟩,⟨(R u117 Z2738 117),Z7649,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,(R (R Z4905 u15 15) u79 79),Z523,Z523⟩,⟨Z1392,Z5720,Z1392,Z1392⟩,⟨Z2217,Z6666,Z2217,Z2217⟩,⟨Z2910,Z7797,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5005 u15 15) u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1607 32),Z5843,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2395 u106 106),(R Z7026 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3293⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5184 u124 124),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z6222,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,(R Z7475 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5507 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z6474,Z2036,Z2036⟩,⟨(R u53 Z2757 53),(R Z7682 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4938 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5743,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2238,Z6719,Z2238,Z2238⟩,⟨(R u58 (R u57 Z2950 57) 58),(R Z7836 u64 64),(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨Z859,(R (R Z5021 u15 15) u79 79),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R Z7127 u64 64),Z2432,Z2432⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3690,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z5356,Z1121,Z1121⟩,⟨Z1951,Z6286,Z1951,Z1951⟩,⟨Z2670,(R Z7511 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z372 68),(R Z4275 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5657,Z1326,Z1326⟩,⟨Z2066,Z6542,Z2066,Z2066⟩,⟨(R u53 Z2808 53),Z7720,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z619,(R (R Z4957 u15 15) u79 79),Z619,Z619⟩,⟨Z1499,(R Z5770 u106 106),Z1499,Z1499⟩,⟨Z2266,(R Z6835 u46 46),Z2266,Z2266⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z932,(R (R Z5040 u15 15) u79 79),Z932,Z932⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2463,(R Z7237 u64 64),Z2463,Z2463⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3739,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1165 87),(R Z5378 u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1972,(R Z6348 u64 64),Z1972,Z1972⟩,⟨Z2698,(R Z7596 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4580 u106 106) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5683,Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z7757,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4977 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z5801,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2334,Z6934,Z2334,Z2334⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u4 Z980 4),Z5080,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨Z2491,(R (R Z7394 u46 46) u64 64),Z2491,Z2491⟩,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34779 ok34779)
