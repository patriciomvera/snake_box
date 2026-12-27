import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25955 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 9298185932829023305780) (lf 2751782949) (lf 2751782949)) (node (lf 598087) (lf 6494001588452941152268) (lf 598087) (lf 598087)) (node (lf 7449731119) (lf 1153025970023153712) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646761) (lf 12080701492) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 138553498501216) (lf 97318524510351) (lf 97318524510351)) (node (lf 14967054487) (lf 855762000700489742) (lf 14967054487) (lf 14967054487)) (lf 13872496543862660726840)) (node (node (lf 10403111059) (lf 138547525812302) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925874) (lf 1022405085873045518) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690051161) (lf 6789122477532624715798) (lf 53332690051161) (lf 53332690051161)) (lf 141304291885304)) (node (node (lf 52231030448159) (lf 136350985551916) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150620029082) (lf 1044959919126413348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 1153012774809681952) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 9298140897932261146678) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 720654007852498958) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 1153040264211398712) (lf 811059) (lf 811059))) (node (node (lf 13624369291) (lf 12483354682) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777865) (lf 1044917583901540372) (lf 1777865) (lf 1777865)) (lf 9445854497302812360888)) (node (node (lf 819738705199775878) (lf 12214255646) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 124807186710548) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958062240) (lf 1153018271696814102) (lf 123709958062240) (lf 123709958062240)) (lf 3326217)) (node (node (lf 10625756950164884619280) (lf 1035922479812231212) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685058221) (lf 140754334122032) (lf 12685058221) (lf 12685058221)) (node (lf 892971) (lf 855771896305139744) (lf 892971) (lf 892971)) (lf 3506491))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 1026922976333381690) (lf 12550758563) (lf 12550758563)) (node (lf 129756131049668) (lf 6493947546356924235790) (lf 129756131049668) (lf 129756131049668)) (node (lf 8389566565) (lf 999903577189875774) (lf 8389566565) (lf 8389566565))) (node (node (lf 43433863667727) (lf 15033171975) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318457376912) (lf 1008926169741606990) (lf 97318457376912) (lf 97318457376912)) (node (lf 104576584825608357357895706) (lf 1044926379994693652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020088513050675347548)) (node (node (lf 14563942553) (lf 981896874993221662) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 1022405086678351898) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304280612) (lf 1153040261929697302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 139649654702126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 140750105632828) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859787) (lf 1153018272636338212) (lf 1859787) (lf 1859787)) (lf 3293511))) (node (node (node (lf 598041) (lf 1105950) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 15301640270) (lf 130304007577741) (lf 130304007577741)) (node (lf 7584096333) (lf 8191093037137563779086) (lf 7584096333) (lf 7584096333)) (lf 8523800631)) (node (node (lf 3288473613) (lf 112159112151116) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1026943867859796064) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 140750239547412) (lf 53332690034719) (lf 53332690034719)) (lf 115457101795695841518534718)) (node (node (lf 12684845197) (lf 1117018059967332382) (lf 12684845197) (lf 12684845197)) (node (lf 1116994424494424216) (lf 1022421579755667488) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135805726957799) (lf 8191183115727181119514) (lf 135805726957799) (lf 135805726957799)) (lf 3178789)) (node (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931139) (lf 140753059471464) (lf 13758931139) (lf 13758931139)) (node (lf 16980484325) (lf 1153024869840420902) (lf 16980484325) (lf 16980484325)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 12214452278) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 7231916387398939181068) (lf 5973286981) (lf 5973286981)) (node (lf 7584210993) (lf 8191327243009885143088) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812045835) (lf 981883683873701940) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 136354743648356) (lf 105015240155279) (lf 105015240155279)) (node (lf 16577716375) (lf 1153030365788028942) (lf 16577716375) (lf 16577716375)) (lf 136905775456473)) (node (node (lf 1243006692703223812) (lf 125351842578439) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 1022425976594284558) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 8191075027137100775446) (lf 53332690018337) (lf 53332690018337)) (lf 141304157634784)) (node (node (lf 34636696870927) (lf 8265060173910305767468) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 1022425978204897318) (lf 1548349) (lf 1548349)) (node (lf 128108608659657) (lf 7231916398394055458848) (lf 128108608659657) (lf 128108608659657)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 123157785346106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 140747017977870) (lf 14698520779) (lf 14698520779)) (node (lf 2056437) (lf 1153043562746331192) (lf 2056437) (lf 2056437))) (node (node (lf 9887797105876965343236) (lf 1116994970222804999) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 1035940071326990412) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950553) (lf 1044919782924828692) (lf 16711950553) (lf 16711950553)) (lf 9445854496202495295672)) (node (node (lf 3825410071) (lf 1008908577555300382) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669463) (lf 138004279394324) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589619360) (lf 1153022669743390742) (lf 140752589619360) (lf 140752589619360)) (lf 3260685)) (node (node (lf 123156108083344) (lf 100067235512366) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 1044959920468590648) (lf 1564735) (lf 1564735)) (node (lf 811051) (lf 8191246169420499304480) (lf 811051) (lf 811051)) (lf 3309885))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1144016568390123578) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756131000460) (lf 8559982882616152113166) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712114405) (lf 1153049060707205182) (lf 16712114405) (lf 16712114405))) (node (node (lf 81605370723245044590043142) (lf 15436144742) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959857203) (lf 1135030259721961550) (lf 3959857203) (lf 3959857203)) (node (lf 137453853434010) (lf 999895880608120852) (lf 137453853434010) (lf 137453853434010)) (lf 114852565098911132447113276)) (node (node (lf 50031738707987) (lf 123151745400862) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 1022418280818081818) (lf 66524279136281) (lf 66524279136281)) (node (lf 128108474179749) (lf 1153043560464629782) (lf 128108474179749) (lf 128108474179749)) (lf 3227927)) (node (node (lf 125905692565667) (lf 95665028448302) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196298414) (lf 140754334236734) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1663147) (lf 1153022670682914852) (lf 1663147) (lf 1663147)) (lf 3178833))) (node (node (node (lf 1253511) (lf 9060614174) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 16912449614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644405983100600336) (lf 1153012773601722382) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 16712130743)) (node (node (lf 401425) (lf 1035940073407561804) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 1022399588180606988) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364451407) (lf 17180622868) (lf 69825364451407) (lf 69825364451407)) (lf 141304358887647)) (node (node (lf 103364831690892) (lf 95669054717996) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178124558541550665770) (lf 1022439171941974048) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135805189808295) (lf 8191210137324945391642) (lf 135805189808295) (lf 135805189808295)) (lf 3326245)) (node (node (lf 88859811120685952419553286) (lf 138550545711156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15369576645) (lf 792710503452540940) (lf 15369576645) (lf 15369576645)) (node (lf 16980484269) (lf 1044926379995136038) (lf 16980484269) (lf 16980484269)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3178857) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 12214730806) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 8560117989505461846028) (lf 7047159881) (lf 7047159881)) (node (lf 958563) (lf 1153043562209460272) (lf 958563) (lf 958563))) (node (node (lf 9597722763) (lf 1135006071204577332) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 136354877866086) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254830153878) (lf 8560289127390813863950) (lf 135254830153878) (lf 135254830153878)) (lf 136905641238745)) (node (node (lf 1237015) (lf 138547525812336) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 124804636262420) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321697) (lf 1153011674626949142) (lf 6510321697) (lf 6510321697)) (lf 3416479)) (node (node (lf 52228882882575) (lf 1008900880974069804) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 1022418282294476848) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117020816129425576) (lf 1153018272367902752) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211577))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 136351925076026) (lf 3959808043) (lf 3959808043)) (node (lf 981896882577490058) (lf 6493929531958414721038) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 1153029269363392572) (lf 2023603) (lf 2023603))) (node (node (lf 11610988683) (lf 13691314252) (lf 11610988683) (lf 11610988683)) (node (lf 91882494582086001678942224) (lf 1144026463994495052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272217) (lf 828750296124751892) (lf 15101272217) (lf 15101272217)) (lf 1007675)) (node (node (lf 5972893717) (lf 15033171998) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 1022405086409916438) (lf 105015642742935) (lf 105015642742935)) (node (lf 811043) (lf 8191210135125922136086) (lf 811043) (lf 811043)) (lf 3211535)) (node (node (lf 11476967587) (lf 11677581358) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 891816086956720188) (lf 34638576082975) (lf 34638576082975)) (node (lf 1941731) (lf 8191327234213792120864) (lf 1941731) (lf 1941731)) (lf 3195205))) (node (node (node (lf 204807) (lf 3359103) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 125358016593996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 6789122473134578204686) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549813) (lf 1153049061244076102) (lf 16980549813) (lf 16980549813))) (node (node (lf 95667176464518) (lf 16643981319) (lf 95667176464518) (lf 95667176464518)) (node (lf 12148170915) (lf 138546787516494) (lf 12148170915) (lf 12148170915)) (node (lf 68725987057755) (lf 101161244229652) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975676)) (node (node (lf 12550627475) (lf 1008926169741606942) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 124804905271322) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 7010483408616565243930) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195163)) (node (node (lf 125906229469349) (lf 819754093462863924) (lf 125906229469349) (lf 125906229469349)) (node (lf 4765294659) (lf 1044959921408114758) (lf 4765294659) (lf 4765294659)) (node (lf 8389533805) (lf 1153049058962374692) (lf 8389533805) (lf 8389533805)) (lf 3293521))) (node (node (node (lf 1253509) (lf 94565516541959) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 126458467762266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443449541) (lf 8191147080333092323342) (lf 16443449541) (lf 16443449541)) (lf 2023655)) (node (node (lf 10805715085) (lf 119855827861582) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1022421578413490188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12913153249393756454942) (lf 5903651740395191353366) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 9445881521099734106334)) (node (node (lf 18144022454287) (lf 102266124582956) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 140754333990944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870067985174806694) (lf 6493992592248802672672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260711)) (node (node (lf 127005875298467) (lf 8265060178308352278580) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027628456416746422278) (lf 8559964867118130970636) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584211047) (lf 1153049059096592422) (lf 7584211047) (lf 7584211047)) (lf 3277149)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 9150503894947532996662) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1153025967607234572) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1153024871048380472) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 100064618463286) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 16912449648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1549291054346862616) (lf 720658405899026452) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 141303956185273)) (node (node (lf 10256524826167014998022) (lf 11677319198) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93696104730988573316399126) (lf 124805710135316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123710025179297) (lf 1153012774138593302) (lf 123710025179297) (lf 123710025179297)) (lf 3211529)) (node (node (lf 1297054836638023696) (lf 1135001672419491884) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 103916399665325) (lf 1130531061630828592) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117020815994978472) (lf 8560118000500578123808) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 8265060181606887161914) (lf 11611234443) (lf 11611234443)) (node (lf 6241755149) (lf 8191029986742780477454) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 140750105575484) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 14630469639) (lf 13758505101) (lf 13758505101)) (node (lf 97318524526737) (lf 9298167931624653324364) (lf 97318524526737) (lf 97318524526737)) (node (lf 52233044189211) (lf 1044923081459761172) (lf 52233044189211) (lf 52233044189211)) (lf 2056379)) (node (node (lf 10805780631) (lf 16643981342) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 1022420479572934678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859747) (lf 8560181045397803286550) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 126455514972206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 124807186972732) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958115) (lf 8560289137286418513952) (lf 1958115) (lf 1958115)) (lf 3162439))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 138552156323916) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583948873) (lf 8191075022739054264334) (lf 7583948873) (lf 7583948873)) (node (lf 8523817079) (lf 1044957166320730204) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731791) (lf 16912449543) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 9298185953719744233562) (lf 12282388627) (lf 12282388627)) (node (lf 1567320846489067596) (lf 972880879511109652) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 14093884496544902529118)) (node (node (lf 14698373275) (lf 1035951066443415582) (lf 14698373275) (lf 14698373275)) (node (lf 1116994424628740264) (lf 1022413883174158368) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1892455) (lf 6789194537325686030362) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 8412526037914533249156) (lf 112162266251316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 17181728860) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 1153018272770555942) (lf 7315693613) (lf 7315693613)) (lf 3227993))) (node (node (node (lf 1384593) (lf 95666571952174) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 139652607492186) (lf 34637904994319) (lf 34637904994319)) (node (lf 16376332484) (lf 8191183109130111352846) (lf 16376332484) (lf 16376332484)) (lf 66527500640313)) (node (node (lf 1204243) (lf 8926396494) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 140754333827084) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114603743) (lf 8559982887014198624278) (lf 17114603743) (lf 17114603743)) (lf 141304359002361)) (node (node (lf 34636831121431) (lf 123156845821996) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648923) (lf 1022420480512458788) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731273498665) (lf 8560027928508030550048) (lf 57731273498665) (lf 57731273498665)) (lf 3522861)) (node (node (lf 8486322021408760414342) (lf 981883680853704756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777987) (lf 6493974566855176880140) (lf 15503777987) (lf 15503777987)) (node (lf 8523735143) (lf 1153022671488221232) (lf 8523735143) (lf 8523735143)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 9371972909123995729972) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 8560036924712169029644) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 882802290162434096) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767374980) (lf 918833288956182580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 139653010145376) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564253847) (lf 8191210130727875624974) (lf 14564253847) (lf 14564253847)) (lf 13872496542763149099064)) (node (node (lf 12013723795) (lf 1008926172358901850) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1022407284896333838) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338141) (lf 7010483406417541988374) (lf 6510338141) (lf 6510338141)) (lf 1157564759124410592)) (node (node (lf 17044242358287) (lf 138550008840236) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 140754334023716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751456828358694338600) (lf 6789194540624220913696) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424565))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 112162668904506) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 792711602964168718) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 1044936275599786040) (lf 679987) (lf 679987))) (node (node (lf 7453250302387237781643) (lf 918836587491065914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 981896874993238092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2040025) (lf 140747554865172) (lf 2040025) (lf 2040025)) (lf 9445854497302812229816)) (node (node (lf 1253401) (lf 918834384642424862) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 124807857881108) (lf 135802505339063) (lf 135802505339063)) (node (lf 1153045214564909216) (lf 7010591492808599076886) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178765)) (node (node (lf 1297089471455625232) (lf 6715425586424339398702) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 846777891659677752) (lf 16980091061) (lf 16980091061)) (node (lf 909411) (lf 8191210140623480274976) (lf 909411) (lf 909411)) (lf 3522875))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 102262098214970) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 6789095451536813932558) (lf 112713499443340) (lf 112713499443340)) (node (lf 8389566517) (lf 1044939574134669374) (lf 8389566517) (lf 8389566517))) (node (node (lf 81604190059559036492267526) (lf 15033491552) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318323159184) (lf 1026940568519524430) (lf 97318323159184) (lf 97318323159184)) (node (lf 104576584816600607743361050) (lf 828759092217905172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050675347516)) (node (node (lf 14564139161) (lf 1008918473160097822) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 1022407285701640218) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 999881586957320214) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326229)) (node (node (lf 88255274414891845003001860) (lf 918829986730311726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 140754334220348) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859755) (lf 6936804524210208047140) (lf 1859755) (lf 1859755)) (lf 3342663))) (node (node (node (lf 598057) (lf 9060335646) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 15435874382) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583932433) (lf 1153011674090078222) (lf 7583932433) (lf 7583932433)) (lf 17114800375)) (node (node (lf 139277) (lf 112159246368844) (lf 139277) (lf 139277)) (node (lf 33538930286629) (lf 1035951067114553440) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825498701903) (lf 1044943972181000212) (lf 69825498701903) (lf 69825498701903)) (lf 141304358953199)) (node (node (lf 12684894349) (lf 1117019159478976542) (lf 12684894349) (lf 12684894349)) (node (lf 1531963) (lf 1022425977802244128) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 8560117997202043240474) (lf 131407277777063) (lf 131407277777063)) (lf 3195173)) (node (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 140754334580840) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 8191210143922015158310) (lf 15906676941) (lf 15906676941)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 119858981978166) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 792710506405560332) (lf 7047028805) (lf 7047028805)) (node (lf 7584161841) (lf 1153040263674527792) (lf 7584161841) (lf 7584161841))) (node (node (lf 2885787659) (lf 1008905281637974068) (lf 2885787659) (lf 2885787659)) (node (lf 131404458762415) (lf 138553766936676) (lf 131404458762415) (lf 131404458762415)) (node (lf 16577519767) (lf 1153040261392826382) (lf 16577519767) (lf 16577519767)) (lf 136905775456441)) (node (node (lf 10182836929063844724740) (lf 125353386180708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 124804099964942) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338081) (lf 8560009908611962896406) (lf 6510338081) (lf 6510338081)) (lf 3162371)) (node (node (lf 52228882915343) (lf 9150503889449974857772) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 124805710577702) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608659625) (lf 792721501521838112) (lf 128108608659625) (lf 128108608659625)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 5682272792713718054926) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 1153049060304551992) (lf 2007267) (lf 2007267))) (node (node (lf 9887797121270128132100) (lf 13690830853) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688721) (lf 112157702864972) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272217) (lf 140747823333396) (lf 15101272217) (lf 15101272217)) (lf 1024123)) (node (node (lf 5972893719) (lf 13690830878) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841255) (lf 17181728788) (lf 105015642841255) (lf 105015642841255)) (node (lf 827491) (lf 8560136009401529499670) (lf 827491) (lf 827491)) (lf 3293453)) (node (node (lf 1335331) (lf 7527091332868290822190) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 1130531062167699512) (lf 34638576148527) (lf 34638576148527)) (node (lf 614443) (lf 8560181050895361425440) (lf 614443) (lf 614443)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 13690847308) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1153006176531857422) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1153049061109858372) (lf 2040053) (lf 2040053))) (node (node (lf 96216999387275) (lf 1089648) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873587) (lf 1144037459110920270) (lf 3959873587) (lf 3959873587)) (node (lf 137453651968154) (lf 1044931877552914452) (lf 137453651968154) (lf 137453651968154)) (lf 141304224653501)) (node (node (lf 10404224882845061103626) (lf 7516831774) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 66524279119913) (lf 846761398985261082) (lf 66524279119913) (lf 66524279119913)) (node (lf 130307497435301) (lf 1153049058022850582) (lf 130307497435301) (lf 130307497435301)) (lf 3277079)) (node (node (lf 125906229436579) (lf 1008901981559586862) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044470) (lf 1022435875957178438) (lf 139650796044470) (lf 139650796044470)) (node (lf 9224444023323630321834) (lf 1153024869706203172) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211601))) (node (node (node (lf 1384583) (lf 11543814188) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 17046683726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716463577138528272) (lf 6789194530728616263694) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 17114783975)) (node (node (lf 9731956877) (lf 112159112429644) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1022405085738827788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909873183) (lf 1044957166320730132) (lf 52232909873183) (lf 52232909873183)) (lf 141304358887615)) (node (node (lf 12617728140) (lf 98967589650476) (lf 12617728140) (lf 12617728140)) (node (lf 94905178124558541550665754) (lf 1044959918857977888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266394310) (lf 8560145018799807512602) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162407)) (node (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369609413) (lf 1044912086343385100) (lf 15369609413) (lf 15369609413)) (node (lf 15906480301) (lf 140748629180454) (lf 15906480301) (lf 15906480301)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 136351656640566) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1153022669072302092) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 1153049059767681072) (lf 958547) (lf 958547))) (node (node (lf 10403029131) (lf 12214902838) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 138553901154406) (lf 105015105904783) (lf 105015105904783)) (node (lf 135254427353238) (lf 1153043559927758862) (lf 135254427353238) (lf 135254427353238)) (lf 136905641238713)) (node (node (lf 30238650343447) (lf 1144050653250650119) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 124804904730644) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 6789149499130388987926) (lf 6510288929) (lf 6510288929)) (lf 3514795)) (node (node (lf 52231030431767) (lf 1026915279751987244) (lf 52231030431767) (lf 52231030431767)) (node (lf 1423171021246464044) (lf 846773493613166640) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1049465172316979368) (lf 7010591498306157215776) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227961))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 138550948364346) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 6789077437138304417806) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1153030368875036732) (lf 2056371) (lf 2056371))) (node (node (lf 13758472331) (lf 1089614) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 9150566957436944203852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711885001) (lf 855771894291628052) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 3825475609) (lf 15301640222) (lf 3825475609) (lf 3825475609)) (node (lf 135802505322647) (lf 1022407285433204758) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876195) (lf 8560145016600784257046) (lf 1876195) (lf 1876195)) (lf 3244303)) (node (node (lf 12013838499) (lf 119858445107246) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1022425979681292348) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056429) (lf 999887084515459104) (lf 2056429) (lf 2056429)) (lf 3227973))) (node (node (node (lf 335879) (lf 3383707) (lf 335879) (lf 335879)) (node (lf 90673421238057828838834188) (lf 126457528238156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 6936696425724523053070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007269) (lf 999917870841036888) (lf 2007269) (lf 2007269))) (node (node (lf 95667109314694) (lf 16644104312) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 1135043453861691470) (lf 12148170899) (lf 12148170899)) (node (lf 68725718605901) (lf 999900278654697492) (lf 68725718605901) (lf 68725718605901)) (lf 1153060609606910140)) (node (node (lf 14698111123) (lf 1135026961187029022) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 1044959918455324698) (lf 136901614297269) (lf 136901614297269)) (node (lf 8707908163813707907236) (lf 8191075029336124031002) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244315)) (node (node (lf 125906229502117) (lf 9297978767246163886132) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 6789194543922755797030) (lf 7584194637) (lf 7584194637)) (lf 3342673))) (node (node (node (lf 1384581) (lf 94567060602924) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 14630649946) (lf 1433647) (lf 1433647)) (node (lf 16376332484) (lf 8560081961807954444302) (lf 16376332484) (lf 16376332484)) (lf 16577781943)) (node (node (lf 11879456909) (lf 123154362794062) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 124803965747212) (lf 103916265447603) (lf 103916265447603)) (node (lf 105785658228184424664121374) (lf 6493947550754970746902) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099734106302)) (node (node (lf 34636831121435) (lf 112161729380396) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559987) (lf 1022408385884373028) (lf 105016045559987) (lf 105016045559987)) (node (lf 1908841) (lf 6789140497428692369440) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 127005875364007) (lf 8412634130898297126964) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1153003977374351372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523751535) (lf 828759094633889840) (lf 8523751535) (lf 8523751535)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 9298077847537477845046) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1153043559793541132) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 8560145035292481929272) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 1008906381149601846) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 17046683760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1549304248486395928) (lf 792716001010696212) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 141303956054201)) (node (node (lf 10256632912558071889926) (lf 918829986595848222) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091763) (lf 124806381305876) (lf 105015777091763) (lf 105015777091763)) (node (lf 141302345490593) (lf 6789194535126662774806) (lf 141302345490593) (lf 141302345490593)) (lf 3227913)) (node (node (lf 10625756950164884619280) (lf 8265123224305089069100) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107381) (lf 140749300326448) (lf 12685107381) (lf 12685107381)) (node (lf 909421) (lf 1153022670414479392) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 918836586081779770) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 8559964868217642598414) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389599349) (lf 1153043563014766652) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758734477) (lf 14630838362) (lf 13758734477) (lf 13758734477)) (node (lf 797232803100295312) (lf 9298185946023162839116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232909905947) (lf 140748226035732) (lf 52232909905947) (lf 52232909905947)) (lf 2072701)) (node (node (lf 12416393367) (lf 16912449566) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 1022425977131155478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1153030366324899862) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 1351717) (lf 11677859886) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 999902478013808700) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056431) (lf 1153043561135718432) (lf 2056431) (lf 2056431)) (lf 3211591))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 139651667968076) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096335) (lf 8560009904213916385294) (lf 7584096335) (lf 7584096335)) (node (lf 8121147495) (lf 140752387293276) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 9298276025712291807322) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 1044938474622779412) (lf 1826911) (lf 1826911)) (lf 14093884496544902529086)) (node (node (lf 981886983751221386) (lf 1135030259721961502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424628740248) (lf 1022418281220735008) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 57731273252903) (lf 8560081968405024210970) (lf 57731273252903) (lf 57731273252903)) (lf 3244321)) (node (node (lf 8412526040113556504708) (lf 12080234548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 17181925468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501005) (lf 8560118003799113007142) (lf 8389501005) (lf 8389501005)) (lf 3277145))) (node (node (node (lf 1646737) (lf 1116988373152940039) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 125359358771296) (lf 34637770711055) (lf 34637770711055)) (node (lf 1999044) (lf 8560117990604973473806) (lf 1999044) (lf 1999044)) (lf 13872496543863466164312)) (node (node (lf 1543675923) (lf 136347495546887) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 124804099375118) (lf 134702591025317) (lf 134702591025317)) (node (lf 17114587355) (lf 1153006177068728342) (lf 17114587355) (lf 17114587355)) (lf 141304359002337)) (node (node (lf 52229017165847) (lf 125355869110316) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399583387) (lf 1022425978070679588) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642343) (lf 6494001599448057430048) (lf 66528037642343) (lf 66528037642343)) (lf 3359023)) (node (node (lf 8486322024707362447494) (lf 1035926877187457076) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035937878814244998) (lf 8560009903114404757516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927727) (lf 1153024870511509552) (lf 7449927727) (lf 7449927727)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 102266795671606) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 1153012773467504652) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 1153029268558086192) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 918833289090400308) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 126459138850916) (lf 97318524477583) (lf 97318524477583)) (node (lf 16577667223) (lf 1153025967741452302) (lf 16577667223) (lf 16577667223)) (lf 141303956299993)) (node (node (lf 12013756563) (lf 1117012562409111559) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574692) (lf 1022418280012775438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690051105) (lf 7305631311597431685142) (lf 53332690051105) (lf 53332690051105)) (lf 141304291885280)) (node (node (lf 34636696870935) (lf 139649520484396) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 1022413883576811558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108807751488355205487591464) (lf 6936768493214165762080) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473717))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 12482887738) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 999877188910219278) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 140749837140024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 102263641718842) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1008918473160114252) (lf 1450033) (lf 1450033)) (node (lf 1777817) (lf 720660604922314772) (lf 1777817) (lf 1777817)) (lf 9187586568371679461560)) (node (node (lf 1677910037) (lf 100060793061406) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 15234465812) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668512) (lf 8191183113528157863958) (lf 140752589668512) (lf 140752589668512)) (lf 3195149)) (node (node (lf 15100813465) (lf 98967723868206) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 1022420481854636088) (lf 16980091053) (lf 16980091053)) (node (lf 909387) (lf 1153025968949411872) (lf 909387) (lf 909387)) (lf 3195197))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1135009369000886330) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 7010456380421731205134) (lf 129756131049612) (lf 129756131049612)) (node (lf 7852564533) (lf 140750239793214) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370651179753903570950) (lf 15301910628) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 1135026961187029070) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 855780690384781332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14020088513050675216444)) (node (node (lf 1269787) (lf 1135019264605519902) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 1022408385213284378) (lf 66524279136309) (lf 66524279136309)) (node (lf 130307766132933) (lf 1044917583902113814) (lf 130307766132933) (lf 130307766132933)) (lf 3162391)) (node (node (lf 88255274414894044227608580) (lf 8265060175009817395246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551833775) (lf 140750239850558) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056395) (lf 828752497564123172) (lf 2056395) (lf 2056395)) (lf 3457359))) (node (node (node (lf 79791760605869320014184452) (lf 119855827861534) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 917582) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096329) (lf 7305658328797149446158) (lf 7584096329) (lf 7584096329)) (lf 16712130791)) (node (node (lf 3288604689) (lf 981896877879017548) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1035953266137808996) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332689936415) (lf 999917870841004052) (lf 53332689936415) (lf 53332689936415)) (lf 141304358953183)) (node (node (lf 10738679948) (lf 139646433361950) (lf 10738679948) (lf 10738679948)) (node (lf 34638710399003) (lf 1022435873407041568) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805324288167) (lf 1153022670011826202) (lf 135805324288167) (lf 135805324288167)) (lf 3260709)) (node (node (lf 88859811084653856798556166) (lf 12080513076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 6493893502061884063756) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 8560145025396877279270) (lf 15906676909) (lf 15906676909)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 729161) (lf 8560081960708442816524) (lf 729161) (lf 729161)) (node (lf 13577312605488510992432) (lf 999895880608481328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033271307) (lf 1026919677798285319) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 139653278580836) (lf 131403519221903) (lf 131403519221903)) (node (lf 135254830153926) (lf 999877188910809102) (lf 135254830153926) (lf 135254830153926)) (lf 136905775325369)) (node (node (lf 1243022085866012676) (lf 126451354222599) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638441930791) (lf 140752723230734) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321753) (lf 1153009475603660822) (lf 6510321753) (lf 6510321753)) (lf 3195139)) (node (node (lf 52231030431771) (lf 9298077842039919706156) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570860085) (lf 1044959919260631078) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835899561) (lf 8191147090228696973344) (lf 136904835899561) (lf 136904835899561)) (lf 3473719))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 126456320278586) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 5903633721598635327502) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 855787289467928636) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270329483268) (lf 13691297868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 1117004865827618892) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272265) (lf 738678302235164692) (lf 15101272265) (lf 15101272265)) (lf 1040507)) (node (node (lf 2214797333) (lf 639006) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 17181925396) (lf 105015642841239) (lf 105015642841239)) (node (lf 843875) (lf 1153024868766679062) (lf 843875) (lf 843875)) (lf 3326221)) (node (node (lf 2617548835) (lf 102266258800686) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 855787289937690684) (lf 34638576148511) (lf 34638576148511)) (node (lf 109412288176133264657432618) (lf 1153030366995988512) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 119860458373196) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 6051252710184853962766) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 999907975236386886) (lf 16980549861) (lf 16980549861))) (node (node (lf 783705509597364358) (lf 1106032) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 1135032458745249870) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331803290) (lf 140749299908628) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1153060609606975724)) (node (node (lf 10404368998033136959498) (lf 138546787237918) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 66524279119897) (lf 1022420479841370138) (lf 66524279119897) (lf 66524279119897)) (node (lf 134705543946405) (lf 6493974574551758274586) (lf 134705543946405) (lf 134705543946405)) (lf 3293463)) (node (node (lf 99517413531813) (lf 1144009971320356910) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044462) (lf 124807858061382) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941613) (lf 8560145024297365651492) (lf 1941613) (lf 1941613)) (lf 3244369))) (node (node (node (lf 1646727) (lf 11543830572) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 123159932829786) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473472877395984) (lf 7010555459613533536270) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 2089207)) (node (node (lf 10805715087) (lf 1117004866700378188) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 1130500272888872972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825364451359) (lf 140752387293204) (lf 69825364451359) (lf 69825364451359)) (lf 141304358756543)) (node (node (lf 12617777292) (lf 810742496161595436) (lf 12617777292) (lf 12617777292)) (node (lf 94905178124558541550600218) (lf 1130531060557086752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266394278) (lf 140747823874074) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211559)) (node (node (lf 100617059360931) (lf 918833285265195060) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412634141899923931268) (lf 140746883760140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135037413527748780) (lf 8560289140584953397286) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 138550679928886) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1153024868095590412) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 8191201146618365050936) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 12214919222) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 139653412798566) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254830006422) (lf 1153049057485979662) (lf 135254830006422) (lf 135254830006422)) (lf 136905641107641)) (node (node (lf 30238650327059) (lf 11543085086) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 124805307432980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12986944728738600517664) (lf 7305658333195195957270) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3383707)) (node (node (lf 52231030431759) (lf 1035922479140945964) (lf 52231030431759) (lf 52231030431759)) (node (lf 1423205656064114740) (lf 124806381666352) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9150634525732254580904) (lf 7305739403486046912544) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277113))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 139650460008506) (lf 11611234467) (lf 11611234467)) (node (lf 6241755205) (lf 7010438366023221690382) (lf 6241755205) (lf 6241755205)) (node (lf 1859763) (lf 1153040264479834172) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835723) (lf 1105998) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914660876304) (lf 9298140910026889052236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711884953) (lf 891800691847462932) (lf 16711884953) (lf 16711884953)) (lf 2089211)) (node (node (lf 5972959257) (lf 15435874334) (lf 5972959257) (lf 5972959257)) (node (lf 135801968320663) (lf 1022413882503069718) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892579) (lf 1153025968278323222) (lf 1892579) (lf 1892579)) (lf 3260687)) (node (node (lf 12013854883) (lf 123156980039726) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705567) (lf 972880880249536572) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941707) (lf 1044923081460252704) (lf 1941707) (lf 1941707)) (lf 3260741))) (node (node (node (lf 598023) (lf 3408255) (lf 598023) (lf 598023)) (node (lf 97318390292645) (lf 13691125836) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510207053) (lf 7010483402019495477262) (lf 6510207053) (lf 6510207053)) (node (lf 16443547829) (lf 1153043564893814872) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 16912449541) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1144052852273938510) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057741) (lf 1044936275599491092) (lf 68725987057741) (lf 68725987057741)) (lf 1139548161054703804)) (node (node (lf 12550627467) (lf 1144034160575987742) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 1022407286104293408) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003056068993060733092) (lf 1153009475872096282) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083)) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 124809468690524) (lf 13624713411) (lf 13624713411)) (node (lf 7584194605) (lf 8191147093527231856678) (lf 7584194605) (lf 7584194605)) (lf 3178841))) (node (node (node (lf 1646725) (lf 11678031918) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 136354072559706) (lf 34637904994343) (lf 34637904994343)) (node (lf 1769668) (lf 1153018271159943182) (lf 1769668) (lf 1769668)) (lf 2023607)) (node (node (lf 11879587985) (lf 125353386082382) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 1022439170599796748) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101321435) (lf 7010456384819777716246) (lf 15101321435) (lf 15101321435)) (lf 9445881521099733975230)) (node (node (lf 52229017165851) (lf 11543363628) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559979) (lf 1022418281489170468) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129454243941) (lf 7010501426313609642016) (lf 62129454243941) (lf 62129454243941)) (lf 3326247)) (node (node (lf 6715398561535624495238) (lf 9298077846437966217268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 6493947545257412608012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584211023) (lf 8191183127821809025072) (lf 7584211023) (lf 7584211023)) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 100063074959414) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1153049057351761932) (lf 15638143177) (lf 15638143177)) (node (lf 974899) (lf 1153025970560024632) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 1116992771199516679) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 138555109113976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987383320) (lf 828744798566531092) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 136904835801273)) (node (node (lf 10256632915856673923078) (lf 12080021534) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957911) (lf 124806918242324) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345441441) (lf 7010555464011580047382) (lf 141302345441441) (lf 141302345441441)) (lf 3260681)) (node (node (lf 1297089471455674392) (lf 9298167914032467279916) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107373) (lf 140752723509296) (lf 12685107373) (lf 12685107373)) (node (lf 893027) (lf 8560136014899087638560) (lf 893027) (lf 893027)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 981886979388588090) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1153003977508569102) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131109) (lf 1153049060572987452) (lf 8121131109) (lf 8121131109))) (node (node (lf 7527046280383705464964) (lf 15033171973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409704) (lf 1135019264605814860) (lf 97318457409704) (lf 97318457409704)) (node (lf 104576584825608357357961290) (lf 1044925280483049492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 68727329235005)) (node (node (lf 14563877015) (lf 17046683678) (lf 14563877015) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 124804636835862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139018789) (lf 8191327228716233981974) (lf 57731139018789) (lf 57731139018789)) (lf 3227925)) (node (node (lf 55528894341157) (lf 136351119769646) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 1022439173821022268) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958091) (lf 1153049058693939232) (lf 1958091) (lf 1958091)) (lf 3227975))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 14630469710) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583948817) (lf 1153009475066789902) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 140753058463836) (lf 8121147447) (lf 8121147447))) (node (node (lf 139279) (lf 17046741118) (lf 139279) (lf 139279)) (node (lf 12550824083) (lf 9372081016405773746266) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 140750105313300) (lf 53332690034767) (lf 53332690034767)) (lf 14093884496544902398014)) (node (node (lf 10805797005) (lf 1144037459110920222) (lf 10805797005) (lf 10805797005)) (node (lf 9150418326558640242840) (lf 846764697520144416) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 108203214782563847118798918) (lf 1153018271965249562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277089)) (node (node (lf 8412526040113757855876) (lf 119858847760436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 1044959923018727518) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389500973) (lf 1153022670817132582) (lf 8389500973) (lf 8389500973)) (lf 3293529))) (node (node (node (lf 1384601) (lf 12080021509) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 15033303136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14967054535) (lf 1153022669206519822) (lf 14967054535) (lf 14967054535)) (lf 13872496543863466164280)) (node (node (lf 1812111379) (lf 136348502523982) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163571364) (lf 1022399588314824718) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139653010940122) (lf 6125039690877872898070) (lf 139653010940122) (lf 139653010940122)) (lf 141304358969569)) (node (node (lf 34636831121423) (lf 126455380754476) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276699) (lf 1022435873675477028) (lf 105015911276699) (lf 105015911276699)) (node (lf 66528037642341) (lf 6789149504627947126816) (lf 66528037642341) (lf 66528037642341)) (lf 3211569)) (node (node (lf 8486322024707295297670) (lf 1135006070466002996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1153009474932572172) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 8191210149419573297200) (lf 8523735119) (lf 8523735119)) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 112162400469046) (lf 7046766631) (lf 7046766631)) (node (lf 598085) (lf 6789194529629104635916) (lf 598085) (lf 598085)) (node (lf 17114718383) (lf 1153030368069730352) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 98965106835508) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 15301738596) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907031) (lf 1153029266276384782) (lf 14966907031) (lf 14966907031)) (lf 141303956299961)) (node (node (lf 97866870866067) (lf 1135030260460388448) (lf 97866870866067) (lf 97866870866067)) (node (lf 1098981675520925860) (lf 846754801915494414) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6510338137) (lf 720658409925640214) (lf 6510338137) (lf 6510338137)) (lf 141304291852512)) (node (node (lf 52228882915351) (lf 8043699245025388494892) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227823600260169882) (lf 846767996055027750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835916005) (lf 7010555469509138186272) (lf 136904835916005) (lf 136904835916005)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 119859250413626) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1044913185855012878) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 8560289150480558047288) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 102263641997370) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 1026932871938031692) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272265) (lf 792718200033984532) (lf 15101272265) (lf 15101272265)) (lf 9445854497302006923448)) (node (node (lf 2214797335) (lf 12482723870) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669479) (lf 127558583386132) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909216) (lf 8560117995003019984918) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244301)) (node (node (lf 15100813457) (lf 810743597954924590) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 124806918537272) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909355) (lf 8560172043696106668064) (lf 909355) (lf 909355)) (lf 3244349))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 33538124898341) (lf 1008908578629353530) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062962225558880396) (lf 8191048001141289992206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980582645) (lf 1153043563148984382) (lf 16980582645) (lf 16980582645))) (node (node (lf 81605370723237347941498886) (lf 15301927012) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 1144034160575987790) (lf 3691421747) (lf 3691421747)) (node (lf 137453853434058) (lf 96763197653012) (lf 137453853434058) (lf 137453853434058)) (lf 14020088513050138345532)) (node (node (lf 50031738740763) (lf 119852807864350) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 1022413882771505178) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705812644005) (lf 140747555438614) (lf 134705812644005) (lf 134705812644005)) (lf 3211543)) (node (node (lf 99517413499043) (lf 1008901980485697582) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015844192430) (lf 140752723623998) (lf 105015844192430) (lf 105015844192430)) (node (lf 2056363) (lf 8191183121224739258404) (lf 2056363) (lf 2056363)) (lf 3490127))) (node (node (node (lf 1187975) (lf 123154362794014) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 16643981390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096273) (lf 8191102044336818536462) (lf 7584096273) (lf 7584096273)) (lf 2040055)) (node (node (lf 270353) (lf 1008918475643289676) (lf 270353) (lf 270353)) (node (lf 31339638464533) (lf 138001326563388) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701855) (lf 127550328897556) (lf 69825498701855) (lf 69825498701855)) (lf 141304358953151)) (node (node (lf 12617777306) (lf 1144052852273938462) (lf 12617777306) (lf 12617777306)) (node (lf 34638576050203) (lf 124805307924512) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 1153024869035114522) (lf 128108608413863) (lf 128108608413863)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 136351522422836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 1152999579327774732) (lf 13758963909) (lf 13758963909)) (node (lf 16980484301) (lf 8560181054193896308774) (lf 16980484301) (lf 16980484301)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 125356540198966) (lf 3825606697) (lf 3825606697)) (node (lf 860233) (lf 1153018271025725452) (lf 860233) (lf 860233)) (node (lf 974965) (lf 140749300269104) (lf 974965) (lf 974965))) (node (node (lf 1812062219) (lf 1116991671687872519) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904807) (lf 15435956326) (lf 105015105904807) (lf 105015105904807)) (node (lf 122060287819926) (lf 140747018567694) (lf 122060287819926) (lf 122060287819926)) (lf 141303956283577)) (node (node (lf 1243022086067363844) (lf 1117019159478976519) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638441930775) (lf 140754333843470) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555800609) (lf 6493992586751244533782) (lf 53332555800609) (lf 53332555800609)) (lf 3260675)) (node (node (lf 34636696838159) (lf 981879282807193644) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860077) (lf 140754334040102) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117020816129425608) (lf 8560081971703559094304) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178809))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 12483166266) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 6124994650483552600078) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 1153025970828460092) (lf 2023651) (lf 2023651))) (node (node (lf 9731940491) (lf 13690830855) (lf 9731940491) (lf 9731940491)) (node (lf 11215841098488869093392) (lf 1135019264605536332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 792721498568917012) (lf 16711950553) (lf 16711950553)) (lf 1007707)) (node (node (lf 3825410069) (lf 14630469662) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 1022401787874983958) (lf 100617327796375) (lf 100617327796375)) (node (lf 811075) (lf 855766398747000854) (lf 811075) (lf 811075)) (lf 3162383)) (node (node (lf 11208532131) (lf 112161863598126) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 882808887701962812) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958125) (lf 972865486616985632) (lf 1958125) (lf 1958125)) (lf 3178821))) (node (node (node (lf 139271) (lf 3539325) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 123158993305676) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 6493974567954688507918) (lf 6375989263) (lf 6375989263)) (node (lf 2072821) (lf 1153043563685855302) (lf 2072821) (lf 2072821))) (node (node (lf 79174434898054) (lf 16644087928) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550840499) (lf 1135033558256894030) (lf 12550840499) (lf 12550840499)) (node (lf 53332555817037) (lf 855785088431357972) (lf 53332555817037) (lf 53332555817037)) (lf 9445872513900345131196)) (node (node (lf 10404369013426299748362) (lf 139646433083422) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11511025036863824265240) (lf 1022425977399590938) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074085041039229124) (lf 6789122479731647971354) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162395)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796011694) (lf 1022439174492110918) (lf 139650796011694) (lf 139650796011694)) (node (lf 7584194661) (lf 1153030367264423972) (lf 7584194661) (lf 7584194661)) (lf 3260753))) (node (node (node (lf 1187973) (lf 94567060324396) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 125358956118106) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473472743178256) (lf 792711605917188110) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 17114783927)) (node (node (lf 11879456911) (lf 1135019265209892940) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 846753702403866636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364353055) (lf 140753058463764) (lf 69825364353055) (lf 69825364353055)) (lf 140204310257855)) (node (node (lf 18144022454295) (lf 100067101294636) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 140752723378208) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076843046387410583718) (lf 1153049058291286042) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227943)) (node (node (lf 127005338427555) (lf 8043699249423435006004) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 6493929530858903093260) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1153043561538371622) (lf 1957999) (lf 1957999)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 139650191573046) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 8560145011103226118156) (lf 15638012103) (lf 15638012103)) (node (lf 1007735) (lf 8560136028093227171896) (lf 1007735) (lf 1007735))) (node (node (lf 13624254603) (lf 918834388467810358) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 16643981424) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777753) (lf 693636807732150292) (lf 1777753) (lf 1777753)) (lf 141303956185305)) (node (node (lf 84022336846697872777953286) (lf 1008900880973791262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 124805575901204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345490649) (lf 8560036930209727168534) (lf 141302345490649) (lf 141302345490649)) (lf 3178761)) (node (node (lf 1318945) (lf 1116987273641574444) (lf 1318945) (lf 1318945)) (node (lf 1423205656064065580) (lf 1044959919931719728) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1117020816129196200) (lf 8191183119025716002848) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 918836583800078394) (lf 12550774955) (lf 12550774955)) (node (lf 5167947789) (lf 675618015605342222) (lf 5167947789) (lf 5167947789)) (node (lf 1126035163149254834) (lf 999902477678247996) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 11611021453) (lf 14630469637) (lf 11611021453) (lf 11611021453)) (node (lf 97318524526761) (lf 1008918474234003532) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 999887084514967572) (lf 1794139) (lf 1794139)) (lf 2056411)) (node (node (lf 5973155865) (lf 917534) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 846759199962005526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859779) (lf 8191246163922941165590) (lf 1859779) (lf 1859779)) (lf 3326223)) (node (node (lf 12013887651) (lf 125356003328046) (lf 12013887651) (lf 12013887651)) (node (lf 34638307647519) (lf 103360737542204) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941675) (lf 140748226527264) (lf 1941675) (lf 1941675)) (lf 3342661))) (node (node (node (lf 204805) (lf 3441023) (lf 204805) (lf 204805)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583948877) (lf 720654011879129102) (lf 7583948877) (lf 7583948877)) (node (lf 2007221) (lf 1153049062452035672) (lf 2007221) (lf 2007221))) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 9371954915616207143002) (lf 12282388643) (lf 12282388643)) (node (lf 1567305453124927564) (lf 140749836845076) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 2089087)) (node (node (lf 14698111115) (lf 1026943867054456862) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1022408385615937568) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9003074083391570215076) (lf 8560036932408750424090) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785)) (node (node (lf 8412490009117514285188) (lf 837768491972378676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1017924579749298371) (lf 127558583386204) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8389501029) (lf 8560081975002093977638) (lf 8389501029) (lf 8389501029)) (lf 3211609))) (node (node (node (lf 1253521) (lf 11678048302) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 138553095848026) (lf 26941189316623) (lf 26941189316623)) (node (lf 1999064) (lf 7010591488410552565774) (lf 1999064) (lf 1999064)) (lf 2039929)) (node (node (lf 792721505079378060) (lf 126452897726542) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915996995749) (lf 140752723214348) (lf 103915996995749) (lf 103915996995749)) (node (lf 140202833862875) (lf 8191048005539336503318) (lf 140202833862875) (lf 140202833862875)) (lf 9408965512754617893054)) (node (node (lf 18144022421519) (lf 119858310889516) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 846766896543399972) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 8191093047033168429088) (lf 66527500755045) (lf 66527500755045)) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 9371864822732938641460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794375) (lf 1153006176397639692) (lf 15503794375) (lf 15503794375)) (node (lf 7584210991) (lf 8560118009296671146032) (lf 7584210991) (lf 7584210991)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 9150566945342316298294) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 693632409685622798) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 8560181064089500958776) (lf 811091) (lf 811091))) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1843417) (lf 82469546278932) (lf 1843417) (lf 1843417)) (lf 9445854497302812360920)) (node (node (lf 12282159251) (lf 1008905279020367902) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 103360737280020) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589668568) (lf 8560081966206000955414) (lf 140752589668568) (lf 140752589668568)) (lf 3293449)) (node (node (lf 1297089471455674384) (lf 1026915280557473836) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 16980091067) (lf 140749300523056) (lf 16980091067) (lf 16980091067)) (node (lf 893003) (lf 1153024869437767712) (lf 893003) (lf 893003)) (lf 3473723))) (node (node (node (lf 122887) (lf 3187075) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 1008908577555464250) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 5903651735997144842254) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131061) (lf 1153040264614051902) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 15033475168) (lf 1171471) (lf 1171471)) (node (lf 97318457409680) (lf 9298276018015710412876) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961242) (lf 792724797103849492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 12416458905) (lf 112155421147166) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 1044959918186889238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076773038304280644) (lf 8560262110191096102934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309487) (lf 1044938474623098940) (lf 105015911309487) (lf 105015911309487)) (node (lf 1958059) (lf 8560081973902582349860) (lf 1958059) (lf 1958059)) (lf 3260743))) (node (node (node (lf 335897) (lf 1089566) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 15033172046) (lf 103915728511117) (lf 103915728511117)) (node (lf 7583932489) (lf 6493992582353198022670) (lf 7583932489) (lf 7583932489)) (node (lf 8523800679) (lf 1153049062854688862) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 17046757502) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 8486529217773582450784) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 69825498701915) (lf 1044939574134423572) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544365527102)) (node (node (lf 12684894363) (lf 1035953265466703902) (lf 12684894363) (lf 12684894363)) (node (lf 1116994424628641944) (lf 1022420480244023328) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 108203214782563847118798886) (lf 7010591495007622332442) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326241)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 140754334498910) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315497005) (lf 8560136018197622521894) (lf 7315497005) (lf 7315497005)) (lf 3342681))) (node (node (node (lf 1646745) (lf 12080685108) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 136354475212896) (lf 105015240155307) (lf 105015240155307)) (node (lf 16577716441) (lf 1153024868229808142) (lf 16577716441) (lf 16577716441)) (lf 13872496543863466033208)) (node (node (lf 1812127763) (lf 138547391594574) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1022401787338113038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 6493974572352735019030) (lf 1843297) (lf 1843297)) (lf 1157564759124410592)) (node (node (lf 52229017165839) (lf 11543642156) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029098) (lf 124805576359972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642313) (lf 8560036935707285307424) (lf 66528037642313) (lf 66528037642313)) (lf 3260721)) (node (node (lf 1384489) (lf 1144013269854961716) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 6493992581253686394892) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 8560145030894435418160) (lf 8523735087) (lf 8523735087)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p25955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b327cfc0391f3d3bf60258efc8e171c2c009446d880211b204ec09d0b953ece3058df09f632a644df82a713053ebe2e186369f5b05b40b3809301793eae2fc855e9f5317640de82509f4f01342474fa58cce192c25186a28d53128c24746a78d4e189c3544fa38d3e1a840a183569aef192c31b4cb79aee32dc1738d969f4330842268cb49f3f01ac00e81d89f3b399c3ff46db8d561b6a7cdc6410bae1b0e35586c28eef20b43bb4f999b9633741738e189f2f0d0c17e46c58d561b12738c2311ce13b5e27788b28db71b0c76b86da8f8b20b43e24f9585be18da7c9c6b104620eac1b44f9180720b3c1cd8304900b0bac3c2c805105a1e127c7cc5105ce30827c6c1bd16f13e2e1008b8c9f130a0414483869f0f00ec23d4f8585aa0ce27c1c4a309193e0641688049eff2e845c1824b15f13df649383bb14091c6e419871b00c93dee3e9819b0f561d7a236c46d1eaf3d5c0324f7992320ecc4934f77900620ec4244f75850607da417c7d50e8b20fc3a24625908e20bc3124f739ee625c41c6896a9ee70e3c1c889d48e3b1c740324f6383363a867b187488e771f5c392c8410e750ad63928ea105691f663ec88331ee31d6c0d14f6f81f604627b6c13d02413dae2828bda9ed3215c3c5c83b0f1520c641d88310c493d9e41987d89ecb1d5c397c83f0e5d3d8e419875a9ec320343cf4f5f8f963d7642087249eb7050407a80828e3b1c7408488250e7d3b460328ed10fb518a631484769eaf3d5c38d4f598fb23d5e41987cc9eab1ad435c83ca9ea7050c0414f518bba25ea7a7c22f071e0db2732c6b31cc93d361b68f49098939ae1ce8e6a9e970b7416d8ef29e071ad43038f029e931e8c3d687ea9e8f1ad433586030de53b6e35b8eda9dbb1acc76d47fd81ea06a23e3c7fd0f8d21463d687a2901b20b440647998d620ebc76e46db90a21e6435686db0c3a0da27a2ce8d10853d0e30682a505353d06358814709c2130279fc65f0bf21b6279ec0ef019d3bc63fd8ef09e770f840164f398b223cde11183609e6b106c0414ef58d723cb41c284cb05b60b7477a4f33873e1ae432787070da13a1e35c86d10da618b4743474f907e1d3a798c75d1e5f3b440324f2d8d7217242654f2b8eb61e4e41987929e5308842cb47978fee1e5a793c49f09213c962f987149e4717cc36c4821904216b2790c66d0de13c7e35c84c8908b1ae40ac84c88e231c444224ee98d5e108c2ed8ee89e3b08f42e54f1b8d7208f41e186070dee18c41c34f1987d6110238ac6af0ff61c547784f178c5a11da78ac6b9047a0f0c303837f0c621bda3f0c5eb0fc13c4e24b84769e2308dc1ce87e1817609b238ac7e10db21c5430788430d813c3e42987e09de31abc26084bf0b4a3bc236fc6ad0dbd3c3632786d09e1717f436f4e838d723a0a784c6610db91fee355885110aa1c5438888430fc63c22389c7130ff53c2626084bf0b3e184c36042bf8c9e11da15ec2bf00f20af2783c6ad0d823b84782c6ad0cbe17e436d4f0387861bca780c3c50de53bfe10d82150aa13bf629a853903ed207638a881d0b593bee2d6884310a620723f4c7130fd13be625880829d13176c2698e7d89d21ab474486c110861c543f088511cf93a2627484250bfa1ab430786130db23a2425e4ef7908e1f8a77ac42f085a00b2779c42b084e00b2744ce890fc5202e40588569de3186c36c4eef8a6e14e40164eed8bce1b4a775c845108e20a23bdce67104d09f62ea827d0c1a1dec42988269dd3215438887e310a21c5442184d30d82184c25e4ee78be63b9635686da9dc714cc32685e10aa13b8676b8850901720ec405427d845a0a9c13e435b86b616b276fc0bb04dd3b7616583688db31ab436c4edb8c9e1b3276cc7e11daf214c4214ed583ea18140fc4ed3809607d43028e929da3209438e4ecf87a60fea143c04b0ac60a1c0fb4ecd8076025c21e80bc9d9700e410a81af03b10c1e190835685fb0bf431683069d93012c10b828303e93b1e191868706bd3b1639d88410eb13b0e06f81989d830b3c1bf4ebf8cea0482731c6731cc53af6318848c9d7711fc31b4eb99d72360c1098d8e9d73083c1088d989d6f06bc0eb4eb58cae0c02759cead0b961adc0ad4eb1881e101c6d34eaf88022d8a756c6b9046e172a755c143083a3a9a754c211041a35c2753c04b0432020a752c3c70c0e0f2a751c20f069d3a86420877c9d3f013420b80829d3b182c6de4e9b84be0b0a74cc5350d6a19ac31b4e9782c60c123b1c8410ec53a4e10a8e929d2b04fc0d44e93809606bc0fc47b9907e1ee2748c6ab1d1e13041b587e10c2a1c5442186c89d1f1aac3cc87a10e2a1c4c42187e9097e1304309859f0d911b3e35985e10c9a1b3a746c8530f313a2e35682cb0cc20dc473986da9d131c4442a4e6f8a5619142ec8e6e9d0f16dc1bf4e85859e0c122a7c5330a9d3a0e1c083830c5a16dc36a4e818cea18da73fc6b70852132a73ec6ad0bfa109436c861b097939ee0a383709cf314cc1f585569cef190c2ee83910d8539d635686dd0dbe183c2cd86c29ce721543cdc8470f3539c616483689cdf06f42a14e6d8836165a735c2370705207e16a83ce86b7211c40f435986b601f41ac4e6985aa0b6c0fc4e6790a62142732c64f0da9398e29a860503e615c2730c66f0ded164603b807d0585163e2c780810b21) (q (ReplayFast.packedGroup 6 0x41f61068f2ea0f70b541e0906720d141e6394873ea0ef0efc11e8386905f20bc24d50758cb21b72839c1f3068141c61638316a0df08dc1ce837ea0db216c426906b8dbe1b742cd860f0d8128ee5218455147541a633783c10de5419e2df8386a0cb0ed4517506385aa18da830c6570c6d416e3f587e910a2216c82d505f883a166282ec1bd0c8a1502356c3bb0d59416e1da86df0dba169c30e8370a0b30ef482c482b871a20aa82cc5ff0dbd20ce33786071065415e16b81f6a0ab0ec41188840a0a708cc13650518466172a827c0df015941360a3836ea097198c257869ea093181c1e186f6a08f074c182504587360b3c80590309d830e6c7605031873640c2229c4250c02114a821c3790c6d41062118f40a07f1e4c1a8503d8d823b8436e503b9f5e0e1281cc5350ce218da55bc5db156d40de2ee86c0a06b074c17e503383a61542818c2cf070140be3fd86dc90a718044294f319e620662816c3110cfd40ae31d8f74a053172413650279d1e0daa812c5bf06fd408e32b8476a0433b64260501f827e0d7a80ec0bb02d9406e1678300a03319b437b4fcd873a3f3280bc139024140560e985e50aad3bd60ac8ef4a02710a47fc501182b239fa807c3a50da940361678636a0170e1411e83cea01317ac05d84489eaf3d5c235500787d611d2802c8550e221b02801c5d70c821b02800c39f1d053ffe11b8ec09ffb10a42634ffb8cd6180c3784ff98bd602ec22242918522172a7fbc4291e313fd62b98ff3892e19ea7f8cee10d853fbe0d981d49fdb0b247f5c38d1fcd3fa61f5847a9e770b4479d847a9fcf1b0c7a2836a9fcb180c33585710ad63f8e10d8598819708fc065829e9fc3048401080d29b5b36b42268c5c9fbf21343604fdd87b61edc0324fdb8c7a14fa7ecc67b1faf201c41a4fd5813203327e9c1011fa304ec0904fcf8c7a15dc33e4fcd846e0e127e5c2270b2d3f261cd83849f8f0a7c150823b03f13f1611e837e9f833f042604fc38132034a7e0ced90d913efe329854e9f7b0fac24f865308e53c662f18f189f77026479e4fb98132033a7d5c6071e413e262678f089eeb13547b7c5db0d813d3e2f1865307d6153a76ec5e11db93d362f386cc9e13108c25e4f0198ba05e461e4edf844a164a74dc42509793a2e08081209cf708c41b84e71844a165a6bbc0ef01a1214e116881888db011423648478d623d3213ec2a704f9132e35c84ca90831ac473d483f875e3a2a41dc52d1f5520e635b8d7690671ad4780482d8d723e22415c6b11ce120960208f6e9047012c7ba48218d623d3a183c13b060d206e2f58ede8d5b1ab4784481781e63a6a1b6c6b106d914fe295853e8abb14b42ae41c1806607020e1c033038506fe01981be87b700d41ed43dd806a0f72055c02f0155029e01780a6815300bc05440ad805e02b208dc041023504660208118823b010408e41178082045a085c0310215030e01f80c2818f00fc06340c5807e0312064c03f0191079602181e483cf010c0f341e38086078a087c031021d0f7e01a83de838b00cc0e241e9808607a2086c03102190426018810887e701141f943f5808a0fd21f8c04507e11b7635686dc8abf14b42af4801908e2002403c853100d1e1e42987868027209400947b5904a1ed23b8c8250ee11d9641287648e5320943944815904a205a3bfc8250efd1cd641287348f9f20943e747bf904a1efa3dec83310291ece41987b28edf20cc3b7474990661d2239ec8330e791eb641987bc8ef31eb43bc4819905a2082401c82d10551fde41d88388f0720ec3c147f39076200a3d5c7ab0fe51ede3d587b68fdb1eac40d47df8f561f7a3e9c7ab0fa51f0e3d587c28f631fdc40c47a98fee1ea23c0c7f70f011dce3fb87728ecf1fdc3b3470d90821c323d2c8410fd91dae42087b08ea321043d2472190821d42385c83f0e151c7e41f876a8b5b208c2d640658e42019238cc71f00c91c5e38c80648e1f1c5c03240138e1e004a386c70d00253ede0dd85428f471e8c3d6885d0dc11f8e27683b5028e0dac31186ad06da16ac30e85a70dc2215442387e309893c2e3568f0a86d31ac41b443718d620dc21b5c6b106d50dbe358836e8d831aac36046c98d561b22363c6ab0d8d1b8635686e089831abc26044c58d5e131225ec6af097912fe35784be89871abc26145418a5615022a1c52b0a853db60248f6c9e7b011c79e4f118bd63c42735c6b91cd53c8635a8f209d7f012475f4287842e0a1a769c2151da53b560258ed49e1b1acc7864eff8a663bfa767c04d1d9d3bb63598eec9d831ae47604eb7842a3ada0fac04b03e907de02581f683f3012c0fc41fd809607f21fdc04d07f51bd635a86f48de71ad437946f18d6a1bc237bc6b50ded398635a8e6083f7012c0fd41d78072075a734c04b1cd1132635b84c8870f1ae41c344cd8d6e13327dac6b70995131e35b84c68da31acc36841b98a7206e21ebc53707ad034e02380d28ae314d42b840d1808e0342066c0470199033e02380ce817b00dc05e4121809204822a8c5330aa1155629985548adf14d42b7456d8a6a15b22b5c5350ad5075601c81d483bb00e40ee41d9807207620edc03903b50fb601d83ec86ff1ae41bf43818d720e021c1c6b907050e1635c83849cef1aac73b45538a66154a2abc5330aad1b5635986d48da71acc36946cd8d66) (ReplayFast.packedGroup 6 0x2e1604480a696f314cc29c90ac96432de459082e3162d2de617282e716f12dce1828358969308341038b7286531c941944ae381220332489c913172e080c5c649138422081c5c2490f80f201dc1b0407f80fe02041b049058aea2a4247dc7570e8a045a454c8a915be15f457148a98aee15ec570488f96922d0c1738b12911b049c08c41a18e36068243dcecb053520be31787df8092013424a46a796b62d541738b148ad3193436a453d82ae054c016449d8be61964772449b8caa40ca245c35706c20c2433b882f0235013e020804f18790156768849880a716bc2db829e809f01140218c8918d2122c2b385690a7a013c241869e809f011464487df093a14ec027804318d243ec63e80451912122c2b38c950ab2015402986790b0620543ed849a893b013c0218c6921f631f40228c890916159c64a8ecb18c61a9c24e8c8a8d4f01142418c888a7b0114644804318d2122c2b38c950ad2013c5878b0d0c5a192c32990fb1d9631f4631887b1916437429e8c868917013c0218c69008a32245878b0d0d4e0cbc1928c7d0906122c7d28c8b0ca63b2c4478c6310f6325229ec53d03d62232447c21b111d22762f2854e8d4f010c634804519122c3c58686a703f206d424580451912010c63486a70906322c7498c63009e192c32990fb18fa21ec64a888f882e165243dc64b093b19e424e46a7808631a47498c63008a322435387df8906322a353c04318d2086463e821b192a013c24b86790d4e127644781eb85ce30a2027c04318d201146448111161e2c3432b87df090e120c2458c8b058a0cbc0da82cf009e07e40fe821b04323eac64a8c7d0cf222744548913121e19841d783191ed23c12027cb0d161e0114644865709160b3c0218c69065e120c645848719261f7c2b38ffb192a013c10c81eb18fa19e444e88a911f6244c43d823109d217f441f8905028a1322027c0451912010c6348567192a195c2418c8b0fbe013c62e90cf09391f7e170800500a219dc614810b0e861f7c24dc0451912014402a84830936322a867c04318d20c9409c804519122c3c586848b036a07e4867835e91a34444090448b891618da24ecc7d0cf22342027c0451912121c6498b0d161e122c8888c8b0a26010c6348567219e3fec64a804f0cf231f409d8ebe809f013c02880551226127447d8f6709de06863ad81a0a2e708640fc50cf8ace15a434f4ebf9d7e433c0905171835e07527a6c64f1e9945be10b82250add45b616d824106fd45ae2ab82210a9d270e230845b138545a62f5826e8a7f18f429f46878d0e1a3c31b516781e211128b2c0ed1fa9458e21484cca2c30f04730515f8cc23b9288cd1191069457610f81dca2b714d433890608eab1cd43aa51599fe21b6276cc6c11db23a6a8abc7e90ba23f7a8aac55d0cf60fbc24b848ca2a713ec37b515180ee04827b8c71b1ee1453e3349062a29b1794136514b8afa19ea8a4c2e30a81418e35c9062a28f215c3fb867aa17b08d411c90bca28b214442e8ee49cf3194c73c514389ea13228a0c4f51ff91df607082af014e3d743be5121a24219ea89fc2d3060944f677285a706d144ee338856aa2730b541bf51378442077289ac6b50cde44ce1668636a26308bc1b4512f8ae60a94306512d835e07d2895c429085a0fb288dd11b10b120a64008828a253427c42b51278afa1504892d1210cf9448e7c0853f8afa14fa890c801106d447e7338ee4a23b0b4c180511b9006183288cce670db1445e321838d0d8540ce2f290328d230cb47b6468982061a443448636a22b060c85b511384f6078a888c1030c6d443e3e18736a21b009c01180ed027203340f68120a21742fc387444981f6042a221c4490b6a110a7bdc0e71ef611a2884c2db04820e12883c10b220b0d3c3cb8740a207156c0f25101804600ac1f680bd0ca643fe0e490fd8bca154287dc13b04320c941ae50bf8e3e42fc0f150f9805e038c38750f781be00bc02080fb0e3943d62db85c9088943ce031805f00b61f663ec8498a1b7180c37b42b18e321e041584761a1b61d82878c3db0f6e1cb2877c117001e078a876d0e7021143ae3138476a1d316bc2de8444a0a317ac82850e78f6e1d0a872c60b1cbd438e34e8596a1c319cc30281f30ad90cfe32886d4866f0cfc3188336a1bf089c20e869d0b3143762388636a1b71c7c0f250a181d6428286cc1050c6d435e07d8108a1ab1a242cc50d383660762868c5490b310ca60858009014d0c76194831d0c6d433e1978636a19b41e408450cb81fa0422864c7350fe9431e41287478e8e1c9408450b7810e42da862cf5d0e61430e5418a5b09aa2a82860c10b210a046285fc273019942f6169802ca177021c06350b980ba018c12682aea16f031485b87308ea703fc0a681190e921d4a85bcf5d015142d604880eb019d42ce31a862f067942c677290af9ce60da2856c21d03b142ae32b90a986020c1410f81d6a05f134426f902ea14f03d474a4f3580763cd2852c6b90d66428e7b989e913060e2c51950a1812202f284fc7f70cf942762cd8ee4a1373ddc29f50998c3a0da284bc08f0189425607380dd189d424e0bb80c8a1230c8409d835ea11f1fdc42b41bf835a06fa846c25b03ad422e35c82d51d0141de16a9076a11303b40685087821642163928746a107060c62a508185aa0cea83fc23d1d81))) (q (q (ReplayFast.packedGroup 6 0x45ac2cb854ea4cb495c040841b03aa1542931d1390b7e3982930c65b0be215ec2af8fd70cf9497e221844500763bca8d2c4392349497677f85511cda155a92dc35f0605496607782c2a4af155c8b581d4a4ab207441352539f02200c2a082490c1944be302829b225e15b2928c4f91f55493e2d38ee483e3493429e84c8837307c40dc524d885a131a810c429017617ac2234b738846134c810900285ff2dcc17f524b9f0210d429f52498afa491e894849ca48b089c2cc511b8be6173c24e857d223541a683485bf24653d0e30290e103e615cc7a14847846e44e22d2c4ed028e1b7c36e85a70b4a186c42352438d863b8435651698c8a15f491f50ad85aa0e12847c5eb22d242b41364fc18846134c7e04fa9a11e12723bcc391045a0a9c73b8fa90ef2213a7f8cff11dc949062e886430cb212742be885910ae21547c087f70e22150433e82e30d8520ae88b8f45105544c6164838b226148fe1a2865d0cf94676092919ca33704b48cd503b8d7240ea802c5d1200948be2e8922ea307082c8c151b5824e46d28d2c0e3234900060228000a2ef04b48bb5107825e441a7f4c6531fd1435620c90d49f5f1ae47d751458cc24512806c0df20193d8e07f8f6283d3081c0f451ed81ba47b2279c08f09e5481632c9204a39b14148e6511581ae445287bc12721ed48f632a8fe884fb17dc13e5237859648da8afc5f322bd486e097921aa30f04bc8c351ef81ba47ba8c8c0dd2321465e06e91968ac7086c2b141bf840206fa91dc12d021142de06b90b6a207081c88150e3844e438a7e7c65b1f9d412e37e904aa44f03cc91351e5844247923d9c2210f650cfe1d1833ea1a3088486851e3844e478a8ccc41b2331477e10d91de8a7f173c29f469182061a4285dc0d72175423610e908ca12b03a484a483b8cbe20ea412c1251049208e10b8822902f088c40b512d842a44b2027c03f009d436e33590daa02b195480a52398bce3992769c1af1da53b3e2098ece9d6f00e475b5145875e45143cc5237845e0ebc1b4523582ee05ec63c5233878244e2802d00522bd48461699210a4633bcc7a58151070948be7f8915e8da70e94369522d89d21302915c59b0b4242c27a9c2231ea548a61f680250179489e10e825b0585489611285989d930c7c76452238ca61552910c5e70da9479620d91e4a43f19c42b747ad835a0702324c6490aa11c8e22680dd0e4e1c8c3d6872f07e2031e00680c6a43b12a424747b38a9207621edc0fd02620422003c0350f661c6c00383daa4370b9c08752199fca163a194c54900c21c941948245226e0b8408743299eba08842a4806100ba0ff419480ad05c210cc0ec802b2331485e2d785bf04d1485600f83eca4271dfc3ae40a18142027c2e5521185a200b2806c44f02fe42da756c6b92019185e7e68ead054305540a88eee85330a842df82988b5b186430b85aca41f13e44a445698bc215a2906c1c903713f1616a8fc4a41703b47dc520989f6131a903c5d1222d481631d9158907f08c441f52038b5e1bda3a3c0fb0e8d46b609290d6a34b469422591aca40304ec1908120a3ff10e48fcc08723f139e62f18e7883d309ec0f451fd80fa47ee03c81a8a3f3035c05451cb87a2472a8fbc44b239547d60d681e2a3e700d42038f2ea3e3105404151ef811e46428f6c189232147ae3e18064a3af1bb427e41e98ab607a2878c3d1086e43c48eb51e9883a4632138c67706b1099e13385b704e146360a0918ca3cf0b4c75a45638ac6165a8f2c5490b29478e0a1869d06b947860fc8ed50ad5477e2b381f8a3bb050c1af51db828646ba8ecc1d5113a076247dc8fb0331461632b9184a37b1ee41fa50c9a37a042a279c0dd089e140c25c80c5219213ca8ebc0e3086e02a28eac4390151474e07191d18872473e04480a8a39b04b40bd91b4a35b1f343e587ad1eba46b48e5c40107e13d8e093816f1ec604628e4c141170303b40d4474d8f2e1d323a3c1250e8e2e028e3c0f10351471607680cea387021c06b80c4a38303ec8dfc109237b1c943ac8198a377024406751b989722542199c32d066618da8dbc759034546d607d9176a36710d41ed51b186460c6c31b51af844e0d828d6c00d015146ae00b801b010546a60d982dea34f005400c808285f70bec17a8636a34b1004225846886533d7419451a380ee01e418d82f306ad46861ea83ec88db082c019813301ce11b28cfc12d2195025e04a80970b95467607d873d0e92042c08d82e106120b7a8cdc03103461d643ad8725000b1c6c0028108a33315241f65197889e05fc062519581ce03746285171842a45c28c9c75b0331464622680c48e3b00c438e518f806204c4206871ca31b00dc0788082a3171dac3dd518985020a342e5518781fa0b9c08550d1883643428c2c5471d95460e3cb834ea30303f439dc13102121cec24c517f82023db28bec201035a070a8bdc227043e15428bcc4a30c9611e2863c12501f6061c86340018f7e3cbc00083f0a2ef066c7628108a2eb00d42048f2ea1f7023c06150cf81323bba7becf7d146a285c1d6893c9efb3df41d783b512412e961da891c96eb2c845ba8ba505d22c72807c5e90c56403a819c43701c602b24fdc55b13f53e2e0928b8181f6045a542c57b15092d265a48f8b170106fe17481be8f4f1e9c1cb4f698e7e0422768c0eb15c5) (ReplayFast.packedGroup 6 0x2f141d786d70cee0d8c18483cb0e0220c497f8a80978f38942888d9a978b2f1453b8bc7246e2a625e3c2ed075e0d8c35b86770dae13fc381830907962f1c7178e4710620b8481186571d7520c633b830906b220c44f44bc594ee2f147f48a8a978b19dc36b84ff0e06215c3fb885905da0ebc358836306120f2c7178bc5178e391c5458e3f045e29642ef8a689c7f1adc329930d1c7e3fcc31f89e91d771e9c6704bc789c6139c4a647a7978e120475d8d3505a20b4c8ce87a69fe7197433f8983068a3fcc4f4530d8a1a3912925c24d0ef9177e2fe85de957b116c55e498789a213544c345438cae216442b8f810fee408c23d849707b2150a8bac3eb20413fce24d8ff520453e5e3298f4f07d615cc7f984728a87150c33f81bb1f2d40f626f84d120793be624e88570fee14348a543198086010418c47f18ca611ec23b83e91df10d1e31d92a7093a215c3fb88591f02197488d92490a7e452c92580e906920d1c8ba87f109ad4c2e1d7849d10ae1fdc42c8f810cba18f488d92490a7e452c0748349068e102402a530988ee11ec25683eca49f06bc3d9459d87da11ea25dc5db09a640f47b7859d0976210c7338e8d249d4c1e1c792f8a5fb1fdc97e52378c7a0ebc24e88550f3621642f985d5246d4c162de8446a607194436853018c7e48fa929c6b1045e175440c5237a4a648da97ec53f22960f6424b8472a29718f48a552f788b61184553522b8c7a494a858c41908f52b5e1ec847a85db0e2497b92f924560bb43f1d2fd13d10bb61c483af0596197456b87f70f161e0c85883450c7e48fc17682eb062e0c5410381c10e8246b20e0c1ad038116963f18e730b4948ae1c492f925ee48aa97fc49f20454bf61d08982a5f7127c29152f98cba18ec2d14761835a1d840e152f787464bec97c863f25ed4be61c483af0596197456b87f70c9e4be41a292f4a5f34be497dc389045e45142fe85f314c94be61d192f7874a25aa7e7c4df14b907063b9876703ca3f3c0e052f59e2619fa979cedd150d48ae11791450bfa29a2312c0e90e2d168e16583af24561b0c2d18624a53f19c4302856c87ef01e403b835c84bb19c41fb848c84ab095412e85caa49f493c1b8483f8bfe20fa8a6c0b30856111288fc5c7053d0f8e2f18ef307c600b284ec23722990f8e1f18440a0e30f6484e44538182114a3ccc34520e11336266929e857708dc15d4625a4563fc22d1c8430b4e3a343cc459d8c4a16742d1911f0d8148be2f9922ea50f180c3359286a4a715f4929526da4da15c2978c5d10d811e1601d8037088d067e2bb85d90f09067610d829880b3067402c819e83df08ec0f752ef87223fc2953c5f32009448627d92a2a13b15f4890853e8bbf10842ef41e183c24a9a418c3451c391896355862510622154424909ca5db15ec2ae52eb8cb23c8a3c2c1bd20ba1e1417850b1876617fc11890b0a56717542e98988a4133a343ff5153a2a616f49044ea1884a4aca08ecea102394ba62df826ca5cf17fc902509da13a1b020f6c1ed05354b962fe84ef0db12b7e2be8adea4cf059c0b6809302b549960ea926524cd4b8e1d8882aa5c305647e652df89f64a2294bc2d7252d4b7690485bd253d13362de84cca5b719b431b52cda59a3a9494f52b783524ada266c4fb09994b6601c8304a5af1b542da9208a2a719b48a94c6d9b0e34740bb8c6ca5ab21347b7503b8ce240ea969c7070da1447e88f8842a27b18b416286d507120da256bc79d10ae44f24aec95d15832b5c27784ed15812b5e56b84eb15954b4663f817f1b3d25764ae895109d2252278ec6b50c0e3c72967c42924114b3633684fb0de94b2e0ac8f2ca53f13ec7904da19c7631fc0c88d2c8c2f320469781771b41071e1d082cf046e185c40d81c72461268607d8125253d267e4cf857713414b261cf8fc4a58f05040d452c5846e48ca961c23310354b06301856aa57f00ec01c8556a57b10a422252bb823e041a7d7c6751f5d4ae639e87cca25f484431b41ef83de44ba95bc03702c93f261678fc8a56b18b431886a4a567180440c52b1809601342b852af8b9209aa3b8c1e30ee21d2a93ec5f124f94ab633684f920913d7e7af8468a5570e7477a52a9835e07da953c5f10af6196c2af52a587363bd2951c66d09194a860ac91429ecb3d940cd529fa10e045a94ecec503354a6e2bd865b0cf9154e2f18552a0cf0b541e0906722c1498e1e09262a53317d43064f95805200ac7ca529785b200b294ac6730add4a4e2d5836ca523179c19f528f863e0a7a935c0f324d54a362c892728fd702ec87447e58c0619ac2b645a98d621f943f5883110a216a41b84169816205a2945d0b502d14a2630383c51cc14a1e0ef856ca50b05fc6364abb8ba6173c55d52838052056a940d0d902b5411e32a9046a46b03042758c788bbf177c40c4d2582024802218c3d5086130ce6198d971a0206446284c33a46a34940bf8c329fff0e647ff526183c2498293fc07900ee0d7a93ec57b0c1949ee11e8382a4f310f421f85caa24f173c89352778f0e20d2414c5cf0afa14fc414860ca4eb16bc2de8440a4e7088c1af4fc5877e3f12805d00b070149c603287d308d149be2b981bb0aa149b602683f90059209e10c81f6900f201c413526b844a0b0a839c67320e50a6e14d8f3d054549a675e8f6d0929499e2cb8550a2d7)) (q (ReplayFast.packedGroup 6 0x449e0be8c8ea243193c23d502f87c240827efc0a125013bc607a82c28ff741e48d6459b8ff63bc481786df0fd2183c2cd8fdea23b02640ad50ef89de3c2a871c49f2242430e7678474a17b324c0bb8d48a08b196436c503b89a2400a80dc4a309211d263a4876f21dd38fe04380c2952b0484333911090a7106401d804701de3d4a381c3d908e9195607982c2884310845508347146a19741cf8569151a18f4871864f074a261454d9127037606f474289ea89974b2c2654421868e28d42108a7902b219dc184904506b238fc1a38a35084229e40ac901b0d7619dc8a1870321863892210c4211c7e0c2433b83592036296c26986bb0cee4672210d01b14b6134c53584210c760d1c51a8309217a195411e8fc9127a05142758a0309811956167839b09a610842ed863b0d56270480a898510a614ac296861f151a2a5432a8a030986051481d50bda036296c269863b10963dba80dd01b223a261431d8347146a438c85e92ff13d542f616383911cee21243c182eb037606f473c8a8ca0370d1c51a901b068e28d485e8a830cee1aec3818a6b096e13748f6c4fd1cb546763808e24a23b0d1c51a8237073a206c0dd863b11be237432e90e322162a348938a9aa21717ac11b839d103602ec1f581c92462111a871c3431f2e38fa860c657060942f635d8a832186134480dd01114f140561e7906e9f2f0e6c7c9c6572035280e3f492d48bbf200c3cf434782920d1c501863b13823e5c7c989850bba0e3c2ef86c29f2f0eac0a4863b0cba3dcc4f5837110561e742eb85db0fee2a347cb8a5a9f27052446e88df1f2602c61d090150162411c1f290bc9f2705247c9507181f61c727c9d071151919461d18568868f05241b186770612280c35d87010ca20d6471f8f731c320d1c1d381491ee638fc31d82cb0cba27ac5468a9b240e194c2f288490f061fdc175926f0cf90d1e0a48f731c7e18ec32e853b1f3621243fb83469ee70e344f546519406195c97f90c11ee60e247c9814908f62a0c5468a9b07d619427c9c657029219747c98f9a9ee74bfc33b86bb0e023dcc87184330d7605244c290c3071e38e2871c149151a3fa452d50c1829208cc8388a8d11ba237c058507194063dce0a4865d1ee53e4e42588491f021fdc7c983d908f2125c8a58a9a9f27052429f8a9a9ee7195c31d8f731535280e0a48f9320e22a8431e863f0292234476e8a02a0e318fc0a489eb0cee417697f87068b4b0ed42d2476184021d82391c4010e45412e04791ec89e7062c2794abb8ba22aea0dcc2d7037140f62ec905ca06b107487148318c96412a265c39f02b20e14316883109953fd6021910a891704ac2454f3b8c5a3cea402c38b10093e4e0a48f93154102c62f283a1202a074c137904707ca02c49084f9382923e4c3278f0d1dba0e8c56b8a8d029238fc32e8ff50afa449429f4ff582922a6a7f9c0790b3120162ec905d037a20121d2c3a50bd239927c9c6771ec13dce811847b092e41c27b0c7071df3193c24f84769d7b04b438e41e186e23d840f04ebb8756246271fc34513d51b4e2f486d2978b19ac9604ab189ee3ff2530c6fb153123461d1930290fb1c24966483f80e600e4038835f05f920c62da86d48ca3116c2308ab08bbf3d141b845cd8d6a19b431b84951d7a04f4468454f934a0a9c4b54543868a26921b8c2cb1f250d1e33e8319951a15f454d42ed81f643020e5c64f25a505261d7865d02923b942fe849d14c9052618c863d0c2218e40e5814910b20bb435892210ad225ec528822f0bbe298218cc149063219440e582ed075e197416583470ad20cfc36885cd10aa1e6c2a1897b045e0dc40a281670977147481143478632052432882ed0dae19dc96943198396052442a879b10b23e0442b82ed075e19743278e650bc20c6497e897f2262279218cc97b226227820e5c1490bd20bb4732414985da0ebc32e82cb06c6052497c930706323dcc31d88570fee20c44bd81cb12ee12ec7cb89728397195c435886d0c76215438888570fee408c7cb847b092e10644b983e50cfe3dd41a1897905fa12c40e881cb010614f441f4319829218ec17683af0cba0b2c2a7834709760c644188a51017605ac0a2902f17890c66165865d075e18ec2a792f9071a215c3c5831913c221f42eb903d261627921a3c1490a9e18ec42a871110ae1fdc176865d068e195c4188a6f118a231c811847b092e106433f912b06863ed488e830102ae3cec5288f75178b4bfc53d48318c76175c2a143478292153c97c838d059619741d788570f160c6442a871113c2400c4f28ef9068d153e97c838d0c76215c3fb82ed075e19741658831068640d42a784bb1f2e27622a7c2ed0cba4be41c6863b10aa1c4442b87f70a9e3fd444ec65308ed153e32985e5257e126c2a88f4f0a9e22044ee81cf039227641f2853d1eea277c3f8883f834e059a418c6530c76215c3fb92f48f4f0f4c1f641c18ca622720a4cbc50f4e052454092ff13d1052642a879b10ae1fdc3c58783075e197416583450c7e44c491f8317062a19fc2088207025612643ee87d50fae1d1439291ad05de070441f9055029204623d3c831178a215432b82e10cee1b5c27f870309be1e6c17683af05960d8c18483cb12762f247238e2f19c2210411787a708ed20c633b86d709fe1c0c1d7883106121b5c1b183ca978b) (ReplayFast.packedGroup 6 0x2d9c05f93490daa17042e186350a6614e4315815d2682058c1c28bb9164a16547fc90a90a6614e40ed872d16fd02fe2e083ef08024d242e186350a6614e405f853d0daa05749a08163070a2d3458985951ff242ac0ed8b430e5b0ba44eb89fd071e25b22cac5330a6e165236ac5c10a6616c429b84450b2b4ce41f6453d968214f406e85c10a6616c429b844515d60fb40438439015210643968b650fa61434234453d807616c429c85370c5639ec0b08b310daa1654480853d129a06440c78b6916c22dbc31786ed09fa145c24945959cf62cc458a80dd0a7214dc5b785950a7a297426984d1235a4ae423445958a6614d4036806b0096263447b93630d2e165205fc5c1017e00ec2d885390a6e05140478fb5177a140c286880509aa134455188f1088a45347fc802d01f2263c0b1923b0eaa46424c7c98f0a662b0c2e186350a720e148558a3d13f2076c1c78f8c900b2ef428685c1028a3ed429985b10a7218ac4028ac3158a403c9ab86d5131e27e40ed81bd16aa2df40b19358900b2ef4286850309fe17040a28fb50802037431a85330b6214d429c862b099e2bc42358aa7088a3fe45548acd159e26642ba847715ee058c52290ab13fa076c59082c90c8a201257bc5330a6a2dbc9c28b6a9553023c05f934116ca2da491d8b1523221ccc39e91ad09022cc2553c5330a6a14dc1f68aa9154e2abc20d857517a52bc60478145017e03743e487cb0e5e3d748f7904b0152051c91d8a4515e22bd48eb8af6948b170c31a816326820e14522523ba6d64e245b24bbd8a6614dc3158bbd086648ec1f64bbd8b8205147da840101ba170c31a84690f921cbc8f78bbd07120e14512814714b92ef606e846903161f2c3d280bf26b605142e085330b6214dc20c83ed088a135c0a38bbd02c64dac9c4c48116d12ef62e18635070a2d7c5de8519147d2f8629a8ece973b2e745f05387889a2f3a73dc049020239ea9c2c6970b1d4e0e86280a68eab1d540a6498d8c5e01240268492931326344c38988915322a453f53658e8a4d92454c5330a6a22a273dc5390a6e00dc73d4efd842e0a1477e538181120384053521b8eb21c9490d537f85123f529bec249037d4dee174810a8023440c2ad801107e94de606a80cea6ef039c0cd4625881a189299ec2891aed2de60a087fc860318d4315933d06022de29bac2050622078a9b9c5770aea2a5a9b8c17715fd4dae9b5936f82de05c457e4eeb8c1a3bac9914b8d97520c345c6536d8a6a14e410b81f8a6d72cc40c18b00a04f051c27084d1204d4d9e9b380c2a6d3021c3be53678e5e4d963ab8198a67f4cfc54d536396c62d5c2ad8b6aa6c3050c34d835ea6bf1a6c1ac535d88422a7a150c5c30c6a0a829adc62b08ed482681e920922612f4e5eb862b0a2214345b58bd3268211ec9acc4190b8214cc2d88537088a0fb29abc533201e18d429c83a321554d565508f7314694d4e2998535044e106c2ca535195d62d641258b54a69f100438e534d853a0f329a5c69708ed130621284c0a69318ac23d50b38a222f32150c2a10709208e31786350a6a14e419d882321654d1e1739106a68b039497e534381d6020a175c2c9071a0baa9a0c5b10c56058c36a533f93820a9c4c24b9d8c162e7299ec5330a72096410e81d6a6772dac3058b58a67318ac91dc41908ed433e004923a9fb30404867455f8cb618f42bb8fd90abd4cd629993348deb13e437a5337825a066299ac6532115427e991857d213e2122999c9b3054e25da998cdb70a16396a997c64f21151a7e251869e9d034a5c740532d8c4e1f7a726cc8d089a3932995ce4f089a324a7c4cef70e223e243098f6ea6530cdc16f50458bfa4112335c6030cd64ac296ac5dd25a94c9e085800f038549a63189268a64b19d416b863689cb28bc49b8a6509ca4a8453e52ef8c96422a8f8c669107142de21c844f216d1e1602691f08b9317242db8784a52705647354e91a5263a421f9c1331ee1031e032871b0f861ccc06383f2a31717749774f6f89a63dba782d18b07e920ee0b88c8290173c14405883aa25f195c35b85c1085e44ba370c65f0dc1130627584c0a15f14ac2eb8efb1f353cae29a85330b293b9679581a28db71b6c7728615215d3b96772860f0db54c8e2e886c2a6431784384531f874a1c221aec22706b94c7611081d6a63734b40bb8c7ea633197c8ac522d884a48b273dc09300591e8e35b86368c47188c30d83b30f4639ea98bc3b509de1b8298ac65700720c0a210c421142d496e32b8073007201c492d526f8ae249bc2b65313818226fa988c57d0aee2a3a358cc7d1a5205dc6cd45fb8d6217ea987c4dd09c224b225fc147209a188c25f4821871e2084750cf451f3517ee2758147084a3a843cf87e720aa188c262455d8bf615728aac65b22a911062e48440958f13945634fa98cb23ea2986c3b307722812985c3bb1415452e274892c9f533ea48a5530789d22892129c25301c20942981c4970a514bf609981a31e560d3a97cc4e720b14bd677086dea5ab08b41ad50998dbe1b742d390989d4308c475045a98b521312843c0fb024a421a965c4e91e151e563b2879492c715d44b152c18be61b7a95fc12d21914a0642a90588b4719842d1526f882e08842cc523f8b7e1bda91bc0ed019948c62fe84e90db144a632c912925d5467653a857d14dd)))) (q (q (ReplayFast.packedGroup 6 0x1004022935b028616c401e8737133e4d242ca85c1088a02fc235812d0866106401d80b91d4e26644c9898d000a2d1c73d8b348eab1d549ad8737133e0fcc24f88a887e711ac9ad80bf17ae2f4423e848307e50016018840f0c1611bc3e6873d00091d56251935a8e6f4d6c29985350946163a315c0e5034511ae9a485351d9e4d242ca8433017e00f458d80e516461004592851108d611bc3e9875f0fa21e042d885c1088a01640d1805f024e0acc58882731cf62c4c0b88ed115f511ae01e935b163614cc29a860b16564e14593403da69216542e085b1007a11121f9cbdd239a2cfa182c0df233e041e83c91ce807b02fc182803d0a222c9201ec305007a05849ad80bf020e14442858b0b16a22f548cf847d0e7242cc3978816820f02fc0968305007a0584079934926b6106401d8635008e024477e8eef01f2041c09e848301061d5485981ff133e4d3a182c0bf01ce00f40b093490b2a10cc05f8305162642d457d817107e61cdc39787d30eae066c030846917c2113459143f3817e4d2429a88171d9e2c8a182c0f3237600f40b080f30a7214cc846934926b6106405f803b060a3d4c1f9846b0b0a2cbc29c8533211a4d249ad80f3007610647a9803d02c2223c31a862b060614d409e84830106089410b8b45169e2d4c22689fa8b0b03f40b8917688d702fc096935b160a2bfc5818afd0416120c58480450802264a1f9c0bf02220fca182c0bf025a0124026830507e703ec8bb936f26e10c169a48595086602fc59d8afd165e10042c2403d81e614e4299908d26924d6c20c80bf007618d4315830507e611ac4298f5301ce0124026803d10462cec57e8b33167211341748886904702fc09686a7235900f6026804b007a012405f80e7216602fc288840116fe2cf45c58201131911ae05f83f3025a4d6c29c8533211a11ac5ba810f0e7e208c4cf85110a162dfc5d38bd5041611f45e6804513f3100479749d7880a3cba4cfc0e7017d208e05f80e707e602fc09685390a6642345ba810f0d4f1c948db43f3a6924d6c29c8533211a11ac0798419017e00ec592851101ce1a9c024813d09063d4c0418b23163a07fc022840107e51a9e05f80e7164a144429c8533211a2c5c58886a710462dd458e936d04162c6418892fc8d4f02fc093934926b62c9428880f30b2a10cc20c803b10a63d4c57d804d02ee2c8c20086a6933314cc29c8913211a2d224cac0ef26fd264e07e871c921b002c0f14909844e3cd22c2c1710b0921c620684691eb2126240bc17123dd20160d19213055d1d56022804317111a9e57d8b230b0b11347bd446b806200cc58b4301812202640b540bf817e11ac9a4862b0602147423b4301860218ac4024301835214cc29b807b1325042e0a0851d035102fe23580bf26922c04180841b0eaa042c29ec69926a5042e9a4846b017e2c04180841b0c56042c9a58f2a82172d6c5ac820f01d22c5409780310a6e14cc20d83ed008e00ec2e085b10a72086c1108b5716aa1a9c021853d16ca1114048802d01f2042c39f87411e5e460c757831109062cc2180cb6b081e2c542c28aeb01c6205c180812f02622d6c4298b6486030c045aa8efd16ae06b40218b6b041a00cc01d87170e4a21c48658b4090e33bf45ab80ef008e02647ec8b311fea0c4c9bf8b60902f161457580e3162a2dac207830116aa0834023803b0b8616c499d935104d621c40b28fd9131a2cc22c2cb15008e00ec29985390a6e03ac048802d01f2205c097812502622d6c5988b650832214c1f68b6716b24cec2c285032711205e02385370a7200ec048802d01f22c545b5830116aa0834315890d01d22d6477e8b57035a3b441398289132a205c08587390e3e440c4848b62902f2c545aa82e90d4e205c5af499596c22d5477e8b57035a03e404880eb162a18d459881070626058485f8b5f0e724dea486cb6b06022d54106840f121a011c29b85390076024401680f90e3a2c52486c62b008a01045b18b311213120c23b430196d6011c01d85c10a6616c429a85390a6e103c4ca8b5b04262c541808595025e2d6499d844501d2024401680f9133e2d944cc86770e3a24349b989089333128c4cc499f96b62dac317862b092e19e43528999a6762a5a4cac5330a72087c0eb85c11ff216523dec0470076170429985b10a6e10640a183ed26861112235c0bf08d516162198b6b081e1704299853501d2084423787cd0e7a1ef40868109235a048c0978b3101062d6c2418219043e4d8c5aa8ae50b0a06f47fc899e93270fb42e085b122cd11ae2359348931f3b3c24a47c98a1a4602235c5c10b62165422290b5161902fe9a480bf08d64d2431584770a6a3b3c22793870b6214cc29b841907da170422285190e5b03c496342ed824a0bb22bcc4e312b911ae29a8ecf089a2d8a05fd3490a6a02fc2358ecf16c511ae9a485351d9e4d2423585c10a6614dc20d83ed0b8618d429c862b1ff21b54591931d02ba058c9a08b7b1d2e2ecc1c2872c88d7170c31a85330a6a2f845e88b230daa1654219815d0176058c9a08b4f17660e142bc846b159e28b41c789948af32b344c9838f148111ae018840f01ba00fc2ba857908d63d5c3e4812502621cbc59d8bcb212e062c2408bce931b0494838475389721d4a4b6c139035120160a084768eab14cc29a8ede8a7b18ac78940bf817e) (q (ReplayFast.packedGroup 6 0x123e1cf85688853128c205414991be10a40a486a9118510a64618149091e1cdc22d8867105e10a47da814520260564488890b114e208443948679162230c22a81498e6e230c247801f00da218c47a8149120220bc1f69120905f123c21485e71f6a4af40b09238829320bc42a87110292238c73f81452022404c452886f10430ed4410482f89ce013435692f91e7e23dc44c8e6310f11cde39b88c308aa22d239bc48f1fee22c2354c45b10d1124e02680490946199c249448f89fa237c39b88ad10ce240c479882f084a231445988cb1e16215c42a87f71dee123c026804902ee113469b448f9206219c026804b00360064023804918ce30e40b78c47098a056c309861b265a123c354908b092e29fc816889a9197011c024817d02f230e2462c06900ce06a2456c06900ce06a439b88b5115a1444459c04d008e31642268da8915b01340238e4c91530cb431b489f820245447ea4897861a26a2449c27504061d22181c6570605223e48781a88d1f1a3c32b832106b1221e0768e9490ff04ec18e81210912444239ac2cd0e6921d6126938089bb15e44ae84dd12a91cd633a90608b0b1014039411982de04621f8c0d90b09031639a87bf018a00341f8486b825e0b9c1a7485f87a20ffc1ee484f805e038c38c47d187a246ca3bcc17f03351c3e01780d70e1d1d7e33486a48d3f199c7c146458d720b3c8ad45c980f601e42cb44c3866e415c19d440b8c9611da1d5c45712550bc63fb878b0cba0d1498083150ae64a1a175c6670c961a7a128c5d5045a0a9c1284253871608bc16481bd0c8a1764425884910863e043bb87831d1a39bc128825305d60bc41b7840b041e04bc4c940b58bd608e405a826a860f04ec54a865706ad01d619083072122195c54a4073806641f2037c657227d00ee2308457147d00e63d088510fd2213c261859f0d8d00de00a80831ea608943504035806a10dc2038fdc802b00e401b801510ea227c0379315058a0b3401d83ab112501be01c889f00de187442f803a80df0d0c03a80370ebe0e2446788a9110e190484f88ca807701d401b875f071200e444f801510ea08c445488871d420da201cc88f006f1f4446b88b3115a00dc435801510ea21fc01c85730076232c3bc88c48073232c44b88b310fe1f442fb88d7115a190c2e8803710d60e441538eea806f00540378073058200dc01c85eb0b9209aa474cc731bfe09ec6eb48b39166115c46548e78c864bc2472c5d125c523860be818f19fd23761738d7090bf005443a83b110bd22fe33783c11f0922a63e888d691471bcc2d786cc8aa7195c742403b807200ec2a946db871e1b6a44bc01510e9223e32b8f9091073c8c77092f090cb17cc1dd90048f033a3473384e7076a42622d5c5f30c1915de020898c829319047ba4015802a01d601d917880e317cc2e89158802b1e0400a85ab110e223c32c88bf11ce01c42b9886510fa2382038c5ab117e221c44780150cb201c4037807300ea052436a90e111d215dc45441498b5622fc473888f110e0054038806f112e052445188dd11061f4447788eb09a223940ac92b691d7175c31e86c110921fdc8b488ea917f1f44443888f11da22fc47c845511fd23e62be80152056210c733887d11f123c643e8ee1205523b6443853b002a1b5c03980750b321c1c01b803b183a10dc72548dd859e496a454cf3f10cb18f401d88570fee2192447c5ab14fe23b42308a96910f23143298f8690fb138c82248658cf6125c23a47d1807644822d5c0370076110a00ac01511b9005e2e886c6802b00ec00a912111ad005600a8781117d005627f86bb007601c40378037002e00540d481650b56056c23d864b25be21f22d5c03b22f21f4225fcf410b5612fa429c5db1f8120fe0c581831a11208e62c818718591d7e3af883e8fa300ec23a87d11e06412428b87d388f6193c38447d180761f36313847a8f7b35448418d028eab021c06b93831c7d1b5636a808310be1b540418ed70ea91e9e33a8657059a1e8a3c0c03b093e11d23b8c5d11e0d1d7e32b82cd25b11d5626d928911b91cde39b84ed09de23c239bc86309d2219236ac04d0092136c33a84948b8747e42268f5e8b83104c3d34595938214f61da89ac88d705bc09388fa87e715f42f985d70cb23c8c42c920522523e048a441f7835a017402d87730ece1ec40f3917d068a160a02cc50500b102fe3b88116807b1c943ac8058800b267c00286d52691001600280bf0a224d249ad846b017e00f473d85c1233e1cfc0fb8731000a106424190b3008a04f4024812d006200ec20088171e5e2c2c0ff9342807b4d2400280bf08d604b4018803d26b60fcc39f8595172a2cf4285804117aa2f6423e90b308023cbc108820f17ae14f45d34595800a144405f43f3800a02fc288846b235a2cf20fbd34908d602fc392919f000a165421981f7235a0fcc2e08e7b0a222cf22e0c005017e14445a843f3800a4d6c05f8af315d214142408af483ef3d7439290cf0151001601e93490b2a17042d88445133e1cdc00281f7172e0fcc1078ba883ef001401e840f03ee084c1088b9083ef267c235919b017d00162d88737133e4d242ca85c1088a07dc00283f387e60114200875483ef00f49ad93490b72170c29a853903fe244c3de81f9251e07da3aac0bf08d604b44c9898d16a639ec59f40058eaa) (ReplayFast.packedGroup 6 0x2dbc33782cd06712dbe09c8bab17522d947154b698cae2da497f83a316d710a49694b69a5fe1c147154b67825e44140874b658cae048454a82d325fe1a343834b63997215dc6854825904a42148d64ac7958e1acc27f86b50e092d8635a86b30e092b1e5ed850317bd253e2708ac689bb13744a74b5f880e43c25adcf5500e92d665ac8b5b0422080c6ed4b5b96b2374c1038df696b30814109820f1bad2d5e6ee82031bf12d5610382131af92d4e6bf82051b312d46873885e818f00fc2268401018d2ab609e878493570b547d7492385ba49a248dc9ab12460ee448d49ab877a0eec4d54349952e118422d8aac82570d2418b812b0cfd2d3e1f2802c969b15f49044b4999ea35440bb8c44968f2d1c0c48173030a30b25a3c7bd02e205bc61a40bf84ee02fa41fc823107e05bc0ba8c38968b24dc5a1c93108b624b2411cb43107e208a5a1cc3f19e206446a94b3d88c225ca3fdc203041e344a331c7fb014d191e097871c8b631be432386630b621b342d784f90de116c637c86630c8e1acc59e813f0d9a1b442d785b10de606a48d18636968331d42268e06967f4cac227844b19112cf637c8fa49677082c1078dc0967310e42269114966b133c8204b3387c200b23f3c5dd045a1aac2128601166620643f3884b1d36184c81b4b338c3e184476c44178b1e105c767916a8aab0f942aa4b318be215ec8aa4b2f878e3d1a29ac6570a6a19cc8994b2b846614cc2f285ca8db708bc36d425390963e04129903c919f10942fa88ce964b17cc117838f2289095e12b81b103a92c8e31684789643026404f829e850f04bc173932683f304f410c83250f0a07e476a84850ad5004638f87b9002109560d782870096106c2a48eb704aa23cc8d0483f82e220fa58ecc411a9a05dc6794b0980462c2258dc1b503f124a648f8929122e48244ab4b19825e04cc64c4b179db616d47da499188c2264258ac0ef01052c4e07180e917d12c462a49136961b01240258336961706dc1218b0980420b7a523c04b0436020a4e5c1b303b515e627f8578938f272c22b89c69477084c0998ee506a1264622b89909473199c80d4a37807628ec523403b807628e422d8a36960b35743058d6e9607198418a4b019b2635d41738cb295ff00a401582de8af315e47e74afd825e04dc6724afb82ee311a57bccdf05ce386a2d1c643071a168a2cdc1591e5a0e1a217c3b509ce051c2cd442d885a10bc0164af58cee1c1a579c2d103ad2bc632b83530d412bae1078f7095d3001431b4ae58aea40f2568ceff03e90a6e302823d077e07cc83b829b01320a8a567c221044e0c0a555d0b108ed290e251849f14fd287617c81d4936308d4906494b81be11aa449c0fd268d216e4499192909b00bc0708f2e8eab06243aa4821871a2082420c9b108b626d23a4c45713610ebe98689a9075e26b20a6c0ff03060532370c22f24a61e7c1b646df94aa0a9c4d74665809606bc0f846498bca192205fc2030e921ccc0618009001602fa30ec44f0191179e06b8f65114d169e26f885b0dba137c42d86df0cc2137c42d90752582213454b86e1151e1e842d385fd159e187426786650a6a2b4450e8aab0d66191c96485e7148644f431b461d959e17f42d386610c3a137c42d92c109fe1b5c3d084b7143a252c27e88411c820efc5214acf89be216c96085fd0bfe2722426c85b109a137c268906a8dc317e43704aa9959e13ac9878aa914c52b3e98789351553136c7fd8aa9158613ac52f86fb14d12b0e49886fb12752aa626d90db0752180c8b0853525121ad45548ac3123224dc2e8882b0e6a2472561c4db0c06458486d8aa9075214d494486b509d626c453285d110561cd44ed4aa9944a13ac4934aa7842a4aa2551d1c3010e4e0a522c09701790e661cc82cf208d15962b28e92948302e487a43e381660f8a351c64b095e1bf433186a2947f087c1ab4a3d8c9612bc23b474da49a005208bc18502520c3c08b874d1d4527f6511838d13b101d609d807493f706fc17487650e7e112200ac015225d1e1600a878493f30054740499f802a442a058c01501611fc600a87f09333005493643e3802a0f8a4c6c015252d255600a92aa9227005495241c7802a071a0f8c01503e1242e00a92109207005477a48ff802a3cea47dc0151f5923e600a8f5a91eb00547a548f3802a3bca477c0151d4d23b600a8eaa886f005474f402d802a00b2041c015010510d621a8439086e380a21acc0b086a3022346c6b525b50a8600a839905423ffc16786b90cae3e5c2a984770c6e1a3410f832323b923ae97a932291c73c040c7817d1a19045e09481168bb317649154869808a21a2449c3131125223e09f888e88d703fc23548d78d564b52467c6ab215d161602285848a7b0ef429e45798dae15e2465c5392649188e2ff8622916717f498b400d8c7a0032224c125089122b610091f48deb19b437a48a781ae38fa452c2d92575226e32b8eac9133195c89a419f8c7e067a43cc6571d2d21ce96f92cc806b1964923400d8cb24922003c015083a08947ad4003886e001c39380a90006003401a486f864a3f42434c0e713f1219e433893a905f20bc6d28dbb032a3172433c927071e2452417c82f1c8e05f4649482f830205fc64244e389ce138c49648218e221e6c16491170b420da239bce6f150d1aa69758f9d0a7d))) (q (q (ReplayFast.packedGroup 6 0x1e5c1a886770e1236f2189c20f01ca0c4c18492fd16ce0cf2189c0e50252083c18986a516ce03ec1878311219205bc0bb8d571ad6312414a83c68d4b0394094820f195205bc0cc875b0f260d4433b86a486270394094820f062646b42bb87250eb211940d1431399ce14441898129041e28a4506862b05960c3c3ad903f19be0e240a2816117d61cc48968fb1197a174431d824b1fce25c2398c273052a309c390c1770bcd12ee107814d0746045c17092ff097604bc5b3810f06121d0439287970eb20d4433b87091b7a0e8c33b87090cae03940cc8d4b0e4235bc0ba8e5f090211da390d17f204512ee0a692ff09751a963848cee89770e8c677834f88521c2219ec51119cd053608b82e1029a366466a80e5025a078e08787250eb2068c2888e22829b3ad408b814d067a078a189c129041e0c4c5b391ad06221c946bf87590c550cf6094820f05c2052c19e803116ce46b4188873f1afe21a46f3433d9972339c2888313841e330465c83112689078e08b81e302cd0c2e1868b66842b128c352409f82b60f1c04c809f0539078e170820f022e078c097810f0e7e00c475a82cd2046052c8bf8214855f1c2438392031cc9085668588691a71052e026814a83c73ad416691e719423db4811414d822e3ad4166863105fa012c7698e930ad6052e0b681670cae024c23d83d31215045e17081e3022e33540a5816302be30446b18e2301c203f4086873f0e5247420a5ccd500963ad417e8e17059a0854189833d1a4e304412680e10cc6021c0448c7b2416358a08bc2e10296045c18482cd1d6a058c0af8129041e2d9c1a78beb1952339c3c880e101123d748ea411782963e5c0f182af0746058c0af82e1022e05348d687410f2e1cfc39483a907420e24094820f16ce0d44185872112e21f8c2e8863b1fce4e0425d472185c2083c0a581291f2e078c15783a302c6057c08b814d235a1d043cb83510cee195c19c84bb0496374474982f71d320f2a25dc67702c60e8c60e833989761c220a6c20f17d632a4673808901c20ce4153824b197a44b414a8c270306229c3988f5d0e4202a40a684d312750ce60448b8b0ef9045e08b91ad0e7e1ca41078b67061e35ac60b8e4301c24742157c14b03c6012c75a91e705fa18c41688ed3042a3a4c896856b067a0ce489682730096085419e8295164e46b439f877f1da618c4749856b041e05ac10a86350c66012c32b902308f605043c283d301aa242c15780a1048a152c75b4b27841e336c5f58c27049a4da219cc2a5067205aa19ec65715560cf208bccdf195203fc08b43398cae2c8423d83d30059052e10782e102960c245b38b6e8297083c0f18f97054a052c59383a30cae0ce409782e1021e1d043cb83510cee1e3c1e58b7b1a952c9e32b8f97067204bc170810f0e7e1dfc018820f00960bf41898215225a34ac1398295187600fc06d8f2f07fa42e45f8833da31a408a19ccb271652328409c8b688297083c0f18339025e0b8408787410f521e5c39c874f16ce0d4433b833d0746058c0af814b0f1e3d1c74983030c620b44379860703f91e3e97f8708829719dc1a384210e0230746b78e49011203f41dd814a867b19dc17082fd06263a4c695833d1e8e12ec38483a5072b15a475b433d8cee0d1c1ca86bb0e02352a19ccb291942337c5be8c2704f20c4c0b1815f17d632a43aa824b197a3a4c17b915a862704e48f3812083c7078c1898bab17521cd2189c33903c6376c66a82e1054a2d641898e1b1c563e5c1e38273079633548d6873f0efe1bb4713833d02be358c71184c90f1d0cf670b84bb067a18960d4814120450cf606a80f1055e0934608431386262dfc4d08e17030a057c6b141e38672078c8d687410f2e03ec09482a516b23e5c170910706a20c2418783111bca0cf46f883390dda18946f6815f1aae13246f4878f830e12e449746258dd619dc19c91ad0e821ea47cb82a505c2377c1e384bb0e121aec94883a51cca0e5c2db824d053a4284601433d86120f2a0f1c33d19820ce41528b5905c218940f18cde867b0ce408882cd067a3ad4334866f07461c0467741e3862204a4170834f0f1e1c7c3a28f971712003c0f18b8b84e60f1a5c4c129023518961888129069e1e3c38f82750c4a4dd466d800f02be045c6544b7fa35a1ce438f831304ea26840f181850016358c0ae8c11049a0384331462582520c44751878f0e3e09d49ba800b001e045c654815d24962faa19ccf9706723354650862506722dbe5948b270e69189609c8cc116522c9c1528b7d184e09dc3128cdf02422dfc1e5462587520c3414c89a886730ce47cb82a50c4a349c6ed8b6f04ea0ea45be8299135a0eb475d4b7d827203b45bad2ff0351189619c830900620a945ac8f9705c204bc08787410e4a1e5c3d483510cee2dd45c48b7d1a660f1c6a58d1700860a9417086eb0c4a1c2435d9291074a0e8c7328d2b0b6e0e5c14e824d21422fc2312c51d0c4a34fa5bec677054a2df25c4c6b506122e341868d17027204845bfc66d05a641825bac67706123e5c5bf830d07962dd25bfd05d1be10ce61528b591f2e0b8419c8b6716dd2df609c8b7b02420e8c8f34b7b8d6a195c09c812125fe19b43848b9d22212dd682e8e4896df195c5d48bab1c36349c09c873516d30f2c090866d22210ce61528b5905c20ea45b38d2716d2) (ReplayFast.packedGroup 6 0x3ac7cb811711a2434418182cd002a4bfc05181a9078e3d1c2e440a39f62174499f8b250be618ec32c83af1fe1005632b8b27013e11ec07590d1060618c4162815f204605040b183a1083a125c7cb811711a215cc15282e10496009400c823f25fe1f8c0d485c901da1814051829f083e00541d483890ac61e3c2ea8609007608bc1b4879f0f3a214492987f70b5a184433d47e3a47a47ec2cc409f822e3e9404f45938cae2b3c74c8596813f2c9c08b88d10742027c1c480eb1f2e195c170847b21a20c0c166859325fe0f1c7a3858f1cf2271a34cc6df12e518d615389bc8b273ec499f83c9075e2c9470e8ce10c76083c9178b6681ef0b4c34c859302ca08fc04c829d01ee291a04fc1171f4a2c9c0759023083a045c152809f0fc5158e53f8a9d14ea28c48138938813f0b3416986350c660e847cb88d10cae11ec1258025033a3a9404f8a3b01422ca40b2409fa47a02cc2cc81650436055c04f419d8cae11ec31a83a1169e28ec2b18165167a02440ce456381322c842b18298969f48f4059858f02ca181459047e381d6195c3f18302964b4d7454e898114622c945094593a47a164c47f424ba1a2092c1814b29948a025c4cbc06712151a6691e875b0b2701ac59485928497092c2c786991cd9092e302824a9317262c22b8996967b18c431985990b2e0f943028b29012e242a593c1171f4a2c9a43bc877054e21b22cec083003e1672594c60525612c9e0758b1385fa195c3f149c3830620923f1d0d108f51e3e1c489790fc624544b8902712ed1a6603583e51215092e318841b2562242c1e983e51fc615c208bc0eb0cae092c34c89c301d6092c08b902321be1e3c2b487928f1f14740b6424b84960e8c07590230d2e1e3a556c3a30f1d28ee2a285ec938f12ec59e84610dbd271660f8ca502ee325a04ec23f013a0a720fcc46108ae297a08bc0eb0cae07e434c811713870e8c179870120463a6481a411781d607e4152811692eb270c4e389c490eb02bc4854117a046437c81a81170ca2195c860806f1cf218c4168847b0f4a0f940b38093005a019c958921711f507e607581f907460e84811841d0d2e052c38084b1022e03ac32b830305a60b4423d887500f2019c0578b4f0b3121d632b847b0d6a0014075839700d61d6c9148545148a181c3a4c74912e6115c4ba4749854e1d2436f475b85a602cc47f43978b2e19ac041424b81d607e608b82fc837f1a5c38441178cae408c23d869721a103ae1528117072e1d6c58280eb0c160b8460e8cef01c203f4086873f0e522e1443a824b1ba20be471e40eb8c1603ac0788163072e0a943ad8b05022e04fc1708cef01fa043439f87650f6a408c0fc80e91cba352c0df821f0f0a394420087d10aee392c1018419147506fe71e8cef0cae374412481bf155628ee4778fb283f3408c170875b19de0e5c1528b0501fa043439f87b50eca03ac0788163022e012472e8a3b03f2087c8c68aad083239443e88e4a83f338f467790c11ba20b4412481bf03f23eca51dc401090639424ebc65715d11d6e3ad80eb022e0e5c0b583a30f4b408c34d83388eb703ac08b865702c603c4811869b0a3a1c2423d8aab06251d46026841301050e5e08b80eb027e057c0ae83970c161d4220ac10108291d4600282e1183a33bc0708e5d1c7a2f8c21c824d015a1c9c39e8449021a352c07c84158e6a04821cbc60b01d6045c09f82a902ba057c1cb90230a3a1e4c94883a5082a0ab6074872b0aee0ab459e89788e57117c2328a4e882b34ac6a28bf1087209344b942a9855210a43598338872f05740af82a505c22c4c5f58ce719b6093421c80ad0e561ea4811851d0f261aec1cb42a9800a1cd45b240eb81d63a7417082a90c16144472e4351890245fc56387348553182c74e835119dd052e1d1870881d703ac81181170296059a075c0eb2046045c0b6814b87464bfc3c940eba046045c0a5860b0cae00140b0869b197236d45b682a91a1646b439f87b501d6105439a847b0e1249fc189441587fa105420c8dab0fa2369a075ccb9235a1cfc3b281611b3a050c25685171b721d440c88c5b008e03ac04188ef043e35fc9be8d788ea332e4176c2e105d9187610f90c085532db439a917e8297182c002809302c2408c08b869b05c2275c0a582a90e122d8494883a5017a1cd493f42a989fe0d420a5c0e52046045c1708cdb19ce328428881270c561d5c3ac872f0ea21e940a587930d764a441d284d9072e428422b82a72126309a0a5cca1024e339c288862b0eae1cbc07281172046050c256851719d605ec0a582030552330430e88ef01d6309a0a5cca10a2e33ac0bd84ad024e339c288862b0eae1cbc3ae8b2901ca00140a1814b043e0bec763875b11de0c9c075912d184e09cc30e414ba18232f40a5803310d2338a4ebc1610d36120469292ff090a0aba3adccb91942330466f80e90eb5046e07d811a936f10a41af48c1825a4a7408748bd880a15da42dd1a702b51e5e4bd82a7136d1e4e34d87088efb352c0bb8c948eb705e442d473199de20946a546a5808a275a25dc979054e26d21a8c12d021e3b143154313a5220e942b4922883c70a5489641178c16045a0a6c133118228ec45e857f1ee1045e08b814d1b32039466a812d05c2078a0a6c4bb0252083c0a683a10746045c7cb82e125fe0c4c65c91ad0e82)) (q (ReplayFast.packedGroup 6 0x274175811902da0e8c01b8165013201cc81186b1002a23041d1807300d6195c00287050f262d840a582d3059a0b4417b88ff121611ec114855507aa0f4c2f68bc503fa181c148407380d6195c00282bd043a0c0c31982d311fe242c23d855507aa17b48c440378232408c01b807325fe05b400a82e1138e1712039c119006e05b41759023013a0af411183030c62085497f874c806f04640b682eb2046027400a872300fa01e403580810cae001417080f7060618c401b872105c207d407380728e474bfc08c8b2c8de3118422d893e823342d408c46859b1635346c684d78972135a0a5c65702962d84342863682330bac391816102320054590836882330bac811830305a60b347b6811880231014008411985d60204811865700f201ac18186311476085c3ad80bd012a0af404e821d08f648a42a885af05461c8c0b082cd07360b8408c86f0902f355462e81831a19046623e8119195630a443c8cbb194603647b14119938604b408787390e5e1d1440b80fb104a05dc08c8c4a902f33ec61e88171a751bc637883ca9387355462e89c31a1928ee1758303013a18c411182150e45271641f89c4842b195c10a8aac8e4701e4035861d0eb623ea175d023013a0054391816d02ca4bfc1758b2d0d624964460cccd05c2364469080e715be1122358c099008e0e6c0808481090a2b3a175c72302da027400a8b2514760bac00282e101ee0b0c06a872100e607d65fe8d0d1b6e31740fa844880e700c402782e1025a043c39f88c10efa103c797807304261ac494682f917061cd2460c8c1104a14446a3472190f21c8251dcb2525fe1c8c811801505c217143a682bc8cd319a4578474d82ca120402484851f561d3451d8dbb17fa36dc62e8503158242da51dc481000a0b8451d812d021e1cfc394917f0e6a2f6c57c91ff161d28ee6768c2917da28ec67445c5890236446668e0f1c2214142e24b2d938e05b2594cd8f19fe2c9e2078576964b1c8c0b68b21a5fe271a58ec50b0a223232589c511193d2b7e39f812d1c26303c690840f008243dc03982131b820be46fc4acf82b61d363a684c6947710e48064721857a09cc6148cbb17da328c0938720932f04cc0938c9c8b8b364463a8e1102fe1712391d0b5002a027481192ff132e195451d90230e46005404e92ff132e19541708167158f42546c88ccd1c1e03dc28884811a4a20bc4604723802a027481192ff132e19543918a3b82c20da24cbc997138f10a40a549a18a22142c7064997800a1c8c9b08b610e69242641f8b1c912f329c6638c2309e63322391c16701261c8a43cccbb0a2233a243ac57b15bd1f8e1a4857d25ed1e3e2888c6e8ec3331c2888cae8e47195c17e8eb505a211ec0eb8f4f07ca265c47d45638ac63702181c21d04460c0a30ec61d1d691716096810f1d8a17122c2c10f0b0a1cfa36fc8e102ee34722e2c19b01be03645f2424b997e330c662824b112d0fc664d8cff07e230c22d9cd4d194e33cc84a91b48b5b363c6658c7307e2356a2c9cb471639161e49c857d12650276214809c8ac745f46ec4535834a069c04143c982c243a204ec09d0742408c58990df0286089c2d6904683eb1cfc39491fe813b027415e81f5044e001400a902321be40d40a1865106be226429a870117410ebe3358603075e00b20fac09d057a07d403c807d25fe06a432b902316260e8c384807908f6434418182cd05a600541708f6d01a203de6c88e0f0a2203da19cc30d030a2682185c5d10c763baa125ccbf04f6308a0fac65708f6434418182d1059a2aac04e8b1307463e5c00a859703ea4bfc3848303059a0af4170824b079237e46668dd91c022cec185424b859a2cba07bcc751b22333469080d902ee230204ed023083a09cc32b800505c211ec868809d044e49147e581430a7619442ac835f113214d40f98701171e1d845c1409d8cae11ec8689023000a005417e824b06060e8c31982cd01ee050419c8163013a01e45ba419d999a35746908117a18e384204ec019000e0504011841d04e616642cb91a70a8a1814076809d23be31d47038e0f181e1c8c8ff40f78cae11ec8688303059a0bf41d1824b1f2e408c20e811700fa086c112819d1d4a03da1b4cd911c1e144463a8d91199a0fc46ae40f78c6218cc1d1865708f6001404e80f71475045e86883030c66092c811841d000a16642cb85450c0a2cf41b440eb949e134c5364015802a03ac08b869d2045071620d83d30b82161c1fd411781d6005411381c5027e16b400a81c5027e03ac113811711a20a9432b902308f6437c81a90d107d6158c86088790742407c7d888770a6a242435b8f7f17b6069c4c384ba838b03ac00a8227054a408c86f90350286071417982f51cf2195c23d816d07ca16ca0e2c0eb2046005486f853b028640d42c98227022e234432b82e108f643441f590c107420d7c7d885350d6e2cb45b88b8317b604b4104810f0e7e1d940e282a70dbe134c4d945b38c6216cc03388748b67106c79a91a72562485c05e45ad859a0d7a2c9c0eb002a089c811841d1e56437c32b847b0a8a158c1798b3d02d9158e0758015206a050c20e8227022e164c1af85351cc61adc97f847d158e25745ef43af812e0da60508164802b005408b8fa4814716cc2e28444813f3e6c320909a802b195c593809f08f6408c0a083a10712) (ReplayFast.packedGroup 6 0x25c03c8067015e17242cc868d0ab215a41f28545091e26340b081ad0ace06d456882df04e603e41308d731a0232c46288d9500660494063426185d6098464c8d0516324d3a130c129055a32d46108cad0066031a0d6c6030cda1c2435d857108fa208c3788ac2812f434400284190d6a02f447d9229004a008c01086cb075e025c92e86eb0dd20cdc76785cc812b128c38483a500b60a942388419002a01cc4878eb9012901ce1d2910111f648a403986cb1dc645ec50e4095800a01e434680950b823fbc771409581d20246305859280e7001435a80bd11f63b349148021012a0e7c3658ee30b9645c437186eb066e46a431b405b8832128c00a807303fe02442588361013a02dc079805b1b0643441058d70813b07fc1cb809c812311c420c81ff000a1ad43848091074a016c86885991cda35c41f285450cd6180c74c820b012e29144c683f71b05016e02d8d8f05a645c47544073893e01cc20c84a30e121aec0488caf1b1633fc8d6857708ca117c3a187ab09b1024638483a501e649ac2ce40738832128c00a80d500e643440e684b1072e291c8d782251af6360c6578cff212a35c418881ad235a024485f8738839b1c241d290a124d64252039c471094600542ba84ff0962145c37d8073195e362c67f9095235a118c3a187ab0d0a13640b08d8513fa3c54768407381aa005491381cd1e6e059c47d809304c2154403982b7019a0374231845d13da0a048ca45758832128c06a87090b3a0e942ba459d8e12489c1d28ee3245115b6096899680073ae400181290ad903ae0758a8082972fe46c48cff1d62052a2c9cb63080236aa2c8c0a1005914e64e581db0a7218da2c2c9df08c227622bad0a1212915b66c1860b1b31158e4d085ac8aab15dc68744b59612056a259c9e30aea2782256c0bb087a10fc15e860708cd07360e682a289371c3c39790ba88cf1ad431b8f1d0b9609fc0db9328882b01140218d1487a7010c01f8c2e85d701041754281989a0b8c629425f8096085c04141cd800a1ad412f82bd2142181c140927908f502760ff809d03990a8e12f82bd0caa0e9c3038217047a0f0c151439581da25b21a8cc751aba060c690433997ca2fbc0c18bf48627364463a81771a410c0e6c8816f1a410c06378893085ef238c6428da502ee34d2175c03f18590b4e6578d7b1b1e081c59442d18fc60a1643a8a7e842b021c8cb41f5825e04b40928d00839b2d545a9419d8b261bb4484414d880e0f720a5c1290005046681980a7010e321a086c047162902760258082806f2d1c5a4817d02f230aa00ad023021a00dc00a8141029a069c256851d0a32027466681190a6a012402382eb181e05740ce41198742073430e806f05fa0b3409088ef02310276086814d0a3212bc28e84ad034e13fc0a0809d006e126c1d08467029623e43c291ab234e0b040b58047003e07d493986d51cb6324c60d8e4f05a2038c21c85c283eb195c7cb815b20264c220a6c10d0282027401b849b0742001400a814d03ea0854666828502d6303c0d480ed05a60bac4db841509060d44192921f173221d452142d3821a06a4076803707423ad48f382f7059a0482142c72d021908565bc810c82970e8405d825b029507d6086814123f5053601b83a5069d0436086902282330e841228015039a119c6e08dfb1a4237644fd8ccc821b00dc1d0816d216a4bfc01b83a102da02dc05d8167013a126c00a82e1021a04640a5825b212a2b1c04e801505c236447078e131bf21444109814c8297195c17e814300e711ec555807282330b840e68467158e0bf2086c0b701760e841d286570e121e4c25984b505fa07342ce4073a42a020a01bd023006e052c0768047028201cc04184ad035101ce039814b008e00dc00a811903ea147428c8c0f021a0c040b5861d12160b4c167924d02b5043600a809d00e6333401b82e102be2c1407e810d0e7e1ca48e98e0e83eb00dc0a08b81029501ce01b814b01da027432b82e1057a16441618289050a0a340ff811908ce087418182230746057c31880730ada408c23d8b7d010a1ff4767851d0a32085407182d103ea328c66b8ce919c233b46558129030a1d4a0fac5771a9634a469d81f51a210b4620784011ca10aa60c38752842b2fb46098c19180a2fcc19c8bf683fb31cc5938c308297408c97f80370282052c189816b042a3bc4002801503fa0aa45d0841483fb005404e803702960854778831302d607f41688ccd05d70bac393873d235a348217bc015199a0b8417b83d285a308540028b61072a0c4c10a82d0872b1cd49b042d185fa3ad416881d70ca20d3a0fec141000a30345768c0f082a07f41098207041a301c6008bff072a1e4a189d2ff006e052c10a8ef102be0e8c00a8555013a005417089c7062515561a78c0e88cf087411182fc87a746b4087812f1a350c4e5828ccd01fa043417bc73f0e520baa0fec1fd17d1085697f821485d731d4148d1ff1c1d085603e8079035200da0fecbe5181a2fbc06e8b2683eb04bc2c241d188ce118c22e8aa4829704640a59023006e069477880f102ba005428e8519095a020c024819c829700dc0788624823300dc078815d02c6027400a865705c20204035861d0eb611ec91483130a76074417e821904461e945828ccd01fa043439f87650ac500de97f803681ef039c0718bf8806f))))) (q (q (q (ReplayFast.packedGroup 6 0x128c3e940a1883a3ca2039c4a30fa601cc008816502da0014238841900061ad400a86eb0dce031c86e80a113960a3c1328fde8143000c0088165000a11c435a86e721b243740d986eb07ca152c05087df005907d689087928007000c008816c82b707d464c81291961052e378814b08ae483a0a5c6f1128501fe2c2803b12ea0b242fb82310c1a177c1b740038022000c28b84a30dca1ba438486cb073e01fa04ec09d150a2a2203fc64f0d6a00140b290d9014213ec0ad40038006052c00a84a305a6050c9af807f121e19bc47782570681052e00a84a30006476c0a1807f121e23bc3f2801105a6488c1ac92890d6a127c00a91db02863cdc1ac87930c9e0e948d8814b26750b4e35a8471000a4d7c8d8807284ff026414a80d281ef03a407b4003893e09fc16984a321b6163c00882ad074a0ebc0398003074a436c2c787cd0dee181c0a5c33d09761e5c04e82ea8007000c305814a87a7009494143af857a181c80c42d380220ab4169839f02d90e5e48c82a712290cf622184351342293a0a5ceb901ee052c6c1432b8fca3a640da832b05bd000e7588d8f1b4e2fec68580e900050bae28585111cb10b4e156864f0dce1bac13f801102da1b2c23d8165000a1ad405090d90832056c147d12b098d09fe13f8073051d0ab62518708851f194c2ab85af203109fe24f8653094609fc990855684ff1bac299801102ca1ad4251816d0e1217840508389028a1b9c86e837d058a0f941d48e79002a1f7c24a898d1d9e00ec1b5879d04fe0a0622d8461149509fe53f89df05e228320dbc27f12c215ec4af4097928606dc4a84037806e025a13fc57d12c5095e316847a8487009c0ad41b789a6256a0cfc4cf09aa254a0cec5b70881047633784c2819314dc7ca409d8afa241204aca13141e25bc5a68a048023127c00840919a9a313c6c584f31b19004625187090022448202dc49f0e11004604a86ed00b60f8405980b90832128c00a809d216a016c05d80b3000a1ad404a86e924f211c43728637036e145c251870924420e7c121816107121bb400880370ada09cc00a80bb07d61ad400284710c6e0b141f080b3083211f490c8fe501220a6484a804b005a03e40ce80c904ae0472064c45b0191067653f8959123e255c48b9177033d024620c83eb07b202ec0028471002a11f490c84a50ada02e4152865504be12b40ff80f9033a039c08e8825082a02420ceca7f241e255c2fa8828819342542b6876102121ce439780c90f1d025602d83e1016602e423884190946005404a81430502001435a86e7033a18da04ac49f0129098686d860725123f1a04ac01100b60f8405980b901760fac23884a3002a1c249108161073e129404a411d8b0e0cf204ac56d000a1ad436b866d0d1a01cc24a87df13960ea43758785131a49e458581b704fe0a4c147802d045203e42b98095107e24244e280e502121c943ac81a3163a05dc0bf8cf6812b15b404a892901ca095c08e8b1284af03948df40118d6a001423882610dca18dc02d86e924f206dc376851707c210fc21e80b3017202ec1f5841909460054384922102c20e7c1218011013b050c14040118dda004485a80978f7a2d1c61f818f19e1004600284710dca1ba43768419094a0042048c4650e39004604e847d216a486400890950122095a008c27304be119c19b80f90022025c64c401183ea20940848d0b1a0a33f4008873884c3127c130428186b20d84477866f068201ac4c6426180b611c42518b450e1248840b090b51045095e5948cae80b7127c02d424b82de05e40bd8d6883fb115c45a419d86360d62057c0e51009025684a82ac80b7128c98f805a80e719b486d898e80b7001423884a300e61a34057806700f20674850805b08321ad400a8709121e02542e485990c060f942a28569091e058412b91530862172c0db802d01f207f41308b47169205f461541fd8ada092c0fe4257800a11c4346898d0c0615b433680e5054a1bb41e384950ace0a740db802d01f2095c1e987fb04c22714395871c84c31c2435d8ac312561154496425783fa05bc0bd8afa83fb039408ed3651119025638480151fde19b415290a11dc60fb42e08fe5092a1bb404a81611cca014c3a440958ada03940b3839f15fe0c242618273023a095c130858726ce023c67c407388e210642518015012a01ca08ec46b03fa049c08e819884c32d1c0be8b4884af182c61d424b82de07f60bc8b48833b428402d84710832128c0fe809500f203540798599033a05842b481be833b067437885b31ec60fc204ac00508321ad49148545012a29120fed0a100b6128c00a828101e6095c13084a30cda035403c8419002a1c2448782af1cca15a423e80531fca130c0fd8b59049607f436f882505a5098633686ed092a17042b4870884af001423884a3002a016c140868d015e03cc06a90a10d6a1b5c0b0819d055a1bb4374847d09f610c45e28161015e03cc06a80790e120e7c36585cb04ae06dc1218ee31f8e0c2413082d38b0e347a156c9a1112e16cc07e9176850311c420c807380e61c22130c82508d6329a02dc49f00b506b61738b66818f1ad437383730c6d025e6598fa119620c3c49240958dc6180c37484170929016e02d84a3002a025486891db012e08241078d72812f128c04a90d100b61c241d290a101d200142388419002a) (q (ReplayFast.packedGroup 6 0x1dec2d541cf839e0732216c5eb088643d4868826a857342b41e742b785720adc041427d8ac209f20eec21d03b908a62168fb4836b012c0da822885fb073c32441dd85fa07721b8c339160a0dc430584b08a8b1074738453982fe05ec61e4537967e24b2195c52506564cc425d453381ba03a463a44f39a1a36ec0c88c5c898731d470881951c0112c60ba8171192112b6096813319ad125698d8d9e88d7261c4c144678a2224c2168c45f05a21df418044618efa36f222fc2d11b79117669081791c01110606c80df17cd047608e8a58817f364462e84411a1a02fc6c044419b3634341888d8082973d1c419814a887f04940978d28882b10540b3427d8c5e09f221ec5eb04d910c66a5860b1a41105e3058e48882b059405d83a687ef16bc98243f1840a377a1f0c9790722277a1ebc339160a05bc181860b1a950f56607860b1839068628881a0867b0cf466643af9c1e182c72e4371960a05c463a419f902e067c625817719f50d3e31b86a105e63e8a1a4c2211fdd067e0b8816f1879025e04b819f128a13444a0433d8c1633ba181c3031ab907e60fc8a4b08b6293a19cce9d1b210cde683818f18ad0cae25d8fb109a24cca049c09301790bf617e8eb4845323cc599822885fb2bcc17e431592163ad201bd0b5006d0c3e112810c861b43748d083d521a610ac48542eb921e226493f42ad8b6a40a214fc5af25d1056e2b6815a853b190c4f3427da4f21f32130c5eb08890246340860f0d0500ee31a89808023115c52b4003802a000c28e80110d36223a008c4a1094600ec00880030a3a050404841df845e0e3c46741d1a356216a0e6c65321f90246002866d03521ff4384807901da03c432783a50ad248e496b816b0d1a11ec2cc85c107da12545e283d30dda39a404841bf872225ca0a5c6071f8d04762678a76819727d44f784d113e102561e090808077000c0a0851d035203b403c807b0ffa057c0b183890022005404a8697037e16641d286cb073e3fa403d869700f216640df864f08f60f942cb8e99058a2c44301866d0ae6073401d85850196047498083450cba20dc41a879b0f0e0dc44ba814b08fa159c37b829d075208ac89e414b8c0619b424a85710296077c1d68314823b281c2308a0c8197180c06a8067000a1ad436b89f9010a032c4ba872b0e92047423e805b112e0d2c1738554823b180c33684950ae21bb40a581df07620ce413e8cc50cc63472065c3c5019503260a386e0812b0ab400181410a3a06a4076807900f600143fe815f02c60e2400886b5092e0054251866d0e12193c1cf868d08f60b147f78ee3023a032452090e903a21f945e281df08fa1bdc1d48231012a098431f83450cba0c5493b867e84c329fc22d8a6683a31c24002864f0d1a3fbc771847b0cda3b3c58d8495053a1bb411881d1013a078657b8dcc83a32d6404e826103a20c3c1868d1683a3284c4d481d103c1047600a8003028214740d48079055a001425187090c9e1a347f7839f0cda03b43fe815f02c6004424b88a5023a180c5e2832b08fa1bda08ec3090e123b8c327847b0cda01e400a8ecf092a1bb43748337023a077c14f8a41039a0b442c282610696078417586090abe298c22b8a52855f23cc7fc42ad800614741d282ac851f273c1c8896e84c3387c7118c7b1a4e358c59c8c1084a316d495740c981920fb2118c9db08b6277a0fac5d10b9e2a2a008c481002107866df8ccb1ab6224c6fb41cd869229fa008c0030a3a00442d8834e8023000c0a0851d035203b403c807b0ffa1ad424187090c9e12140e682610022436c2cb41cd8d22001486e847a802306a40768bc50e120e9432780f10ffa1ad436b80150dee0abc2dc90e90712057c1cf91110d1a3afc162801116b207320e8c2a712de25f40f08970839b07442c2872b0e92225c02d864705ce03f40e6405b9bea356463584f31be5000e0018481093e016c00181f509061ad42388005063a1732114c3d70059016e001848100b5031e26884d51565024614c82d112ea1d24474405b8006016c19e849f018d016e02d90db01221a5c0504091893e031c24f90db00b606ec00186b50dae00542388005069e0e9437c8483090a1a348b88fef075e0abc2e68539058a01e40ff8389073e4a241f580d1002208a420a9095039a103c3058897051e0242114c145039b16144ba8a3704620dbc3cf879d0eee20343fb82511316264431f8b3114a501ce99b8ec5233d016e24f805b00e61f4a02dc07300061b5c00a833d21b6016c1d286fb075e121437b82af0c0e0e241cf82290ae6163c73c83f702ca42d42c2874902ca15cc00a81cd07c20fc21fbc389002a05142c2874907e30fc403f89a1256508a61cf813d0832121437b860708e2001435a911122a60e941d790db00921b5c77183f702ca42d475f8229010602e404e84158e92158c04843f782c20f4c87483ec87e332bc46e8d8280b701cc02d43e18122225c4d0812d0d4e467a1bccb01196e06547c78c4c867b001423886b50dce44444548f6c85d74bdc53d42d394b21184540428f825a264a039c6f9095e0d3a008c045008600fc6324003802a128c00180110286087c1b04011802a1ad42518011000601cc28b86ed0dca0a3c3e942438046090a147c471000a05b40b2863721b20de48d48337263e45c2039c49f00e5099612c82bc818f) (ReplayFast.packedGroup 6 0x9963168264867b05d419e40a5814a0fda25ac0d71545108e2698ee91e46183c211861b140612f2095c65d0255041608284b48b93177436d428784160a1a2e2c0fb0e750476846816c81d7047407545c390ee233217cc8a111020e3446d426b85f209aa2b1c2630ac50fee1fd8b56872f0e5c49b4341923a24e41a2892086770d0419d45b99c72143471a45b5841e08246e145b3840e1a922d8c59526b916b629c89d88b4f037402a459d953a27a41a28a1484531a6c11443f184260fc22b5c56b08ed166687a844511ea0e1a2a2ca7f0a8a277a2cac6590cc2284a2c8c0310e3515c609b812f19b115be01d8a968ad7189c24845439352150c4de4265939606cc132455784323b522a2c345141914fe518834514090f5e1eb81f914f914e652b8345140d0156206805482b7056c533453780d601a41b08b0c89e7115455e44bb8cb218ec44144b1a66629ca24dca5d08ae293223fc03b0a7e1e5a233c9dd14160d1453a44619fae4a6a22fc80724f90bc616382f08883178c22044478c86214a220c3eb0ca6495a1a0c827068110fe2be903c88633e6c7a886c2857708f415d442d897629f21aac643245d0d3e33486a106aa0d3a20bc03f093509e613c827b1ba90cde20b8e00860b0c1419b8da283270cf46a8819319e11056586859c87f708141078dd887ef110406b8c5c87af07e41eaca6508aa295204ec09d150e4c4454b43d3841e084470b43d1843e07521e6c91512760e4448e43c987920ecc0c28c3884672cac119887a86730ce462843c983120eca182c33706090ece6418d69030634c21d7c41b148d0dce1668eb486e30dc40b9883a86e335a40be8c46866f0cdc1258cf7030233d21b4c5d1156d0d1e349868b0c6d0cf60c3818d1a050ce66a781891b250cde0b9816f1a610cae48e893b071a249a0dac1b5066e185a0eec25b03b90c166a981851a1108d607d8ebc815b17ac15687e1088e08e411a8b3280f701ec7f9407f815a01fa180c6572265028e2ee80a2856f196488c867c85470a8c180850b056d0c066d785071b650a8e28182a285a308d401642b78a26394a157c31d0ebd0a8e288850d1b610a5e4ee839112ed0a365408a29071a277a13eca9714220d144f242658bc6495a121c4e7076a090a130c8591f022b5c7374243a26239cc83a422982863cda10dcd3b1a96156c68c41cd9c9e397c2ad8dee823b047426884d5149906de12183d3020216420dac1b502f205dc64041b59a5e05f461b419b945e0d1c508415b94120d144ed4157926e13845394133876a28ca059c5150e26169a056ca2f076626ea051c5d712f501fe524896507622732012c005004a128c21f8f4d03f101e68fc90c5114d0096251870900f2009423f807f008e4cf479e8fbb02ae1bcc0118021045213f203fc079004a1204251870900fe07e403c816116f211f423f8481094612841e48fe90166028c2b5846080ff2de400a8709033e0c045bc8e7f09fa0a8c0b24025802a128c38484a5094201e4152838916f200940568fab1e423fec1518265057a16f42a2839d04c207341688abb08be120c04e8537096201fa012c04701de3cf47dd8d77061e097c01282b7253e0fec1d38587105902b60fc807916f2128c38483891ffa155c07b895d126220bc056813282af0a346bb4133857a0e741e640ad9f560ea414480ad090a04f42418595167e18e4565858d159103de99885030a2236ea06dc5d11e49033e0c58c54817f0f441ff83f48173142c0cd4079800a01e2056c0ad09e502ce8748fe90b32163c10d8570815b14e485e40a388fa11fc7a781b70ade2f142b584fd0b760fdc0ab8153036a437203cc1f9094601e4240813d0942120c2d68ffd1e9a028c0b180ad216a00540b080bb017210547f48369148e163c195827d053102b62408ffd0b5a058405c80b3019e0dc2051cf4d027a120424280490886028c23890dd2222161c090873511960abc1d3407983f2128c2d680ad02c64b1c0af801500f2243c7f4905f06e60eba056c4a30b5a02b420e8f4d094a00542b680f702c202e4059815b148e033c0cf80db08ce02fa07bc443085a11c41f583a702ca163c3388132815b16b47a68431002a02b40b083d7104a0cf2056c339075e10cc07b844307aa0c142388b05067a46b48e6873f052e1ca423f80ad026609141d341b7836e1cc2230c09d08c116b6251843e8b3b263419d4595a22222a4090459381b21de22c6c5f311d5027e2eb809e8b0f0b54491458586422d6a217c4d1085d114e27584528af300fc3874575841621aa08dc1250235025633780948adb1a748ed456784021eb22b1c21f1439158609c87fc85fb163417e44bf89c212fa1f9c63f07e5157e3388998838f17ac0e3455998da23846188179189d155e27e8b7117be3dac4ae4371875e0ce414b8b0506e214148dc44dd89ba15564ae8579129d1376498857909b914f68a78a94895b165429e83b1146911666fe92851b0d036e84a8db701b61d5c397804f19d2389470784ad0aaa00c410784591e6115566b69097191d154631d9322887f000c38341338d72410a06dd337033204cc66840bf9b22317406d80be86eb14449bb430588660f54182833c86e70cf458283d5087e432c083c43901c6041a14bd0e51c2109f600286b906ea0dcc13e90dd24ea15c2149c005052e0a4c93c454b9dce))) (q (q (ReplayFast.packedGroup 6 0x6349058c748367045c70585191c2200f469084831c0e112c0a29143128e00f469081171c16120c70385191c22383c27f818b18ea46940ab4117999a125c29484970a3e13fc20681172302357208bc117241614ca08bc03d1a42383c27f848724162d0443880a98872023201ec03d199a02a46ae80ff09fe045c705840d0e75045e0548d5d0a32045a054cccd1c1e482c63a812501f6023404cd0cd23fd02360ae8c0e807b364427f8ccd024e022c01e90d68117065c151830306260f9c690817b1c220ca404c9379008211741828b9f173606cc70785111ee209fc0d1820d181e1d643ae84391eba1f3c82780a908d211bc2ea808d01164a642fa9254841b08341038dc11bb2078e18f81e284ff0a8c0cb90b5062506ce1f381b304fd0f9e0188ccc84ff0a8c690817b1c22065c189830301324de41828329008211747b8827f07f50ca620684011c1611f470342a385460ca4708817f02ea060463a8d5d1c02065c08092011c163844284830507ce148c81189de87cf33340188df90202382c708850905ce0b946e08dfb02c20ddc607911d0cca037c6ec83fb00863dc4263847508ee0ff42a6912a86530a8c705830d0546382c2438e07199a00c41f38403008a0c141948f7087cf037c06c8c0f216a31d2194c2a321e6382a186c50f1c1d0a8e240830d1c020f9c09e8e1102fe05d463a8d5d1d16120c19890b5181e037c66683fb1c2237e460780311c0e011418282a303463dc43ac921b080a0ffc6e08e13065238121f3c30d1c0234942408d5d02ea3842186c18109023842182c12d19990a8e2828e0e836714447074157a16a303a08ccc8f190e101c3e840f781c6046203cc723073a3c4405d8079214e05b203cc0bb088603dc03c87230e2608dc1ce8f110d7245b440d81b31206055c27e86ef258a1b6c306854502da15842f14157817605b42b08b790ad503de1d28723073a1c4c788916d046e206c10e80bb02ae0b0407a816c80f30e94391839d0e2645b403c80f702af0f0c38240f7873a240c389916d0e4601e48eb8f11046e206c05d81b3043a110c07b82a301ea0b0207bc3a50d721834373870480f30e7448187eb0e4601e426d8f2109b901e605d839d12061c4c884916d0bd6008c78886b91e7a1fac39183a5046e206c0d9872b00f2055c22183e70e4217c40d781c9043a0c1496280f70dde1b6c18683590b721554331846709a21cc431483408e6330a437582e513a5198e2868e208c53119c0ad84d1262515561ac8e25191e37ac674834106220b94314430589fa03de07b8e5b16f2143472a4157817609141e184fd09ba306c649808701ae198c676407981760e744818f110e2645b4391872b074a008c79e843302ae09cc1e184fd0e0a2fcc61e8d490aaa01e20abc0bb073a3c44391873109b6055c07b87fd09b605b45bc830482af1cc41ce89031e2208dc40d8723074a087426d870502ae0b0400180f505451cc605d839d12063c44389916d0e461cac39891d71a8614442868d0916f234f2398c0bb073a3c4411b881b0e2644243f587230e56008c39085eb0be2072410e86b908860f9c39a821d21d61cc239ac8f902d91cc622183e7061a351c2868d408e570e742b0816c8e470e7411b881b1e22087405d87230a6a0f9c2214723873a4072390c2dd02a23f32389c237073a02ec4cf908e86b7276422b89e4848f14ac400871106b615041238f9a8bb317644b54247871208ac0dd8247103625aa387c8570fee4c0c33d46f18e5e1c7c48680c28dd731a41888c3c8ccf18bc7b64629934603044e8447380923e9a157c69f0cee290c333864b0c521b6c0e2c62f055e071423942afa56a0abc7e846298cee290c31446e98c9e19f2372cfcd103e39aa370c0e9069a01521c1c3eb08f10ae615c83828dbf139c1da838d0f02208442188551ce912fe26884be8db7199c3258ae88dab276422b89da8d77115c53546b18bea2072353c40d080e382c70286750c190c1609c856a85a339dc7bb843e82a739fc0a9902f047308e4168418d81ba113406240cf831a3f8406741939c52366c0bd8d28831b0c140c6819285ff195c17f46a1871a281234bc3bd136512ee27684ba8d2319743cc468d877a26ba345ca2508ae28ba344c9bb1f8a2842343c4ed069f13a44a64005800a0d3a1a3c005068d0cce0028332860300141804685800a1a1a0dbc005036d0c36002830c85d700141754585800a161212ac00504a901d60028074860f00141834683800a21fa340c0050e690c76002831c8cfb00143464669800a1e9a32ac00523e11926002932e8c8f00149774637800a1e8a31ac005211518ce002889a8c63001486c42fb800a0bea317c0052221189600290628c3b00148284617800a2262307c0050d11183600290dc8c13001441c45f1800a3aca29ec0050d72192c7d28a39027614f22f6c3b7142d178e7108cd71a52177e20685c4877326cc1dc8a0a8b9b0eec8af45cb8c8619044f9455d89da108a22fc65b0af6117c2ae446188c20cf632d833c81b713b406d4371a2ae130219ec5f125d90abe00282ae8497001416786871f25064e182833d0326092c67a418d8302064a067c0cf06e206340c08195187d0dc606783711aa6062462c40cf8b9617340678d508b9b05d40bf8c448b970dc46d144bd877626a21fbc0050d2621fa1e4c1450791) (ReplayFast.packedGroup 6 0x1be436580e1067e03dc23b8a11020e09f41ac8481014a333a083c937075a28ba052cd231abe20940b780a52392364a07bc02508ed0386070864f073e3a0c37686d081c30e7c3278b6a815b2c5c8a184c909f602a62148706814b357c691818318ed025e51485a51505023680b866d0c5d022e242866680eb19d47a181f31cc618140f7823f07f2157c4c6811f20e501760809016801730a4045805d001631fc0248075033e0bdc1bb88a08117023463e80671d2a0134644800b18fe058c5f3815f1896012461e8c29024a323c0548c9309fe14646458401230101d60248c3d00ea0c243a34075811a31f40248c3d00d201ac176835680bb0d8c0058c7f011a31f40248c3d00d2019c035806d161e01745f3807502be30a462e80a501160bdc0e88097112a0c8c18d83010caa0d8204bc309078e21cc1e5408b824a03ec76192bf015a1d5a03ac861189601d40a388c5228622ea03acc4b00ba2f9c0468c7d009230f4034806b18ba02940cf812712960664184875906ae1c94170809680bb002c63f808d18fa0134644804b18d2012461e801d009e05842b181631852067c6318c5d191e00c4092820101ce0382005c04d1912012c6348049187a007c03680f71852002c17084490e7e1ed402e8075071e27ec631886d03a602ec1f6811880eb01d462e80f71852012461e800b05c211243a087a902ba019c0358393048a22847e482bb047a170c01e405d8016234446d400b9852012c6348049187a0074035811713f6318c0ea86d311b603dc614804b18d2012461e811713f6318c035801d03aa02ec458807518ba03dc0ae8c8f1852012c6348049187a045c4fd8c631f3e01ac00e81d50da602ec08d838d04b600f4101853b024a03ec625804d1912134c084808b0e721cfc643874f0e3e20543d98107029e325402e800b0ab6440c15585808237224444284d509a6222c44486530992146423b41179852023463e801d048a0f4463182e9110103de5f3808d18fa0134644804b18d2012461e8069003a30a408d8c6301ee045c3d98c950ab628fc94a88c8822f005446640f797ce019c035811705c203dc122824d058600f208bc049187a012c634811b18c6045c7cf40f7809230f45f384490e7e1ca407b411b849e27ea08bcc87009230f409280fb009a3224072c53b01172d4408440758712065c0b6808b00ea318c7cf806b003a07540258c6904b600f410180e51852012461e804d1912041c64383ff0aed041e0268c89009230f42a488bd192901d60248c3d024e0134644804b18d200cc1008c2900ea21a439f408b81ce0b840248c3d1852112439f87b50e521c940188127032e0e240468c7d009a32240258c69003a013c2d98c95020e318c17a81170e2e080c01e811b190e022c0258c69040600f400e806b03ae423412280f717cd046e2a4811c822f0134644806b161e0ffc2018c871916152486a860c820f0b840248c3d1852112439f8031024e0134644804b18d2080443440e188020682046c04b009230f437580e1011a30a2070c04b00921bac00e806b05c207ac6318f9f03aa03841318c7f0d9e041a070c06b05c200740f58c6303aa012c02486eb18d2081461e8129009a32240278be7005e30a408d82e50e9631fc12c803d01c2213435283ff192a1ecc643410785f24cd444a4097889230a2046d0870235022e29d885e80eb0ba4224403d8116364403a8117011a0d440ab8ccd0116364403a8117011a35741a880ed007a4b1c7078e0b020e0f6a046c08b1b22025c0458d91011a383c0458d91241631d4666808b1b2201d469081250131045e0458d9100ea34844128ccc8117063470581b3181e037c182808b1c1e045c2828e11090234848e08ccc836742d463a820d0366113c708420d9c1e022c01e81b31c2214144a441b3999a063470584811a4231d406c8305011647020c6c08b007a0c344984117807a022c49840ad85c21d141ab83091f1502a604482a8812f01d469080fb199901d66668031027200f45d08395009e31d404b896d23fa03540788075181e37e409780a91aba3a2c7078331065a47fc1fd87270d4e1c6a054c03d072a25b463a80f1181e02a43938290815333345d08097007a47f403a8df9025e1cf48654097807a0e5463a80971c02013c666803102722e84745812123fa06a46ae802701aa03c40478189181e02a47088481090e12247058e07168218bc098840d232212d432b8733048a0d5c0ea871b167637e2054c189216e383a04bce01009200f45d08097020205740af8e0f1bf602a405692dd0cd2045c19590a3095a099c14f82ad0465045e77683d6815b37ec707803d17423c340758681015a428a054c2d51d0e0dfc48190f501d5025e7008d5d031202a449382d507020e1c2db8049007a058c80085991c1e3cb404b40a99c0235740c4803d06ca37ec4988163181e383c28680a8807b00f424f8e0b02623332054ce0b090242dc708403d8152045c705803d1a42120429240a9822e382c28c8e11007a34842418e070896100402284a71c1e012427f818d09723574666920b006231d429980a908d249c43e581ff1eba46348ff8c0e831b045c70585191c2200f469084831c0e112c20080451c1e13fc0d98d5d22fe3334018818d241614cc2618d2506620fec0549270831b14647088e070896100427f84f10fea)) (q (ReplayFast.packedGroup 6 0x14b40668b5d00c611c418e8333176e2e8c1b98bad02462d9c1738b7700b2079c07b8b87249e2efa02cc71f0eae12045dd818100b1018e18485310a5a14ac5d78063029a0c945c3810f029d05365d78063163e0c24298852d0a562e8c091847b0ca605345c3814f83ce1db43b5885f09062ec20a6c3091d9606b45bb412395ce0814109820b170e2efc5bb832f066a053a087c203172608a45e04063963e0c2402885310a5e14b429582e106e60c945c3810f0e721cfc38f87b503ce018c1ee40cd95ce1a0458f830900a22b9c298852b019a2efc0038b9302461edc02b8baf08e2017c18e8b770b6a2e8c17381c30f2a3a8a091c0cd177e2c7c573852b0e861da40918baf08e2017c18e8b77050e2e8a091c483176214bc296805707fe3c12066c0cd01ee2ebc02b87af0f72018207bc30915ce14c42968471063a2e8c10981e7170e0cbc19a8ae8819b2c7c573852b0eda1dd439287630ed61f0c02b8baf08e20c745d1828716ee017c5df80618a5e14b42418bb1080a0fd202fc419000e1ecc5888221005606c407b843d2331015e297852b029901460288b5d025a2c7a028c29900a2017414f405185222c7c0928b3702622ed414c8ae700a2195c045405196962c7c0928b3702622ed407e805700a2017c09185310a5e0a8457780f100c2204438f870b011e2c1c14680cd170d018614c91e3177e018402f852d0a5609c2150c29916962c7c0988bb523c62efc07e805700a2018402f85310a5e14b429580890e1a204c138c2710b050a6614c8bb502622c7a14cc299053f2cdc0928b1e85330c24030805f0a6214bc296848317620fd43e0877303ce2e1c1928291974604bc58f40cd8a6214b40f281e704e60c2406680211ed90a360768219064a4434476878522e6155c89d4283926224bc268893a83230ecc0c8818b030e30d20c8cc45032233d20b9c33902e605f4621427f86660f1a137c01513b10006073844b000109a61d8842509d6051c2fd861f0c22186431085a884c70ed42e4425989ea147a12bc6af084a1ac20cfc705033d093e2be830a8027004c7b4424787b21cda11fd2670c62059a056c0ad020a1ba211cc6430c76279c00a8a96846713dc10dc49f03a107ae52e81eb125d0836276914a84030a0c13441fd895a3de449e41f3857a00f20f8c63f0cb2462a03ac3e50039002e005807483df002c3914079801601e20eac00b047107360058314838f002c29a41b580160f8a0a4c00b054103de005918c800f002c00340bd8016267a058c00b0161020e00587f080db002c4c6406b80162552034c00b1225019e00581c6809b002c0f8404b801647a2024c00b1205011e0058f34805b002c47c401f801623ca00ec00b0059006e00580828033063c67b400b8032006c466801d001607f4458801507d64024220400b919a007c46688c70016236c46f804d008e22d459f84db07e6124c469400b808e002c02688d10da63b744408f9f10da231c0de8dcf089a22d200fc0151101006e45a8019003e2184462801a803f13e4033866b11ee007c035806d0b2e013402580470092218c005821b032213e40e64067809a011c59f401f809a012427c921c8037011c0268dad001601240bb844d1a7500660f7814903aa13ec0ea801903de1bb443088bb118601a403381a9008e012426881b4803307cc46d867703aa019c0258019003e011c035806d119a006c100866b0dda0e9407b82c3017a0fb414c8877086a22c2100c1ef15e9006e33b81ef0e0e4a440ea81ef0cee006c00e86ed0a6e48e408d82df0dd107ce0f981ef040207bc0a442018df229fc54b845b11f907ce0f78911120e116c48041ef8926075428b84f9057e1c020f5c3b521dd07560ea81ea81ef1784326801d00d60e9407b926483d7230c45a845b119903de1d2801d003e01b41d1865101ee095c85541d5893e11ca0e9c34706b9071627d8ffd0cda1adc251864b0c1228e40e2869e83a343ac23b8475091a194c2e041b7a5a238ea0d9c4ef09d62b720d0c659228e12720cfc2bd267e00f2048c7f70121066681d8a86831b18fc31e80151401054e0a992dc82af13dc264415389ee3ff4530815314d104a60ab8129071a063434589fc831b404c8514157a1462a64534901302a7115c52c414fa30a2ba2094c9db023a27744f289d513d204a47b985d11102428c1c4832b174a13bc78588591f02115c4ec9175204217ac05d815313c20f6413786411f6d04a6094823113c904a64ed811d13ba27944f484f71ffa115c4fe411d93b60cac08e89eb13d2428c1c489e506b617442f580bb0252116c14641298cda1ad425b89d5110213e47de8f2713c214ac2fd89a50c0e06dc0b5411d93d213ac21289d5028e1aac8518389085e0ed474485fd20b60a3478589d9245a131442c885501763ef435e86bf0c3e188c4f08819134a091c11592c313ca15cc259908f035e4a7a08dc39f0e1104661a98f96822f402c1e540f7a47215a41f640e1951227841a28a0e815b3be401b40a58ade00f201bc0ad09fa193c23b8037094a059c8e3816a806f193c07080370dda3b7423b84a308fa12840128fe50746193c1d486cd0bd23b7497989e5145e25fc04e9208806f193c07b864f0cda228c37c86b3014a1a0429b86e905b2232c365803702c6497c1eb4037857e120449b803702c90296327866d1146) (ReplayFast.packedGroup 6 0x337407e800f1c3204dc02b8e33008a100c38e820f041600cc6fd8dcb1c6203940ee4057808e359c07e805701e2003c70c8137027242d4206804f0e3a07fc10984371c79012e02584871c65012e0078e191c6a04dc201802f008a012c797873f008e359c8658cdc8097011c6b38089001e012a023c00f1c32015c24084870ae238cc0ae8c15241631fc06b8e391c6a16e421c804710e1012e0198062801f015c09c8bc30d0618b40258de100c2003c71740618b0a0c8469291fd09f2045a025c6830cae18b43138325043221bc24381d3004e4782007c06118fe003c6b3808f0312015c06e804f17861a0c32b862d027209ec04280c30e66012c184848103a638d466e8e3d026210442c8404b80c231fc0078d670312023c13d805701ba030c399876f010a013c5e1868300de305466e80fd009638f4378873907b607a471a84831c65012e66e8227009638d406e918e810b015c5e186830cae04e41038e3d07ee46ba037c27b0312195c3aa88a7048a1ccc3b788ad1b9645741e88547035638f41039112801f018463f804f00ae2f0c341865702720174240815d090e0c241928e3519ba30547198de10262100c00781ff040e0d843498e3c801f035c2bc871d0e3e003c889406396be38c2030c057241642d40b540339c32082c0198dca80af120471a84871c66367c02880571c6a100c6cf81350fb101661968e2e80a3037c06c80511829015e2878e3880a342d463f40339c322f0c102820f042637846fd80331c79011e2268043a41631fa019d24f23ce0952016c0f9035e461410e8bc3000e38d42048cdd005a386409f8ec91c5e00cc318862f1ace34b40c282ed091500ce1938564805b001c71a81370686102407c8021005206bc10e8cdd039a45c40ec825b0a763054016843b1c7100b687683de805719b47934013843a00b2004c009002605b2004d0b5163e2edc0048b3701f6004c5ae8b0702ee01441ba87570e8a2232009cb1f00562d2c0048b370082014429880ff006214bc009808f160e02148e2402b808e00cc5da802b175e2edc0048b37163e03ec0a0841900820144298852d01c602640848b070e7203b48b2871f003609cc0ff81e50e3a2e1c20783af177d00ce0048b37006603ec58f403380662d74030840d00122cdc02085310a5e015c5a58063160e010c02c87d50e16021c023406380662d7402b920b1695015e58f840d0f922eda023c15d15dd010e2868bb6806710340738513008d00ae02b87b70e86002459b91ad163d002658f8009005601745a580fd00662ebc028852d00861eec05f8bb109062ed4876814e808700cc5d7876b00ad00ae5ae800900562ed48bf8166805700ac0198baf00a2102407b876b0fae1262019c0ab00662d74015c5130a1600ac5da403380862d2c0048b1f00662e4c5738139202e00a401380210206018c5df806f01e62e8c0e687650f661cfc077406381562c7c0188033172603a4297852d0a560844207860b00c616045da88110a0e1ee45dd83f5090e2ec2055c00900662e4c296852b015604e480b8103019a20543b280f3177e0844207860b0b0103ce010802700522c7c573806f1746073410781ad0f662dda066c0090156405c0818021004e00a409c804316962c7c573873f019a2efc0378ba3039a1ecc077d18716ed01be1a381d300de0bec33891e4819b1cfc0218b4b163e00c40198b9301d2084403183db176902ae0198b9300a22d74055875d0c5502ae29787bf015612042418bbb23ee2ec2055cbb5081a010c5da8b1f23022d2a021c009163e00c40198b9301d2014402e8fd322fe2d745d18bb50a26083c20680590fba1f6c3b387b110d23cbc0d6814d1762010c5bb8bbf170e06bc8ef406180622c7a02cc051093100ce030803316ba2ed4289840d01ce2ed45ae804780a21f62019c06116ba01645d1813d083200cc5df8225061e011c58380f315de14bc240848317762ec410a910f23ed00ce09e80e7042600cc5bb821d003603cc577802f00c500ce109803300c5018602c8ba301562ed420c8007005a03345df83f1043a2e1c5bb80330a5a14ac030806303ee1f02055c0f5027201645d180510a6214b420680ab04be006c5c381ff044a08740218bbf16ee053401988110fda1ec4032871f109e03740f28aef160e09cc57140ab881a14bc296841b08262efc5d8814d237a204202cc00915ce04ec111830706bd00ae2408bba8013014402c8bb5021e2e1c004813b06422eb40918baf005607fc1038203177e2e4c02380f501de03cc5ae8b0715de144c0be827b0bcd00ae58f8031021e2e1c0218059176a0c2402885310a5a079c38f8773081a43e438c8aef01ba42d45834009821e2e1c02c8bb5061214c42968ba3040a079c3b6876b0012053c5d740099746043c5c38205061214c429681e70eda1d8c58f81ad16ee0dcc02c8bb50eea1fb40a68bbf0e4a3d740288b110f6609140159199086602ec0848aef001202aa0d6c5310a560b9c0e1414f8a5e14ac20483dc821f0c945d18335065e01645da8309163e0dcc08787911026048c5d7814d177e493c2ba8b76829b14b42958679042610442c1412380b21c0a087cb1f17462b9c29587250ec60a1c5bb8ecb0ca62ba207bc52f0a560f7205cc0e70171033610b802c80c7120c5d8804500a2018420291ea80b32c7c1848ae70a62)))) (q (q (ReplayFast.packedGroup 6 0x195c31c82bd0dae016c7d8856f007e28447de843110920bc44f2403f87b218e4991884b1f023ef423f40318cae18e40f782bd22c613fc1c2822b033a0f643a881ff0062016c7d884b1072e3ef42b780a303b600fc53284eb246a385466980611b8d00fe3cb80df0afa01bc32e8a0880630f6415e827d08ce16740ad80650ba22bf41f580df199231c47048031007e169a06fc79708fe14ac12b87fe81bb0f0406e805d0a3a1b9c376849081bb1bb41e080cd00550366768816c819b45fc29040c58b7e16bc135826c81870ef42f640bf897a270205cc38b0012494a055cc79184a0b9c63040998b76447a047cff901760942042c1d705fd020613c8c6704ea31c2037d1251fb5016649b892d010a127c0478843057e24ec040808f10862d0c03789390c960afc49d8059125e134c23c892b07d6005449980991f35023e5a1806f12720afc49d85d100b224bc7878e67011e134c4958fbd125a24cc212852b04ae02ac49e923109d24b2c30d8661098a24841b38647124d02ae37e84f90a3d023e5a1806f1272192c15f893b0ba20164497892d1cfa24f435a86a30dfa00ac27c9251063a1bd429e83c680df2d0c00a891d0172249c15f80ab1086023c424878b1096203449d85d1005613e4951811107de0cf449a90db075220ac348806f123102e615f80ab1086023c05c84f903a102e600a891d057e02ac4258f8103de245421f9007126502ae49d863b0ba201644978f6f26461b044958283002a026619581ef0799023e49e865900b224bc73392311259016602c8b45126e24b455883aa80b301645a2408588b624c202cc08f147a24dc04287010002005402c408f871224dc042893b0ba224f42f98a3d1272481426d808d9ffa086a01bc03709910216214808512563d847a64085926e115c496408191ce005448e4073893e13d40e8406fa5122482033cf17070901961a0815b09d6119a031c05d02d9018617489a680bf0b542cd4059809204a202bcf411e924132028ce8f10863c3c25f404d874e428c000404b9bc637f413b8c82808f0c2413e40458d72092a016c0810059010e35a808c8083019c03c403385b2009c080833a805b194c1f491d9244500ae27c802a8027127c2b54001802616e40098e35000234b42ef8cdc802700b400780131b3e014427f80011a5a46d466e402d8026367c02880011a5a3374020849502de05e46b38e2f132a00f401682350026367c0008d2d02f638ec200847d1c6500b6101820f0412378470c81e31b95004e00780011a5a146471d80431b42061c9058d66801f00046968cdd01f60494009802d001e45940ae8c7f182a026471c400f805a004c000800f1f861252007cd9f01ce0004696800f19b900b60008d2d19ba359c0198d9f01ce00b2019cd67002600cc021c0011a5a209466e4033800234b40c1908918fd004e0008d2d19ba03ec09280410066050402280431ace060c0c28c7f1c5e1ff44438295007a38646f083fb01d20c4438e810916ce0ff4009873e808700cc0ae8c151c7200046968cdd01f6049404c8042808b00cc13980011a5a337407d812502121ce4397804502ba30544538042808b00046968cdd01f6049408487390e5e00cc1398d67008a472463f404581ba43ea019c0011a5a337407d81251b3e039c0198495237d00ce0008d2d19ba367c073827301f604940208109237e1cfc39281790efe1d6471781a305120a5401e8de104063af423282b2805b05bc039401385c200046968cdd024a00c40208e191f32004c01e80e9041e3cbc8f9840f1c62017c71e400f81f604948df4001805a367c0008e35026a003c71d85090066039c4388045216a305421c8e38808b003c0238e3b005a367c0008e350a1206dc4984001805a367c000812d19b900060168d9f001e38ec2858485008e2f0c000865315d218bc4988f6d03020162000c02d1b3e003c71d850b01ce012c25184a1090638cc0228485027a011c02b804d007a00040c081751c5e359c6928cdd1c3200c45754001808e04f424284830942128c719804b005a367c073800f1c76142c02b804d007a3c3401980b90eae1d743dc800114f62a048e58211013d015e019802d1b3e003c71d8c7f036e03143ae8592809b00b46cf800f1c76142c7198033021a0c3c8b78223043a38f41428e1908da372a025c4831c661214016800f17860ffc718860d08e2040c7b6858705ae013411f4047805a003c97d4033808e00b40078e3b0066149a023c02d1b3e003c71d80471c6a142449892d102ea13bc6b38fc31f562a0a023c00f1c7600ce241844b1c6500b60168e3519ba04c4206800f1c76141c24c87d71eba00cc6b3815d2416305463f91ff1c7100ce0a28cdd1ace38d471d8e390a020f6c3a181d10f5610cc26b402d893e003c71d84831c66112c2008033008a12145e18f6d0116040c32b8cdd0062158401e80e90c1a38c48e587c30096223c70c802d008d012e0188bc30c1e1a541e98e19008f04bc03240338e5a38e460a816b001e38ec0198503126100ce66e811f090638cc242800f1c762f0c9058c7f08a206547179201065a0cc42b08e191bc200f41fd812f04ee105c1ff860d1c61003e240800e805b3864102820f0426082c0198de11bf638f46e5802d1c61003e007804701c63052023c00f216a037463f400f9c6a012c60a80471ace) (q (ReplayFast.packedGroup 6 0x1ee012867700f602041c480251df201f44988a6d1df2025a040c081004b3be403e802514f901f603e8085004b0afc77c802500063c32042c05900fa19dc0428a73074a25fc17086e9012628bc324839f091e0b6c1ac827d24722a1c0ed8a55037a133c6e240938dd20b1453984e1074a25fc32782e10d660d8c0a3822f07160dbc3cf87a11f021fa459a8a550126232c22082472241024e374835904fa02b40828d60810b3be403e92cf07ad0196419806480fb19dc03d83a500fa24f403e8ef9130a28d411782c90716193c0428a79006e05141b7847b0f3e0f647c08e6f151a3fa452d845514d50216327898507160b24117842105c21acc826879f0f423e043f48b3514b6232c2208a8d1cde0f64890407d9df2016427383a501020e2403e82c904860ed42d2897720ea21543cd836b028a00da03ec07d074a25c40428a2b0c9e098443e8a24810b3be433b87071db9020633b8ef9039501f633b807b9df23cca037c45b14b901961cb803c80c70ed402c4061857a12c401e405f9f7a2a32025c5a500b10036006911b1f520d2c370404385362a4201dc22723b900e601c81b3158a1a1c56a403992a60d3c4b340318e020044384402b80c605aa009c4f5002613d48a1805d0199009e36286c70c2618542d0803906dd006633a86368023004401380190df61bf40188a61002a28cc50a8059075a0b2c24f865d0b3a27a431f84f9005604440e8831708ea401c3c683d903ea448c54540318022009c00c8031142213e424f81d108ee3fa423a8657141e0f644e7857d0d42027a018c0590022006402183ad00be00ac088803b0062012a02fcab1046500c6018801100b21bec00c804305960eb431d81471fce127c811811c8063176c2e8803080b709bc52a404b806629ca021ca2f0ba218ec3458a230cba127c7de8a2b08ee11d42be865707b227541a2806e807f127c86192a2807720843c4869080231bf454b8a6700221bf437d8a9d003228c40138a13156229d402c82cb152e17441d68147002a08e47f589e6806700544ee402780b2006437d86fd0d6a13e494480270d02127c95183ef006600ec4df89e902a60b2453b90550f3e1f142298a68807713e424f92a307de00ec4de89a50592481c1c6884b10862034746833d1372436c1d4836b028a051c0ab89b28077174447286d51562277413489da80671ad434086fd0df6006401384f92512016453089bb13ca4b8c2ed80318bae29547de8a86804f13e494489ad146228bc51986b50d02275401382a505560a9c4b8803109f2127c95183ef0c76016427f8a2d21c6196c2bd833d08c2289c404880f101a0d3438887c7107a3dbc22988710cf500c6015811f09f2127c95192890cde1ad430183f921b6075413f83310ca649bc0dc801d016a0742013c4f9093e4a8c1f7802b023e1ad434089d5251226b451785f70ba228c402c866f08be28b4301825d21b6289413f92010662030432987e524de28ac03d9225049e034463582e318bd0066013801909f2436a00cc4f9003200c41a188bf0dfa4a248b08aa70b5e00cc329925c8067006483392630736057c16a802720de4a2415e86fd00620d0c04a803f117e2a9c02f858f00b20184019896b134a0a9c01d403386860de404e81e1030205f40554019805600c401386fd00323a2c03e80771f724ab427c91530cda0b0486d86f703f616fc76080650a860204025401989f2009c35a8019070e18b404584768033006401386b50b7e1bdc313808b0a410066013851b00b6009c28d851d00621bf400c815f21d63c5c81286f680333c7c0199031068201941e481910032311a018c0310a36010c833815f24c5010e018851b004e010c02dd01700ba040c336923f070d010e01880270a36147480c86e3092100ce78d90888063016c27c8043006601646198101010a4ab40184085846e0e7491980928063016c01384f9108a1bf437d8059008600cc619810121b600c415e806109623ec42b780850712498c049cf6d0a41021631d803b264621243fb929b137248d4531405b808600cc0138059067205cc6af817118ed010e27c92ad004e010c83385210956033c02c4043a55a3f0a01fc03f113d00ee5308a7313762994300805a806713e437e803106b2498c1ce80310dfa0d6483392630712051401392890cde436c019890f108a05847dc86fd1e720d6473085bd0b5e4a2437d8059008600ec030c45900c206540c08c4e80c331c40be8d8c807712c401d8fb10c764c8c42487f725362aa442984450d31010e37e8f3906b239842f790db25121bec02184b11f62016e35789bb151e29944bf89e50a5a109411685dd1df639da021c6fd06b24a242ac845910de29cc4dd8a6509d6020201fd2891f8500c6018839b0aa500c601380310dfa13e47ff8ec10b7e0dec120916102a20b3c7cb816d24fe087c04981b5010900c681880278dda0f041e180dd004e00c401f839b02cd00fe37e835902ca3b4402c803f188635840bf8d4e807f00fc628817518f100fe0b8818b1b2d00c61a18f9707821bf413e8003004e1bb4290402787864224013851d0dda0742013c1a7034a147406e83c307821b9c37683a90df61bf436b916303de00ac80b8043004e040c24686390cae1a3c1f780310712058c2218ecf007e0d0413e84670b3a056c991884b0f8a114c2a1403f8886) (ReplayFast.packedGroup 6 0x11c1cd8001008a00c2002c04f000a2a6c517803f14fa015c1ce897f002626ec01dc02f085200c2009c0cd0076004c26887e714c9015e06689e50c86013c5178005153600fc02b88431e1e011c000800515360334009803f14fa134402c8065142200ec71b86ed1c5a0edc4dd927b028a13045324057808e004c06686c50d86134403f404f809e001401f8a9a809f001402b89e5009e2a6a02bc04700b2004c06682c900fa16842cf807f09a2015a03ec0cd00260164023911710863c3c74684bf14f9013e30b801300b20d8c02380cd142201f4165902714f9011e02c8013019a0e240408363028e0e340238151023a00ec0588657150e2dcc52a80bb02da065c01f8a7d09a2013c3fc8f130a2902060238a2f019a19b401f8a7d0c6627941c8897f00f20f52027c013019a1c447c49003009d011e0028a9a8077016400984e1000a00ec54d400580b2004c27680cd010241940028ee90dba186c045400580b2020400980050b4a28ba002c05901024194023801309da12dc0668389145e29540a6815102a602ec32b82cd1d6a05b400284768103011c1848059002613b4066808110aa3ba43888a551fd22a1c2958f9b20760e2453e868903de25fc09f8a648103011c02c801309da416479f80808117134c83687e91e1102064dd829b151d011e02c8a110776004c27686d7019a020497f86ad10aa3ba4388808b0852011c0188e1d0796279473b8a5503de25fa045c08125fe10a41ac40819422016400984ed019a02043568fe910aa1c440cc8a7c8103016400984ed019a1ab47748a54809f020452a401394e6013c00984fb108a004c184808b00624b32045c1c500270c240668a9b002628bc0cd85a3152e2794251902280270c240098a7d153603342148a9714ca40444788a54809f29cc508804f010f4b740e28030809f01643348675019a013c4f28a9b145e1b7c53e914109ea127c7938259055e00c2027c66913ca0334027838907223f144bf81590dc9013e31a86390c8e2a5c1b184e5266a033454d8a870cb2175c8ac92e70bfa17e40278a8e81033fa4543407f819a175c1b48fe915c1014e1da814c809f0a6c4e4403b807e29f201bc6b91e9e39e43298383017a128c0508349207100be3368f02805b016404b80d701be09a40784019852a49ea007cd9b01ce35946cd8f631a51001e53f80c701ca133c0774005893e001c08581410ffa03d48e381a923fa472406a803b0cae00f4027800504e641fc04c8053029600640079053020e1a047be808b1c92306469a840f042200bc12683371422044c15840198cae128c179803724fd00160a087fd021600f401d86570352471c00380f5092e065c00a8005005a128c1cd83a105e649fc0fe8019016500b60a087fd2392471c007808700fe00b40408058810f00f47248c19190a08441268086800b195c35a866d0de6031417580050c66023c0ab800e8077128c447402d935644e200dc117005a0292003c0b70d3a03d481a8f47044e006c07680070ada00ec3408645179202640fe40f5894604cc96380f5121d04ce0a0927f035102ce04784b1026610b426f84d10165055e1c48a2f02a20bec1334151871e25fa07ac0f50cae221c18d8323063e18cc4eb867d0b76171c9a6410b82a2042a0aac24913f502de11381510035020e05b808280e74504039410f8006102a016c157021d00762f283990e423efc0e7802d07ca071c00e815502d105762f2823705b645b40e489b1040240520abc11709a6266a020c2cf1ffe010480a4153823a27720a8c69b05d6040a0a7c5d10cb615ec31f880b0ee2152c01a81a104061434370414d904221541c690991e8a39d20a1c4d3009229d209fc4250bfe235c940401180221bd208dc0150099019601f806510663f14323811a80cb191c018806187820b54837803f20d241ec0af815502b20af4069808f00c200f4032842d09a236dc8938e44827b0f8404e413b9c3a34a40bc8d9a8273387463e818f1a5104de0188084823f137c2688882808301041458f10805300a4010811f082904d614780f6820b0124094408f820a07ca01ccf811006150494c81bb054a023a00dc41d0286006a012c025007104ce012819e826300940c6412f804a4d52094c02502510476012811c825b00942ce4125804a04ca091c02509e5045e012846a8223009485140eb804a03aa087c0251311043601281f4819700940654109804a0b4a083c02510cd04160128fb0806300940184103804a1bfa080c025151503fe01288d481fb00944c140fb804a296207cc02511b103de0128a1481e7009451040f1804a26fa077c025157d03a60128ad281cb009456d40e3804a2a4a06fc025146503760128ab881af009453440cf804a2a82066c0251531030e01283a6817f00944f440b5804a2aba056c025156902ae0128a1a814f00944fa40a5804a2672051c02515b1027e0128acc813b00945404097804a29da04ac025153900fe00884f91ff600fa043c08701ae0ad4053404d804a0132049c1551f99021615e80a4804b009477c8085002a08c2042cef9010a29f494883d4810b00944f24081818602fa03ec107142101ee514845b1449009621480251df2299c53f845b152d00de33a8ae8804b3be403e8931004a02041c4807b006e132c0a28a831452196416483b506d6214442e88b314bd))) (q (q (ReplayFast.packedGroup 6 0x29342768049140e00744d7905910aa005438886470035012607d800714a2190402c85cd10ca2154075871100c5007607d800714a219042e885f300a63f1414d83892632294a003c0fb00a6001c1d4805907761a3483f89d9140e190c7e2907705360e240ac8a53149a197c2768070800f016400a8053000e211426d806b0091001e36b800709fa03ec00384db258221543888859100600542e88053003601241ce801d05fa15cc2d582a501064272024c0fb0056190c4ec402b81f600ac2c6401b81f6174402e8052800f03ec02d92c110aa1c4400a85d10be6014c031806700520124003801b03e2032a033c6d7015214f2031c01501f61744029849f08160176014802b00b9014e031805309b6023402c805b89da2932029ca2301f60164029805a80c7288c031802101f6288c033814d13b1019e2718a4e80770464014402b93b206fc07d4019803200ec088802b22ca48dc04d82b88057036400cc03b02223f141ac8037003200ac09e8103178d00ae0888fc500ce42d40154067822208f4037837f052a00649458995000a044401d8fc506b200dc00c84ff00b209cc01883fb032600f46948d9b09b64d7409a81270a521ab405784970c16215c048806680df04447e28359006e0064945805906fa00c409d401982223f141ac80370076482c805801924f60b7480b8289006201bc14490a521420a4c1328dc91a52335c6ee8155007901be0888fc5006e0d641398c131aca0fec01e8089249501b64d280f1072225a2033c9e70722025201dc00f022100be11e8fc506b200bc710840d0076019a02ec04f0d85004e35a860710660f1400940558c863fb2026c015008f0e340234049809e1b02022c0d708ae03ea01dce2100ba34a42e28cd6806b31f470e8139031205f46b2805d1b3500a60a48005001e00a401d803525c100ee007802914f201e4022804f001e00a401d814500b2296c269837114d500ee00780291f9a00d616a935c8053011402785d100f217cc014803b006a0ea49498e6b00b205141dd8a19143e13b42698714806b0e7401a803b801e0e7416a8fc50dca295c0a192e100b2051406d8a74806b295c0a192a7142500a601d839d008a013c0268fc500aa490424e88550e224bc4024802909a640ac01a4055809a01641ce8fc507524a4c9858e6b028a4a4c02c85f3008a17442768715084600a2026c045073a013402a83a9108e4a4c02c855d07710156026865900760e74022804f2482127442a87111ede40ac024803114da22e445b8a6f029e007453885730b1616240e3870e806b00dc5368a6f006a15cc00e404d808a013c03c839d009a127442a871125e20124014404d873a0ea4423891a808b01e407d839d046e011489c83a900da013404a803b0c7e13fc037803503420d341a5846301fe03e402a406f809a01b4022860b0ba60e7411b91390752025432c911b0a96115c2b9801d013d0116022807901de115c074404580da01ac01d863f006e01bc022805880df016401b806d009a00ec037857d0ae601ac00e80a280df15fc2be85730cb218fc27f824509da4bac42b87830f161fdc33f806f058e0eec581812b0d22126408a87dd0e761d9c2b382ee80df00745074045808a00d41dd80f280db003c067404d80f2042201dc0bf13ce003c03c806b00b200ec01489f7097627ba01dc00f073a016401d83a9108e27ac1dd89ce8077013c007803b08ae27fa01dc49d10aa1c447b789dc803b194c1ce90ff003900a603c80290c7618fc0534029807601e402682d500b2293427689d9005203ea026c03700f2293401d80450afa15cc03c8a510e42194c02681c121fe024c03a404d807601e41ce82d505b6013405680a701560d140228573003a037409180b4809b00ec03c89d905aa01e429c8079149a0b6c32c8079073a047c0228573003a293a022c5f3041a0ada01dc00f00f2296a014c00f00f2296c83783a9009e01e49208029001e01e41ce80eb14a200dc0ae91290ae60072014d241115e22ac528814f0ca6294c33986248007000c25780a8800310a47f489e100f200a40188047000100a62e789e70afa3fa402280bb00523f6c1ec844280530e242e787f310921b0c05f401789c2014400b401f811e20cc07e80cf0be6007c05f804d20ee0a6c0ac805901c6025c32f84ed0db221647c08ae5266a040200fc059011e20cc067801f005241fc092402997921a0200fc08f077e046a009c61d002610ac213801f00da1a140144037805e00fc2a2815b08b60012017c037005e001201bc34126ba13bc0ad402fa6ba17cc096804f00de01842d884671e46108c01788590b5a01e401b803b01c217644f3406f8b2a01c2032c4b709a247b2030c3890209013e31d829c807704b41c88981068a04d2017c12d023a0e3429f400f8076003c01f88410009003e0078031021e0012010c0150009003e214803f001e0564266400f800a0054139802f06b2013c498854500c2297c0608c7d01a2034c7e18077004204840074061926209cc8448c7d0182297a027c059000a01bc0178005009e015e22d80d6809f00142e884d104721b0422d884914ce28240ad89db076e0bc49308a628047051c0114041808201e2009c23b0025011e0948152805f00bc03040458c7604c2014c6750051008e747836d0b423a42009c02303d900160278a2f000a) (ReplayFast.packedGroup 5 0xc40038079001217cc2e8801100b24cd4009920522b2021432f8042802700c40038079001a0e247e282bd026e01b401e83bd0a9e0a9c920897a802300540068429009e00c40038079001217cc00780030ba2165401b835922b20e2409e801900b200d424f83cf005e14a2004c015001e001c0018a8303de261400689eb1cee003c4f5800700062a0c0f78985001a002454f82d100bd00264258f8113d607bc4c286b909523ef45468e6f0db60f64591400380060074006400388b62894000c01f001a005c00a8003001a17440008a5f13b6004432180590752051c7f64001802a007c0018363001a17442fa842500020914061800924a6212c88b89df002201641d480c88003016400a80010006001c00685d104d200844bc89b500360eb45068833002600c2010c01500420006003800112d5008600180110752006e0a3800d0ba2015200bc01700b1000e00d8002803f00341b1804c80070d8c0018015025d000e003800d14d6000c2e88429153e18ec2a8884b1fd22a3418c80388007001c006801b14d60d8c4c281df151a046c1f58031000611d200dc363001a0134025401789c2006a003c01f001e00540068021008e0a0400b800700b2134c0a3802709d6008c22383a90022277a013c03f14bd0086003801f001e1a2a00bc0170935007e02c800d004217cc00f8017000e157401989771cee098c4218a271cce17345058647266a29d41688a6e80431aec003401f8042007c00b8a79000e00342698015146a011c4f586430ba21b244218f0f146a01640a384c114d5007e0108017001a174400a801f13ba289c012d1171086399c0f5401f801a007c0034021885200a200fc20d0845005e03981f8801b10a400686d7001e005c0188095002a046c05f8fe90c7e0404086857d003e03dc8b4883d0072035a00fc00d0dae003c00b80311fd2043441992cf0059003602b8095002a02fc06786590be600c404e807300b2025c27686d910ae1fdc0068029003e03dc98085730041003604a80cf013a016424f8015017e03fc07c8125001a22740804021802a02fc04a863f006201142198f4f020215f472e802109fe00fc8a0849f09b2033c0128e570fde1aa489484091ece0d3424c402181ae116c04e401d80b2138427f800f0152019200dc14709a201440134017819e00fc084400781f601640038a5b007e006c511801d149a051c0108047000a293c0758016803b001c0438a5a8037001c0078a5a800f001402c80530036016c95080fb000e01242e88a4f09ce007450380612485007607d80070092014c16a801d25c21a34015405b80a601a400d4049802a172a00dc05900a6)) (q (ReplayFast.packedGroup 3 0x400480150006003c009805914f22774505930b06a9004e0308296802329c432f92e514b90026001800f000e010401d80788007000c004811a8007000c80980068013000c00480730151000e0048003000229e4000800d0ba200940194009801a17440018009000200cc88b884b000e005445c8a5d0bea00444bb80c304a602e4537841f1e31004600680010066190c00385d11fd229bc01c8573233a20c422d8a6c80134b3c003400380f600040398a268003000400180091452004401f8a34802300040048011001a001c0018a29002a3ef44ea8a2b07e610a4518401180024c1c004c009041a00540068429009e) (ReplayFast.packedGroup 2 0x280090006003c000800d0ba2016400a8013000e29e44bb89dd0be639dc42588431006399c00b83a90d2e002c00840178002001c00680590006003c53c800912ee00544ee8e771086399c8778a5c800f000c80880068027000c0039011001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25955 : (runProg 6 (evenMask 217) (s25955,get4 s25955 0) p25955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h96 h103 h106 h107 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s25955 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z5406,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6806,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2822 53),(R Z7659 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4264 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z5636 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u107 Z2222 107),(R Z7005 u110 110),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4548 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u74 74),Z6042,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2455,Z7191,Z2455,Z2455⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z715,(R (R Z5124 u32 32) u96 96),Z715,Z715⟩,⟨Z1496,Z6394,Z1496,Z1496⟩,⟨Z2689,(R Z7422 u64 64),Z2689,Z2689⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z5486,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z6886 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),(R Z7726 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4372 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z5652 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z7051 u74 74),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3100⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4953 u32 32) u79 79) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R Z6130 u74 74),Z1373,Z1373⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7237 u64 64),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3359⟩,⟨⟨(R Z783 u32 32),(R Z5183 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u78 Z1543 78),(R Z6492 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2725 53),(R Z7457 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5536 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6920,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2951 57),(R Z7791 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z301,(R (R Z4443 u32 32) u96 96),Z301,Z301⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5725 u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2319,(R Z7105 u74 74),Z2319,Z2319⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z4994 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,Z6234,Z1393,Z1393⟩,⟨Z2582,(R Z7286 u64 64),Z2582,Z2582⟩,Z3418⟩,⟨⟨Z887,(R (R Z5246 u32 32) u96 96),Z887,Z887⟩,⟨Z1592,(R Z6565 u64 64),Z1592,Z1592⟩,⟨(R u117 Z2747 117),(R Z7511 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1118,Z1118⟩,⟨(R u40 Z2044 40),Z6956,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z346 4),(R Z4470 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5839 u120 120),Z1288,Z1288⟩,⟨Z2405,(R (R Z7144 u64 64) u74 74),Z2405,Z2405⟩,Z3237⟩,⟨⟨(R u78 Z686 78),(R Z5044 u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1446 u96 96),Z6314,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2644,Z7350,Z2644,Z2644⟩,Z3488⟩,⟨⟨Z935,(R (R Z5346 u32 32) u96 96),Z935,Z935⟩,⟨(R u106 Z1743 106),(R Z6710 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2784 117),(R Z7596 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z6821,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u40 Z2869 40),Z7679,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u1 Z180 1),Z4284,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,(R (R Z5640 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u107 Z2234 107),(R Z7021 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3086⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4679 u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1341,Z6074,Z1341,Z1341⟩,⟨Z2461,Z7199,Z2461,Z2461⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z719,Z5131,Z719,Z719⟩,⟨Z1500,Z6422,Z1500,Z1500⟩,⟨Z2695,Z7426,Z2695,Z2695⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z5514 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1905 117),(R (R Z6900 u64 64) u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2931 121),(R Z7731 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4411,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1189,(R Z5658 u103 103),Z1189,Z1189⟩,⟨(R u107 Z2274 107),(R Z7066 u74 74),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3104⟩,⟨⟨(R u4 Z554 4),(R Z4972 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1377,(R Z6164 u74 74),Z1377,Z1377⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7247 u64 64),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3376⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5209 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,Z6526,Z1553,Z1553⟩,⟨(R u53 Z2732 53),Z7471,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5583 u120 120),Z1087,Z1087⟩,⟨(R (R Z1976 u104 104) u110 110),Z6930,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2974 121),(R Z7796 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z306,(R (R Z4452 u32 32) u96 96),Z306,Z306⟩,⟨(R u57 Z1242 57),(R Z5736 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z7115 u74 74),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3183⟩,⟨⟨Z618,(R (R Z5005 u79 79) u103 103),Z618,Z618⟩,⟨Z1404,Z6250,Z1404,Z1404⟩,⟨Z2602,(R Z7291 u64 64),Z2602,Z2602⟩,Z3425⟩,⟨⟨Z897,(R (R Z5264 u103 103) u120 120),Z897,Z897⟩,⟨(R Z1601 u96 96),(R Z6600 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2751 117),(R Z7521 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4108 u79 79) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1124,Z1124⟩,⟨(R u40 Z2052 40),(R Z6970 u64 64),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4494,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1305,Z5962,Z1305,Z1305⟩,⟨Z2415,(R (R (R Z7169 u64 64) u74 74) u110 110),Z2415,Z2415⟩,Z3245⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5060 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1469,Z6338,Z1469,Z1469⟩,⟨Z2659,Z7367,Z2659,Z2659⟩,Z3496⟩,⟨⟨Z942,(R (R Z5350 u32 32) u96 96),Z942,Z942⟩,⟨(R u106 Z1752 106),(R Z6736 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2788 117),(R Z7628 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z6837,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2916 57),(R Z7686 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4308,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5644 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u107 (R Z2238 u105 105) 107),Z7034,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,Z3092⟩,⟨⟨Z493,(R Z4716 u120 120),Z493,Z493⟩,⟨Z1349,(R Z6102 u74 74),Z1349,Z1349⟩,⟨(R u40 Z2469 40),(R Z7214 u64 64),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3331⟩,⟨⟨Z723,(R Z5141 u103 103),Z723,Z723⟩,⟨Z1518,Z6450,Z1518,Z1518⟩,⟨(R Z2714 u120 120),(R Z7433 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5518 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u103 103),Z6905,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2938 121),(R Z7747 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4424 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1205,(R Z5662 u103 103),Z1205,Z1205⟩,⟨(R u106 Z2281 106),(R Z7071 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1384,Z6174,Z1384,Z1384⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7262,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3384⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,Z6541,Z1567,Z1567⟩,⟨(R u117 Z2738 117),Z7480,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R (R Z5592 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1995,Z6935,Z1995,Z1995⟩,⟨(R u121 Z2979 121),(R Z7832 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4459 u32 32) u96 96),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z5748 u103 103) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2351,(R (R Z7124 u74 74) u110 110),Z2351,Z2351⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z631 78),(R Z5029 u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1420 u32 32),(R Z6278 u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2608,Z7298,Z2608,Z2608⟩,Z3443⟩,⟨⟨Z905,(R Z5316 u103 103),Z905,Z905⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2755 53),(R Z7566 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4175 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R Z5627 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u106 Z2176 106),Z6979,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u68 Z371 68),(R Z4524 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,Z5994,Z1313,Z1313⟩,⟨(R Z2423 u43 43),Z7173,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3258⟩,⟨⟨Z707,(R (R Z5102 u32 32) u96 96),Z707,Z707⟩,⟨Z1473,(R Z6348 u64 64),Z1473,Z1473⟩,⟨Z2665,Z7399,Z2665,Z2665⟩,Z3503⟩,⟨⟨Z958,Z5356,Z958,Z958⟩,⟨(R Z1787 u43 43),Z6762,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2807 53),(R Z7632 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5451,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R Z6855 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R Z7696 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4328 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1176,Z1176⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z7038 u74 74),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3096⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1367,(R Z6118 u74 74),Z1367,Z1367⟩,⟨Z2487,(R Z7226 u64 64),Z2487,Z2487⟩,Z3352⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5146 u103 103),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1531,Z6488,Z1531,Z1531⟩,⟨(R Z2718 u120 120),Z7442,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z5525,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u40 Z1939 40),Z6914,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2946,(R (R Z7765 u64 64) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4439 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1211,Z5691,Z1211,Z1211⟩,⟨Z2299,(R Z7080 u74 74),Z2299,Z2299⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1389,Z6194,Z1389,Z1389⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7276,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨Z859,(R (R Z5242 u32 32) u96 96),Z859,Z859⟩,⟨Z1571,(R Z6554 u110 110),Z1571,Z1571⟩,⟨(R u117 Z2742 117),Z7486,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5596 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u40 Z2036 40),Z6943,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z3000 57),(R Z7849 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4463 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),Z5826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7132 u74 74),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z5037 u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1442 u96 96),Z6302,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2613,Z7332,Z2613,Z2613⟩,Z3470⟩,⟨⟨Z914,(R (R Z5340 u32 32) u96 96),Z914,Z914⟩,⟨Z1712,(R (R Z6698 u64 64) u110 110),Z1712,Z1712⟩,⟨(R u53 Z2760 53),(R Z7577 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4212 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z5631 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u106 (R (R Z2186 u74 74) u105 105) 106),Z6989,(R u106 (R (R Z2186 u74 74) u105 105) 106),(R u106 (R (R Z2186 u74 74) u105 105) 106)⟩,Z3072⟩,⟨⟨Z387,(R (R Z4538 u103 103) u120 120),Z387,Z387⟩,⟨Z1325,(R Z6028 u64 64),Z1325,Z1325⟩,⟨(R u107 Z2433 107),Z7186,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3291⟩,⟨⟨Z711,(R (R Z5120 u32 32) u96 96),Z711,Z711⟩,⟨Z1479,Z6362,Z1479,Z1479⟩,⟨Z2670,Z7409,Z2670,Z2670⟩,Z3534⟩,⟨⟨Z967,(R Z5365 u103 103),Z967,Z967⟩,⟨(R u107 Z1805 107),Z6781,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2817 53),(R Z7642 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z5407,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),(R Z7663 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4266,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z5637 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u107 Z2224 107),Z7006,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u74 74),Z6046,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u40 Z2456 40),Z7193,(R u40 Z2456 40),(R u40 Z2456 40)⟩,(R Z3313 u96 96)⟩,⟨⟨Z716,(R (R Z5125 u32 32) u96 96),Z716,Z716⟩,⟨Z1497,(R Z6400 u64 64),Z1497,Z1497⟩,⟨Z2690,Z7423,Z2690,Z2690⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z6889 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),(R Z7728 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z225,Z4374,Z225,Z225⟩,⟨Z1181,(R Z5655 u103 103),Z1181,Z1181⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z7052 u64 64) u74 74),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3101⟩,⟨⟨Z546,(R Z4954 u79 79),Z546,Z546⟩,⟨Z1374,(R Z6142 u74 74),Z1374,Z1374⟩,⟨(R Z2503 u110 110),Z7239,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3372⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5193,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1545 78),Z6493,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2726 53),Z7458,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R Z5538 u103 103) u120 120),Z1070,Z1070⟩,⟨(R (R Z1972 u104 104) u110 110),Z6921,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2953 57),(R Z7792 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z302,(R (R Z4444 u32 32) u96 96),Z302,Z302⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5726 u103 103),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2320,(R Z7107 u74 74),Z2320,Z2320⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4995 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z6238,Z1394,Z1394⟩,⟨Z2585,(R Z7287 u110 110),Z2585,Z2585⟩,Z3420⟩,⟨⟨Z888,(R Z5247 u103 103),Z888,Z888⟩,⟨Z1594,(R Z6568 u64 64),Z1594,Z1594⟩,⟨(R u117 Z2748 117),Z7512,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4080 u79 79) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1119,Z1119⟩,⟨(R u40 Z2046 40),(R Z6958 u64 64),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4472 u103 103),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1299,(R Z5843 u120 120),Z1299,Z1299⟩,⟨Z2409,(R Z7156 u74 74),Z2409,Z2409⟩,Z3242⟩,⟨⟨(R u78 Z692 78),(R Z5048 u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1447,Z6322,Z1447,Z1447⟩,⟨Z2646,Z7351,Z2646,Z2646⟩,Z3489⟩,⟨⟨Z938,(R (R Z5347 u32 32) u96 96),Z938,Z938⟩,⟨Z1744,(R Z6712 u64 64),Z1744,Z1744⟩,⟨(R u117 Z2785 117),Z7602,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z5435 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z6825 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u40 Z2878 40),(R Z7681 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u1 Z181 1),Z4288,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1164,(R (R Z5641 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u107 Z2235 107),(R Z7030 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3087⟩,⟨⟨(R Z464 u42 42),(R Z4680 u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1344,(R Z6086 u110 110),Z1344,Z1344⟩,⟨(R u40 Z2463 40),Z7200,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3317⟩,⟨⟨Z720,Z5135,Z720,Z720⟩,⟨Z1505,(R Z6434 u110 110),Z1505,Z1505⟩,⟨Z2696,(R Z7430 u110 110),Z2696,Z2696⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5515 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6901,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z7732 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4421 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1192,(R (R Z5659 u103 103) u120 120),Z1192,Z1192⟩,⟨(R u107 Z2275 107),(R (R Z7067 u64 64) u74 74),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1378,(R (R Z6166 u64 64) u74 74),Z1378,Z1378⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7255,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3378⟩,⟨⟨Z811,Z5210,Z811,Z811⟩,⟨Z1564,Z6528,Z1564,Z1564⟩,⟨(R u53 Z2735 53),Z7472,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1088,Z1088⟩,⟨(R u40 Z1982 40),(R Z6931 u64 64),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7817 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z310,(R (R (R Z4454 u32 32) u96 96) u120 120),Z310,Z310⟩,⟨(R u57 Z1248 57),(R Z5737 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7116 u74 74),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3199⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5008 u79 79) u103 103) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1409,Z6253,Z1409,Z1409⟩,⟨Z2605,(R Z7292 u64 64),Z2605,Z2605⟩,Z3427⟩,⟨⟨Z899,(R Z5294 u120 120),Z899,Z899⟩,⟨(R (R Z1602 u79 79) u96 96),Z6634,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2752 117),(R Z7530 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4138 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1125,Z1125⟩,⟨(R u40 Z2053 40),Z6971,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z361 68),(R Z4498 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z5970,Z1310,Z1310⟩,⟨Z2416,(R Z7170 u74 74),Z2416,Z2416⟩,Z3246⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z5075 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1470,Z6342,Z1470,Z1470⟩,⟨Z2660,Z7368,Z2660,Z2660⟩,Z3498⟩,⟨⟨Z950,(R (R Z5351 u32 32) u96 96),Z950,Z950⟩,⟨(R u106 Z1755 106),(R Z6746 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2789 117),(R (R Z7629 u64 64) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z5440 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z6838 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2917 57),(R Z7687 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4318 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R (R Z5645 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u107 (R Z2239 u105 105) 107),(R Z7035 u64 64),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3093⟩,⟨⟨Z499,Z4727,Z499,Z499⟩,⟨Z1358,(R Z6106 u74 74),Z1358,Z1358⟩,⟨(R u40 Z2472 40),Z7216,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3337⟩,⟨⟨Z724,(R Z5142 u103 103),Z724,Z724⟩,⟨(R (R Z1521 u14 14) u32 32),Z6453,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2715 u120 120),Z7435,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6906,Z1924,Z1924⟩,⟨(R u121 Z2941 121),(R Z7753 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1207 u32 32),Z5684,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2282 106),(R Z7073 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1386,Z6178,Z1386,Z1386⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7263,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3385⟩,⟨⟨(R u65 Z845 65),(R (R Z5239 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z6542,Z1568,Z1568⟩,⟨(R u117 Z2739 117),(R Z7483 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3881,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1101,(R (R Z5593 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2003,Z6936,Z2003,Z2003⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7843 u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4460 u32 32) u96 96),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),(R Z5750 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2356,(R Z7125 u74 74),Z2356,Z2356⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z632 78),(R Z5034 u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1424,Z6286,Z1424,Z1424⟩,⟨Z2609,Z7304,Z2609,Z2609⟩,Z3445⟩,⟨⟨Z908,Z5325,Z908,Z908⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2756 53),Z7567,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4176 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1129,Z1129⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6980,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z372 68),(R Z4528 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R Z6014 u110 110),Z1315,Z1315⟩,⟨Z2425,Z7176,Z2425,Z2425⟩,Z3259⟩,⟨⟨Z708,(R (R Z5115 u32 32) u96 96),Z708,Z708⟩,⟨Z1474,Z6350,Z1474,Z1474⟩,⟨Z2666,Z7400,Z2666,Z2666⟩,Z3505⟩,⟨⟨Z961,Z5357,Z961,Z961⟩,⟨Z1788,(R Z6763 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2808 53),(R Z7639 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z5452,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z6882 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),Z7703,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4344,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z7041 u74 74),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3097⟩,⟨⟨(R Z517 u43 43),(R Z4925 u79 79),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1368,(R Z6122 u74 74),Z1368,Z1368⟩,⟨Z2490,Z7227,Z2490,Z2490⟩,Z3353⟩,⟨⟨(R Z780 u14 14),Z5165,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u78 Z1532 78),(R Z6489 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2721 53),(R Z7443 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5528 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6915,Z1942,Z1942⟩,⟨(R u57 Z2947 57),(R Z7767 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4440 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1229 u96 96),Z5696,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2308,(R (R Z7081 u64 64) u74 74),Z2308,Z2308⟩,Z3158⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1390,Z6206,Z1390,Z1390⟩,⟨Z2560,(R Z7277 u64 64),Z2560,Z2560⟩,Z3413⟩,⟨⟨Z864,(R (R (R Z5243 u32 32) u96 96) u120 120),Z864,Z864⟩,⟨Z1572,Z6557,Z1572,Z1572⟩,⟨(R u117 Z2743 117),(R Z7487 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z5597 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u40 Z2038 40),Z6944,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u57 Z3001 57),(R (R Z7850 u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4464 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z7135 u74 74),Z2401,Z2401⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z651 u79 79),(R Z5040 u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1443 u96 96),Z6306,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2623,Z7341,Z2623,Z2623⟩,Z3471⟩,⟨⟨Z915,(R (R (R Z5341 u32 32) u96 96) u103 103),Z915,Z915⟩,⟨(R Z1734 u42 42),(R (R Z6700 u64 64) u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2761 53),Z7586,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4243,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z5632 u32 32) u96 96),Z1146,Z1146⟩,⟨(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110),Z6990,(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4543 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,(R Z6030 u74 74),Z1329,Z1329⟩,⟨(R u107 Z2439 107),(R Z7187 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3293⟩,⟨⟨Z712,(R (R Z5121 u32 32) u96 96),Z712,Z712⟩,⟨Z1481,Z6374,Z1481,Z1481⟩,⟨Z2671,Z7411,Z2671,Z2671⟩,Z3536⟩,⟨⟨Z968,(R Z5368 u103 103),Z968,Z968⟩,⟨(R Z1814 u103 103),Z6791,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7651 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z5418 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6817 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2845 117),(R Z7666 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z175,Z4268,Z175,Z175⟩,⟨Z1161,(R (R Z5638 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u107 Z2225 107),(R Z7008 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3084⟩,⟨⟨(R u65 Z430 65),Z4639,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u74 74),Z6058,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2458,Z7195,Z2458,Z2458⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z717,(R (R Z5126 u32 32) u96 96),Z717,Z717⟩,⟨Z1498,Z6402,Z1498,Z1498⟩,⟨Z2691,Z7424,Z2691,Z2691⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z6898 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R (R Z7729 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R Z4380 u103 103),Z228,Z228⟩,⟨Z1182,(R Z5656 u103 103),Z1182,Z1182⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z7053 u74 74),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3102⟩,⟨⟨(R u4 Z548 4),(R (R Z4955 u79 79) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1375,(R (R Z6154 u74 74) u110 110),Z1375,Z1375⟩,⟨(R (R Z2504 u104 104) u110 110),Z7245,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3373⟩,⟨⟨(R u78 Z797 78),(R (R Z5195 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1546 78),Z6494,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2728 53),(R Z7460 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5540 u103 103),Z1076,Z1076⟩,⟨(R (R Z1974 u104 104) u110 110),Z6923,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2955 57),(R (R Z7793 u64 64) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z303,(R (R Z4446 u32 32) u96 96),Z303,Z303⟩,⟨Z1235,(R Z5730 u103 103),Z1235,Z1235⟩,⟨Z2321,(R Z7109 u74 74),Z2321,Z2321⟩,(R Z3181 u64 64)⟩,⟨⟨Z599,(R Z5000 u79 79),Z599,Z599⟩,⟨Z1398,Z6242,Z1398,Z1398⟩,⟨Z2598,(R Z7288 u110 110),Z2598,Z2598⟩,Z3422⟩,⟨⟨Z890,Z5251,Z890,Z890⟩,⟨Z1597,(R Z6597 u64 64),Z1597,Z1597⟩,⟨(R u117 Z2749 117),(R Z7518 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4092 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1120,Z1120⟩,⟨(R u40 Z2047 40),Z6964,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z351 4),Z4482,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5853 u120 120),Z1300,Z1300⟩,⟨Z2410,(R Z7164 u74 74),Z2410,Z2410⟩,Z3243⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z5053 u79 79) u120 120),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1450,Z6330,Z1450,Z1450⟩,⟨Z2648,(R Z7352 u64 64),Z2648,Z2648⟩,Z3493⟩,⟨⟨Z940,(R (R (R Z5348 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u106 Z1746 106),Z6719,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2786 117),Z7603,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5436 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6827,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R Z2881 u64 64),(R Z7682 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z4291,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,(R (R Z5642 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u107 (R Z2236 u105 105) 107),(R Z7031 u110 110),(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3088⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4695 u120 120),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1346,(R Z6098 u64 64),Z1346,Z1346⟩,⟨(R u40 Z2465 40),(R Z7201 u64 64),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3319⟩,⟨⟨Z721,Z5136,Z721,Z721⟩,⟨Z1507,Z6442,Z1507,Z1507⟩,⟨Z2707,Z7431,Z2707,Z2707⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R Z5516 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z6902,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2934 121),(R Z7737 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4422 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1195,(R Z5660 u103 103),Z1195,Z1195⟩,⟨(R u106 Z2279 106),(R Z7068 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1379,(R (R Z6168 u64 64) u74 74),Z1379,Z1379⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3380⟩,⟨⟨(R u1 Z814 1),(R (R Z5222 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,Z6533,Z1565,Z1565⟩,⟨(R u53 Z2736 53),(R Z7473 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R Z5590 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u40 Z1984 40),Z6932,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2977 121),(R Z7827 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1265 121),(R Z5741 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2347 u105 105),(R (R Z7117 u64 64) u74 74),(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z621 u14 14),(R (R Z5010 u79 79) u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1410,Z6254,Z1410,Z1410⟩,⟨Z2606,Z7295,Z2606,Z2606⟩,Z3428⟩,⟨⟨Z901,(R Z5309 u120 120),Z901,Z901⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6638 u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2753,Z7537,Z2753,Z2753⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4140 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z5625 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u40 Z2055 40),Z6973,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u68 Z365 68),Z4502,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,Z5984,Z1311,Z1311⟩,⟨Z2417,(R (R Z7171 u64 64) u74 74),Z2417,Z2417⟩,Z3247⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z5077 u103 103),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1471,Z6344,Z1471,Z1471⟩,⟨Z2661,(R (R Z7394 u64 64) u110 110),Z2661,Z2661⟩,Z3500⟩,⟨⟨Z954,(R Z5352 u103 103),Z954,Z954⟩,⟨Z1761,(R (R Z6747 u64 64) u74 74),Z1761,Z1761⟩,⟨(R Z2805 u120 120),Z7630,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5441 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z6847 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),Z7694,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4320 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R (R Z5646 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7036 u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3094⟩,⟨⟨Z505,(R (R (R Z4908 u32 32) u79 79) u96 96),Z505,Z505⟩,⟨Z1363,(R Z6110 u74 74),Z1363,Z1363⟩,⟨(R Z2477 u64 64),Z7220,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3341⟩,⟨⟨Z725,(R Z5143 u103 103),Z725,Z725⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6478 u110 110),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2716,Z7437,Z2716,Z2716⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z1935 40),Z6908,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u121 Z2943 121),(R Z7762 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z264,(R (R (R Z4428 u32 32) u96 96) u103 103),Z264,Z264⟩,⟨(R Z1208 u32 32),Z5685,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2284 106),(R Z7075 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1387,Z6186,Z1387,Z1387⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3386⟩,⟨⟨(R u65 Z851 65),(R (R Z5240 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1569,Z6549,Z1569,Z1569⟩,⟨(R u117 Z2740 117),(R Z7484 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1103,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1103,Z1103⟩,⟨(R u40 Z2032 40),Z6937,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 Z2981 121),(R Z7847 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z334,(R (R Z4461 u32 32) u96 96),Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5752 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2362,(R Z7126 u74 74),Z2362,Z2362⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z633 78),(R Z5035 u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1435,Z6294,Z1435,Z1435⟩,⟨Z2610,(R Z7306 u64 64),Z2610,Z2610⟩,Z3446⟩,⟨⟨Z911,(R (R Z5327 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z6690 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2757 53),Z7575,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4202 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z5629 u32 32) u96 96),Z1134,Z1134⟩,⟨(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R Z6981 u64 64),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110)⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4532 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,Z6018,Z1316,Z1316⟩,⟨(R u107 Z2428 107),Z7179,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3260⟩,⟨⟨Z709,(R (R (R Z5116 u32 32) u96 96) u103 103),Z709,Z709⟩,⟨Z1475,Z6358,Z1475,Z1475⟩,⟨Z2667,Z7402,Z2667,Z2667⟩,Z3506⟩,⟨⟨Z964,Z5361,Z964,Z964⟩,⟨(R Z1789 u43 43),Z6767,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2809 53),Z7640,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z5460 u103 103) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z6883 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2922 57),(R Z7704 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4359,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R Z5650 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2267 u43 43),(R Z7042 u74 74),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3098⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4939 u32 32) u79 79) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1370,(R Z6126 u74 74),Z1370,Z1370⟩,⟨Z2499,Z7229,Z2499,Z2499⟩,Z3355⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z5176,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u78 Z1534 78),(R Z6490 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2722 53),Z7451,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u117 Z1064 117),(R Z5534 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6916 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z7768 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z277,(R (R Z4441 u32 32) u96 96),Z277,Z277⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5703 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2316,(R Z7093 u74 74),Z2316,Z2316⟩,Z3177⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1391,(R Z6218 u110 110),Z1391,Z1391⟩,⟨Z2576,Z7284,Z2576,Z2576⟩,Z3415⟩,⟨⟨Z882,(R (R Z5244 u32 32) u96 96),Z882,Z882⟩,⟨Z1573,Z6558,Z1573,Z1573⟩,⟨(R u117 Z2744 117),(R Z7488 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1115,Z1115⟩,⟨(R u40 Z2040 40),(R Z6945 u64 64),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u57 Z3003 57),(R (R Z7851 u64 64) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R Z4466 u32 32) u96 96),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u121 Z1280 121),Z5837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,(R (R Z7136 u64 64) u74 74),Z2403,Z2403⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z680 78),(R Z5041 u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1444,Z6309,Z1444,Z1444⟩,⟨Z2634,(R Z7342 u64 64),Z2634,Z2634⟩,Z3472⟩,⟨⟨Z916,(R (R Z5344 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1736 u42 42),Z6702,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2762 53),(R Z7587 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4261 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1151,Z1151⟩,⟨(R u107 Z2220 107),(R Z6991 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4544 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1335 u74 74),Z6034,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7189,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3296⟩,⟨⟨Z713,(R (R Z5122 u32 32) u96 96),Z713,Z713⟩,⟨Z1485,Z6382,Z1485,Z1485⟩,⟨Z2677,Z7412,Z2677,Z2677⟩,Z3546⟩,⟨⟨Z969,(R Z5371 u103 103),Z969,Z969⟩,⟨Z1818,(R Z6792 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2820 53),Z7657,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5431 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6818,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2847 117),(R Z7672 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4272 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1162,Z1162⟩,⟨(R u107 Z2233 107),(R Z7015 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3085⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z4668,(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨(R Z1340 u74 74),Z6061,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u40 Z2459 40),(R Z7198 u110 110),(R u40 Z2459 40),(R u40 Z2459 40)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z718,Z5130,Z718,Z718⟩,⟨Z1499,Z6409,Z1499,Z1499⟩,⟨Z2694,Z7425,Z2694,Z2694⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z6899 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),Z7730,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4408 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,(R Z5657 u103 103),Z1186,Z1186⟩,⟨(R u107 Z2273 107),(R Z7056 u74 74),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3103⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1376,(R Z6162 u74 74),Z1376,Z1376⟩,⟨(R Z2505 u104 104),Z7246,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3375⟩,⟨⟨(R u78 Z799 78),(R Z5204 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1548 u96 96),(R Z6518 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2729 53),Z7466,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1081,(R Z5568 u120 120),Z1081,Z1081⟩,⟨(R Z1975 u110 110),Z6929,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2973 121),(R Z7795 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z304,(R (R Z4448 u32 32) u96 96),Z304,Z304⟩,⟨(R u57 Z1239 57),(R Z5731 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R Z7114 u74 74) u110 110),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨Z615,(R (R Z5004 u79 79) u103 103),Z615,Z615⟩,⟨Z1403,Z6246,Z1403,Z1403⟩,⟨Z2601,(R (R Z7289 u64 64) u110 110),Z2601,Z2601⟩,Z3424⟩,⟨⟨Z895,(R Z5261 u103 103),Z895,Z895⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6598 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u117 Z2750 117),Z7519,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4096 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1123,Z1123⟩,⟨(R u40 Z2050 40),Z6968,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4486,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1302,Z5914,Z1302,Z1302⟩,⟨Z2411,(R (R Z7168 u74 74) u110 110),Z2411,Z2411⟩,Z3244⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z5056 u79 79),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1461,(R Z6334 u110 110),Z1461,Z1461⟩,⟨Z2649,(R Z7361 u64 64),Z2649,Z2649⟩,Z3495⟩,⟨⟨Z941,(R (R Z5349 u32 32) u96 96),Z941,Z941⟩,⟨(R u106 Z1749 106),(R Z6730 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2787 117),Z7616,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5437 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z6828 u64 64),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u57 Z2914 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4303,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1166,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1166,Z1166⟩,⟨(R u107 (R Z2237 u105 105) 107),(R (R Z7033 u64 64) u110 110),(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,Z3091⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4699,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1347,(R Z6100 u64 64),Z1347,Z1347⟩,⟨Z2467,Z7203,Z2467,Z2467⟩,Z3323⟩,⟨⟨Z722,(R Z5140 u103 103),Z722,Z722⟩,⟨Z1509,(R Z6448 u64 64),Z1509,Z1509⟩,⟨(R Z2713 u120 120),Z7432,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6904,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),(R Z7740 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4423 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1203 u32 32),(R Z5661 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2280 106),(R Z7070 u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1381,Z6170,Z1381,Z1381⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7261 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3382⟩,⟨⟨(R u65 Z840 65),(R (R Z5235 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,Z6537,Z1566,Z1566⟩,⟨(R u117 Z2737 117),(R Z7479 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,(R (R Z5591 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u40 Z1986 40),Z6934,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7831 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4458 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5745 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2350,(R Z7119 u74 74),Z2350,Z2350⟩,Z3206⟩,⟨⟨(R Z624 u14 14),(R (R Z5011 u79 79) u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1415 u32 32),Z6266,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2607,Z7296,Z2607,Z2607⟩,Z3441⟩,⟨⟨Z903,(R (R Z5314 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1604 u79 79) u96 96),Z6642,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2754 53),(R Z7551 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4148 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z5626 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u40 Z2056 40),(R Z6978 u110 110),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z366 68),Z4506,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,Z5989,Z1312,Z1312⟩,⟨Z2421,(R (R Z7172 u64 64) u74 74),Z2421,Z2421⟩,Z3256⟩,⟨⟨Z706,(R (R Z5089 u32 32) u96 96),Z706,Z706⟩,⟨Z1472,(R Z6346 u64 64),Z1472,Z1472⟩,⟨Z2663,(R Z7397 u64 64),Z2663,Z2663⟩,Z3501⟩,⟨⟨Z956,Z5355,Z956,Z956⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,⟨Z2806,(R Z7631 u64 64),Z2806,Z2806⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6854,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2919 57),Z7695,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4322,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1175,Z1175⟩,⟨Z2242,(R Z7037 u74 74),Z2242,Z2242⟩,Z3095⟩,⟨⟨Z514,(R Z4914 u79 79),Z514,Z514⟩,⟨Z1364,(R Z6114 u74 74),Z1364,Z1364⟩,⟨Z2486,Z7225,Z2486,Z2486⟩,Z3351⟩,⟨⟨Z758,(R Z5145 u103 103),Z758,Z758⟩,⟨(R (R Z1526 u14 14) u32 32),Z6486,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2717 u120 120),Z7441,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5521 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 Z1937 40),(R Z6913 u110 110),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 (R Z2945 u105 105) 121),(R Z7763 u110 110),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4437 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1209,(R Z5689 u120 120),Z1209,Z1209⟩,⟨Z2295,(R Z7079 u74 74),Z2295,Z2295⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1388,Z6193,Z1388,Z1388⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7275,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩,⟨⟨(R u65 Z854 65),(R (R Z5241 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1570,(R Z6553 u110 110),Z1570,Z1570⟩,⟨(R u117 Z2741 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1108,(R (R Z5595 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u40 Z2033 40),(R Z6942 u110 110),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7848 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4462 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z5822,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z7127 u64 64) u74 74),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3211⟩,⟨⟨(R u78 Z634 78),(R Z5036 u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1441 u96 96),Z6298,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2611,Z7330,Z2611,Z2611⟩,Z3469⟩,⟨⟨Z913,(R Z5329 u103 103),Z913,Z913⟩,⟨(R Z1706 u105 105),(R Z6694 u110 110),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2758 53),Z7576,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4204 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5630 u32 32) u96 96),Z1135,Z1135⟩,⟨(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110),Z6983,(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110)⟩,Z3052⟩,⟨⟨(R Z384 u104 104),(R Z4536 u103 103),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1319,(R Z6026 u64 64),Z1319,Z1319⟩,⟨Z2430,Z7185,Z2430,Z2430⟩,Z3263⟩,⟨⟨Z710,(R (R Z5119 u32 32) u96 96),Z710,Z710⟩,⟨Z1476,Z6361,Z1476,Z1476⟩,⟨Z2668,Z7408,Z2668,Z2668⟩,Z3531⟩,⟨⟨Z966,Z5362,Z966,Z966⟩,⟨(R u107 Z1799 107),(R Z6778 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u53 Z2810 53),Z7641,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z5485,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z6885 u74 74),Z1871,Z1871⟩,⟨(R u57 Z2926 57),Z7716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4370 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R Z5651 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z7049 u74 74) u110 110),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3099⟩,⟨⟨(R u107 Z535 107),(R Z4945 u79 79),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1372,(R Z6129 u74 74),Z1372,Z1372⟩,⟨(R (R Z2501 u104 104) u110 110),Z7236,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3357⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5179 u120 120),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u78 Z1536 78),(R Z6491 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2724 53),(R Z7452 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5535 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z6917,Z1969,Z1969⟩,⟨(R u57 Z2950 57),(R Z7790 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z281,(R (R Z4442 u32 32) u96 96),Z281,Z281⟩,⟨(R (R Z1232 u96 96) u120 120),Z5705,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2318,(R Z7095 u74 74),Z2318,Z2318⟩,Z3178⟩,⟨⟨(R u68 Z589 68),(R (R Z4991 u79 79) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z6226,Z1392,Z1392⟩,⟨Z2581,Z7285,Z2581,Z2581⟩,Z3417⟩,⟨⟨Z885,(R (R Z5245 u32 32) u96 96),Z885,Z885⟩,⟨Z1590,Z6561,Z1590,Z1590⟩,⟨(R u117 Z2745 117),Z7510,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1116,Z1116⟩,⟨(R u40 Z2042 40),Z6947,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3010 57),(R Z7852 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4468 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1282,Z5838,Z1282,Z1282⟩,⟨Z2404,(R Z7143 u74 74),Z2404,Z2404⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z681 78),(R Z5042 u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1445 u96 96),Z6310,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2635,Z7344,Z2635,Z2635⟩,Z3475⟩,⟨⟨Z917,(R (R Z5345 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1738 u42 42),(R Z6708 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2763 53),Z7595,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4262 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R (R Z5635 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u107 Z2221 107),(R Z7000 u64 64),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4546 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z6038,Z1336,Z1336⟩,⟨Z2454,Z7190,Z2454,Z2454⟩,(R Z3311 u120 120)⟩,⟨⟨Z714,(R (R (R Z5123 u32 32) u96 96) u120 120),Z714,Z714⟩,⟨Z1495,(R Z6386 u110 110),Z1495,Z1495⟩,⟨Z2683,Z7421,Z2683,Z2683⟩,Z3548⟩,⟨⟨Z970,(R Z5372 u103 103),Z970,Z970⟩,⟨(R u4 Z1822 4),Z6794,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),Z7658,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25955 ok25955)
