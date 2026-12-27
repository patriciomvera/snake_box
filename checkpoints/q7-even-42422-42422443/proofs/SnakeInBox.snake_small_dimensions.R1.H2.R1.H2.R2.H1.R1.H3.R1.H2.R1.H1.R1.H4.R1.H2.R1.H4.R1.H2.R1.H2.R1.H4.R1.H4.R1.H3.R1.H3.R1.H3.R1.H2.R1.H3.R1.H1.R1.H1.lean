import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33248 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8389566525) (lf 7674566187574735667212) (lf 90117)) (node (lf 88858040197222780681601030) (lf 17046757502) (lf 8560280149878373056580) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 1008908577555300382) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160135155916) (lf 981902374564741206) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1646745) (lf 3277077) (lf 7010609502809062080526) (lf 1646745)) (node (lf 130304007577741) (lf 1135030260326170720) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 8855274920576303972398) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1022420478901846028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14027202705) (lf 3547567) (lf 8560081966206000955414) (lf 14027202705)) (node (lf 12148170899) (lf 11677925422) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 927841586850152502) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 1022421579353014298) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50031738707987) (lf 3309929) (lf 8117423164328507850784) (lf 50031738707987)) (node (lf 94300641405253634983526424) (lf 15301640276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12618104419557713788950) (lf 8265123241897275113548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023669) (lf 1044936275599843384) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204359) (lf 1148555360443678910) (lf 7969930265536739541004) (lf 1204359)) (node (lf 3825541159) (lf 98964972961844) (lf 3825541159) (lf 3825541159)) (node (lf 4094107681) (lf 125351037141022) (lf 4094107681) (lf 4094107681)) (node (lf 123159933796558) (lf 9298167939321234718810) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 13624369291) (lf 3211553) (lf 7010438369321756573716) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 139646903238776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 1026916380605972526) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 828740403405979662) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801122323) (lf 3408207) (lf 7010483408616565243930) (lf 46732801122323)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781587041621250719886) (lf 9298167919530025418806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 1022425977802244128) (lf 15906676941) (lf 15906676941))) (node (node (lf 17044242358287) (lf 3252619) (lf 6936804525309719674918) (lf 17044242358287)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 9371981929517390020684) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 1022435875420307518) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1351813) (lf 8121098337) (lf 7674521152677973508110) (lf 1351813)) (node (lf 15637815465) (lf 963882479503720524) (lf 15637815465) (lf 15637815465)) (node (lf 14161633475) (lf 125352379449374) (lf 14161633475) (lf 14161633475)) (node (lf 12986944727638820388896) (lf 9298240000213807661152) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 25840603750411) (lf 3326247) (lf 7969840197942238478356) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 15435874334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698504387) (lf 1026919677798547508) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 1022407285298987028) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84023517546408279848181766) (lf 3473751) (lf 7305766421785276301338) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178579145) (lf 1080966172667183162) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 1044959919126413348) (lf 16175194287) (lf 16175194287))) (node (node (lf 123156108083344) (lf 1105950) (lf 8560118009296671146032) (lf 123156108083344)) (node (lf 68723570860085) (lf 131956831289446) (lf 68723570860085) (lf 68723570860085)) (node (lf 123159866687640) (lf 8855446074954330406990) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147495) (lf 1044959922616074328) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335897) (lf 3293449) (lf 7231844330904412749838) (lf 335897)) (node (lf 6862972516324592599178) (lf 125353386082388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 1144040757646000230) (lf 811043) (lf 811043))) (node (node (lf 5435957263) (lf 3522869) (lf 6493974572352735019030) (lf 5435957263)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 112713566560397) (lf 1026919679140855860) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 1022408384944848918) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 3440993) (lf 7231916398394055458848) (lf 3825475609)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 1080966173204283450) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 1022425978875985968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274414891845003001860) (lf 15033475168) (lf 8560145035292481929272) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 1135002771930857502) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 119854821228628) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 5682272791614206427148) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 548871) (lf 139104664527069) (lf 7231952416195958210572) (lf 548871)) (node (lf 88859811120685952352403462) (lf 8926461982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139650796011694) (lf 112155823800350) (lf 139650796011694) (lf 139650796011694)) (node (lf 138553499295948) (lf 9298167937122211463254) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 1006739467) (lf 3211543) (lf 7305766415188206534670) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1080989263955099748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 9298077843139431333934) (lf 5436416069) (lf 5436416069)) (node (lf 65427989127207) (lf 1022431474018287628) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812127763) (lf 3260741) (lf 8117396137233185439766) (lf 1812127763)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (node (lf 114912858300615) (lf 1080963973643927606) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 1022435873004388378) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868947) (lf 3441003) (lf 7969930276531855818784) (lf 120409073868947)) (node (lf 833265998702641304) (lf 16912449620) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384967) (lf 9298140910026889052236) (lf 14564384967) (lf 14564384967)) (node (lf 2007219) (lf 1022424880169648188) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335435) (lf 8523817073) (lf 8560280119092047478796) (lf 1335435)) (node (lf 7046766629) (lf 918834388467810358) (lf 7046766629) (lf 7046766629)) (node (lf 499745) (lf 138546787287070) (lf 499745) (lf 499745)) (node (lf 139652608213198) (lf 1080983765390327898) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 9887652990688889487364) (lf 3359011) (lf 7969714097152671875092) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 11543085086) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 1080959576134516782) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022420479036063758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840614172431630340) (lf 3211601) (lf 7969714100451206758426) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 12214501430) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 9298194941127789690934) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 1044959918857977888) (lf 15906480301) (lf 15906480301))) (node (node (lf 10551816850933027127318) (lf 3449251) (lf 8560118003799113007142) (lf 10551816850933027127318)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 1135019264605880396) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 1022435875822960708) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 188423) (lf 3162371) (lf 5903651735997144842254) (lf 188423)) (node (lf 3959791659) (lf 112159246712908) (lf 3959791659) (lf 3959791659)) (node (lf 55531042054213) (lf 1135033558256893982) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 9372081019704308629600) (lf 15101272273) (lf 15101272273))) (node (node (lf 81605370651179753903570950) (lf 3522861) (lf 8560280123490093989908) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 17046683678) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 8043744285419708792884) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461608) (lf 846758100450377748) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963853893275631750) (lf 3211609) (lf 8560145018799807512602) (lf 963853893275631750)) (node (lf 65425170161703) (lf 126456320278586) (lf 65425170161703) (lf 65425170161703)) (node (lf 132506252353737) (lf 963872582892437562) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 1022420480646676518) (lf 17114718415) (lf 17114718415))) (node (node (lf 11208532131) (lf 12080685108) (lf 8117423173124600873008) (lf 11208532131)) (node (lf 8389107757) (lf 16107110512) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9298194954321929224270) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 6789041407241773760524) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1187975) (lf 3244301) (lf 8117288046444081840142) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 9060679764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 9298122878036193493036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 1144052852273938552) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3522871) (lf 7305631311597431685142) (lf 3288604689)) (node (lf 1080961229026328720) (lf 98967723868206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912724033677) (lf 7527109351664846848054) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731))) (node (node (lf 10805780631) (lf 3424613) (lf 6936804522011184791584) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 13825114190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 8855365009061525962828) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 846777891659677752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125905692598437) (lf 15435874309) (lf 8117504242315940200504) (lf 125905692598437)) (node (lf 8523341855) (lf 1144013269854748702) (lf 8523341855) (lf 8523341855)) (node (lf 51133398294605) (lf 123153356161108) (lf 51133398294605) (lf 51133398294605)) (node (lf 66527500640313) (lf 6789077436038792790028) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286739) (lf 1139548161054703804) (lf 8117396131735627300876) (lf 286739)) (node (lf 6715398561535624495238) (lf 94566926450732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516157) (lf 1135019264605519902) (lf 516157) (lf 516157)) (node (lf 15101255887) (lf 1035945570093285462) (lf 15101255887) (lf 15101255887))) (node (node (lf 9597722763) (lf 3326231) (lf 8560145012202737745934) (lf 9597722763)) (node (lf 1433647) (lf 1135032459483644004) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 8855401021365870575662) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 1044959917515800588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161191059) (lf 3211591) (lf 7969849206241004863510) (lf 14161191059)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967751) (lf 963870383869182006) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 1022408385615937568) (lf 8389501005) (lf 8389501005))) (node (node (lf 119859250946194) (lf 3285391) (lf 6789149506826970382372) (lf 119859250946194)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 972880880249536572) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597603) (lf 1040497) (lf 8117234003248553295886) (lf 1597603)) (node (lf 11342766245) (lf 1026920779524898870) (lf 11342766245) (lf 11342766245)) (node (lf 401441) (lf 1135024762163740702) (lf 401441) (lf 401441)) (node (lf 53332555800609) (lf 8486529217773582450784) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 112711552835723) (lf 3260709) (lf 7010510426915794632724) (lf 112711552835723)) (node (lf 105015240155279) (lf 12482723870) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107521035) (lf 8264961099116549947444) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642341) (lf 1022431474152505358) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 3375445) (lf 7674638252865355120666) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 125356540198966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298454544) (lf 8265060181606887161914) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 828752499644497956) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214846481) (lf 3375485) (lf 7305766428382346068006) (lf 2214846481)) (node (lf 9224227824150619963546) (lf 15033368672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584173128) (lf 1080977167783460942) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 7852564533) (lf 1022431477910601798) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1237127) (lf 3293443) (lf 7231817309306648477710) (lf 1237127)) (node (lf 11611234467) (lf 113258624122958) (lf 11611234467) (lf 11611234467)) (node (lf 97926681115941660810297348) (lf 138546787581982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1080989262948466788) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 927820697673220230) (lf 3457327) (lf 7010456384819777716246) (lf 927820697673220230)) (node (lf 7583703087) (lf 102266124582956) (lf 7583703087) (lf 7583703087)) (node (lf 51132727140365) (lf 9371909858729212428340) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992018976014504) (lf 1022425976996937748) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1253401) (lf 3342681) (lf 8560226083593100328986) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 139650460008506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8855378520966094717072) (lf 981886981401952314) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913489) (lf 1022431475763118118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013854883) (lf 12483354682) (lf 7231970454783723536440) (lf 12013854883)) (node (lf 139100905971885) (lf 17046683768) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584816600607743361050) (lf 1008923970718318676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986667575) (lf 8117206980551277395980) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1187973) (lf 3211535) (lf 6789194530728616263694) (lf 1187973)) (node (lf 97318390292621) (lf 1035945571099918422) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768159698950) (lf 9298167914032467279916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280644) (lf 1022399588180606988) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715087) (lf 3391803) (lf 8560009908611962896406) (lf 10805715087)) (node (lf 3691421747) (lf 113261375242286) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 8264979114614571089974) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 1022438071759241238) (lf 1958115) (lf 1958115))) (node (node (lf 12416393365) (lf 3408231) (lf 7010609512704666730528) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 125358150811726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133264076821) (lf 1008918473160163404) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085497268139327664) (lf 1022425979412856888) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8412490009117514285188) (lf 1089656) (lf 7969876248729490063420) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 981884780365135902) (lf 34638576082975) (lf 34638576082975)) (node (lf 68725987057749) (lf 1080990361923141716) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007707) (lf 7305586270103599759372) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 8117423153333391573004) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1135002772535476270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228259873) (lf 113257751363614) (lf 4228259873) (lf 4228259873)) (node (lf 17114554583) (lf 1135024762164019286) (lf 17114554583) (lf 17114554583))) (node (node (lf 10403045515) (lf 3473695) (lf 5682272796012252938260) (lf 10403045515)) (node (lf 34637770711055) (lf 1135033558995271782) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 8855419035764380090414) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022405085873045518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3375437) (lf 8117504223624242528278) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 126455917625396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893197967) (lf 981884782378696758) (lf 13893197967) (lf 13893197967)) (node (lf 16980517101) (lf 846764697520144416) (lf 16980517101) (lf 16980517101))) (node (node (lf 34636831121435) (lf 3424627) (lf 8560118002699601379364) (lf 34636831121435)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430036119) (lf 9371972922318135263308) (lf 14430036119) (lf 14430036119)) (node (lf 1859763) (lf 1044938474623098940) (lf 1859763) (lf 1859763)))) (node (node (node (lf 303109) (lf 1024121) (lf 6789077437138304417806) (lf 303109)) (node (lf 11879653541) (lf 1026922978548154426) (lf 11879653541) (lf 11879653541)) (node (lf 13624713411) (lf 1026943867054456862) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 9371972933313251541088) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891447050372) (lf 3211559) (lf 7231952420594004721684) (lf 918828891447050372)) (node (lf 105015105872015) (lf 14362001438) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 8264979113515059462196) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 1044959917650018318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 47832447049751) (lf 3490133) (lf 7969822186842263846938) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 139650191573046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595529) (lf 8265069188806141919290) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449731119) (lf 1022424878559035428) (lf 7449731119) (lf 7449731119))) (node (node (lf 123156108083344) (lf 3408255) (lf 7010591507102250238000) (lf 123156108083344)) (node (lf 4094124085) (lf 131956697071716) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297584074776) (lf 8486484171881704013902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 1022435876628267088) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 204805) (lf 3178761) (lf 8117261024846317568014) (lf 204805)) (node (lf 12550791339) (lf 119855693643860) (lf 12550791339) (lf 12550791339)) (node (lf 8412634141899923931268) (lf 8264961094718503436332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 1080990362460094566) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3375413) (lf 7969687076654419230742) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827939107644646129676) (lf 8486511179185817124916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 1044959918052671508) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3473755) (lf 7010510433512864399392) (lf 5972893719)) (node (lf 135802505339063) (lf 119860458373196) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 828759095103651888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528894308389) (lf 14362001413) (lf 8117414170323392626744) (lf 55528894308389)) (node (lf 1564735) (lf 1135001672419213342) (lf 1564735) (lf 1564735)) (node (lf 14832853147) (lf 117655797940308) (lf 14832853147) (lf 14832853147)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253521) (lf 3326223) (lf 8560081961807954444302) (lf 1253521)) (node (lf 97318390243469) (lf 1135024762768031830) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 6863008546213539004462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 1022408384273760268) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456909) (lf 3522875) (lf 6789194535126662774806) (lf 11879456909)) (node (lf 3959840787) (lf 123156980039726) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898132620) (lf 8412634131997808754742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 1022408385213284378) (lf 1859755) (lf 1859755))) (node (node (lf 14564139161) (lf 3539303) (lf 7231979448788838760480) (lf 14564139161)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726246480931749908) (lf 112158239785036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 972878682836893752) (lf 811091) (lf 811091))) (node (node (lf 1368103) (lf 16912539772) (lf 8560262132181328658494) (lf 1368103)) (node (lf 69823216607263) (lf 918836583665713182) (lf 69823216607263) (lf 69823216607263)) (node (lf 139103322218715) (lf 138546787582036) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056411) (lf 7674539165976971395084) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 155653) (lf 8389501021) (lf 8560009903114404757516) (lf 155653)) (node (lf 88859811084653856798556166) (lf 100064484048926) (lf 8117540284307098763344) (lf 88859811084653856798556166)) (node (lf 105015844192430) (lf 1080966172666970142) (lf 105015844192430) (lf 105015844192430)) (node (lf 138553499295962) (lf 9298140915524447191126) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1646761) (lf 3293461) (lf 7969840194643703595022) (lf 1646761)) (node (lf 103915460010125) (lf 1035953267547095140) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 837765196256067630) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 1022421578413490188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3178821) (lf 6936804516513626652694) (lf 1204243)) (node (lf 12550856883) (lf 138550143057966) (lf 12550856883) (lf 12550856883)) (node (lf 12322920481182758551622) (lf 9298086854736732602422) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 1022424877887946778) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707979) (lf 3342697) (lf 8560145022098342395936) (lf 50031738707979)) (node (lf 833265998702641304) (lf 15435874388) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12618104419007622332438) (lf 8412697194487219961932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 1044959920468590648) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335431) (lf 8523849849) (lf 8117504218126684389388) (lf 1335431)) (node (lf 7046766631) (lf 1135006071070359604) (lf 7046766631) (lf 7046766631)) (node (lf 499769) (lf 126450682986526) (lf 499769) (lf 499769)) (node (lf 139653010899158) (lf 1026940569861783642) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 7453250302387237781643) (lf 3244321) (lf 5903651739295679725588) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 139647037456504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564335817) (lf 8855473078959908634670) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022418280012775438) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801155093) (lf 3440975) (lf 7231844337501482516506) (lf 46732801155093)) (node (lf 103915996995733) (lf 102266795671606) (lf 103915996995733) (lf 103915996995733)) (node (lf 1712209) (lf 8486529194683838267446) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1022431475360464928) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636696870935) (lf 3375481) (lf 7010591501604692099110) (lf 34636696870935)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348821) (lf 1080976068808933452) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 1044959920871243838) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1613957) (lf 991345) (lf 7969669057857863204878) (lf 1613957)) (node (lf 15637881001) (lf 1035940073541779532) (lf 15637881001) (lf 15637881001)) (node (lf 8338874188302428700867) (lf 1135032458745249822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 9372026976508780085344) (lf 15101305049) (lf 15101305049))) (node (node (lf 43432789794827) (lf 3375405) (lf 8117414150532183326740) (lf 43432789794827)) (node (lf 8781505959783715651726) (lf 16107044894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698504331) (lf 1080962874132299828) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 1022408384810631188) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615582834835) (lf 3490135) (lf 7674701303260138422298) (lf 100615582834835)) (node (lf 65425170178103) (lf 119859250413626) (lf 65425170178103) (lf 65425170178103)) (node (lf 132506252353741) (lf 102262635135034) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 1022413883576811558) (lf 17114718439) (lf 17114718439))) (node (node (lf 2617548835) (lf 11543830572) (lf 7010609521500759752752) (lf 2617548835)) (node (lf 68723570860077) (lf 15436021862) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311374549144) (lf 9298167932724164952142) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147479) (lf 1044959922884509788) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598041) (lf 3326217) (lf 7305631307199385174030) (lf 598041)) (node (lf 1417261) (lf 126452897726548) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1080958476085788716) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876195) (lf 1135039055815180400) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3408183) (lf 6789122477532624715798) (lf 2214731789)) (node (lf 132503030833297) (lf 11543707692) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793849485) (lf 9371972909123995729972) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443))) (node (node (lf 5972959257) (lf 3490145) (lf 7674638256163890004000) (lf 5972959257)) (node (lf 105015642742935) (lf 13691191372) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 9298239979323086733370) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 1022431476434206768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99517413499043) (lf 15033491552) (lf 7674728341350577111096) (lf 99517413499043)) (node (lf 4228309039) (lf 981883680853491742) (lf 4228309039) (lf 4228309039)) (node (lf 53332555817045) (lf 1135026961187029076) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121032793) (lf 6051207673089068548108) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 7305739392490930634764) (lf 155659)) (node (lf 100617059360931) (lf 9060679710) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228358201) (lf 1008918473160097822) (lf 4228358201) (lf 4228358201)) (node (lf 15101288663) (lf 8486529212276024311894) (lf 15101288663) (lf 15101288663))) (node (node (lf 1812045835) (lf 3227927) (lf 7674701296663068655630) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 125353252028516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286981) (lf 8855364992568851546158) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 1022435872064864268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3293509) (lf 7010609507207108591638) (lf 10134659219)) (node (lf 12550824083) (lf 112162266251316) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 100063611879478) (lf 14027448523) (lf 14027448523)) (node (lf 8389501029) (lf 1022438072027676698) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073868939) (lf 3457387) (lf 8117504229121800667168) (lf 120409073868939)) (node (lf 101717040758936) (lf 17046683732) (lf 101717040758936) (lf 101717040758936)) (node (lf 16577667287) (lf 8412724216084984234060) (lf 16577667287) (lf 16577667287)) (node (lf 2023651) (lf 891816086956720188) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 8523817057) (lf 5534689832924518449166) (lf 1597579)) (node (lf 3825606697) (lf 100064484294710) (lf 3825606697) (lf 3825606697)) (node (lf 3825606689) (lf 1026938369496236062) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 9298239996915272777818) (lf 1843297) (lf 1843297))) (node (node (lf 9887797105876965343236) (lf 3424547) (lf 8117288049742616723476) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 11677319198) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 9298239972726016966702) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022421578547707918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3244369) (lf 8117288053041151606810) (lf 99516071190675)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298487368) (lf 9298239977124063477814) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1957999) (lf 1022408385884373028) (lf 1957999) (lf 1957999))) (node (node (lf 10551816850933027127310) (lf 3473785) (lf 7010609516003201613862) (lf 10551816850933027127310)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 1144026463994839116) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 972885279906660420) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 319495) (lf 3195139) (lf 6493947546356924235790) (lf 319495)) (node (lf 3959808043) (lf 1144026463994478597) (lf 3959808043) (lf 3959808043)) (node (lf 55531042086981) (lf 131949449314334) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 1035953266674679908) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370723245044590043142) (lf 3359023) (lf 5903651740395191353366) (lf 81605370723245044590043142)) (node (lf 26941189365801) (lf 95669054717996) (lf 26941189365801) (lf 26941189365801)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 1022420479438716948) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7896026202252887867526) (lf 3227993) (lf 7969876230037792391194) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 131953878499386) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353681) (lf 9298122885732774887482) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 1022421580158320678) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476967587) (lf 12080701492) (lf 8117504237917893689392) (lf 11476967587)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696388745191374922) (lf 1080977168320561230) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8523800631) (lf 6936615359831718608908) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1253511) (lf 3260685) (lf 8560009904213916385294) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 138547391594580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 981879284820557868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 138001326563388) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3178809) (lf 7674566193072293806102) (lf 5436088337)) (node (lf 1080961229026295952) (lf 100067235512366) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 121510062301325) (lf 7600896327959819272246) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429))) (node (node (lf 12416393367) (lf 3457381) (lf 7010591498306157215776) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 117661569302606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 981902380672499858) (lf 9298086866831360507980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8892402629997261095088) (lf 1022420481854636088) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125906229469349) (lf 15436144742) (lf 8117540271112959230008) (lf 125906229469349)) (node (lf 34638576148527) (lf 918834384642424862) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718605909) (lf 1135030259721961556) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643491687329514818043960) (lf 6936651388628737638412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548899) (lf 1139548161054572732) (lf 8117414146134136815628) (lf 548899)) (node (lf 8486285992611741450374) (lf 1135001673023848492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325425) (lf 113255335444510) (lf 4228325425) (lf 4228325425)) (node (lf 17114603735) (lf 9298194958719975735382) (lf 17114603735) (lf 17114603735))) (node (node (lf 10403029131) (lf 3162395) (lf 7969876223440722624526) (lf 10403029131)) (node (lf 34637904994343) (lf 1080990363466727526) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047159881) (lf 963865985822670894) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 1022398488803180558) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3260743) (lf 8117423158830949711894) (lf 10403111059)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858267791) (lf 9298122883533751631926) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 1022413883174158368) (lf 8389500973) (lf 8389500973))) (node (node (lf 119859250946186) (lf 3482023) (lf 6789194542823244169252) (lf 119859250946186)) (node (lf 33539064487963) (lf 126458199326806) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415255) (lf 8486529206778466173004) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 1022435875286089788) (lf 2056403) (lf 2056403)))) (node (node (node (lf 7158066364012550996100) (lf 1040481) (lf 5682272792713718054926) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 100064484589622) (lf 11879653543) (lf 11879653543)) (node (lf 11806195463340117327904) (lf 1080983764853276702) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510321745) (lf 8855464099248444571744) (lf 6510321745) (lf 6510321745))) (node (node (lf 774698310208405636) (lf 3309861) (lf 8117315071340380995604) (lf 774698310208405636)) (node (lf 131404458762415) (lf 13690830878) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893214411) (lf 8486322028001467220020) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 972855591482097678) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 98966046916740) (lf 3391829) (lf 8117360110635189665818) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 131953610063926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 918836586618650682) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 846766896543399972) (lf 7449927727) (lf 7449927727))) (node (node (lf 6509830175) (lf 3416479) (lf 7969849215037097885734) (lf 6509830175)) (node (lf 9224218816401005428890) (lf 138553498501216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 8486466157483194499150) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852433461) (lf 1022435875957178438) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1368199) (lf 3514795) (lf 7305604285601620901902) (lf 1368199)) (node (lf 12550774955) (lf 1135020364721520718) (lf 12550774955) (lf 12550774955)) (node (lf 125907840311491) (lf 1144052852273938462) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 9298240002412830916708) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7600842263877932630150) (lf 3506479) (lf 7231817313704694988822) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 112161729380396) (lf 3288703017) (lf 3288703017)) (node (lf 59928820162573) (lf 8265123228703135580212) (lf 59928820162573) (lf 59928820162573)) (node (lf 893027) (lf 1022431474555158548) (lf 893027) (lf 893027))) (node (node (lf 1677910037) (lf 3359067) (lf 8117540254620284813338) (lf 1677910037)) (node (lf 101717107957911) (lf 113263388508236) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966672) (lf 9298140900131284402234) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584194609) (lf 1022435873809694758) (lf 7584194609) (lf 7584194609))) (node (node (lf 8338730055520019054755) (lf 13691297868) (lf 7305757431078695960632) (lf 8338730055520019054755)) (node (lf 103916332548268) (lf 139654889193596) (lf 103916332548268) (lf 103916332548268)) (node (lf 12765696388194831515674) (lf 1026938369496236116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253509) (lf 3244303) (lf 7010555459613533536270) (lf 1253509)) (node (lf 95119232770189) (lf 1080981567373705302) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023109831) (lf 9371954890327439704108) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 1022401787203895308) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456911) (lf 3440955) (lf 6936723451720333836310) (lf 11879456911)) (node (lf 3959857203) (lf 11677630510) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132676) (lf 837769594302578742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 1044959918186889238) (lf 1958091) (lf 1958091))) (node (node (lf 14563877013) (lf 3424615) (lf 7969840204539308245024) (lf 14563877013)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1026932871938080844) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 1022431476971077688) (lf 958547) (lf 958547))) (node (node (lf 8412526037914533249156) (lf 983047) (lf 8117450201319434911804) (lf 8412526037914533249156)) (node (lf 69823216705567) (lf 1035927976698888222) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725987057741) (lf 126451891093588) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 7674521151578461880332) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529086) (lf 7969876222341210996748) (lf 1335429)) (node (lf 1384489) (lf 1135002771930857479) (lf 1384489) (lf 1384489)) (node (lf 516145) (lf 1135020364117164062) (lf 516145) (lf 516145)) (node (lf 17114554575) (lf 8412724223781565628506) (lf 17114554575) (lf 17114554575))) (node (node (lf 11476787339) (lf 3490079) (lf 5903633724897170210836) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1135039056419192944) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012103) (lf 9298140893534214635566) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022407284896333838) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3440973) (lf 8560226081394077073430) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 131953475846196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040714439) (lf 9298140897932261146678) (lf 16040714439) (lf 16040714439)) (node (lf 16175177933) (lf 1022420480244023328) (lf 16175177933) (lf 16175177933))) (node (node (lf 18144022421519) (lf 3473779) (lf 8117414159328276348964) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 139652339056726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577650839) (lf 8855473095452583051340) (lf 16577650839) (lf 16577650839)) (node (lf 1728691) (lf 1044959920737026108) (lf 1728691) (lf 1728691)))) (node (node (node (lf 565253) (lf 8389533793) (lf 7010438366023221690382) (lf 565253)) (node (lf 12416524453) (lf 102263507845178) (lf 12416524453) (lf 12416524453)) (node (lf 14161584323) (lf 1080987063388209182) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 8855473106447699329120) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828891648401540) (lf 3227943) (lf 7969822183543728963604) (lf 918828891648401540)) (node (lf 131404458745999) (lf 14630469662) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893198019) (lf 8265060178308352278580) (lf 13893198019) (lf 13893198019)) (node (lf 108807751488355205353373736) (lf 1022399588717477908) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 8117396139432208695322) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 112162668904506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353743) (lf 8855364999165921312826) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1022425978070679588) (lf 16175194343) (lf 16175194343))) (node (node (lf 15033704600) (lf 3473791) (lf 7231952435987167510576) (lf 15033704600)) (node (lf 4094124077) (lf 15301804132) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297449857048) (lf 8855419053356566134862) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 138554908639412) (lf 1022438075651555408) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 204817) (lf 3211529) (lf 6493974567954688507918) (lf 204817)) (node (lf 11745452171) (lf 123151745449989) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 819749698234925100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 9298240003512342544486) (lf 827491) (lf 827491))) (node (node (lf 1140973581) (lf 3391797) (lf 8117261029244364079126) (lf 1140973581)) (node (lf 132503030849709) (lf 119858310889516) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510062301387) (lf 8855446060660679245876) (lf 121510062301387) (lf 121510062301387)) (node (lf 909411) (lf 1022401787874983958) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 3490139) (lf 6789194540624220913696) (lf 2214797333)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 9371954898024021098554) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 1022418282294476848) (lf 7583965233) (lf 7583965233))) (node (node (lf 55528894341157) (lf 14362386518) (lf 7231979461982978293816) (lf 55528894341157)) (node (lf 4228341815) (lf 1008901980485435422) (lf 4228341815) (lf 4228341815)) (node (lf 14698569883) (lf 1135024762163740756) (lf 14698569883) (lf 14698569883)) (node (lf 16577781943) (lf 7674512144379207122956) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1384593) (lf 3178773) (lf 6936804512115580141582) (lf 1384593)) (node (lf 130304007577765) (lf 119855693889626) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489772093574) (lf 819750797746552878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644005) (lf 1022413881831981068) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14026940557) (lf 3350935) (lf 7010555464011580047382) (lf 14026940557)) (node (lf 12282405043) (lf 125356003328046) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 9298077847537477845046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 1022418280818081818) (lf 2056395) (lf 2056395))) (node (node (lf 7969822190145161576596) (lf 3178857) (lf 7305766425083811184672) (lf 7969822190145161576596)) (node (lf 8120639543) (lf 14362001492) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 990893079735795768) (lf 811059) (lf 811059))) (node (node (lf 30239724216359) (lf 17046683653) (lf 7674737355146901635140) (lf 30239724216359)) (node (lf 105015911309487) (lf 927843783054671902) (lf 105015911309487) (lf 105015911309487)) (node (lf 139103053766861) (lf 139646433427540) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056379) (lf 7969687071156861091852) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 90119) (lf 8389369917) (lf 6789194529629104635916) (lf 90119)) (node (lf 88859811120682653817520134) (lf 102263507337246) (lf 8560280156475442823248) (lf 88859811120682653817520134)) (node (lf 139650796044470) (lf 102262634922014) (lf 139650796044470) (lf 139650796044470)) (node (lf 1135030266232520908) (lf 8412724221582542372950) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 7379454317793767374980) (lf 3326229) (lf 8117414147233648443406) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1035953267681312868) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973286983) (lf 9297996778346138517550) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 1022424876948422668) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3195205) (lf 7010591492808599076886) (lf 1543675923)) (node (lf 12282388643) (lf 139649654702126) (lf 12282388643) (lf 12282388643)) (node (lf 12322920481182758551566) (lf 1026920777310175286) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 1022425977399590938) (lf 7584194661) (lf 7584194661))) (node (node (lf 10404224882845061103626) (lf 3359083) (lf 7969876233336327274528) (lf 10404224882845061103626)) (node (lf 101717040857256) (lf 16107044948) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564384979) (lf 8855419052257054507084) (lf 14564384979) (lf 14564384979)) (node (lf 2007267) (lf 855787289937690684) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597575) (lf 8523849825) (lf 8117540246923703418892) (lf 1597575)) (node (lf 3288670245) (lf 1144013269854748677) (lf 3288670245) (lf 3288670245)) (node (lf 4094042145) (lf 131948912214046) (lf 4094042145) (lf 4094042145)) (node (lf 139653010899150) (lf 8855473103149164445786) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 1155085) (lf 3277089) (lf 7969687075554907602964) (lf 1155085)) (node (lf 97318524510375) (lf 1144052852743716988) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077641) (lf 9298194936729743179822) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 828740405016592398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836929063844724740) (lf 3457359) (lf 7305631313796454940698) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 1026920778652483638) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 1022435873407041568) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636696870927) (lf 3408249) (lf 7231952430489609371686) (lf 34636696870927)) (node (lf 103916399648939) (lf 14630715482) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882133) (lf 9298239989218691383372) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131093) (lf 1022425980218163268) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1105927) (lf 991329) (lf 8117243010447808053262) (lf 1105927)) (node (lf 1400875) (lf 1080976069681348684) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1080990361923141662) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1135030259722158176) (lf 15101305041) (lf 15101305041))) (node (node (lf 43433863667727) (lf 3440941) (lf 8560172037099036901396) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 983070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043708269824413548682) (lf 98964100251700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789388457) (lf 1022413882368851988) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782145171) (lf 3539287) (lf 7969849208440028119066) (lf 118209782145171)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556881) (lf 8265105217603160948794) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 1022418281623388198) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885984291) (lf 11678031918) (lf 8117414165925346115632) (lf 2885984291)) (node (lf 4094074925) (lf 138553901154406) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 8855464089352839921742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147447) (lf 5460875833932270125068) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 598057) (lf 3178765) (lf 7674566188674247294990) (lf 598057)) (node (lf 24741897609229) (lf 131950321729620) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 8265105209906579554348) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892579) (lf 1144046255204139120) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3424567) (lf 7010483406417541988374) (lf 3288473613)) (node (lf 797232803100295312) (lf 138550008840236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510062301381) (lf 8855473082258443518004) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 1022418280549646358) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5973155865) (lf 3514795) (lf 8117360113933724549152) (lf 5973155865)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 9372026955618059157562) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 1022435874480783408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125906229436579) (lf 15301910628) (lf 7969876246530466807864) (lf 125906229436579)) (node (lf 4228309023) (lf 1008905279020367902) (lf 4228309023) (lf 4228309023)) (node (lf 53332555817037) (lf 1026943867054456916) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121032761) (lf 6124994649384040972300) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 286731) (lf 139104127525053) (lf 7674674273965792755724) (lf 286731)) (node (lf 127005875298467) (lf 138547391594526) (lf 127005875298467) (lf 127005875298467)) (node (lf 4228358193) (lf 1080976068271767582) (lf 4228358193) (lf 4228358193)) (node (lf 15101288655) (lf 1026938370838528086) (lf 15101288655) (lf 15101288655))) (node (node (lf 2885787659) (lf 3277079) (lf 7969849201842958352398) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 125353386246244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 9298086850338686091310) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 1022438071088152588) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 3342661) (lf 8117414151631694954518) (lf 10403094675)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 114912858300559) (lf 8043744286519220420662) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 1044959918455324698) (lf 7315693645) (lf 7315693645))) (node (node (lf 102264984453258) (lf 3506539) (lf 8560226086891635212320) (lf 102264984453258)) (node (lf 101716906541208) (lf 119861129461846) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384919) (lf 8855446073854818779212) (lf 14564384919) (lf 14564384919)) (node (lf 2023635) (lf 936852083230507068) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 1040505) (lf 5682263785514463297550) (lf 1335443)) (node (lf 7046832169) (lf 963870384741597238) (lf 7046832169) (lf 7046832169)) (node (lf 466993) (lf 1080981565829988382) (lf 466993) (lf 466993)) (node (lf 53332555800657) (lf 9372026973210245202010) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 8117306064141126238228) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 12080021534) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107537483) (lf 1135002771931463726) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 1022424877082640398) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810731505810817156) (lf 3260753) (lf 6789194537325686030362) (lf 810731505810817156)) (node (lf 134702591025317) (lf 119858981978166) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553310987325458780586000) (lf 1135007169977974838) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 1022413883442593828) (lf 7584211023) (lf 7584211023))) (node (node (lf 10551816850933027094542) (lf 3187075) (lf 8117414160427787976742) (lf 10551816850933027094542)) (node (lf 9224227824150620029098) (lf 126458870415456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 9372081008709192351820) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 1022438074846249028) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 581639) (lf 3227907) (lf 6789095451536813932558) (lf 581639)) (node (lf 3959775243) (lf 1144026464464650316) (lf 3959775243) (lf 3959775243)) (node (lf 97926090784102505085681668) (lf 1135039055815114782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 9298194966416557129828) (lf 15101206689) (lf 15101206689))) (node (node (lf 113811198713999) (lf 3408175) (lf 6493947550754970746902) (lf 113811198713999)) (node (lf 3288719405) (lf 98967589650476) (lf 3288719405) (lf 3288719405)) (node (lf 51132727140421) (lf 8855401024664405458996) (lf 51132727140421) (lf 51132727140421)) (node (lf 1049465172316979368) (lf 1022421578950361108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 963870386017198214) (lf 3277145) (lf 7969930273233320935450) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 12483231802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906966728) (lf 8265123232001670463546) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 1022424878693253158) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013838499) (lf 12214919222) (lf 8560280138883256778800) (lf 12013838499)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388745191374874) (lf 9298239990318203011150) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 7986798679) (lf 7674485122781442850828) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384583) (lf 3326221) (lf 7010510423617259749390) (lf 1384583)) (node (lf 97318390292645) (lf 139646903238740) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 9298140892434703007788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 1022395190134030348) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436219409) (lf 3277113) (lf 7969714098252183502870) (lf 5436219409)) (node (lf 1080961228892078224) (lf 102266258800686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130306155323533) (lf 7896044233139708969014) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707))) (node (node (lf 14563877015) (lf 3506533) (lf 7969822190140798730272) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 119860592590926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995625029) (lf 963882476215369804) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367919390896) (lf 1022421581366280248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 125906229502117) (lf 16107217008) (lf 8560280143281303289912) (lf 125906229502117)) (node (lf 34638576148511) (lf 927841584031383582) (lf 34638576148511) (lf 34638576148511)) (node (lf 68725718605901) (lf 1080989262411497556) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024123) (lf 7010438364923710062604) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548160517701820) (lf 7231979437793722482700) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 95666438078510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228325409) (lf 1026933971449659422) (lf 4228325409) (lf 4228325409)) (node (lf 17114603727) (lf 1080981566367072342) (lf 17114603727) (lf 17114603727))) (node (node (lf 11476770955) (lf 3277083) (lf 7969930266636251168782) (lf 11476770955)) (node (lf 26941189316623) (lf 126452897874022) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 9298122879135705120814) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 1022399588314824718) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013723795) (lf 3293511) (lf 8560145016600784257046) (lf 12013723795)) (node (lf 33538661720085) (lf 123157382692916) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448463) (lf 8486484158687564480566) (lf 14027448463) (lf 14027448463)) (node (lf 7315497005) (lf 828750299010629664) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022454295) (lf 3359091) (lf 6936804524210208047140) (lf 18144022454295)) (node (lf 34638576115755) (lf 131955757547606) (lf 34638576115755) (lf 34638576115755)) (node (lf 14430134423) (lf 8855464088253328293964) (lf 14430134423) (lf 14430134423)) (node (lf 2056371) (lf 990895278759051324) (lf 2056371) (lf 2056371)))) (node (node (node (lf 106501) (lf 8389599345) (lf 5903633721598635327502) (lf 106501)) (node (lf 12416524455) (lf 1135007170581987382) (lf 12416524455) (lf 12416524455)) (node (lf 4765294659) (lf 119854821228574) (lf 4765294659) (lf 4765294659)) (node (lf 53332555735073) (lf 1026943868396666976) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918813498284261508) (lf 3326245) (lf 8117360107336654782484) (lf 918813498284261508)) (node (lf 131403519221903) (lf 13825064990) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980291) (lf 819754096281436212) (lf 13758980291) (lf 13758980291)) (node (lf 108807456308923179341512744) (lf 1022435872199081998) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 98966248267908) (lf 3424597) (lf 8560081968405024210970) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 12214796342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085573325) (lf 9298077849736501100602) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 1022420480512458788) (lf 8523735119) (lf 8523735119))) (node (node (lf 10625756950164884619280) (lf 3506557) (lf 8117423167627042734118) (lf 10625756950164884619280)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584173080) (lf 8855401038958056620110) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16980549861) (lf 1022438074980466758) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1630343) (lf 3547567) (lf 7674539167076483022862) (lf 1630343)) (node (lf 11611234443) (lf 117656670355540) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 8264925065921484406828) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 1135032458745413732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 927837190414786694) (lf 3522863) (lf 7305604289999667413014) (lf 927837190414786694)) (node (lf 3288702993) (lf 113261241024556) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 9371927873127721943092) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007725) (lf 1022435872601735188) (lf 1007725) (lf 1007725))) (node (node (lf 2214797335) (lf 3391835) (lf 7010501426313609642016) (lf 2214797335)) (node (lf 105015777091751) (lf 13690896460) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906933904) (lf 8412724206189379584058) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584161873) (lf 1022438072832983078) (lf 7584161873) (lf 7584161873))) (node (node (lf 1351717) (lf 13825531982) (lf 7674692312553558081592) (lf 1351717)) (node (lf 138551150198956) (lf 783720896249823262) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832853203) (lf 1035945568885194836) (lf 14832853203) (lf 14832853203)) (node (lf 17114783959) (lf 6789068428839538032652) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384581) (lf 3260687) (lf 7674638246268285353998) (lf 1384581)) (node (lf 103915460059277) (lf 117655797940229) (lf 103915460059277) (lf 103915460059277)) (node (lf 7896134315035445444742) (lf 1080958476622889004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678058756990325784612) (lf 1022405085738827788) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940559) (lf 3473723) (lf 7010510428015306260502) (lf 14026940559)) (node (lf 3959873587) (lf 117659421818926) (lf 3959873587) (lf 3959873587)) (node (lf 8117504253868195217548) (lf 9297996782744185028662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 1022405086678351898) (lf 1958059) (lf 1958059))) (node (node (lf 12416458905) (lf 3457383) (lf 8117414157129253093408) (lf 12416458905)) (node (lf 3825655861) (lf 13825409102) (lf 3825655861) (lf 3825655861)) (node (lf 51132995510293) (lf 1035940071327039564) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 972878681226281016) (lf 958515) (lf 958515))) (node (node (lf 8412526040113556504708) (lf 1106040) (lf 8117504244514963456060) (lf 8412526040113556504708)) (node (lf 34638307647519) (lf 100063611633694) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718556749) (lf 131949449314388) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072827) (lf 7969669056758351577100) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597573) (lf 17114783935) (lf 8117450174931155845132) (lf 1597573)) (node (lf 2751782949) (lf 918833288956182580) (lf 2751782949) (lf 2751782949)) (node (lf 516129) (lf 117653516222494) (lf 516129) (lf 516129)) (node (lf 17114521807) (lf 8486511200076538052698) (lf 17114521807) (lf 17114521807))) (node (node (lf 13624270987) (lf 3522847) (lf 6124994653782087483412) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 138547391594616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 8855446057362144362542) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 1022408384407977998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 6493974574551758274586) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 12080578612) (lf 103916265447603) (lf 103916265447603)) (node (lf 13893165199) (lf 8412724203990356328502) (lf 13893165199) (lf 13893165199)) (node (lf 16175177901) (lf 1022421579755667488) (lf 16175177901) (lf 16175177901))) (node (node (lf 34636831121431) (lf 3506547) (lf 8560280132286187012132) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 123159932829786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 1035940072535146572) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 1022424880303865918) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1155205) (lf 1024113) (lf 7231799294908138962958) (lf 1155205)) (node (lf 15637749925) (lf 1135009369605242938) (lf 15637749925) (lf 15637749925)) (node (lf 13624729795) (lf 1135030259721961502) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 9298194964217533874272) (lf 6510288929) (lf 6510288929))) (node (node (lf 1171471) (lf 3260711) (lf 8117396136133673811988) (lf 1171471)) (node (lf 7010555477762724118670) (lf 15033171998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698537163) (lf 9371864822732938641460) (lf 14698537163) (lf 14698537163)) (node (lf 132506789404901) (lf 1022401787740766228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 7010609509406131847194) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 113262180548666) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 927843785873408058) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 1022431475628900388) (lf 17114734831) (lf 17114734831))) (node (node (lf 15033704592) (lf 3506559) (lf 7674674293757002055728) (lf 15033704592)) (node (lf 8389107771) (lf 138553766936676) (lf 8389107771) (lf 8389107771)) (node (lf 123159866687688) (lf 981897976518230094) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1044959922079203408) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335889) (lf 3227913) (lf 6789122473134578204686) (lf 335889)) (node (lf 12550758563) (lf 123154228576340) (lf 12550758563) (lf 12550758563)) (node (lf 1026932878448541828) (lf 9297978762848117375020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 9372026979807314968678) (lf 843875) (lf 843875))) (node (node (lf 2214731791) (lf 3424565) (lf 8559982887014198624278) (lf 2214731791)) (node (lf 132503030849705) (lf 123156845821996) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912724082829) (lf 9298167918430513791028) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 1022405086409916438) (lf 909355) (lf 909355))) (node (node (lf 3825410069) (lf 3539291) (lf 6936768493214165762080) (lf 3825410069)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 1026922977675739194) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 846773493613166640) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88253503491431971867082756) (lf 14362402902) (lf 7969849224932702535736) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 1080959575597105182) (lf 4228341807) (lf 4228341807)) (node (lf 14698504347) (lf 1008926169741606996) (lf 14698504347) (lf 14698504347)) (node (lf 16577650871) (lf 8117234002149041668108) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1646737) (lf 3195157) (lf 7010591488410552565774) (lf 1646737)) (node (lf 103915728511117) (lf 1080987063388209157) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489704943750) (lf 9297978763947629002798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 1022418279878557708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879587985) (lf 3375425) (lf 7969786155846221561878) (lf 11879587985)) (node (lf 12550840499) (lf 126455514972206) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 7896134305132256542774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 846761398985261082) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 3211625) (lf 7674701306558673305632) (lf 1269787)) (node (lf 3825639449) (lf 14630469716) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 8486466156383682871372) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1022438074040942648) (lf 679987) (lf 679987))) (node (node (lf 56628003282983) (lf 17046741118) (lf 8560181070686570725444) (lf 56628003282983)) (node (lf 140200551866551) (lf 963872580610506782) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103322218701) (lf 8265123247394833252438) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 8117261023746805940236) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 7969786150348663422988) (lf 155655)) (node (lf 88859811120685952419553286) (lf 8926167070) (lf 8560280160873489334360) (lf 88859811120685952419553286)) (node (lf 139650796044462) (lf 1135009369000722462) (lf 139650796044462) (lf 139650796044462)) (node (lf 138553297944780) (lf 8855446079352376918102) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1138699) (lf 3162391) (lf 7231979438893234110478) (lf 1138699)) (node (lf 130304812884109) (lf 1080989262411497479) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047028807) (lf 8855355985369596788782) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 1022425976460066828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3227973) (lf 7969822184643240591382) (lf 1812111379)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 1035927976699134006) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194637) (lf 1022431474957811738) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404368998033136959498) (lf 3391851) (lf 8117450185926272122912) (lf 10404368998033136959498)) (node (lf 101717040857240) (lf 983124) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441748119) (lf 981896877006602316) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 882808887701962812) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204363) (lf 1040509) (lf 8560262104693537964044) (lf 1204363)) (node (lf 3825541157) (lf 1144013269854748679) (lf 3825541157) (lf 3825541157)) (node (lf 499761) (lf 8053751838) (lf 499761) (lf 499761)) (node (lf 139653010866382) (lf 9298194960918998990938) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 42334217707533) (lf 3326241) (lf 7231844334202947633172) (lf 42334217707533)) (node (lf 105015240155307) (lf 1144052852877934716) (lf 105015240155307) (lf 105015240155307)) (node (lf 15638143177) (lf 9371981913024715604014) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 846754801915494414) (lf 1908841) (lf 1908841))) (node (node (lf 10182981044251920580612) (lf 3490127) (lf 7674566195271317061658) (lf 10182981044251920580612)) (node (lf 103916265447589) (lf 113261912113206) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434573) (lf 1035927977907241014) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 1022438072430329888) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636696838159) (lf 3424633) (lf 8117396146029278461990) (lf 34636696838159)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 9372026965513663807564) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 1022431477776384068) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 122887) (lf 925793) (lf 8559964868217642598414) (lf 122887)) (node (lf 3154485291) (lf 112159112495180) (lf 3154485291) (lf 3154485291)) (node (lf 55531042021443) (lf 126451891093534) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101304993) (lf 1144037459111116896) (lf 15101304993) (lf 15101304993))) (node (node (lf 81604190059559036492267526) (lf 3457325) (lf 8560262109091584475156) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 16912449566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1144013269855010868) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 1022418280415428628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 819738705199775878) (lf 3178841) (lf 8117423161029972967450) (lf 819738705199775878)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579089) (lf 8855401027962940342330) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 846767996055027750) (lf 16040911023) (lf 16040911023))) (node (node (lf 87650737709102135901454371) (lf 11678048302) (lf 7969849220534656024624) (lf 87650737709102135901454371)) (node (lf 8389107765) (lf 139653412798566) (lf 8389107765) (lf 8389107765)) (node (lf 123159866572952) (lf 1026933972792016974) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800679) (lf 5534662810227242549260) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 7969714093854136991758) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8926462036) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 8855401020266358947884) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 9372081028500401651824) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3473719) (lf 7231844335302459260950) (lf 5435957261)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130306155323589) (lf 9372080995515052818484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 846759199962005526) (lf 1958125) (lf 1958125))) (node (node (lf 10268893333) (lf 3375461) (lf 8560081971703559094304) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 139651667968076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 1135009369001230394) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 1044959919931719728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413531813) (lf 15301927012) (lf 8117450199120411656248) (lf 99517413531813)) (node (lf 4228243487) (lf 1080962874132037662) (lf 4228243487) (lf 4228243487)) (node (lf 68725987057755) (lf 1035951066443415636) (lf 68725987057755) (lf 68725987057755)) (node (lf 8120901689) (lf 6493929530858903093260) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 548875) (lf 1139548161054703836) (lf 7969822179145682452492) (lf 548875)) (node (lf 127005875364007) (lf 138547525812254) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228358177) (lf 112158239719454) (lf 4228358177) (lf 4228358177)) (node (lf 17114603739) (lf 8855473100950141190230) (lf 17114603739) (lf 17114603739))) (node (node (lf 1812062219) (lf 3293463) (lf 8117423154432903200782) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1135032459349426276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 1080959575597416494) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 1130524462145044492) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3162439) (lf 7674701301061115166742) (lf 12013707411)) (node (lf 33538930286629) (lf 12080283700) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448519) (lf 8855401025763917086774) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 1022407286104293408) (lf 7315693613) (lf 7315693613))) (node (node (lf 119857170497674) (lf 3539307) (lf 8117540257918819696672) (lf 119857170497674)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 9298167931624653324364) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1022431477239513148) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597587) (lf 8523751521) (lf 5903624714399380570126) (lf 1597587)) (node (lf 7046897705) (lf 981884783251111990) (lf 7046897705) (lf 7046897705)) (node (lf 466977) (lf 117655797940254) (lf 466977) (lf 466977)) (node (lf 6510321753) (lf 1135026961187274842) (lf 6510321753) (lf 6510321753))) (node (node (lf 9887797121270329483268) (lf 3195173) (lf 6789149498030877360148) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 12214255646) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107553867) (lf 819754093865517108) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1022425976594284558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83572884127876) (lf 3342673) (lf 7010555466210603302938) (lf 83572884127876)) (node (lf 134702591025301) (lf 123157516910646) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461298487312) (lf 8043699252721969889338) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 1318945) (lf 3219847) (lf 8560136018197622521894) (lf 1318945)) (node (lf 9224227824150620029082) (lf 131956428636256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865689) (lf 1008919572671791182) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 1044959921273897028) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1171591) (lf 3260675) (lf 7010456380421731205134) (lf 1171591)) (node (lf 11745468587) (lf 1144026463994478599) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 1144046255204073502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 9371981942711529554020) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783705509597364358) (lf 3440943) (lf 6789095455934860443670) (lf 783705509597364358)) (node (lf 3288719377) (lf 100067101294636) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 963869284357554228) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 1022424877485293588) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 963870385950048390) (lf 3293529) (lf 8117504225823265783834) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265082710607389065360) (lf 8855419042361449857082) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 1022425978204897318) (lf 1974385) (lf 1974385))) (node (node (lf 11476983971) (lf 12483338298) (lf 7010609525898806263864) (lf 11476983971)) (node (lf 139100906021037) (lf 16912449656) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696388745191309338) (lf 1135020364117508174) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 7986798647) (lf 7969633027961332547596) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646727) (lf 3162383) (lf 8117315068041846112270) (lf 1646727)) (node (lf 103915728511147) (lf 1026938371845161046) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821735768226848774) (lf 8855446056262632734764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1022398488668962828) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731956877) (lf 3359035) (lf 8117288050842128351254) (lf 9731956877)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 8043618185729653817398) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 1022435872735952918) (lf 1941675) (lf 1941675))) (node (node (lf 10805780629) (lf 3539301) (lf 8560118000500578123808) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133264076869) (lf 981896874993287244) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 1022424879901212728) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6641602578041397330052) (lf 983045) (lf 8117423179721670639676) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 963870381587218462) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555767885) (lf 125352379449428) (lf 53332555767885) (lf 53332555767885)) (node (lf 1040507) (lf 7231799293808627335180) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 7969849200743446724620) (lf 1138821)) (node (lf 8486322024707362447494) (lf 1135002771930857477) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 516153) (lf 1080977167783411742) (lf 516153) (lf 516153)) (node (lf 14698602703) (lf 9298239994716249522262) (lf 14698602703) (lf 14698602703))) (node (node (lf 13624254603) (lf 3408159) (lf 8560226076996030562318) (lf 13624254603)) (node (lf 34637904994319) (lf 1135033558861054054) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399367) (lf 8265123225404600696878) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 1022401787338113038) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161207443) (lf 3342663) (lf 7969876227838769135638) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 125356405981236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893198023) (lf 8855419040162426601526) (lf 13893198023) (lf 13893198023)) (node (lf 16175177957) (lf 1022418281220735008) (lf 16175177957) (lf 16175177957))) (node (node (lf 18144022454287) (lf 3391859) (lf 8117396144929766834212) (lf 18144022454287)) (node (lf 94905178124558541550665770) (lf 14362280022) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 118211661586583) (lf 1026932873280389196) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1022438074309378108) (lf 1859795) (lf 1859795)))) (node (node (node (lf 172037) (lf 8389599329) (lf 6493929531958414721038) (lf 172037)) (node (lf 15637749927) (lf 102263507550266) (lf 15637749927) (lf 15637749927)) (node (lf 13356277955) (lf 1135026961187029022) (lf 13356277955) (lf 13356277955)) (node (lf 6510321697) (lf 9298185957018279116896) (lf 6510321697) (lf 6510321697))) (node (node (lf 7527046280383705464964) (lf 3162407) (lf 7010591491709087449108) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 688158) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698520779) (lf 9297978767246163886132) (lf 14698520779) (lf 14698520779)) (node (lf 108807751456828358694338600) (lf 1022438071222370318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 3473749) (lf 7010591495007622332442) (lf 1237015)) (node (lf 9002839869819446395028) (lf 138550679928886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595533) (lf 9371864826031473524794) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735087) (lf 1022421580024102948) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805772432) (lf 3383707) (lf 6936804530807277813808) (lf 10805772432)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (node (lf 103972048106303450790821912) (lf 9298122896727891165262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549813) (lf 1044959921408114758) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 204807) (lf 3383707) (lf 7969687072256372719630) (lf 204807)) (node (lf 11745452195) (lf 117656804573268) (lf 11745452195) (lf 11745452195)) (node (lf 918844288368394372) (lf 8264952087519248678956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 1144039658134372452) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 927837190347636870) (lf 3309873) (lf 7674539171474529533974) (lf 927837190347636870)) (node (lf 7583703085) (lf 11543412780) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947140) (lf 8412724202890844700724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893003) (lf 1022438071625023508) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 3440987) (lf 6789149504627947126816) (lf 3825410071)) (node (lf 105015777091735) (lf 117661435084876) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609772716176) (lf 8855446063959214129210) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584161841) (lf 1044959919260631078) (lf 7584161841) (lf 7584161841))) (node (node (lf 55528357437477) (lf 1089620) (lf 7969840217733447778360) (lf 55528357437477)) (node (lf 138551150149804) (lf 1008900880973791262) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832853195) (lf 1080981565829988436) (lf 14832853195) (lf 14832853195)) (node (lf 17114783927) (lf 7010429357724455305228) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1646725) (lf 3293455) (lf 8117360104038119899150) (lf 1646725)) (node (lf 103915728511141) (lf 117656670634070) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 8264952088618760306734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 1022407284762116108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715085) (lf 3506491) (lf 8117315072439892623382) (lf 10805715085)) (node (lf 3959840803) (lf 119858445107246) (lf 3959840803) (lf 3959840803)) (node (lf 8707800064226900869260) (lf 8265060179407863906358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 1022407285701640218) (lf 1859787) (lf 1859787))) (node (node (lf 14563942553) (lf 3506535) (lf 8560136014899087638560) (lf 14563942553)) (node (lf 31339772813353) (lf 138552290541646) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 1080976068271833164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 1022435875017654328) (lf 974899) (lf 974899))) (node (node (lf 8412526040113757855876) (lf 16912523388) (lf 8117540273311982485564) (lf 8412526040113757855876)) (node (lf 69823216672799) (lf 1135007169977434142) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890977997) (lf 1135039055815114836) (lf 123709890977997) (lf 123709890977997)) (node (lf 2089211) (lf 8117243009348296425484) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 17114718399) (lf 7674737324360576057356) (lf 1138823)) (node (lf 3288670247) (lf 98964972666932) (lf 3288670247) (lf 3288670247)) (node (lf 4094107697) (lf 119852807913502) (lf 4094107697) (lf 4094107697)) (node (lf 1144037465285902542) (lf 8855446081551400173658) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 11476885643) (lf 3178785) (lf 6789077440436839301140) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 138547525812344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 9298167915131978907694) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022413881966198798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3490125) (lf 6789122479731647971354) (lf 1220629)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040714383) (lf 8855446061760190873654) (lf 16040714383) (lf 16040714383)) (node (lf 16980484325) (lf 1022424878290599968) (lf 16980484325) (lf 16980484325))) (node (node (lf 34636831121423) (lf 3539315) (lf 8117360117232259432486) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 9298194953222417596492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1022431477373730878) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1220741) (lf 1024097) (lf 7305586271203111387150) (lf 1220741)) (node (lf 12416589993) (lf 927853682484691020) (lf 12416589993) (lf 12416589993)) (node (lf 14161600707) (lf 1035953265466703902) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 1080987063925211232) (lf 6510223393) (lf 6510223393))) (node (node (lf 25840603766799) (lf 3309863) (lf 7231970434992514236436) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 15301640222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893197963) (lf 8855364995867386429492) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1022405086275698708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 7969840201240773361690) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 12482936890) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 9298086856935755857978) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 1022435873675477028) (lf 16175194319) (lf 16175194319))) (node (node (lf 123156108083344) (lf 3539327) (lf 8117396151526836600880) (lf 123156108083344)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905540248) (lf 9298140911126400680014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817079) (lf 1022438076188426328) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 598033) (lf 3260681) (lf 7010483402019495477262) (lf 598033)) (node (lf 12550758539) (lf 123151745449991) (lf 12550758539) (lf 12550758539)) (node (lf 1026932878649892996) (lf 8264979109117012951084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811075) (lf 1135033558257041510) (lf 811075) (lf 811075))) (node (node (lf 3288473615) (lf 3473717) (lf 6125039690877872898070) (lf 3288473615)) (node (lf 132503030849681) (lf 126455380754476) (lf 132503030849681) (lf 132503030849681)) (node (lf 121509793849541) (lf 9371954894725486215220) (lf 121509793849541) (lf 121509793849541)) (node (lf 811083) (lf 1022407285433204758) (lf 811083) (lf 811083))) (node (node (lf 5972893717) (lf 3318163) (lf 7010555469509138186272) (lf 5972893717)) (node (lf 135802102669463) (lf 126457528238156) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1022424879364341808) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88255274378863047984037892) (lf 14630821978) (lf 8117423177522647384120) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 95665565057054) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 1080983764853276756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121147497) (lf 8559955859918876213260) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1384601) (lf 3227925) (lf 8117396132835138928654) (lf 1384601)) (node (lf 130304812916909) (lf 123154228772960) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 846753702403866636) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14027071633) (lf 3473729) (lf 8117360108436166410262) (lf 14027071633)) (node (lf 12148170915) (lf 131953073193006) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 8265069186607118663734) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 1022420479841370138) (lf 1663147) (lf 1663147))) (node (node (lf 50031738740763) (lf 3260777) (lf 7969849211738563002400) (lf 50031738740763)) (node (lf 8120639541) (lf 15033172052) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419557713788998) (lf 9298122895628379537484) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 111830139851395718072385586) (lf 990893081346408504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 56628540203047) (lf 17046683655) (lf 8560262135479863541828) (lf 56628540203047)) (node (lf 140200551866543) (lf 981886979388424222) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232520908) (lf 8855419057754612645974) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389566557) (lf 7231844329804901122060) (lf 8389566557) (lf 8389566557)))))))
set_option maxRecDepth 524288 in
private def p33248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259c4c586710dca132c2648e88a69b0bcc18b5341a5c64d029a5c70f0cb61ec41e282f106ea19cc9a4c31712d725ac4c988dea68f09241dd92868e5f1fbc397881aa68b00f402082db049e0a2a9a1c969135223129a0c2f106ea0d2a99fc8d111e9488e911877ea52b1ccc3e781ff252a0a82465c9b711954cf632a81c0a67708747ab531ba636019a99cc2a905620ed299bc067263602ba99ac73f0a761d9a8d4c07100ea0b928d2c73d104146460208043232246a433791a4a6671cec34f497392e626a4491533186060da2997c99312d54cb63fb87fb0562101a42ec9a110ba019a995c53125f74bec03352ff80ce4bfc0ee532982d60212993c2ab04254c964a38887935a221a991c24b25114c864ba8958a60b05d498249979366265c3bf530b836a4c2c445531fa63a049c4a4c94910fb26bc43e531d891616ea98dd30910b54c5e2f39316a63337742fa8d80a62f17b42f58d70a62b041409e4de39bc64c4e9898d8f0bd237aa989c5e30bca35ea6f1ce211b1217bc6f1527182da051a433d27110cd4c462a58084996f0bcc17a8cb691cb26a4472530f8f6226664d489990efd236e4d988daa61b227c437c9ad10dd252e4a5930b9342228a946c7cd0afe4a343465309935e219a983c177260b03f4042530381fe0212980c4450aed4bfe457885a90bf019c42f894ca5f74bec42e52fd891e058c31d85bb0a66252c97dc9a112554be61718084a5ef05e404241938ff21fec0c8c193004e064297ac2db0e820b0a979c39b11f2174a978c37106d2044c0b58148a5df0c2c18492a4a5671fdc3a592b2a5db1fc417a817f2426173447cc8f912022572975c7f70fa61d0c41043518fa20d4295fd2bf104124fe4d4893ea5d3259449352e782020212972c90111f14b8e4738975932625d2970c2cd053d4b7e3f982f507da0e5a96ec55313614a1e3f983db250d4b6e3f9817f0b9d4b661ef920ca5af4a7c380528f8cba4a3a96ac20f05814b4e07980d0a5a31bdc3cb85de86a304e41a852cf88ce1a32966c71910211b2636492cb847e0e322b4c4b309e5130e2508084837b1fec0de83b30ad20c2418584c2a593157c2e54893935a224a963c85f00cd06f63fd86ff04ba097c0de52c58abe1602961c6990d99215e42b88c2a5831c6c3b352bf8f1e0eb295ec98b0dc94aee12c870092a726dc4a952b98ff6097c0c583b292c701f404081b890a7214c4b152b78226053a2e0c5a30b0116f62de80810b810ba612082e485cf0ba403d82e6897f04e41fa81ff21e912ee25f84bb00651a4632e8690a56b12cc94e52b387fe2082958c40110414abe11b82310d054ab633286690425261642b89850dc94aae38e926105120b6c109495b90a6256a953c9b312a9130e26192a6a55302840c492a7898200ca952c4b9096a00ca951c02f031d4a860508441023600ca94fc6670cd200ca48ec993123948562fe9214a53b1ca492d529b8aba17a42e552998cc61ed438f868291ab0964161485590aa235294bc41f06954a5634788cf252726a44b9529184960a721c3c3870dc94a3e2338690a51b25d44c98940a51703e417552898dca25644c9898aa50f0bd41cb528584960bd41cf528392a626dc48c528182f20e3293fc0d701aa026407880f322be43ec0ca912ea4fb254c4db89b091a3264c468527b84221d1c10a485f9322217a34ac43708ed0abe0298695055e084a93cc041046207240f9433b86ae0e0a198c3310f120cea93bc0fd038149d6029823305560842059c03d04fa02ca939c87d24e326bc450410f8222043c3ce526f85fa0eb2936c1470fba0522935c741017602cc38d809704b61c022c5c64d0ed916162c2858b0f3949a601f817101091a6e332869b0e01499e0e481f0a4cb08f4366526380aa10f42598474a4c308cc1188288a4bf1c8438d86caa4bb145c21e8474a413482492e847b08f2143c21b84f2a4bb125424b84f2a413145c904525b8ff6094c380525982f2129c92a5257801e00042b9844ca4ab014c11a8084825b0434096525388061d2c20252518bba1c02927c24f0e52493625b8700a49705d40db5249892e143c2aa524780aa126c042518d8eae1d6c8c6524584fa0bb2921c6650fee1f4c3ce5241821a0cac096523f8746063291ec0f7036d48ee01e80b2915f26bc457523580a648d291bc231246d48e60ba81bea46f014c0e48214a46b085400d8084a467014c1198216a463003c002800100ce11a442c890f935a243a3b9c7ed0dae173c1cc89530eea215c4d888068daf1fb447788f710ae214c4d8895b0b9a173c3b986d7100d48be1f880c5035548b6129828f05120ecc04980f9016948ae3fa871f0f6a2042914c7ef0f960fdc40d5227894a0212912c6d3100e26c442b88ef132a0e5c370877e8da71b4c36c877f072e488e4cc89a911e548860858132a43f01e42df4553936e23ba2a6c54d00fa154a4c3c65b0f621c3c4c3521d85fa0ce2340c6630d01486e44589a110e548660ea82c904d1485e3fc84b70bbd48563928814a42705fc1cf41a9827206a272ec8331cb923c64d988f0a4230bcc1cb498783b619da1c3c9b3130d0e161c3807f0709483e3f8855d0bd6172a906c7f102fe0e6a905c853137915a62ef879b076506f62ef85670ad200ca0ddc1bb00f206f2904c43d08f91b2603c807f05d91b1e36380830d91) (ReplayFast.packedGroup 6 0x4e26392880ea70f02649695385813203429c1c5e526294e063388577127225b29bbc601101d4da639285fb101d4ce607a80d4a66f24944ac53278e4a205298fc55f0bda4c5625685ca83ef08e40fb530584821b2a97ec55d25e712bc2e552f18aee24d44ab52ed8226051a967c44b0ce14b26125839ea57f09043674923924624fc2bf52bd81e60352958c24713054aae21b8478a53721244274991895a264294ac035266d4a363f992f2a45b1fec91652258fda4892942c04f26ed49ae3319368a2470c1c89152578cba4a32922c3ed25d9439e87392f0a483014c95546d5807a49aa369c6d50da5484e32e9294a42303ac97e52098f9a4b3a4dbc7f7257d26ce02a9208935f1fcc90949ad8fee4c7a4d4c7f72561269e3fd933893431fcc908499f80924c524cec053264d266e11f9304932b1fc4964433b82d60cea4c9c3eb250926463f8929a826b00f409a498f8916495a4bfc1712481259607c924487371fcc1cd46718cb619c2092c03702491a3632e868c83bf00e40ef41e1807207820eec03903b9113e01d844e889b00ec226445180761142056c035015902a601a80a8815700d405540af806a02ba09fc049027d04f6024813c828301240a0413b809204ea094c0370251031e02380c68193011c06440cb808e032a101c04b0405081602582048403012c100420980960822103c04b040d049e01b812688d70134235446d809a11b2234c04d08d111c6026847088df01342374933936624ca455c9b7115521864db8860927726dc49d401593220052484c991121122f64c888bc91632644458486b932221aa496c99112fd21d64c888749227264449649079322244a426c9a1109924064d089069177268445d488b9342222a43fc9a110fd23a648088e891c3240447048c99202232244ec9011139250e4b289429273259449c491f92ca247a44dc9651135260e4c992bc838f26a40e349699352269a46ec9a911b924d64d48934921b26a44b448fb91f624324c0c8fb1305254647d8950925f23ec497491791f6245a4afc95f1301235e4af88d6917f257c45f48b392be22ca425c9af109524164d78904909326b442448b7935a22da3bfc99f0efd26364ce877e9313266c3bf48ab932a1dfa372c98f0dc922a64c686e490c7262437241c79156071a430c8a9038d019e431806690b72184033485990b6019a427c85900cd0056427801490a3214400a484d909a0052425c84b00290296225870d0f5e1364052828f03aa19da9bfc3f302fe0e643be87ef07361b8c3bb86dd103626e44aac9b312aa174a1cbc7f3072d0e7e3f9839e87331fcc1cc439d8fe60e72403c7ed100d206e3f7881a8b9f1fc42e745d38fe2174a2e5c7f10b9517363f885cc8ba31fc42e846738cb619ca33ac65b0ce919de32d86768a130154284536d809e4db2938c05124e146963fb91a4a5a7013c96953338cca4cca477c71b11dd4d6638d9358a5eb093c97a52cd8fea4b32936c05124d90abe11982aea4f7014c93d40b381f202ca957c663255d1a5602a8694a56f014495b52158fea4852937c7fb24dd497602a925ca4cf08c4933412d807e04b2108c0530421084e0298212842b014c10a421980a6086223cc05508f111f602a847c88ef015423b447580aa11d223dc05508f520863fb8820842f014c10b41f1808207c21dac7fb0769177e3fc85de90271fd440940b9807a02e205ac03d0169074e33481d28887199c2214133807e04ca097c03f025d034e02780d281af013c06b46a58cca1a92910c03f244105260288148829701440a5414f80a2053a0a6c0510299035602780d4819f013c06740d1809e034205bc03d016d02ee01e80ba826300fc098414780a2051a9bec03f02691a0e33186828d47199435146a18cca1a8234fc6650d3d1a76332869c83df01040f741f7808207da0f9c04103e507d602081f488b3010c22c44578086115a22ec04308b9116e021845a88bf010c22f43ad8ff60eb21d7c7fb075d0ec63fd83b087671fec1d946858cc61a12343c6630d0d205e3fa8816902b1fd440a48118fea2042407c7f5101d1436027850ca68b1c749a252d18ff24b42956c053255921264248014a6f7192c2df5379a67e0a8a9bbc0cf0136027438053758c1e06429b9c5d9032110fe23c8667087e1e728dbc79d023a46da9b8c6f904be09743ce85638ac6159401951b78df246da4c5c15f0076262a8dbc6f701464a7a8aed1b722d210b48ae51b7885e10c48db536f805e009c262520b88821314013856a924f1fbc39a85051036482c493450d81ea14349b645098a1210f423b536d813a03429b5c70f03b609a29b4c6690df207cc145536782ee07029afd35f16c94d960bc8382a247439c016811304260dc2873c05100a60dc2830d06121ce06848915363a25643bc0d09068a6c3007c010818ea6bf2e242f48ba6a6bb2b1c0d98bb291df1cfc29b876c8d1f197439987cf03fe1a3a42bc85711dd4d6e46f88c79326231a9acc03d0086150c27e520f895e483a9abc64b037d46461f182f106ea196c39987cf03fe46441a586a711d21a3c4808978a6ab092c9435211849648429a9d0e320ba068488f535184de1c029a7c73f0a761db29a5c73b0ed14c7e1fe91a4924b264c492498b8ae64c7a265c1db2695132638687b10cb61fcc12582f3072e23bc47a89b71326)) (q (ReplayFast.packedGroup 6 0x51ce2e08bcd104e2f2aa33c30328cd51c607b80ba9c5b05a40a64d6581e203522e7c5cf0b82359471653e18132063a6b2c82d1c5117069f094710bf217ec2ec85d70c3618642e04cbf8342417a2e0d44716660f940dd8cbf0ff617842e0874b07fe096472c8f1d101a1c022e0ccbf175e35942e08b7292c31edc1e682fd10221bbc1d945c18fa204e41f28b850b4617044a2893f113a25840d68641018a149464354718b9e2e8a9f0c5cf27c2183c5d153e387ca4f8aa37c30306d551b641988451cc951ae39a87c9103551661ff825925661e3c1da541b8ab6506aa23c30307fa5164a2d540f875e0ec43c786f51041333618183fd075d3206386940490d721ac44049a985e60ee41cc45cf999a173ca23895d25ca26a45e6882d19020edc9bf8d6099030fa4a078b4b279e51b49bf49a9a88e25749728ccd0b9e26a4a3583e507ce0f7c5999441190151aea0783b7169651ac1cc83d105e62c6a4d4c5c90322503c5a583df279e51b489e92d927ee207440f824b166626a457f546d87722b84a2b8b1aa88f3334a0785e1288e1732a35cb4b279e2b82a34c07905d5519e1fd945d84b20ed2a19c4ad09b133366669427979220b45e64ccd8b9e1fd42e485e118ce184c30a8ccd06061f5c1fe945b0dea1bc41d683b510161e749fac11b0ad600ac0c74ccd999a2cca9f1c1390fa2518a666cccd12ae24fc9fd8b85172a1f44a0d8bc89cb30ffc9f14c6798ce2eba6b2c8451c29357e39383cf1021319e4228bc8884310841a645cf979650cc2f08c670b9e25744ad92e5136a357c4138d651cb21dd40bf93f49cb30ef4a1e92d89abf50cc63385cf12ba4b944ab893f11ca178430986151abe2ccca208b4b28ba2bfa6afc3e5284e351c69d855f02721f442c1846108ce357c3e987430d4a07e41a7837b1ac1319e63388271cb1319ea1985c91032184c63383030fae0ff4a2d944125d61bd41da90e7224601fc11a836b28cb044c0a45123a246084c014818ea8c70dd4178834ca8c30f9ca2fc2472811509e1f2817f284d51761de824b25b14fd61de83df27e9516e3eb83fd1041516637a83b4a84f0ef4a1354578f6e51563938810a8a70c0c3ce54518c72135aa27c079025d11ce3a287d908e61a72a26c4a70da1512e0ed87b10ce551261788998a83b1b8c1cf45cf8b9e18449fd941c8b9f17842e74ccd999a511e2ae8b8490575034733882b1c8151163bb881aa8871edc40854418fae1d2c4d4543f87e2092c4d7543d8db2201aa1dc24f051950e63dc879ca86f093c380543582fe0e72a19c5c90c05173e2e7817f1a824bf469d543183b60c5aa17c55d0b99319e6338e58a80b112c33b4e59907239920f6c1ed0671383e25787390a0d173e2e685cf0aba12bc6d84cbf83662eba633cb33285e184c30a83e50bc22ccc9fd8ccd12ae2574472893f113a319c57f8b9516e6383c09c87d10b0603143e9874308c206b4352842f03f20d3a633c95b136a255c49f83ff27c64bac72c9405076e32fc40383cb0e26318c63a941b18cd50be41f8baea85b12ec380542b91d21dfaa14c0c509560a8c372c8550dc94e463dc9390a84f0bd49fa5425a6e20ecaa11c7b90d01508636f85caa83f02440194e598f9e1f1472c541d8bc2503c2e6541b827250662d28580a82716942bb4e0f9c1e2e545b9941917813396388927c999b172c2578b72997f1fb44ab893f197e0bc43d69413178132fe7078cbf199a3394a0cc139282f119c2c14e0f8f9e1f44707541582ce051a415c82b1cc548a60f686828db71f2c4ab895b133226f436d9228a5c74b8c1a554138cba1f3c4cc541185fa0eba412c825106e3992a06d40d106e208c721540f82fe2d2aa06ce65104a38fa958c7392561502e353869ea5bf09241e192dea813031439c829ea80f06540cc9110a80b1e843d58df4a8070bd41a85401810601fc2e353bba77616029ffc1390fa217062ad85c0a7fb23e42e752c582724b129fdc55f0aba375a9fcc1390fa24b12282c4af018a1ce428253f785ea0e629fac6d707314fce0b6814ca7e303dc27b53ef91c21dfa9f6c4b30c414fae11a8216a7d301ec03f81b8a7cf1a9c34153e58f021e2441086f507594f869f08baea7c71d2c12c89b6a7c32f2c41b8bc8a5af062c0c483ab25ad4f7e03e8458a7bb05d41c553db80f2155a9ecc2fd06694f5e1d18190a7ab05a40a353ad8ab64eb29e9c1ed0e461a1a9e8c72108b54f3e1dd824907354f3612983aca7970bf43ce53c98136035a9e3c25324dd4f1604a923aa78710ec22b53c192b24abe99786708d471a7435186e70e8e4abc10881c90d054efe0fc84610d494ef621b8474926f1c342d187af0ab617bc225857709ae247449b53bb928626329dcc7a30abe16949d353b78bfa4e229dac7430fa61264253869ca7671d0c3e986a50d3a08dc36853b1846e08429d7c44d11f6019a9d6c5a50afd4eae38f87b5101d115639084550d014ea64ad898ca74f112c97853a58132033a9d1c11302d6051a9d0c1790b8d4e7e12186caa73b090c36752e9847e0e0a4bbc4af0abe25c44bb92a725d2250c2e985070342160a9cdc85b117e080212bc2c3058a095c10a53998afe4e5e49f8956a72b09641d653938132035a967c70d259d4bc62f492f113214e460f68332a4fb49f4403538f8e3e1a029c6c84b10e14e2e09f8887109d) (ReplayFast.packedGroup 6 0x23f414e829f03fa2b140dd81b3017e03047948e75086602a4356837d263513263328bc30cc62eec1db86f10dee1a9cab986cd094a12843b6827d05b613dc5808b630e661322ab9c07b00fe0b8412181c12a8d55c6272849d08b155be4238bc8aadb0b841218768aad70d1476e55698c5a3c8aaa0c03f2a81559e7a08ed906263e0aab2c07100e60702ab1c6630cca55865dd8bc90d522f0aaafc17126f955763318665170a2e0c3548b80aab7552c5875559893a03ec2748556aaaf3e0c2158f66aaab3cbc3378f6eaa8b55140ba80710381554e10a82beaaa33ef43ad8f66aa9f03ec2a7554d847607caaa5cf171e1e0c4c75f5547aa8e552678b842d1e25551e21784311eb555169359238aa870b6c3b45541821a54fe049929ea4d701ec07e80f724d554f63c2880e873325749728398aa771ed440b52298f7248a2961c49b2585217e42f85b2aa731b9c37782c28e471c8c34052c3846e4b0a484c43708b51676484894c8b2f165c2ce879caa6f08d410a5535839207baa97c0f924750eb6184825d0759549e0b78130aa471a949d8869caa431a1c11e8680a8a703e408084f6a7e303fc9f8531f8ec61d7c380522d81fa4d9a904c55f0ba5339638c8afd879a510a57dd31f0bda339257bc1db27dd2bbe57786750ee32c0c41c8b008edf1dc4373876e95eb1c6c2a1876695e719749044aefaa462be2576c16902912ba60b5814c837b176c0de4acb8ff6514a33ad521160219d440a871910862bfa33ac67515da172c3da8afb15e6548490a8aef08961c343db8ae90f12549c40485f915ee2b2c33b896712a7254c4c84acb938a07540ed922d159519d633a85cb0f6e2ba417987f30f6a2bec5799521242a2bbc225870d160254d432d95270bc220242fc8af70aba12b445589670ce21ac457e8afe8ceb172c3db8ae905e61ed457d8af32a424854577844b160254d432d9527102a1c9c38c8acb15fe076c3588af512ce19d257ac7f32a4e2bd445555218b962c04a9a83b70f6a2bec32d87b715d22bcc3c095272a422bb41e78acb03b654bc57f882d160a26b43078aeb15ee1fc42ae93eeaa4354e4479884315fe54dc8d2860f07b22bdca908aaaaa730bcc3f995350cb6549c4cc8af58aba156c57b860b15e94d361bf934ca7830c0c1d645cbaa5e2bfc38c85cb0d4e203c9e08b0095fb1a9ca93865b0e1a112c355898915fa247439d953189ae148c3b353c18c8a54ec3b345cba76e2bbca978aff0e32203c2fc8af7095a2bcc2ae87f11022178458095352a4e4f0457d86450b96255c4ae92e52a722bf432e89992a7654f457683cd15d20bc4575882d2a6154f61db82f315d20f44565824925b22aaaa9dc73d2a6d54e635e873b0ecd54de4168b04a78312b42ae95270e1a112c9e055358f861efc57a8613160954ce4c18988aa63516c582552f90862c029f7d49f05e24fba9e0d3c10b9554b6997895892db19c426b891f923e25b2a95c4a108bd54a617888aaaa4f2bcc3d28b00aa4b256c2e55523908a2c02a90c17f1351547e3fb87d72a3b0bec3ce551b84920e5aa8cc1c9042115a629a8568aa2f0bf490e833302e204baa8ac1772a2703fc0df52298e4648a2a88c2990401543e18981dcaa1b045c08a879caa170244077923b016a529c06794c389661d34a6f46ed922e21e227ec16d298504a62b98105025113c627e86ed09e9138e27884e30e015426184825d0765541e2408435024e5374226550582de04baa81c68b0405540627f94a6a9ff05ac11a835b071153f6345820308de245c46054fb916e0804a7cc291019d53de01a80e7109d139e33c84e708b153d642c887d024d53ce37786ff09f153c60ba80f10985263e4c780aaa9df0cac09854ed8e2e1b32a75c917112153a62b984350899235e08f83130ae60cdc66042d990b6235c16c54cfa99e22b2a73c08301020e2aa34c07f28d1539609d80110401538e24d847aa9c31b9c37984f8a9bf1ca4a1b54dd91f62212a6dc6a91c21536607b9366a9af121c42e474781060baa107c7db0e8e083c34f44ed8e4e1edc40b436f89ba13b4380436786de1e3c1b354d582be04142be813ea9a719242e354d188fe170aa67c8b70405533608c879ca997041409341cd839a07caa64c64f0b7d531e33d81f28b1f163c2e154c5824a002c05454c38b220522a60c10d025d52fe1af83530f3952f64358126a97719f422d54b9820e049aa5bc093016952d604f818ea9670784a58c205116e22b2441c8b3110552be1a281c3040952b604480c901564c2443854aba2d610b48af54a98b1211d2a53c09101de0342a52c7990f160db2a51c23903e5528611d81f0a93f0bc41ba8316a93b03f491c44c38086130aa4dc67d08bd52663d787b10f463312a4bcc5f07923562a4ad2231341524e3e287c31a25489617a922486b30d641aa9332a923042409d548f82e20ca41c6548d811e0322297c21f040d14ae295805f0a5d522e2478fbca91305c419c54879f663d4c3458fc0a90b15c4093548381e60ac49969284a9030d5c0a646bb90b6257c35d547f86ae05ac1c5429f84960a7a955c495255551f60e181dca8f709e40f854799db20c547a0547587720f145685473856203cc172546d86aa0aac9f545cf84a651d46af45c18b9e51cc2fc85c1175e17e4419946ca8ef05cc9be546da8da390aa3ac7890765))) (q (q (ReplayFast.packedGroup 6 0x4c5c6f142b5a6be0ad4b0585f516b1582e5be82b58bd617b45aa42a985520ad438056098afa04f2b03c10706260492b02c2670159252e3188571036a252c2d956038c8e06e2b00c67b24f157fe0b6858d029157f602584870d16216cafdc8bf040957e60aa8109032a4c2c09d55f7820e057c2b895f5824e25242d941178b2a045c0a455f38a324db2af8c11324e157be0b9812eabdb147423a521f80fa487aaf5c21d03860782af4c51d2709579e38d84faa4e706d49398126abcb125428e93bca44f040491355e3893a139422b55e1811e031aaefc7b70f6a07ca060c7270f0a030440855dd85120a3c07c80b4abb715f47795261a4c226741b58214815f038c05755d981324a7aae1c44b1f5d56c6784863b1e0d54fead8953e9ed718ec7bb4ec7ab863cbc7b583151d8d575e06e8eb0ab7b15ccaae4df19d7e057c7924da382a6041409d4d758cca37c46ba844b1b4636763548d9c9be31ac43558d9b089637c2adcd5b91f5e12247de533bab7a4cec7a055d5862a51f2ae9c16302b63b52ae8c0ef2b9f024406755cd81c6572e04580a8a947198c33494a2a9b705cc2e34e158cc6199470a94db1c1957260b3810b025d571e0b781c0ab8b0d1465755c3ab863b2c1878ec0ab870c441898f34ab8301fc0f3937cab7f13ac05a5489870a52241c555bd8452088c79555bb807600e479c55b9892212347d352ff83864bfaad3c0e301d63a22a62d5a717612d7e43e94c496bb2d7c3558b5cab6f13bc22e4dd39ba63762adac03700763b3aad9c0f305620baaad8c01f00d202d2ad7d5451e1956b6195954cab573ef431d8fc081a7024406942d98eb20b62ac5d58b1ece087c7ab558b845a088c7a149c78932271a2e5ced50c763b4a060c5cb01821e143938643101d56263b2939ea9ff3b442be8eba998b041c4c545cb87a23314ad0872701821e1440786f10b9619143b345cb87a23314ad080c12abe198c3338785276e117431585cb29fe55147e08ef31f5e04142b9898b10862e12ac3c07b00f20e32a7fd5451db1172e1e88cc52b420e1439380c10f0a4edcaa686f10df205aca7f8357071a01ec11f828b057e02d404887852a8a172c7ab8f672ae70a5475c556d8102020c1c655658ca6203aaa4c169036d4bee76685731f3935e60b7937c9aeb198c3328df51bde1aa46f94d739af235d43558d729c6304f499285b2998b331406087850e4e191c4074cc5818218ac1e886630cce1e143938cc51e2e55249db845d1c6255fc79795471ede00ec3a786630cca19a413e824105b61d9473e86cd042656247b9959d01c611fc7a28f770a66012c10e816325f538c63318785018255249db86670e4e117466286f10cca19a47c193350ece1da4718854904ee0b8416d84772aaa084c7b88e4b0d163d12aa4ccc52a91558e0868132aa93198c33286c71f065516ab188432b0d2ede35786b1176d38c637887850ece203c327958c998b331406083d10cc619a433387850fca4edc22e8e3126fa01fc0f9842f0cc63c3c78f866f177538c6331866708ba1f94aa3842f04ee3c3c78f954b0cde3382662ccc5085e3ca266cc0e301160654054886790ce06d2662ccc50cc6199436682412a8d331625084a701020f44abf937d085e3c9475f954b0fce55ec66240c18cc6199406095731c6233640dd8f171e52551436684a70fce3c92aa2d5731c6233640dd8f2904825522935c48310b138ee1bd8cb099b338c4ab9958b01820f4439386a719b23c5cab2926b26ce563266cc6630cca3364355837f19ad33661bf8cd89c6355ccac580c107a21bc433186650e4e5514aa68f0f2b423ca4ab68e310d6219bc71d8f1f0ece56a624e89eeaadb55cc39383d12a8a0304ad08f292b1655b2ad0c6630cca090c3668081071955b637886632b421f8cab692811e4955ceac580c12b4e55caaa6c6630cd25532ad3c6630cca56965d686ab175555cead295732b160f4439395a72b2a08fca47838d1db202040bc8fc113de3ebc2b98b7eab4f1be4331866905165534aab55a5aae6562c060872704fa56942188f66ab4b1bc433186650ed2568ead08e310d6238eaad0c6ab0d5e38caacfc55311b155ceac583d10de21bdc33186650e4e1b1cab986cd01021294250838d0eda09f427b8b5b085e56767b98f6f099e39f2acdc02701693bee77d8ef706263af2accc66f1e3d565e0aa813cab2b10bc7c14eeb809a01247755593804e04c2ab9c6630cca55cc3634dd597061aac5c04dd38cc619946ea86ab1ba556463c587970cca199c2cf958f8a1e11daac6d58d0fc61f947bb558d9f061f9c7e0558b908a0302ac4c6f10cc619943b3876d05c2129c36655878cc61994ac2cbc10d562ee2ab4d5831e4e55a47925583ab0618ec31a8fbeab073eec3188fb8939727144e555818dc61742abfc6630cd208f40f953818e1a112c9c0557da6823c7aabdcf1f0ae63c92abcc515294d55de75f863d1da955d6171876ca68318fc7d349f38c7e3ef24f7c6630cce116a4e5cf230c723c924e3c6650cce162423c42d9852a0b624e2c63d0c7e3ee247ec7cf07c61a3c0ff93408d5b4c2405444c99392272c04241fd938a271c04240c197620f3c1e883b70f161bc433186650e4e098c4f78b1d169a2eec4f98bc32ade20cc5e8882107b213243b482c904fa0b6c580824b0e66268447a855311a2) (ReplayFast.packedGroup 6 0x1a3e0ff92e30d561a3ab89c24f0e3a1c02b88c49b08e95c0e014802d031d4c462a49310aa370bcc1df951aa247448c10b54298e7250a2b0ec65d2c3950963fd9424a5af1fec96b56d982b65b622cec48b0b39252e0b1894aad0b057cb42561b8902586aafec2232bf9585e0b89616a4e7056c93946db8fde1b6a9b8c7fb26e110fe02a843ea4ff013c93f563d821258f2b3ac2232ce9224e0848892ace70554b3941bd8baa06f2a0dc7d128354bc62ae92f0a74f1ebc9d356ed8e865c0ab04c1592dd94c0e0289302ac0f0574b03538381c24e0ab02c0e52c0950e633194388acf0564b0440ad81c202b2260c4c10acd575610e95d499b3055466c553f807a54faa56c0db295953c612194f0a9d31214a74412982b204a2a81c2232a05543e113950e8b1f129c2c74825907620920e3c661038d21863308860ae1f127c2e156b982da5ae2b32c23d2cc95c3628a9338adc7126cb7156df847a5b7a273c4a509cd144624d8510a57f129495f56ad879a5ab2a63c23d298d589e0bb9626ac231924b08570b84864d92b07c4a12c1d598611b9660ac431954b10547d843a51f2a77c17129dd2bce3988af28b9f0f3c2e7547b847251eaa40c16b2901267e0a9899e933b08cc4ce49938fe6264a09ac16f026925fe01f897e92cb08fc4b257098fae26b298cc091263154661189518ae0f05bca604909892a2422069c0ef01a55c1624f89eea7a71ee49e953bd892a4ef2284c4970a111a5624a8694a4cf010493357038fa6548a9e0c3fd27815b2e18096caae0323dc4ad85d0a69b1e9c9a655f582be57d2a1dc2db287511563618454adff592434e56fd91f20e72b7dc7db0d495be625385c6a5ef08fc97b56f7847207bab7ac4a50eca090436856b98b26052a197c17126fa0cbc08756918c5a5ae22dac4572d22116a2d8c5b100c616d2b79c48f01da213ab78c0fb01755af61dc96bcaddf125c287847aaccb1284b3256ed8afa042409f542383de508c0f856eb810601f4172874105d95ba6111866f2dcf070c0ef56e58e7e0baab71c69908ed5b8607a85152709526e250949aadbf19f40f95485820e057ca42444d82ca21720f3c12f26fa009cb1281e72475002601d890110ba002422656dd81f25a7ab6dc0f327495b662ba9272adaf03ec27594b6adab4ecc36356d38caa5452b68c1972bc15b3e08082ecad9b179c5ce8b7d0be22e9ab4bc0fb2d2d489e12092268d27028404f87008a231a4c2888476a57f1d9495f56cb85fe00caa54c43729515b2601881f0ad8f10dcaf156c58a2a5b0e07a854ead831cfc25996bf8e361c02b5ec2f31ade567c18c56bb831200ca981c16926055ae6244856f099a16762ce844cad6f1f548d253cb8ff64f2ab5ac2a92d6703cc94256b18956135ab57c49708ed0b160b781b6857b0b1437a82bcaa771c7ca9d56ada4de1edc3778816a7a320a47204721a7a213e227ac4f509f21c8448456aba65e19dab54c30327295a9e0789384ad4b05bc09794c10222177a2b3c02b005e159c0c685dead4703dcb4fc0932475179eb4f85e30bce2e2212ac25501455a865bf85f516b5495e23386ab24ad5a7e5d985eb16fd532e0a994caad3b05ac1ab8146ad374b1cb4cc94d0b71333e3f48313199d5a5e27480b6a9fb03440a68611037d533606880cf09fe0a44a7e474588ea1d1423c411b82365332b4ac4d12d270224b495675853259d2b49c0db01555a46390868284e709cc380563f886a58fab47c07f00f606dab46c36f01695a2e010801902e6128c042486781c6022c43380aaac1b12640425501aa0211aa9c1c08f2c19224e045803501d605540ca8049109e4b1c42c888711262294984813b027a061c0c281b52b9a02ac2af934711f24e0ab44c64d03715a1e28e94a6ad0b049c4a485b6ad07245c03356818bb21802b3fc7e30b7159f631581baacf7191c0dd5679a58e22940da55bf81f656fab3bc51501ea0342b3ac68b040d59ce0ca81b4a6f712640bb858926f559c628980d0acdf04fcb36d4eb08d959ae3ed86ccacd313fc06856678bb2180ab32c67d0d99598e013923a8b3b16742d956618d320852b2fc4a108b5597624d8478acb71764303472383de1c8c0f956598eaa14cab2bc0f72cab13bc05a565382f2594625385c2ac9f03dc05a564d921e11b42bd814cac9703dc91d543985f650e2b24c437092a115ab23c4e90a9d5916a20874b25d654dc15f564381ce133c0555641811602aab1fc48308d158f60aa8195261604f2b1dc243010958e631086230e9258de3eb8820ac6b022406d80c8ac6754340a4563182f20e2ab17c49908e958b66258823189958ae04880ef016958a611e9246ac4f128c32a85c4abdf0434af754d7809a535ab12c01900420212196c017003e0212087c10f025d0c7e196831f0f392d7e9848b5eac4701e403e85c6ac43128c07f854eac3f10e422c561d932e25c434854a98946143ca54561b809a10d49d7561984861b32b0bc13106420cbc3ce47458e8a1a7ab0ac15b2971025604a80970e01584e2c6935eac23128c0b6858d0b7d583e33e8458a9771284a5d5535846254d2b06c5010191582e03d8083016e00ac22b54f5806e53d2056c089099e02b2abac71d2ae94d7e0b69464a63303bc91d4de3920a24426b7c3b907ba2682276c3d109d917ce9af8de3263217c42f98d6ea6bf)) (q (ReplayFast.packedGroup 6 0x1f541ec8c59173a33fc47f8bb3168a5c245b7855d0fe21e94219976d12b2255c4ae88d1113a2bbc58a8b2f018a51240d586e108625022219ce3b02fa173c5778b15165e2b7417887c5078a10ca67fcbb315fa2d1247fd2b3168910ce39c80c5048e0b34970977d119e234447288ff069a06542194c59ad6e0f6430e88390e3631645ce817f19fe60464ae92e513522c5267fd7bd16dd31665d987b71022203c1db83d10bc23164a208b9d02fe3156a17895d25ca4f3cbd88c5498b32ecc3db880f0bc220441e883b70f4a2e742ae817f2f2e33fc62c82492ff55ff60bf824b2ff931debd889a918ed603e39e945b180160362d28b8eb017180c71085e7231d5f4ebe983b487530ea4380580991e21fcc1dc82f307be5f3ebe78996b00f0f7c1cb57eb876e0f1c65c97eb18ad48962ae85eb24492f6e5ed8d6f17c960161ee83df17b5517e63f945f1a715e1638d85372f09600e847911303364602c00d76b2eed5ffe29b84b309ed5ff6bb697fb2efa2574212889d245d5fee257817f07be4a321c9c3930ba511ce24e845e84a3363c7048e37095a30f40bf90bb12b24cbc48e80a5048a093c64f870d0cb61fc485d825112b21ccc39c932f1c7a11cc6e157f982fe42eabfbc1d527cf1ed49f357f38fee1d2ca1b83cf2fe55fd616b82d118a95fce9779394ae4b0f34b9257978fe61f141ed82f52f2e4fdabf8c30307fa0f3c9e657ef87762b72bf6c17f226d5fae12993c0a72b0ffc9ca55298f8a54a2bf4c5e325f95f9e3a1869ca86f1c9c0609436af9b127c22f4473af9a11cabf2c24907760f7cb8057918aba5e42bf1c04300821a1ab92c3ff2e4938ee1bf8e3aa74f15749d34d2f9a5e17bc2f48d4c9a5f34c42f18d2eafc3066c88254198ab65062105d73b04164aa2befc5430e3617dcbeec4b709f15f6e32e8731095e260a90cd2190d0548961de83db244910263a08408afb31e14331921c8ac701542b1859702395f5e43f892aafab05ac96545ad8b5a16bcb3c578989f25e2427d57d384a60f5abe8c55b2efd5f3e370877b072d5cf609b81f906e10ec61da83b105fa0f5a565c5eb2e79176e3c385de831306242ed929f15955f3635392ceaf97112cb5852fba5f63e82be4c4ab13055f1e39c8982af8b014c02a86a4917b080445e888ca44b1f14912545f859a517abe1c3e728115f061fe93c6af7f4c340da57bd82fe5db24a1c7cd0cba12bc233894311515dfe32e977eaf7722fc42857b982fe42ecbdbc8f913515ed629396b0af671fcc17a93470fa2488a3a8c44b0f5e196c25685e90e0e4cbc48e8983259e1d4426b57b187ba092c1cd44558f721152bd7c573231d4fde1ed93f6923f247ca1949398aee24e44c657ad92d2218abd5c4c50e014d3638a83b90f4a076c225934d12d619dabd4c65d0e62260abd3c731130950ce2f49432af4b09241dc826926b64d32a09c55b28255e8e3a684bd0e015e8645688b704015e7e013812eaf3b03acb1e579ba01a13348045799810201fc36856fdadfa42eabcbd73f2f2b23cc2e886df13315e4e22591d0af235cfc85d577f8f9a2662a05c1f92815074e17f81d2aebb1d0c3e9869eae7f1fcc4ab895d13324b94370839ea17717a4bae497788ce25dc57950b9a17642e4b9f42518bd212b4bbf41d384a2074abc7c17f095e4a329d4c2f50f8a4ea2bc6c17f174d5c062ae817f0bd212b4b80920caf170eec5725439805600bc0c65229a7a648a4a1c978788765e1aa0cc7c328315e2629f845aaf0f128422b45358a6a5e1625984f8990b321460383dd17c132161ef83e7190907b63dc81eca3d347a42679010a49b1c6c92657598bd25d62a24c7c528915e0eac3924aaf0301fc03c82e4816f03e405b577fa5125d72bbed4092eda4a9c466577b8e1e5c6abbcc71513055dde11f82e4aeeb044cb4e44398872131285dd73f0ae215d48f250b9a17215bc85d577382e25302bb8c25305fa0f2c1d953c787964f1abb7c19522095db62ae84af0ba55dae03d807907155da67318e530d56396abb3c6b11cbd5d966248bf703fe2f82a2ec3ff28b95d8e471834caeb31ebc22597592ebb1574bae5761a8d25d02bafd32f123a0292baec4ad0ba15d6e04a80b4abbb5774049828eaeb354b433b575781f202eabaac6e72ea71bcc2795751847e0e2aba7c49f08b55cd60ea93eead530fecb545521aa425cd422b52a380564a8aba6c43908ad5d2e033892f0a5945960ca9164ae9301f404081b6ae8f08d4109574581f65a7aba1c16d02915d0607e81b69c9f1abc727411b8236063ab9fd1eb217a15cc8f3573d8aba1742220c4410ad546f629391bcae770afc96982c6ae7300ac068573786125c0c1da5735aa42020c25081ef0d055cceb9983e307ca2f82b99cbf707ce31f22dac02f0b691a46398846712ee1a42b98c38b066d5cbe07982ec9287250c2c155218d0e54840f7572d92ea1a42b95d703243b0bf4b95810d243a528419a572b85fa545c0f8807f047604bc19a57298e3a1db21a5c34b053a5c9e46888e6ae4b0964937572382160522b90d481029a059c19a571b8e720b34123971aae3f12dc38d92d68663010403a803f00e60e2c198571da9120cca0e9c1e303a5298e3328a63253d5c6e25786e58dca5022b8cd7032a115c5e38c91a50f022042b8ac3b903b6546cacf934ca5c70f14166824726d5) (q (ReplayFast.packedGroup 6 0x210c1ac8d911ab6604c6398e4324561c6471c8811269a1edc66f4359908602942198c57245623fc1ac8d3119e2355c6aa837b0e7a1c642258619102216242de8d450f6e16941c291e486b348ac42180a508661e943f98bd718de347c6c68e330e2a0bd49a3844b06b2156c30c8e0697af48ac05287192e2e186440883d90b7a1edc62a83851c762f5c2d291d691ff315c9158843014a10cca208c010c3623fc6988c5f1aae3554c078c7f28be34e425587150e7a1c6432d844b048e1ce446686190b120e1c2de8d450b4a3eaa47fc0a50c3648ac42184330dca5fbc47f46e58fe631bc6c68e33187632746e08715049212ac32d82cd0dc923fe052861b24561fe439e87190c32205440885bd0bb2175c3c287b703761c045eb88ff27921694841913f032e45ca62bc839014a10cc3d294971b1e356463887f30e2a092430c85bd1c12156c2d28f912f663484a208c85187a327c30d82cd1b8612ac372c7390dc9302e8d28c57234a0b9c8e14c01b00a30025edc1672e45029641680a4973b457c87d819b20e5246e56e83c9176502960528bb490131c9c60540a590122e742f48bdb1236210c05284330c022ebc9d5873d2e121c642c483851c76479c2258baa9817180440a4bdb923620e440480a508661e942f985ff1c0a388466e97090fe215741bf83851a423deca2489571321246e0528cff0fbf0f344b087b72456357cb95469d859a518217cc73b05f1029641680a485f31af4b7f868085ef0be417b8849115a0772052c0a517690d6632d88f511e64cbc4cc87df0ce109461ef97b8814b09440529369086634c46a68d2f0f4a0c646aa860127550296052825106b25c52208c8431b190d663f984330f4a1c641ac8411070a38ec5ce855d0d3a4eac40485e9063226447bd8c96901310cc5ad469d88661802208c4330e320d641db9441173a2f6c63b8b5a86b31edc9bb40a584a210cc3d2922b082202946978d4d1a6235549b483198e1a112c256873d0e3226444ac932f123a302c96740a58f6e1e0491584330f4a1fcc1ac83851c76210c18c8cdb1c3e36347198d1f0772157425685e90cb64d34a24952923b231bc479891b12ce2024943824501490c6671d83850fe648ac21987a50e7a1c642c4869d0aba0c641dc8cbb19ae32c44c8865b27510c662ae8e3b070a1e947b491d1063226442258c9792ae3474a248cd6863338ec21987a5197633dc6c582f12a521f149f788d9134619bcc0b83188d3b36046698e1b07725e4a2c4d52b08be12743b343598fe648ac21987a52882210c1ac8e3d19b636347198c9d0aba0bcc32d8d6f11ea23cc99789990fbe4b3a1acd4410fe648ac21987a50e7a469465c8d8119a6386c64b837f07720bcc32d8d6f11ea4b9499792cf0d4e1f7c3f186ab0efe38742ad869d06b237f42c491d698ef0f7c0bf90bb11f231da65cc55d288248ac39e8719234a20541ec85e117b605fc2e68cb912b20ee4997891d1976335c96784ad08961c34605c6a72a612f6e5ed8c0b1c8323dc4ad8990997331dc47c85cc8823094440887192e2909461289813244a0edc2084c57afea31bc1668c9c84a3604c21985ff0be6094462b83851c764764c0a8cb9078e356262bc41118ae605413197eb1ab1104621988392882363c7108d59193e3214b808c3c84a309442084e37847e4f72208ce4108661e9441c84111a42363c7108d590f8a0bd4c0d979084a3381472094970e3a1fdc3eb8433245217cc3d288391b1e38846ac8e3727720942a4bd80b292d390621985f30f4a390441c8d211c4235642ae9797303705fc61e5225965e2ecc5a29225173939063eb981b07b2210c41c91a51c81606e21985ff0be647bc20088391b1e38846ac8c3d193e5c061259700a64f17ec9935421a54e5082912c7a524495f3e3f988f12f9d08c61188212a49f1fe43a0924e886710ccc0cc82d1769605e2b987eab02b0ef41dc8cdc98af315c66e83c518e1315e1e383c918ad4aee3a092bab02720b441c8e48ae271d04b89581184660b92bd3c65d095e5e9ac05c3bd077631c2bbfc7f70e964aea600cc7f07ce3002bbec57f08c25f9a3a3c07d0e8d5db63fb874b249d10ce219971590862eba9b4c8431aad471e32d97b29c7b210c70f4e059072210c72044338fee1cf438d84331c0a33fc2fd9369102a1e043c291a5249a0e845a24e05886612dc38d873d0fee0e3c67f85fb26d220549d58ccb0f0a1e1c1e9924d0bbe09bc13a94390ed2597c27d4cff90722eca665c7b726d131962a0845a98b31f0c1ef87f319ba327c6e1837f05e660241258d6f0e72031446689a511e60a8c3f5977f03f21a9c9998e3c98ab0ee458a4c39a3ba60048e3443388662af25f2c95b285d2f5e6658e052e2a319247fcbe518725c545eb443390721c6c39e87f70866315467f8b452e122bf41c28e3b11fe188429b84b311de1d9cbb68c5925465b6c290977d25d65972bbec71b07560e8cb60878510215db62de817d0b9e2e3c59797810b4a04e40a6910691ff10cc62a8b450fee23fc12c878b2d82188267fc1bb0b7a4d7470485a53015315621988390e360e3c1ef8bb3173a05fc62a862119fe1784c08942e99ff23bc38d88152f0a09f41e94c598b7a0e1471d980d227131560bf855d07be1e943db8811101e0edc1e885e12f2e2cbca208c54886720e438d861d2d6e) (ReplayFast.packedGroup 6 0x3de64168b669eeb20b4724c843179938f62f585f51b0938ce4218e1699a71e946694da78fa631ca6aac4a30a9d334e32d893908961c346694cd59086369a1acc83906b12f8e2ae85eb1b150d6666a8be306f21e943e282f51aaa0d6471983ed174e18645cc855b02720d34c0488e29c672b1c1acc35919aa2f8c186838f0e7a38f471043599c42355466a860f0c2638cc90a8e49076e0d645c64e49908630ca6aaccd51aaa1cf45f1830d071e21140528e331c7b1c6c2a192150bfa1db41e993ab04fa3342718c8f126a935563e287a51872210c5614ce78fa65f9a66ac839105a2f4c7109215076e33544168ba91592182c1ac8b9a99ab2f8c2e48379061a20b41c7833d070a1014564819107da5fb2668c54309f213c4a7084b52cbe2bd2664c7571eb92fa64218e6697c720e47108be91c7a38c4309860f19922f8c6aa835897d338f4718882d19ce2fa466a9327076e0d64668860b1c4138f671887a50f8a30e45564e3b8f024eda718ce311c4138e62a1876c9c6320e47038e311c6738cc3078ba69c671e943e28c39158d38c64168e0717a526664ab895d13324b94370839c9c432114052435987da1e943e283589c3f210c7154e1d9086313249ec7131279386e58585e9162538263db93889b1b02046c64e078f6e4eda6fec7d32ef91c7e38f97e29b1f112c6c74dc3818a423a6e0c6bd0d09364603c854e9b1f1494b584d8d80f21542428c95f10a1362e1f6839e9b03092c1cb4d5b95ce0f445904d5787722c3a6aac3b91625348647892a71a4135362d38dda9a731c743a0954298771cd461d4d318e7e50b2697c1591c613486a0e85d29a3f1c44be447378cb61c343f987370496260a68ec7f304921c244c1474d8fea1d3267bc71b0a86129c24f975315e933c609c8c6899bb30dc09c8e0299b7070ca6781e099af1c649a74cd393121f8c9574c718e7e31c2666c0ed10b109ee03d8079071109b6136827b0e0124e632d844b127132ee0b3814a997303147074cb784a60b92658c5a523c91d363a694368d031f643404c9f8f8a1694962439f85ea1fc40bf8bad2f2a0e7a49ec3c325be4b7440341f38e7624f2098c13100fe07ca64ec23f24d1325e17e8339021a545a642cc5927a23922351c9a30fd51a0634096490d4531fe3c091a498ef00b40c64c738e321ed417c4c718a6e4b02637d50d029d0af6b96894084af0af411b8256927b1c5c49e4c5f894a153a62cc835281923fe12588fe873f56041cf4c558fe6092461dc4ab2ef1085e11b821698730fb417a87f30aba05fc5d685d318031b8c36f9223135d2eb61f682f502fe5cfa57ec3cd24de1bbc57e4baba6864daa5b7c0932c9d2be6179824903b60e74acf831a95bb1a4c0c648138f6e204a55ec719102929f62a9896690371cd440d493d8d7a1da247fc73909562612372c9590cb312bcbe3457f8e3a0a2a229c453088510ce2a9943488235f8c042418981e20342052c0a5031210442198727079e173c2ec8814886719642bf8e3b070a20e40528433187216f470485a50c12246c8f5457f905a0624208857f2fe22ed22bfd8132e123812208cb45105a2ed441c88430fe6317c2de865903121e9420883851c7615fc39386e505e62e3c2ad85a50f863dd44cc899711e626946b787eb0d4e2be45d7874b2a851b9632c8b148aff196471d87a5302a348465b94931c120f6c2ad97cf11c60d3409c8c3c8823210c3f98c5f0b7a19640c480a508661e9419e87d72882186c60086e5162a0dfc1dc82f3171e156c2d287c30da65f3c466893d134a1fac35388ff0822327453e8c3b1b825af412584ab0e720314be181232a6615fc15182cf0cc257f247fc0c10e4e186c3fc873d0ed21d9c171854f010255b424e937d23ae42e413785d70e011b9641c86590f4a38147048c3d0ab6169462c4659831233fc1e8c7b70e4e0f444084189b0322b7405286190b7a19643728e3b070a06241eb83b70f4a2cbc5c78b150f8a156c2d282f110863de47ba8997175e4fbc4d2871903aa076c3f593e717551a0e3da86828dcb60643eb81890cb20f4c1fe91a52e29196656e882d176a062467f87a51086317c3db83cd0cb21b944068433168a2ebc47f865b0cba2eac5d687d305f11b969d5880f0e32381c6378d571a3e38cc2ad91c68cb32b740c48cff08660294421882d0f6e0f3437282fb0ff22d145ad8bb50fe6092438a87d72882186c62a8af9157a17545b782cd28121ce43ce84ab119a19641c346e5a756203c38c8e431aae510430d8c010dc9317e41680a50c322ed262bd6f12eae1db261cc6193025302e3ea879c91ff2cbc47f8b8e97af1c64407435985ea506c2ad97cf12790626c0c8add014a0d6467f8c0b18ae2f5c2de97250f6e0bf40c48b2f15f22e3c1bd82cd07c6169461c9721157a04e4883980121f92f5e3fc85610faa2f5a605c0a5031218642de884318160e1471d980d23ad302e67f835915fa1c645d74bd785fa1edc605879c93c32344be1491bad422eca0c4c35912362f5c56e80a5078a2c544f089e30f6e606418192b9199a1f5c0c44c57962a0f1456e4bd786b22f5cc0c4c0b8cd21be4bec83b297af5aa41fe87d718aa302a48dc91b06b210ccc0996a907fa2f5c62acabd07ce2be25ebc1bb0c1247bc8b896a126b90d66416835891ff156cbd94589808200fc19c43598866))))) (q (q (q (ReplayFast.packedGroup 6 0x37d46b085f11c5217ac90784af12b225744ad889d136a4acc4038ca9076e031495893e518ea0f64bb8817d085206aa2f8cf7b1c46372c30787b88a530e7c711870b0f3e20ec29485eb241e256c4da83bd100d14a641d86e51c8a388c2948dcb0f3e1e147bd8b33195238a4307976d1c7e31d42f8893c9077394471146e59c8a0e7c711870b0fda372c32d824b17921b9441d8d0b1bd20bd43078de10cb223d4a1f46e584960e7c711870b0fda196c3728dcb1792388c5d2860f10762ec2722c39f1c461c2c3f68dcb0cb639147bd8df51c7e183ca208e291952483c257873926453dee41e8e228dcb1b949074e459c4620ec5e44e2f8fe60bd409c87d1277525de3e689769c471edc5e74937aee205f42e945299b960e7c3db8e231bf2398c6d48705089614a46e78527095624dc71785e913224a0cbda49378c32183c70c89371c8914a629484ad0c3638ba294ce630c2a18742944e659f022642294ce451c3214a449b4e51907a37d271ac5f516c5388e41e8bc89b971edc732883d1cd1371e41e8dca8f7320fc71f439f8f723dec96b839f1c46209c41f8e570c1e38d21cfc7b925ae3dec1cf88271cad0e7e7bd87b925ae0e7c6e38615107e38d21cfcf7b0f724b5c6f785eb0aba1e7c3c084af107a394439e91a507b2483c4ac895b11a224944da883f1c6a184c7068c41261a328420092b31a4a35743e8839ea61b4b5c7bd87b90f3e1e0439c80c50a0e11842338e4b0d4a07e415082a3084e50f296bc8391ef54aa61d592d72bba078c95453018ec21c0297fc959124a383a96fd65f0edd4b7638d9222a59f17ac5cf52c58bee485a85dc58d0b793e0699b85049eff5e0493b4e539052394a7bdc7b70f722ef27bac6af0d523952798c1db1b41136613284d89c93149425589369c8f26444ac891d095a112c3869451274d36864c8952d19013666252963a99ab254c48c42a58466073c1528210994f24942834ca587d22d4257bc21d25fd222e44588bb29c9263604480c6931303ccb5996e501a924ce9148e45104e391a48fc27d2db9236e0cd80dd2ce64c34af0412d82de04b23bfd1c30896247a340c139220915b659082f1217626341db87a5067a0e141bd92190f8a211442180a50ada1a049d58b51177e0f3c6698ae68d030edc405880d0bfa17e41788b51179a2d9c5d487f10aba26245df86811f025cd494c46818cc62d4435e86c3178e197447e93ef15de0754911974d0d0d15b690c898d2176236c42280a505e20edc3d287c5067a1a9c2b6880b101a17f42fc8b5117362d9c5d487f10aba26245df92990d0207545e3865d27dd15b690c898d217615b41e78b508adb2b9c72490bb27562efc3538845014a0bc485d898d076e1e9419e838506f648643e286ab03b61c3ca4f88df11c24cbc4638c810cee4b8c2b68da1194e1d0457a456d8e32203c3c093ab0d4e1e9439d933315ea499c3bf856d232d236e2ad85a5108642ec4c683b70f4a0dec90c87c515ee1fac4d2893311b6527c5a88bcd03aa0f3c38c8ae709962efc3da93ab0d0e17849804af7a176263419e838524321a9c66a855b0b4a15ec42280a510860bc41db87a506f61f145a88bcd079e1c6499a8ae716f22bdc2fe85f916ce2ea43f892fd194a3dd44ab4af7a7563dec7bf8af7177d3356353855b108642ec4c683b70f4a0cf41c2837b24321f142f093ab16a22f345df83cf0e32196c3558ae7101e2f1c0ed878126664fbc9338f308eff4eac3538d3719aa36641e787190cb61aac337880f0efe368479887812a6a4cca4c6c98d217720e45e9498d9642388496282f124321f144c685f9102a1c64724498d975248ac3d28b51177e262632d855d0fe226244c6932f12b642ec0be85cf1902076c57352c5908a029490a8b66a57712cc29b84f2a573157c9794bb5908a2ed2957d31b2b9948664168359171507ce38b81f30d7a486271cc71b1c71493608294f499b7087466d5229908a604a912c7f12f4d488e3fd92baa3df1ebca0251eb84ba5cda8f2c3bd2f15476e3fc97a2a3af1fe49264c818f5e32028e8c71b2ffd471e3fa9436a3871ebc96751718e1e512a87ec04f29e1420e253939c91af0dcc46b4fab84465332669c70f2896076c9a4435990720d62652cb9b19a62efa646cc95194a119c6464cd38ab6334a6c7c70d1b1d3dd646e8969062e5fdc3f543599c420d643078faa86b33dd47d58359105a0e3c19e8b6717a61c641bd83db108a02942fc93ab0982203c5df845d0f6e112c1c2840523b53eae41c8faa869b0dec1a64faba1063eac87e855b171a44fe3098e20a1fb1fcc17a87c506b23eac8418ba710862e8c87e83b70f4a0dec1ed88452f9e02944718613069a2e3409c8abaa1fb1c645ac922b102a2e7c2f0860119a6184c2ad8b8ca107420c2ae8fab0f4a1f1487e85e91b162b1c3e287a50aba17a46c587f305ea334c710861315722afc2d2837b07b61ed4be789a50fd61a9c9c7844525e143f6841855d1f560d643d287c505ea0dec1ed88452f9e02944718613069a2d5c09c8ab2a107420c1db855d06b21e943e282f50fe643f42f48cd31b162b1c9158abea1fb2d9438c88150bc2362c5595083876e15743e282f50fe6420c2f48cd321fa48ac4218bcaa1fb210c5dc508386b2210c5b04fab9f5620b45d44fab8aba0d643d2882d0f8a2d9c2f48d8b1591) (ReplayFast.packedGroup 6 0x35c82e41ed87965dc417e81ed2ee64e42338c093006509361e5824c873f06ac03a8041007e01ccb98439397fa0d645f7432f83560ccc1978338849b06ac17e85891cc506b616b8bd4835706ac95481ad049a38820d5d2a9035a32243db81ab1c7e0e4c6df86151c410e4e95481ad1912211472241ab9c7e06aa17bd0c10aea47c20d5c1ad255238840d581ad19121edc17b41ab83564aa40d68c890f6e36b405286a30c1e5c246a941ab835a4aa471081ad25521c14644839f0f6e1e7c3c0830d0d460bdc8d283d903550bde3078e1e835751041ac87f30b4a156c32d860f0e7a30dc64d80c50e72092c49d81ab1c72362438684ab11fe50a41c38967119a47bc8e192e104524bfa0d5c5a50ab624ec7138c9b0e7203143e182c9053e233c469893f12d2226c6fe86a70fd610bcbc681aa849b38fc64486a328821e0430a92a90e0a156c0d687c30b4a0e7c3db830d0f3e1afc39e91a52e120f64711893712760bdc5a78af50d4e12bc3f8865b049a108c3f589a5254e0e4c4cb42f78f6e2d946cf424d95ea1a9c563817f2f7a5fecb9f895912ae1b64125824d04924cbc4b486730ce2286c50b87eb044e111c17b493799121edc30a8e3f16ed1afe70e86bf1086373235fc55b0b4a24ec49b86be92771cc492b4937895e51043a192eb28b60f644218d63195605fc125889708524a3235fc8431cb51a8e0d68839035a1edc42186a317961edc644878125665ccc30a92a90e0a156c0d685a50af60e7c32d87850e7a183c5ff87f11c4624dc6818c7d19f62fdc39c8af524ae34a435f893b2ef6317249dd771253a5c0c92e96ec926f1fc464487810e7a4acc30a92a90e0a156c0d687c30b4a0e7c3db879f06f624ec60d8c1117c212bc57a86a70fd626ac4d28df5254e24dc5ec493b99121e0439e81ad0e0a1f0c95485a5073e1edc3cf813927f2251449d88e913460d3c3f581f90d4e1aac57a869f1b3d2ffe3db973325521c142ad81ad0f8616942bd839f0f3e1e0461b8dbf1936346c66e941b0e720dec4a2893b24ae23a44d18e27069e502c3f546a3835a210c64487810c2a4aa4382855b0b4a0e7c32d87b70f3e34ac39e860f234a0f6420186a3186e354c7178d1a8d47210c6958e230d46340c67a8cfb17ee5ef471c817f12ba0b6c97293cf18b91a8e3e185a506b20dec6038d3527f22bd449d86a70d451c160d687b7227e38fc71987b7035a4aa489f8e3f17fe32241cf865b0f0246941ec8c31108a029430a860f1b6e380c3f887052ef631a2382c1ad25521edc89f8e3f0f023224382930d108a029439e839f0c1e380c7118d7f15ea2ffc35391a5186218546db80c507b2344c71c82c92426384c35f82910f0a4a74bb892632e06471289fcc89255244fc0d64bff8e0a4aa464481ad0f6e1e0489f883926352fc65ff835917e14c369868d129a5734ac1ac8d62a637325468992b3261b0d646a54705835a20e438252ff838652c4a3e52d780962bda382c1ad255236b40528c890f6e185438286131b6d1c16644870508020ff41ec81ad255236b405287b725fe4b5c3078e02a5ff184c64452d78aba352c64a97fd18614b263f986588e0b38fc64481ad255236b405287810c1e184ca2091a50c2a0e7c32d87b7186232547018e171b6e1fc438286591a965f0463492c187ce5c6a958c73d258148be2af817f0ba519660bf84af0cb223d44ac943f0efa174a44bc17f095e48bc44b92a711e2174c3be92c89cc7398cbb852a9835a20e43db8b88a38b1ceca9151ad818a4bfc97e5085893611da6fac65b1be93e0638e943a91ff1fcc47f4f7b8e36150c25b85f709e5398e95493c69ca31bfc2794dcb8f864eb26d6c845035935ae07982ad302132266e587b71c7e2f4a5b2cdcb16ca06b43db88391b592d9671f8b65035a1edc6bd8d351c420d6467d86131afe183ca2092eb0c2a156c6c48c8907b235acbfe8c1096cb372c0d687b71c7e36b46bd874316ca39446c48e630c2635fca2d8615182233ec6b58c9f272e4bf2731c7b71c7e06b47108d7a9ca3372c3db8e3f1af606b4710860f1b592d966e587b71c7e36b46bd81ad1ca22d947224e518f6e0ad2722c60f014938fe41c81ac9c6b09ac072826896cb17bc5b24e298b560292711c991274e25643f1932f238537d638792b09bd320a46fb4dcb905a06b26e3c3f1073535868e29085052a46b2685c191296e094c1464ca98c8e177a26cc6e309b131d671a8b86835b388c0d6882717a1312eb9e85828cb3092c32c41ad9c4606b461cc83f176126eebc0814c835b1e7c1cf8e230c1e185456281ad174a2dd43858429170e226690785eb24f906b63c0860f0c261e7c0d692b328822e945a68b87172e14a649e8b34835b18545ba8b010a521e048d283d90c1e0e7c711870b0cb603140d68ba5113206ac0bf8b4c9133225c95388990fda483c32c824b1a8506b606285290f0246941ec860f0c26388cb848b97035a225c4dd8b86835b06b409c8b3493774a9c9078ba4927b1f4461c485390a623da41dc6cd0edd1ee62ae844b0bd215e239ac7ef0e6a12ac4c188f5137651141cb42bd857a160a372c6a9188d17c62d18e188a5314a441385290f6e20c473145299c4614a46e38e230be21b9441e8e3e8dcb18546e545f1907e388a294c5291ef6312a294c39f1c461c2c3f68dcb0cb61e7c3c085291ef6)) (q (ReplayFast.packedGroup 6 0x51b4956835b055a0cf47ce8ee91d5a069c6d153ad8096088c42c4f7f809601247a6835b1dd1107e08f8f89125210a478f8175259603f40ba8fa70f32198c332878506725864363841f24522f64253874f05b63e947d486390a6213fc28092bd1d59102e767833d27123d343cc86650f0a0dcc20588eb03fe3ce419b8313163132d607e8cb5068a3dfa65ad3ad01fa07e49f281b71e720dcc3cc878502de05a47678337294a0c4c65a53f9ab9e3ab29f7c0e701b63e9c756804f244d102e205842f1e3e05bcba0539b80963ce4add81c327354f9e7d393bb89063e92990c6ab1f5d102e205842f1e3d3cae23f9323090e398e7318fa488170dcc475840b068a3cac77448eb8f321e146fa83352945102e767815d2b6a08840fc804b1e72070c1898201117222dc45788eb26420e042059335109e1acc7d753ada75a4cd693184a70fce3ea220fc47f24c656e2205c0d9083e3ce40e1842d1ebe10bc2058f1f116e4e3c7bfd5491dd1102e45693bb11d6107c79c805b044210bc78f840b1d5a036c7428f7f2a5e009c99a8381061a0c4ca938ecea66b0cf41a293d51dd13dfe131827d28fa0c3c7c4440b885e3c7c456841f1e72070c06c840b04c6543c1628ece8817013c2178f1f115a4eec475841f1e72016c11086f90f323dfc7ce833f08160e047c4830d06263b3c9bb83b507a53dfe37482b128e64af47bf82e704824cd29ddd3bb083f4f947af80df01ca107c7568e851f120a0c98c53e59bea108c7c453bb86fe3ce4a3e826305aa3d7c9dd8fa701ce3a149e880e11d594f46048952ea777198cb7a93ad8fca3eba9d4c09101654e760ad8124a72f48a413180a8a72310fc7d2538f84420d141004e9f858e4e241614e5581ba03a474f4e53904e394c72a538d846e3372354c6ab0d522f229c0d381032a065c74a53898cca19a41198214a6ab4d5478b53819dba068474c5377807e19a43338099021a00ca9b4c6650cd208dc10a5355aad63c429a7c08101060e0a99bd3371f614cce9998f20a69b4d3424984911f714d36a458fc0a693198c3339570a66f3ef43458f50a6673c443458f28a64712342498fa8a6433ce4af58f4ca63719943349536a61b199433384790c2e11da97fcfa50cde3cea97ccf3f0ae63b02970ce851d1615cc73752af847e5b3a94bd57b1d7d4896194955e9caf15cc76c4e459c8a3ca271fce3f1ec937ee2188f1e94fb198c33284a52b1125b60b596252d391dfe7a9863d1e2116be8b88a7d2a35029e8f88dfb014e4a5c0dd9290814f47c406092291cae029c5da8bd084cb129c93141d7908a2f42053c6e923e21e1440785e1018237ec3a786630cca199c31593b70bf211745c589fb17a22b9c5d48bc716ce2efc4ff87af095a157438a844b23864e043bf8f3912da259c24785af014e09940eb922526554aa6ae48e4ea52f1bc43748785252255943b652918de21ba43b4876d251f551c946c24319b9498e1208944a4af1ba43788766a453198c3348de8a4273a142688fa6a41b5ddca3383d4a4073a447798cd91e1947c65e991ef90722f428cdc1f1064e0a328c7c1752e813b6e76d8e9703363bd289fc237042543067878f17061e3c6a842c4a712893db611992ac9e5705a4ba04ecd9e6e3db41898ecc9cd31bc4374876c88b313a422c4e678cc619a4020823925f207c2731c6650cce164423c4e619e5619bc7a64e578cca198c64d4e4f8f161e64332866906d62674a524e45ab323c3a145c6f90dd20a2c16d82e1255938be1898f3e9bf7199433186c71bf5387679184311ec537ee7178bcd1c3a198c333878510862fa472b93b71bf61174ae18daa9c7f3b142b98f5e9c5f2f347178e3390862ec2717c84717993886331866500fa01ec3654e1f8cca199c8424e1d8cca387435886a91cc1387633186651c9e395a6fec78b0f320ac415683689beb198c33482771bd308e40f849438abe250a6e3c4f908b936fe78f8e851e06038c0ad92ae9b5b13fc06a4d9fab1a2f226c7c1132bb13626ab98f569aff0c44189919a9aa7128c2aa4cdd894a251231fccdd0c7e18f49014cfb908a55ba66ed18f0c72462a64dcbd1177e1aac5e34c858dde1bd43b44be9990a2fa47344c85907a2d9262ccde91bf120964128c5919363212412c8251761326e4208e66904b20947344933926620cc914883f1cd1322607e9776986f02945d84c11afa60eba550c83915412ffe0528a5c954b2a8441c8aa497fb1d0c3e997c497df01ac03785c297b30104b144bd5a71a03225b2c8391791286e05a80bb0e3a025250bc345040925e6085941492e30154b0648558e720bd41ed87d103fe1a8c4b8897911e221544749355252e4a424f0c5ef1b1d24e63d785ef12710a8e1a8972705452656257899526421a8a42bc16b28c91b768f990c30ae647da150cd6f10ae4b8a14dc2a10dba0a6a44bc3df112e12bc125817f2ff6174c21289e112b10a76399829c93570fb4a014507895e4ae499b85068d071af434149a5892e11e2351c7cd0d45083610696fa8e5f1f1c39749a38496502499f920c92d3092c6e349458cca198c36647a98e1a1ea42f68806926f03fc91c48ff8d4a1a7c21e9710853b0fac9aa81ff267e0a721c4c2430711234e11e81f091370c2412e83b48f6f02540594705866608d4a4446bfa0f6066c88146a38e624a3a339c291018a) (ReplayFast.packedGroup 6 0x2bc07d801310fa48e432a86531f5252147d64dad820e004c43e8125061a0c54aa68f3888cb02bc07d8f03020e004c43e8f1f02b60494186954d1e720c547c48dfb1ebe08fc13e80bf85ca0e14a3383d2815f02bc7af80bf1bf51036b688eac817f05d40578f5f002622bc05f8f4d019a4c242068464991303dc925440d819602a40448ead01e2492a065c6630cd2098c13394a11e7102bea0180af1d5a10347428089002622bc05f8f4d019a012c0658fa7261200dc0ad93971e725a4c10e885d114621cc4b6819f083e3e724b6c0c90a4a06d220fd405032e3ba4bba8f02881b02bc756823f002622bc05f8f4d019a012c06580370cc619a4a3d80f91e720874206827d123e0b947818291011e492c78f815b032e217443980c6881b19a4331947b1e7202bc11f80bf1e9a004c457887d023e1bc437c87990f0a3e2419c83152baa098ca9780931e06041c092815b02a63c7c7748c8906760b1a161c107273902be00988af017e3d34066887d009e080479c918f1e3e056c057803d01224a7c08193a91f1208d618a8124815f00dc05f8f4d002622bc06682011e720874065804b231e3c7c0ad93090dee1ba474284f7046a098c0608dbf015e484cb2d8fac846b3ce410e80f3047e0b94a3982911f3a4e6c19e83471dd205acba84201809e08fc00993090cc619a4020954d03e251ec18682631d0a2d7cae581531e06363c77440cd9f4e198c33480ed01c2039c7af8ead1d0a4ea4a3d93d11f123ce413195d4817f032c7d38235255a02fc07680e11ebe0ab475640cb88fe25b205fc0bf26360d6c774815306aa3e747bf8037258e22349f28e66817f08d4956829126360d547ce835b1dd2198c33480bf111a21d40668f5f055a3ab40d3898d01963a1427f850128f63e9479c8e1f04523eba066d31b06aa3e7433182251e7249e4193840d1f1102fe98d83551f3a0d6c7748235255a0cf437886f927ca368c7af82c3033a068c112822d1e3e3c0c79c8faf01e257a40208fa524b253547d44013806e1bc437c888900264c6c11a835b06aa4f9419e8f7f255a3ba47108f9d1ebe368c1618153020a06740d1813f1e3e3c0c2bd80f12dc257a47d38fa501da535442c8fa9045a594c7d74013806e3d340258201019a3ba40a9841f1c422164009923d1f4d004e0098f4d019a3ba40a9841f006e012c710885901b20414734829101b2222448884a3092e12947d48fa51f5e159c2be868b017e11bc6d68eac80273d340668ee902a6107c01b804b1c42216406c8201247a004c7d3523d81da03ac7af8e371e3d004e0668e211dd23d3445c89111cd2128c24b84a51f523e947d7857d2a061a2c009846c9cd33d340668ee902a6107c01b804b1112388442c81050f161e643c886650f0a39a47d49591087e3e94a6a8567068e3e74a028f5f01d2502a734cf4d019a3ba40a9841f006e012c4448e2110b205e4734857b0c9216fa734c179020a054c4cf813f068e3e74a028f5f01d24cf478f4e218cca199c23f896d251a3ebc243958f1f49337623f878b0f321e4433287851f521214ac8939092db198c332937a8a5f08fc158838328e6100c9d29770819b033466e8f5e819b05ac1008f4d009600dc37886f90cca199c164821f0a5e0b040a380271c4225b403e80cd01e203d423b8f1f1f4e3e940ad926a92db08040b5923d1f3a1be437882c90a5e0b040a380271c423d3410f804b006e39a478f815b12da2162734c16b04021be437882c90a5e0b040a3802729f9388606c80ed01a214547d3452f8a5e036407280df27f23a12297cf4d043e3884297496d88fe3cac7d7824312d914be7a6804b006e198c3328e6910b211fc2974e6982d6056c0db8f1e9c433d340b58201006e38847d78f2b275a057c7d4858d02993886038807b00fa0b247108e69260637ea9bdd6192b7148f666e8e6788363d7a66ec23f02d608041c54465a47a3a12100cf4d04021192666c0eb036908061ab8f9d067a22e43318665040201840ad815f1e3e3ea49bd95ff1f4a009c6668faf094e5862666d6750d163ab410380f129f108061ab8f9d067a22e401b86630cd2333420f8cdd1f5e3cac9d6820103863ce4020954d047607c419393c71f124e7c75680df01b6399a9cfc0510cca199c6c78f0307222d243458fa50a3a166423e4201aa2208141008ead0d160a4406a851d1f49337666683571f3a05ac028833d009622e41218cdd1e72070ca8882011d5a0a4414980cf1ebe005c048832d1d0a11fc9f7885899bb090c33186690082021466e847f1f4e216407380ed1ccf3a14a3d8f5e883f017410e821f04463ce47af8faf1bea29f420f4ccd82d60144331866500fa333410e821f04463ce47af8faf1cce4e7a666c0d900fa012c331866510b214be79596191f5d119619e8f4d009622e444480370f161e643c886650f0a3ba41b88153020a368c09f857b280a3d7c10f940d199a01f406c93e7087e21647568fa5052a11942974ccda7763334756819b1e3d50360a98105027e15ec3c587990f2219943c2808102f210fc7d494d51f494f9e3c587990f2219943c2807d01b203d421f93e710b14eee6668f1f01d2065442c8f032dc23e9caf493ba999b06fc325864d1f523e9c2478ccca80b501475680f305624e9478181952817492c78f54058336500e8c78f1ea7cb08fc3328669042a))) (q (q (ReplayFast.packedGroup 6 0x3e226dfcfa91f4e123c066862b000e3b3c37886e90fce16e4ae48ee911da3ebc3b3840d8eaa2f2205fc0bf128e21bc4a880071d9e3884ad68f392b76019c10d821d044a3d347af92ad055a0a4420640cb800e032c7674d6b8f161e5c02880550b3d3056027941e91db1994333857b0afa59747d240cd819a3c7c4768bb1000e3b3c9a0863d1bf9107e275860883eb05cc25185c4819b07d406680071d9e1bc437b86630dd219940b7841f0372258c9f480fd01fe03c498686cd1ebe3e9c75685211f4a3ebc3b587590a0236fc72e86a91b892d765a48d4908ce34f220fc0071d9e05bc37886630dd219940dc896327d203f407f86cd1ebe3e9c6b58fae83eb07d40dd8f1e83eb033430c80071d9e2f6c77485e70c36107c0fa8ab88bcf001c767819503363c0c16c8eac883f199456041f58cca199c23e8fa503ea001c7678bdb1dd2198c2be84671f5230540b985c50d56129c7d741f5988e30bc2338c18819b03340038ecf0dd21e144d28f1f03ea107c40841f58c0607d42f38fac819b2d7447680071d9e1ba43c2880f019a55f45d84b5d83ea1bdc37486031f5a13cc5ae48ed800e3b3c37886e9108a23b47d78dbf0fc61d9c6fecfa91bf7128ca6d48ed8de2001c76786630dd219943638dfb1f521f9c7b79619048612943b6949d291e23b26fdc6650cc6129c93189452c324fa4aa34dbf8cc61994ad14cb582164a7a5aed31726252bfe331866516b929f6bcf923a934b05bca8948ed9f1210a478f44798dd21e1491288108703042caff41f587023eb430186e90f0a11e478f8811018207d40038ecf065202fa23cc0c115b6001c767816f08f23a140e086630cd201ec07e81f11ebe099c79c46cb89d65bc223cc0f72476009ca82441fa44a02fa1c0c3812d99102e374953c83eb2b6c3318b9f0cd22c4c0fa81db1e710e0637485e12a790b660279376827f3e9408fc6650cce2692066c6f70dd254143018601004e030427b93f12475032e0aa95c91dd1004e2d98e290b71001e00380131ede047c11582271ebe23ac79c400781963e9c0098f6f02ba001c774810505b23a141c08125110204fc45880ed019a3d7c7a68e4f27110e060098f6f0cc619a4186831306223ce47c4828303e90b660038ee9020a032c7d380131ede057408f80e7027e0494189841f1e7104fe08280491f4e004c7b7815d006e1994333887b1102221c963847f2b72120c7d284790af604fc19e834526d23d32003c0cb1f4e004c7b7815d023e00dc3cc86650f0a01443658a7d11da220465a80071d5a011c42c88af05b23ce419b83132c0e04947818103002207740f086711d0a099c7af8b1908160e0499a93208ce319a4333803d0ce10b660658fa7196a00dc36580131ede05740038ead008e21649848a7d1102014408f86f10df2198c37486690cce01044758f5f05b20c3409281030016041c0198f0301263a14054826311a6499c7d7876b1e9a0b043ac829515fd0b66009811f11d63d7c0238f6f02ba00dc331866924f255fc0fa8f4d1f5e098c16c400781963e9c65a8a7d11021b2c02880131ede057401b86630cd236fc7af80071e7201046c78f03020e0494186831124f255fc0fa8f891e9a3ebc1318283275a3a149848200800f29f44408dbf1ebe032c7d38cb50d9601440098f6f02ba00dc1899607024a3c0c00380111b1e216401e88af1d0a099c0ee4dbf80a2004c7b7815d023e23ac79c83132c0e049478181031b1e01ccb6d8dfd028d32d60098f6f01b203b407080e701d63d7c7568e851e3e32d40488f4d055a033a53ec0cb1f4e22c453e80ed01c203347af8ead1e9a36b611982ad255929f60658fa70d96004c7b7815d006e1bc437492c7009a012c0238fa51e9a3ab453e80830932126c9568fa91f5e0ab43f48f5f1ad71dac3ac8bc894fb00dc0658fa70d96004c7b7815d258e011c756804d1f4a1994333851d08ed1b2e23f848f0906398c7d4441f91d610b47af40cb883e032c78f441f80263dbc07f841f196a3d349c48e4f02d25a2220fcf5f002610b47b742018116039405440cb802602fe2178f6e815f198c332821b045e08ac7d78f5f0eca1294365401380263d7c6fd80af01fe193491c4013817e004c43e811f0f32198c334878501963a1401e809328f6247c79c8f8906720c546d68f1f02b604940818105253e014477440cb815e0404a058dbf00264c241008ead011202a413180af020208fc9148f3905ca0a4453e8faf0452032c710887d006e1bc437c815b024a04147748f2b10ba4b1c439888d131a4f9420f82c6840336fc06580af14fa3ebc05f801310fa013c10080991e7208a48c78f1f02b62d7c09282630206041494f8ee900e646a479581471ad60a4419e939b1e9936fe05780bf01b636fa065c0af0202032c071940a819702bc05f80132612032c05480891b7f5b8475645ad85624e92232c5ad2d35032e186954d1e7202bc53e8faf0452388401b826303b64abc3a780cb02a205e47d493230fc61aea065c30d259502fe05f80131e06041c057887d024a057c0a98fa92c223ba205fc01326123c0c2328e85019602fc7af40cb81ca032cae540bf817e3c7c1868dad82ea4b2a05fcf0308ca3a1408380af002621f4984815b2b9a36b4092826301963e241868f5f047e040405f44659e0636fc2324e2180963dfc98d8f4c9b7f) (ReplayFast.packedGroup 6 0x2fc0018007269256ac40b85cb0c56038c01a878b1f4a4d3402187970cca18ec7b987e9045e21fc2ec88791f620134a6b885900ce21a443e89510b6e168c72e89ef1d6201bc0418d8f1e9a167c99b8e108b6f1bc437b94cb0b6e3bb42bd80511b1e1484310487990f2000a43fc0bf0006001c9a480e32b6221fc43c8fb090ff022c01a86630cce535c434887b0155205e05f80e3006a3e9400180072692198c33389ef08ba242404084c7298256c404580ab10d2205ca6b8fb30c763ec240bc0cb045e3daa003c0032b52001a3b5c243098514c633286692b5a4cec79d82150afa0d6c76f44599cee56b473e40078006198c33386e9000e1bdc6e340cb845e08a47b995ad1e79001e05f80030f32198c334878508b2001c07580e91ede3eec7dc8f63012251ec0598f3d1f1e032c2988ed3067215c418a8b0e8a63116498c80c11b5a3eec37b87970cc6199416c85df12124cdc3b54007817e000c22c95830cc61994909934d000e36fc26389ef121201bc2988fc11f863ef47db8ed90ae22e0c40b8f3908ce03342968f0d125621fcb0a48178ae257d4afb81030ce23c323b5cbc5170617ac5d0469597024b3c5de4531800611649098e6886532dec5c1846716d1001e29894c1000d08c633186650d621abc54240078a624df43748785000e0ca440b830d2b5a000c22c9213269a02fcac186f104621dac6c486952b923ea234ac6f10dd2000c22c876b01f21e6437c832907661e1440b830d2b5a02fc34a8f0115ee024498c82db019d2bde74d8e9d15ee3aa2780c23f0cca19a46d68215067a0d6cafc8e949b1308fc3cc86f9076619943348f091dee3bfc0b18af71df208541aa840f1e012bde01c8af68463484c11895ae95ef012c57b83c907762d3a118c0072b5a000c22c9213017e560caa28230996b014465a4231800611649a680bf008619a43338fc1247a058c028810b0d2a00cc0488eb8800f000c22c9213269a02fcac180430cc6199433486671f4a495c003924d2a8a01440858f0d0066024475c8f7f0d2a0a44a3d8f6704623622003c00308b21bc43cc86630dd219a43c2876b28f60ccc0598027000d495e298937ca49b56bcaa2923d817e000c3328ef31ebe58f42bd92aa8a6314c400152138196000a7d7c197270534be0ca8d2e9f5b03a40718e7a9f53058c0aa8eee9f4f15f442f4f4f809a012c7a74dc59b8a3ed27d2c1631f3b05847bb4695808e02fc0018665032e3dfc0da8291113e2294437948d09fe1a547c492c700723cf49c18f3a9f13086c956933a9eff065cbdf96d09edf03acaeb4f5f9e1a3ef47798f392f393d363c587990cca19a4109821505720daa79ccfc12bb63eda795cb990bd62e32697c1091a5d21ee263845c846b3c747878dad1e22070c081809101de3afc3cb87991dba04741a3891f29f63c6c43d82349e3f090c9344f038fca2f22774c7552aa13b3e31695f69d5b05bcb444e858fc62f22734d2572a89399e7de85011f6d398e41689f49cbb198c333857108ba3eec26384ef2d263a22710c153249921de45f88769c2b198c3328e14889b12142264e158eca4c126fec35b263506e630981b89b8b3efc2be8ef09b7f198c333845c99bb201478d49d98eda1b1a476c06b037121e63318908815f1e5c3c5859f1f6a02bc7df45e78c964d9a298c08113dd119637886630dd2199436392630ed911663318667093a1162206c16928c904fe3318667012613bc9ef9654819b01440898670817f000cad48003017e5d244f740bf80065c1405f40cb8cc6199cb2f40bf800627bc2508f291e4a3c8c37886e9081902be7e18ef10fc615f470a400793de02040974003800e3b3c09f8f03021a02fc75680af0006033437b86e90c961924b098f1f09e63ba40cd953f019504fe05f8ead015e000c066862b0de21bdc37487850c9619244e38f1f1f4e203c7d2852101ba065c24193830a0221e44978531107a210c6e740cb9d0a02fc75680af00063eb40668649138e3e9c9098fa50a0252b205fc0af00063eb4066862b000e3b3c02793771e0602fc6e28ee90c963c7c0aa85e701963a149098866819702fc37480030dee13ccb1540bf815e192406640af9f52001c76795c91dd202fc09f80af021a3c0c01380cd0196193478f413f8af615f409f40cb819a18ac332963d01b203a40718f5f1d0a02d42a192bf019502be0018797000e3b3cae480bf19ba3ba47d48fad019a18ac37b9505025e04cc78f80810bce564408f8fa50afa02bc78185df02122e3469785e90bd62d5c7038b98815f3ea40038ecf2b923ba405f812f0102564408f8fa50afa05c47b780af2a0a3c7c2f38cdd02b20124066862b05b23ab45bd89d901ba119205fc003017e195c06640cbaa8a3eba05fc0030dd21bdc2798fad000e3b3c3c296a5101e0ad2001c0cd0006191c78f4003800e3b3c05f8f032bde3ea4001848f1f4e572466e4003819a000c3228fa68007001c76780bf1e0657bc0658523000e3b3c16c8ead01ba3ea437886e91b8a3ba42f3800311da3ebc206c7670fc61032001c0071d9e0b647568dbf128e37f44438003027936fe0038ecf1b7e5dcc7b74dfd808e19943348947129a21bc44392c7028204f410d833d0016085406381fb1e99371600395c91d9d02fe06580cd0c8a190c7d38fa9091e03ac05f8dbf1ede001c7678429244a)) (q (ReplayFast.packedGroup 6 0x654226887b08da53acacb487b8b963a1c2bd857d1d1619240fa444d881e038c0d88e7100be569c06e8e6d051a36b473c84251d22172c743868b2dc239cc0ca844d000610d402780d90f3219943c28e6f10d615f474584a325ee23ac73e83371c9e39dc1898345196521aeb36899e8363038c207828d2b4e109474880dd1cda36b473c85cb1d0e1a2c226804f1b1e06c2226c0030cc61994020886b150506c620780e3051a03747368dad1cf2569c2128e910b963a1c34586f90f32199473981b11d020ecc5a48391089921ae3378e768363103c071828d01ba39b46d68e792b4e109474885cb1d0e1a2c00186630cca37d473b866f036230fa226ce8305625c32207c28d01d603644358f6f275202447c7844d081e3e7a43cc091089921b602e80d9068e53ea435c669051a198ca3d80dd0006199421295791d723a6c337881710d63ad4436899d1d5621e40668dfd1d2e3a8c0cc87e9188121e67558eb51d5e1e2c3cb86631d2a167c2be819d185521b606e957910d63ad440b8eaf00060a342128eb90cd2198ca3d8e9b0cde199474e868b1c9610943f18eb890d70374abc88171d5e000c14684251d7219a4331947b1d3619bc01e80d90cca128cb088e9510d63a743458a8525ee393c75183451a450de60e1805f00ba22fc459895f040a57ac1bc86b690d7014c9c492f71c9d205e28784588b97144c22c45b78006111497f868b1cc1116633286672d5d113615880ce884b129470a4373886a11a219dc8bd02750a360748e551f5a03acabc8f62827f271c7db40bf81c658544359640800f120c963400380065c1400186630cce597c33186650cd20dcc10d80071f82116411682231eca3d4ca3d833b0425001e00180070cc6199cadb80be8197198c334958b28f64cea05fc373027e088c065844d0006001c9a480bf084a3d4431d828c884b032c1b9813f0452113410d822d0b6e01746fe84248b6f1be433186e90cd23cb48cd954c884b1994334821305224c6c19e8355017e36b419d8ec11cee3cdc76f8e9b033a263490d8da28677198c33481f11bea3e04aa2428d851a018402e821b0cc619a4761958b1cf24cec770954d03e20c341318b5f19b2228477c81b50336067474e85311e950a36030805d0436198c3348dfd1d8639e499d954d03e20c34131958b16be22840da8dfd267637d47a4840f1e96086c37c87990cca19a44ce833b2eea0d5c99d832707663be4201819705623a7209fc0cb06e6018402e821b089a000c0039349017e1be433186e90cd256ac76c813f2a9a07c4186832704c63e6c2128e91051a2d7c45081b5081e3e8ca3f8ef32406066c75c853181e616b2212c0cb1db202fc003844d06e6000c9a495ab027e55341938f9b0cc619a4a3d84251ecd04fe02e80bf00064cec7c48f4126360d541488225067a0d6c7d18f671de606746d68da31d72223446d88751e1a263409f8e9081970dcc2268003000e4d2405f86632b5a05c4484933b29824c6c1ad8459019656ac7af40cbab5a4cec98d835b00ba086c11480cb0a623b7c77b863b2c7911667e082291e7d0dce2268003000e4d249a680bf0cc6199c1b98fb91f8203ac22c85b72b6e05c422e8e8b2982131c784964110fe21b22dbc37310f23ecc2268bc5017e000c00393491f7203ac7e0934d0cc6199cae98ed5006e535c42c886910fa117426384ef13de3a2a22cc003000e4d244e280be86e7000c0039349017e06bc4e580030cc6199c43d8003000e4d2405f8af7000e000c9a4934d089a172c43c8d89178a02fc0b183731b8e16dc22c8dbf10b2019c984892f2c82205c76897731e09205e9a48e2f02e2596440b4e2f89fe3b4c75e85330a021d6474993871d8936fe5e280bf02c60dcc22c8067125e36fa2dbc5b70005371e003800326924d3422685cb10f22f1405f81630cc6199c01b885900ce4c2443e892f13de56dc6dfc0032692596474449ef889a000c055800b024a0c34ab689ee9b132f1405f816306e6000c9a480430cc6199c4f7845d00de13bcad3845910b2019c984892f0a5a3ec474496411e0e02acb4992311d6215f46c78eec88b300dc01c803508b239ba5e2cf4f1bfa3baa57bc0d91ede569c04896548b97000c3318909017e000c00393491f7a03acad58163269a198c3338fb7009a172c748803510b2019c984892f13de117403e84c701565a4c29680872cd23ae22e5c003000e16de33186672b6d113600180070cc6199c2db844d0b9656dc74845cb8006001c2db844d017e3e949a4934d0cc6199c22e8909098e13bc7438e8b1d1239f402687e90c7603ac2e595c91cde00dc57b45cb9d0e0134745878b0f2e167c738857d14ea5a6a2dbc78b0df21e6433186e90cca19a410d85b7045a08bc11482231eb63cbc7a281f11bea23acae492608b6f086c33286691f0608ac11082271ece3d5c7a08215255223aa226c5b7017e3e94001800726924d342e58fc11f7a3e0c05f80e3006a000c331866713de1174484807d0106131c7db804d089a4a54495955704c614cc3a782ec95ef019c43fc92f2cb1205e76994c11e0d172e0018007269239a22dbc0bf1f4a000c0039349269a198cad588170b9616dc7bb887f12123eca43fc22f017e038c01a8003009a535c434803510b221f433186690cce27bc22e8083098e02ac94a800b04c604940f88e2e8b6f) (q (ReplayFast.packedGroup 6 0x70498c947b27520474131844d2abe393c8609355160d047e0d8805b023e1ff400880d90f2e1e6411a8021004e047491d828d1e260a0c1c884a51e3e0b3c0d88011023e016c77a82350f2e1e6408e80d9004e48ec3fe828d1e26037c74c82831e1e00841c884591e22070c2e58f2104c6017478b9355271e53ec45f88ad111e51f4b04830d28ee3c921c8c1b100061114722839088b3129411b92691e990a0e01395bf1e4e0a0c66e4391836200443cb86f7004e56fc2ef8f270ffa198c34a428d8f2e1bdc01395bf0bbe3c9c00184450cc619a4a3d84251c8a1a5211ac1b10022070474c80df1e2619a4331947b000611142128e451dea07049c08abe80b700440d88003088a198c332866900b63c8c11a86710382014c02a8e9901be3c4ca3d84251c8a4ccc54242358362016c79180110cc619a4086828d1d32037c789947b04690a360d8805b2dc23c8a11ac0032dae3c9c75f8575088a198c2128e451701016e00881b100b6017406c86630cd208d208fc0110362016c02e80d90cc619a408f828d1e4608d607080ed1d323c4c0e082d928f616b411a428d8022036408f969f018206c400196d71e4e0a340868ebf0aea2e22146c1b10cca19c40e0806f00a6015454c8e992666037c70a8f12823f00440d88003088a198c37486690f0a0e4408f81c11d32037c789947b084a391414680c12de213ac407411f872206c400880d9000611143cb8799004e047491d95bf01823c9c297811f094611647228e15251d047e0018f2510f615bc08f8ddb0afa3c82297c1b1004e56fc79380d92476030400195c12d163c942b78b8888b3198c5de439183623bd400880d90f161be43cc8f2301c203b474c8f131b5a4c649d48f1101823c6c1d988791e3a0dc41a3839119e911360d88f0f1b5a3c440e1805d01b21e643c2830d066604aca3e88ad29f621b419e852f1e390a3677a93810cc6310a0e0c03d0cd2199c60a401183820394146844d08b221ec08f80111ec23b8c0728f650afa06c478980d92b8e039400184451c7e2dea008c459089a21ec08f828d0362036433284250b6e004419e938924723b7479293331e4215f45c940118b6e0a340e080db036203640088dad24723a62008c5b708b21094226887b023e0a340d8805b00be017406c80030c2248e47928f1126663c8421a857d08da59bc48a80112bf518462db828d0362036491c8edc8b6f1164212844d10f6047c14681b101b2393c9c486110b6e22f478b45b79c9e4e24212887b023e21fcac686630cca34946938d110b6e3ce245ec6651e4a3ca499987e91a4d21fe75688ea8c23393c9c493550c2249da43dc78b0f2e21fc2cf46119c9e4e24212808102de5644475811f10f622f400187990cc61e147778ef31d763b7c772861111ad22f645e88db12c63d5c1a28f8292c7198c6e986110272308246dc0030cc64be42b98e291db253fc3378e0c917b3ddc1a28f5290f7000c331866511b64be445e948710f63f0246dc7990f0a0cdc33186651a0a341c65785b72acd22f600185731c5253fc6884459889a0a340e080e501b6039c0d880d900061e643c28f231dda3ac47b18fb91b5a3d4491c8f731c9e0d140df816f1da623ac19b85731e7a0c4c657444d88b2070407381b1089a3c8a43dc66f1a451136146844c88b30364146936708b111360bb844c8c23000c222866f1cc255541a28ede88b3128c0e080e501b606c406c8003088a198c3328e991e26013c2e584251b5a3c44999845925ee01047228a8288b33ca476e86651e2e393c1a287e51a4d0a360e0828d0c92039c0d8864b1e450a360e080e70362000c222878b0de21bdc3cb86630dd21e14146859f0c26184405384591c3e13dc7918fbd0c8e203c3b388bc851b07040d8828d10f6258c4e288db0c9a3b724e2c64d1e49258e00184450dee1ba432284fa91b718ac07280db0362016c02f80030cc619943268e991e263c842128dad086a15f4999846d1afa382c487844b128e16ca43dc28d0382039c0d88003088a1bdc37484f71e463bb47d88fb90afa191c7dc80031f7613542b78d6c851b070406d80e70cca199c08f847d0a3a3ac20e0ce7103823a1c146887a917b35d4729428d836239d406c8003088a1bdc37489c70c8e193474584fb1d1a3a24266856f01c239b4af48c09051a39ca43fc4972b2121ee0e08e870cca199c43f811f10f611f243fc1c11d0e271c0d88e750cca199c4b184772b2221ee28e8e8901c239b2146c0d9034606847418e6d0b96147474480d501da0ac473d41c1851a000c21a8e71036239d402d8445038239b443d8e8901da39ec6d68e79117a21fc31586470c963a349708e8b099a15f42ce48bd9cde39c400184450f321e140ba817711d639f472792e11cee0cdc18995c490ff06c42268e7490f706c473a864d037507061468e71036239d406c80e101be3a2473d864d10f607042128e911cde1e643c2808102ea05dcac888eb1cfa0cdc7458ccf1ced21ee0708e8901be39ec0d88e750c9a15f49168e8a851b39c40d88e75051a15f4745864b036239d40b7844d81b206fa146c003086a0a3474481b11cea05bc02d80d90006103c746969126ae3a2a207c16f2c050a360d88e7502de0364b4441b180be000c07180dd051a103cad38e6d084a36b47488e790b963a1c21a868b036239c4b708e730212) (ReplayFast.packedGroup 6 0x5c12e96ba8a5f070c297451f8a3e146438043a787aa0f5c1d3833783560cda43ac58d27e5166e0b58117297e051c0a6859b2a191b060018e83099e3e7a2aac6c12695026e28680d501a215542a7809b0e825afa3c1c0171b311a561339605001a077a346c195027919ee5e7846996c617b45d243c7878e0f2456640c990ea241c064800f08d1083611d879d063e531c33d86d12c321cec1064687806a039c42d4685891200ec075816110b1196601a80db109d172e34689730a0516d607196408a2f122424891fc889b05cc2264297852e0a548da439fa0ee41bc149908e837f1ec41df82490b96334c20985ae837309241dd980680ef06ac1e5833280eb06ac180833880e7056409e4043802e0144994403f8682368a00ec7ab0bd649f4565401b8076133c24493ae802f005c01f80771429005e00d801d1072005c03a807300864f4c00e87ed1516196c385883f1762183c30a8a0914f61964528407580ea284403bc839003901d600d8075003a20e441f82cd079201cc5d88a090c2a183c52889a314f5006e00e8839003628ea03ac01b07ce0f74502407390f201ca00dc879003601ce550801c8037006c03989ad0f06005a039c01705fa1f5c1cf401d803a27da00bc0170037007400d8b651535006e00e883d003501c637f84f68083067c0d390e08037210c54e4017802e288400e80171072288a00bc01d10f2005c55240198fae0ff49984017802e20e44f8401780ea01cc1c6801d007e01c400c801b0082010c03b8a19153a0dfc00b8a8f0e2e220c3428a6b0d0e084c54b86a70f021e2447e869506da05243098a0d150206fc2e38e29036645b200bc01d153a0dfc03a8073071a00fc50c8017147a35bc47982f30fe6145c0dc8a788a2f00743e185890ab629aa0dcc01d0c2621145404017803a00fc50c85b514261c7439e807300e2005c00d807500ee5c241088a3523222a5c33287d32a46496c28b925d14a6184c0dc8a0d26ba19ca2dac03f0082098c16681db2352464a00ec01d0b6a21144f8488f908e38ca2dacbff14fd0a76125829c866333ec5d84319a2de10c48e042618f6250c20fec9e125065fa200ec5b513ca00fc039807100ea01dc00e81fc807b1ebc18c401d93e200fc0388075003a0bac44789d300ea01cc01f801d23520f441c68879008601dc4fe89d71392184c225837f0b8632c44ed401d93ae1e8c00e82d113da223c43c89fd13a6183c18c89de803b00f42fe801d04c21c64198873d0c8a1db2198c879149a112c5364261908629942258a44803b00f42fc85fd0fea21e401f801700360074001884311ae0f44198880d079a09844fe89ed0e7a335cbd548d7808601cc0388075071a46ec21781b722c100f60398071008601d403b88d70e32223c40781ab071a00f48dd837f099100f601e837f143a112c50f403d807a40148df84d513a5235e42189ec917b18543098474863317a418c46118e1e1842447c5fd26b1220e38b80410086370243fc0491c4121e641689f0807f00fc4f8486d90622f223ddc04927151e0e17e839e8e3f20cc5d8403f905a00fa2c4c65b261d0cc62c483308ce3448465f90e487330e642e64581a30e5ebc855403f93fa19c401f8019002e063201fc671007e28dc2c08a5d108a299a2c0d44114560bd453387c500e6006403b86130296170c52a8a0707da04e43078a590abe05fc86c8d210fce5d8a01fd4410b0200fc51d8a331762184c53b8a090fa21c7c54e87ab17c6183c53d471f8b6a183c5458a7b0f5e24f201fc581288201cc01f804300ee029430985c3139e0d645168a030b4a20e438f8a350c1e28bc0bf93a72296429451485750bfa454a2c0c07300ee18ac2e3884528821d2c51d8a330b02187453b8783107e2a722c0c62b288201cc038803f0032005c021858114ee18640a381bf01a2282453d81b302fe4184894857321451606a208a330b024d1c508934519f516062d1944114661f442ad88f3127e160409c8a088f0716d454587af0cb60bd43f9855b0fa2168c49c97b3148e284425991c68e3f1a541ac8a390b6a28f234aca310b6a28d2338c9fd28b227f433883ff04b21d2c039807100ea01dc9759235058e01c400c801727c2186c06846718e96516a308c65b130a230c9b545cba2e20efc5d545b78896261a2dac7b50e3d16260d582fb0b1116b6029804f0dfe1bcc16344118356130c9e982ed0e2e1b0c208452faa1e220cb03445980f601fcac9923a889b51dc0d5810e872301fc041937d025e06ac2da428d986e2dfa141c2712789016e02d8b45051a20fc5a7405b969a20b45a882cf0c1e184c39e8b4316820e4459f8b4703561e143c193b90f762cec02d8719050648521c8c7b510722d3a146cb4d051a0b3e4218b4a851b2d34146882d16a10a3659f8b4d046a029402d8719102a1ed45a387850f06183c39e8b431c462cec141ce390f6e334211ac8451699016e5a6805b023f21145a2405b969a2cfc3da8b470bf217f45a18e231675004602d8011036206ec76e40118362016c76e80110006111437b86e90c9a3bb40708e952c56191c279405b80b608d4326811e846b016c008823501b2000c22286f70f2e1ba427994712c5652dc06085df056a3eec0708eb6846b016c323811f8376016e00881b10f2e1e64331866900b6047c79180e101da3a6478980911b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13da1b9c50127061bb41b947cb83560c943ce467f8cfe117a05bc279016d1e4e0e492748b2b16543c9471f8c5620bc412446f8afa159ca75846e880708cc10843eb8fb2167a1cbd47516120eec5664323a1a244840cd904e86030c040d28199034640d2180c671032e065481d400d852a0032177c57509aa2d52002c48900090aae1e8830107d60bec177878906464edc1558b33159e2c9459487190492203c1dd85f9072e390459642ab86461e2417d8301276e0fac17e87990f1e0bbc3ca871f0e32204440783b70bc217e43e591a50e7a184c30a864508061d9c3b682a70d4e0aac38088ff142a09241cb88f511ee25d44ad881910362e0c5798b7a90370d6497e8ba490332dd41ac8b688f9748645718b63170e2e94bf28ac48e3f0c8c3c48301276e2b845c28b61268e23dc972895b137e1c7c5e6860f13222e8a38fc3eb0f961c7c5d1860d10362dca38fc789276e26445b0432398ce0bec1918b2f07ef211459a432385f60c041fb83230e321e2440785e10e3e0d644228b7e8e3f2b8c5d88249268e23cc47b893f12b61c7c5ba8819174a18645c38b9727fe2b1240cc4af25b62b1238fc61b0c3a2e945cb8ac50abe49121fbc30105f620641fb92190e3d0fde4198b2e86472ce490c8bd086030bf4180831d846a2d12180c2fd19622d441808b4b10862d32180c2fd07ee2d3c3078b430f124edc59d89d106020bec3c791a50e7a184c38c8bd70c86191c322814f0806204459f87670eda0b7416f8323063a00f40bd8411168d32c617e8aeb905a2d321fbc2fd10722d320f7c1ff08ce07ba1f7c84117090fae17d83f707d60fbc1f983ed16710fbe56483ef155d0fae17d83f707d60f643c78cae87d70fac1f883ed15d50fae55583eb155d0fde1ec82fb05fa1e3c5588b2307ea0fdc5778b51195f1d2c4104ca78abe4e6495c4a298fa64692473ca2925391e0e1e79214854705d407f878283df031439c83510546239c3718ca68397072c0f74c978dee1bc42904c59804e033a621c67d2d92583a61dc0f12bda1474b9c4c3789de52da615c0fb093a591a157c0f5009e05e43c1426d83920abc02984a10cfa499c1368a292c3d30862be81052d0930561ef92db02fe5eda50aca1515b1302e825911d03364332604c1db26d64d0c6404bff8f5e1ecc58b41d183a208525f4c13726c606540cd905897c7123c2dd4bb581e602125d5c05100a60d9a5afc053046e021257cc7af0f66338a493c0c5124d25ae130896b130d2bde57b875b0eae454257bd1310eaa44d2565c4670a0d2a96083810521a12a868c1866f22f11aee337848d0d752a7615b850d0e012a6e2b08a10953306ec8904a9782720d324d5c2f5135605fc54249af83fe1ccc1fa824b05ea4de44d74a9581ae0354014807b04212a3e2af88969517149c7324a859a42238a197c2f307720e5a087c32f035601fc11d810f06692a0e1f282f10fe2157c09c899711c6518a0dfc2f3037d2a063c48d5e94ff02049ed4a7baf8a2a522c4c2f30b1129e6a4c8ce10f6637ba53bc4a10876116a536c7190e7a1d9a535c0952d19039601a80e5258d222e07895e88b5b1d6c076853287f705642dc932500e50e6e1248d1d11ea0e6a0c5c25928ce0fec2d6818a90e70bec199433b806e056c074884e801b087c4458873018e002c006833a94cf2fa4532c82d10d9298e06d97bf1319297611c83328a27125c28996c28d2f1a5c91b4a59896a110a05cc0b90176009ca2740938126063252ac6a715e9248e18d935b04d5140e3e684670e6212bc2af89230a05005e00b8cb492e3005c4b84a53802e34c22b1c0170ac5294600b97f2949b005cb8f4a47802e298a522c017262128f600b93029477005cb654a39802e4bda51bc017244d06f600b81bc946b005ca124a33802e4dc2518c017236d28be00b92a0945b005c983499b802e266a515c01725dd12ee00b84ba9453005c9524a23802e4a7a510c01724a9287e00b9258943b005c9234033802e00ca042c017010928660ac8fa6942b2b5456f8adb12ee2aa20f8c71703e1102639e8408942702842624a118fee302a3c9c7970f1a1e4c3c38c6e941b577c4084391802e128c973413b82ae04ea0f4c08309d2582c0f4845e83d70e4403f8083025e4df401781eb08b5250e3988942800f01340034695844a1a52504c82718b1268e1f889a2940f00e496b47c58e1a5f2a26cc6d909b10d363e2834c940b178c72348998f562262501d5bd000521e604f887893fb148c77449f7905a2ed24f8c0f1247123fe37988fe93df1e94a0947b98f5e1ee24bbc73112ed25ce1df897293db1c34bac400982a600224f2c0f52ce10dce240837280ef0bf403b498d81b626324f0c1ab27b1277e0d593ca93b706aca8f433383560cca19cc1ab06710cd60d5833493af06aca6349d3835648724e7c4871f55272638d8cd0938b1fc4960468f8f9e1a3a4d6c7ed1a3d1fbe3f78c3a930b06ac64b49738f622be217cc71705f11d463f8875090cf00ecb0d41259aea000a00dc017094e0904983400f832e219a004c10502490016267800910d202ac002800f0035258e0d596008b6b09e4b6e400781d6001a25ec4cf0b69082e2af85831c1e24944a0418b802e062c37984bd041524e60cb904491fb20a45d848db833e069c87548d78aea04140a9950691072644a9691c290f3) (ReplayFast.packedGroup 6 0x17649eb4309861200ca0f7c3f503dd288e214915c8dcb2b1455b8aaf06b22ac2137ccb30b7a190c324864b0c2a09bc3fb874f0dca207c6e38753276e4854703872527561e1494087b7289a2a8c5118bb7085e0c62372c5bd0c2a32cca5386430c92192c1378dc71bb61b94aff816d27e658943eb849f18cd1b963a792eb1ba6371c1808d8b276e485470393ab0f021e241db92810dca20841b586f50e960ed46df8aab1a0e2a8a659c26f0b7a192432184f1093e1d4c568c4f10e4a4eac27c84b508b50f268f28ad107922d3a633d75510412fbe25b93ec97d31ca413a870097671e143cc879714612cbe9c08eda9433347c597819714312cbe82a81952081283e11091ae873f0e7c86b9055034e450a1cfca0f073e4102507c1a50342443a505ca0b106a283a3adc4290846456a137c26f0e9e16f432486430ea648ac40a87271b8e376ca2682ed0eb52bde40f870094ff41dc87f81a12265226615892bc8ea7210c41e8bce84df168413781730ea616f46e38ddb0b86183c30a864b0c864ed45ed874f26fa04bc01392d30a0624e415a83d105d91d4e13781732ca2223c321875327561d3c2e2875a8ea709bc0b996510e9e171444786431c96183c15a42ef8c6a59e2137c26f0c86223a137c74f0ea616f46e38ddb0c2a226413792bd26da1d2c8e382ec84df1d3c2e285bd0c961d4c6e38ddb1b8222649d5944d0b42183c30a97cd1c822fbc53f826f196219c41778e471ff232fc0cb8fcc913316f430a860f1bb6371c3a9874f0fee370415a8d8b14fe4af49b682b10e9620843c58899055129fe2de864b0c2a183c6ed8dc717de24e4137d5ff26de09ba44cc27f05d91d4e3a785c5076e16f430786150c961d4c6e3874f0b8a4eaca26875b9c961d3c2e28dc7289a2bdc2de864b154618543078ddb0b4238bc0cb88992bfe4fcca208c590eb6394244ccaa314fe2cbc5d980d505725d723adc75b19651d4e6ed8dc70e9e0ad472584a718ce05b444c875297672bdc2818bb7032a2fa43ad910094ff2ecc55145c58946192453f85c48a072ad47058abb1572140c5604bb39a3a1d5c6be4841907a2f3c4208bb29c9739347254671a0c219c40cb81952079391e2ba84cd16a9390655d8ab715664e9c55f4b2f9816394c7208e47165d38be55d8ab70bd22aca6e0c27d2ead32ce57b819719651d4e15a8752913337043ad8e2f23151d4e70591cb15762adc5638ab50ea62262726c75b1c9909be3fb82ed05d609fc13794410e96028c9f988a30e012fa65f48af69ca71d6c6054e51a0ea1d5c84b4e4d8eaa4732725d1cb0eae4812723c197032a1d6c8204e418eb6347a605cc0b1c82065c0ca90369c83416c0d090e09b8343fc8b291329a3f43ac83281a1224d2fa60ca911a927337045f4893926c50e7e0d1908a852f0a5c1cf8d1f239127f6aa889fd0eae3d8a1d8c3b107a938fe20e842f23712a8e8c68aa29c6743bc0d390689c5f453c0ca91189afb35f48a48195222938868be90eb0346449a006c157001901c637780708e4313c401584b90e41387e25c80a283a348dc0e883369c2b2b1c706c8391589382e55a8527156537be37486f709e513ee37486f709f50f1e1e38ae5078a2c7a692c6f91d3d347e14c919e99cf1764302411b8fee046a511cce71a4a4ef451148a38f321e5c4514a3b94760cd265dc10b197500361a2800c8a2f145c68f96789b8f020c6e34ddb80fa01e42e14dd3894e1b3c6e3c07f0b8537065f490da9b7f1d1ca3485c29b3309fc9a84d9384822ed26c7cbcf169a0f0458e4d8b907a2b1a6c4d0ef2302068c8954d7d8332067486e4297852e0e7a4e3c9c7192d35d637486f9051d09c613882810e0135b6ac389db2ed534c65e783bd16991ac635886af1b252ede3a78bb69a4b4ed421e4bb7976e5582555caab15622b0414e8aae8d37126423d443d8fee5d74673843d0d35348e04e80d685831d2c1604d2187fa51ba1cdc17f07350a1688191cf068e4682139c28504e5347e246848723f51c8e7ba97671c9911d639181cd08e9347668e8199032a43ea68ed12f033a4332683c4190856478261fd06b1a0e43c2372c6e518821abc61f4d07834e460a670cce1044e08bc8ce4d0586820d1c8d3432386820d1c8ab430186460c02372c6b10dc9288e3778e50914704745114671a0a2066c86941ad85a206b228bc0eb036a228c452885d000e145a180c671060241240d390ca99c70cfc86f44758cd21e7221ec43d08e933868cb822923d92a86550915499bb014c119808499b3157c6c54cb5910a25445f14cb1996a32c2669d0d9033a4512668c48908a12ed60278bb4999f3f6c3aa8fde997f40043aa9002996b32d40cb8195205532d684d81a1205d0c8e1808323033e06748194cb3a0ea1d5483c48dba0ca236c8be4aa7809e03bc0424aa3a2c61d548b34a9f847208fc19b432d893a0cb237dc6fb153e20a455348e991d22572196c0fb06591bee413883515451bae37586fb09f1109e213915c996340b4851819b2131319e3678bfd01092d1602a849501092cbe82a8a198336435a4dfc049143123fe47f9091033a411a47fc19b033e4452196c32d2d2d23f6213843122ed20be33486e90f32508c19b46ad810e1ab22abc0fb0aad209643e8684903716640a7471f8e9e209438f88fc90331c6c95d43738af60dca376c6e90dee)) (q (ReplayFast.packedGroup 6 0x390a4ccccfb133116e63f385b88aab13a4b2442859a0a0a1488583452355084610885550431283e1178a0e99c703e46714d05850a0d0419f90f299c70a0cbad4cd78d3244fa270d37d026601e4b31443989c210e2662cd051b164422535c0fb14d528aea7984f914560ed25d5d09f215e0d1c85b43a98ff60ea2143c275050e1c0252fd0c9240e15cc9004a5b80063b5c7858cc51f7d217e5d880a514b6297c42f49b999c6438a476cd2b1bed217e247885e89c7123c2dc428381f20a0c27147cf83b61c3c135434b8f9e0d2a3cdc06911d90d2e399834a8d4701b4035838d17550f8e3cd855908ce1f3449f92930d450ba629d87190e7e335c1748766869707fc1f182f106ea0d2a4bac8311b4902f63f88731017920ae3e483e128d620ac4dc47238e465da2283c8391a9102f6233865d0abe4bcc2838ee512b202f412289751da20b1a707c2991c1d38163f982f30f665252625c9ad11e92bce2af87c308ce4bcc653895912ea1f8c57946a398961a8a4ccce051761174e4cc85d290130f3c4044ee5895e4a2495c4ee3ae8e0dc2415c55b1055172e23385ca93331fcc4cc4edf8fc61f948ee4ed183f21a8a75dd52511ed39ee04b84f2996f096465b483b90761db2721cbb11086390a415c7b3105537e63a082db2e51353625b95e6801b037c0064c7988ce329a3b1d4830e321c9c17342a79b321d8c15382e48b5720fc2d54c6f8356307463746ed8006111437645f187ce0f7c1f28c788b5735342d585f09a9b35346fc4e219d763882669ccd3211e444c0d0914699a739ec82c81a320891b16669912922fe068c87641a7834e1b1488881a121191b160d181a520851b0e36286c301093af675e905c9cf339e4768917e9db712749e14ed19cf244a40d29066834f415c8a281a721b13b1628687630ebe5ad23a2ca210e893b0e0cf81a522553b062508b5e84f30bec19a40b7816e09e401496f69d7b447c0d2916a9d773aec0cc8195221d3aee8a1819d21ad04ee1a0813a99a7501c6694e799cf245140cb908c9cf306640cf90568dbb043401942f785ee1b72719ce791c66600a75ac07f28c90bde17b856f0ae242fa756d1170336424a2d1c5a3172d3aae5c385a716f53a6607d96f1278a0dba1b3ccdd06cd0f0e5a58bcb07862b8274bce991d2d3aa658d8bcb07822d2a74fc0fb296d33c66788c5c983b06aca8e4393983a0e4c6174e939d262f3a74ec63d1f7d20ae17983b92f9d16263f985888c7f20ac31f4e9b8a8e15040424d918102364235dc2290d7520ae31986370c5e462238fc71f10553a66317863722e53a5e8fb863d22e90e9639f8537074a23ba74ac89926721db22f2cb630bca2e922f1cb870bc62e92749c82d17a5390e4168e4290771cec738883a9d13000c26a84cd1d113a2e37886e908ca1d9a04dc0f5013530f641c8c3c9d0f1cf4b944e83907e21146284e7b834a069c86d42578e82095c3b44e77a19e41340cd911e9b1339dc6c44e799cf206740cd908e9cf3444c0cf90449cef39dc0ce8195228d39de86d8199222539d60b9849f0b8d39c625384a30edd0c9624f832494a7000c24684811f6d1486010801f009e01440c78b2f13810e96b5a852086170c2c1d28a529cdb0b7416f80849cd30b8417180849ccb302c216843126a53976179875a9cab0f746c049af818a26ba63bc02918ed224e00184452b723ca47de8e911e1a224c7794e53866e0f5a297ce7d1ce639bc73b852f1cf1394667d828c85534db415442a7854e0acc3804e4da4362632725c48310d535c65d880a51ae139065bc882d16e938fe2188e3e9c1710d4240846c9c0f243c2364dd39ba6418c87481a12249374e6e99053033643526e9c197032a40fa3adc17f0eb5372630b86008d1b04243464d538a2a354a2b0c561242d36fe65984f0800b039c00249438fe2250a17fd3eb05fd36763f897da8d1b05543464659808e1962348c7cd0d21349610e94ae98cf03dc6334d218de23492621c7d71a411a0e38c8682973b08f462144b5843a5b9a229c4b508a525b606e896c8ac700b42b1467389fe19ca2e5c7310b951046120841080832e740209037033a416a5f4c09517d132961ef8ca49b2f20b45714d5381ea354a6c5c341067e43da666c63519992fa65f4923a99674eac24f8ad12f991ac63588cb29afb529cae8962b263212cc3a64d1faf36134426a91e2857f1b9c37782be9a3b056c0934d0781ba038c7e542ffaa32086417f8332861f430c85e830f2159105626684d11ffe402420a9014997f03d49d24cb39b3a365a633d59b2a09140e5b48b770bd62db2213c4270a05194632894d8987f00ac22d4aa3885a10bc8b34a23953a4a1247fc84315891d6e2ae83988b8b37242578e268a071d6c8ae429fa67e0a7a192c4a309e10736192823d039909be2e2826f0a06376cb4f45038a06223c307826f03221e0c3a947298e52496c0c848db842a510410945c5911e09bc30792a30c92140c32184f12e9e223c32193ab0ea5140e281826f26ea223a281c88f0c86192c30a860f0e9e17141379703254658bc28183fd07460ffcb7687532756204c36383851b7e288a281c88f04de183cb8186430c9618543a785c52c2616849758aa30ea64eac363850311b62edc47f4aa3a5d64e149c3939300f651043a582592aa5288e5118aa291b730fc3aa88da9557) (ReplayFast.packedGroup 6 0x3b3420e954a85d31bc437495a10ece1b22094c6e90de21db4532400f906a1ba43c28811025237d4060878b0de21be43cc800f07a62a7c19b8f3b28fe208405382e9058e5cbc3a7882d1dc2329454342e9aeee0b9c03e8e8a801f1ba43c28811025237d46f8862b000611144b082e91c7a5f545a38efb085e567473e800f1d4520d63c281290f161e5c3cc879114621ba43c288111bea030441a82e907a520d66d6878b0f322a7c19b972f28e63a2c1b894e685d303cc06086f90f320ed44d3889905d20b9a270c5f90bfa39a40609757025102c632380b0823b1bc437487671d96551444940b1925e02c4ae4811c86733d2478d81b11e6904760589541023a3d2c315878b0de21e643c886630dd2199433487850022339c19c947b106a393c199938914e227f43b3958d26fa1384040826314ae15ec21f95451e7127f6232808126f920d608e80b12a820ce437886e902e220d43b3823f2516280cba84835823a02c4aa0833901f205c4aaf830d0cc619a4a3d8ce700221be43cc83b31e9619943638a7d04c6490416d8f352ba20f0e5978ac7077a2ac219cc6f90f320ecc37886630dd219943b681c10d8e56b44fe82892a8a0f0c7cd40b1823a02c437c8799019a0ecc3318669025251ec19c88352b423b1c47ecb1f10722c7241ac79906721bc437488348253000c37886630dd219943b686c72a8a27f47e08ed90ae62e12058c11d01621e6433186690bb2181c26388fd28f65b7419c812914ce3b1cac68b1c94cf08fc37886e90ece1e64331866928f61e14a44928b14075104533412984c61e6419c80111be23d2c315800300761be433186650cd2119436395a109361d3c9208ec71dd604a479a853312563c3c42e48fd8de21ba43b695450cca198c37886e90eda1b1c47e8f668163047437c87990766228c37887990cc61ba433480b128f60ce458495a1106b1d9c50195451d52363ca3c8835163d2c263cc83391c9e3b1c193cb09161e2c1c1ac8b1c81631bc433186e90cca1db419386c7140602c44fe83c2823b04744974af58f161bc430a889910412a1e0018663181e309c2258c4094df08fca47492f8dda181c30788d3814e17064168827179d0c9e37886630dd219946d2411d823a48940e0827d01f229f4040807f1d160bb20e0c6f10cc61ba4332876d0d8e27f46cf411d8f161bc433186e90cca3bfc08e891f15561db441086c7014e27f49b985c12c5904763788799023a37d413e80f903822bd44b28e528383119404088d3241a5d4208ec4c71be23d2c3158003088a1bc433186e90cca1db436389fd17925634193811d1bfa032c0e0804b150e39847ab41c18cca198c37886e90eda1b1c4fe8a6f000600ec033892f0a66387208ec7970f3204740e08b2f15853bfe37886630dd219946e08da58eda1b1c6d249bf8ade26fa76aced500053b2e765822f04463d12765cf8304423d5a71ec0030cc62c5c587844b161536964fe8eca9aef35dc71e8da492eb209c4ba4ecb8006198c757cb851772112c5b04e9d9d5e36b47a74bbd8442087c7ad4b478f320cdc78e955a88eb2d1c1de8bbc864f000c222878b0f2e1e44331878504760c9c23a4e819f8618c47e04e7396f6557479c4e6f9cde3c943178f269cdf18dc74e4bc58362000c01d8445178a3bd442c929510fa4b8473796151ce502fe0018f1b1f263b2c77f8e810ae602fa76ac56f0aea3b52788c40b0be5395e72b8fc08b3316640a64a6f83623c8c0768f1294af000c01d933b10b25a6c4578f3f1ea65ba47e04a418006198c5208a57089629ba77acef500053c3e2148f0f043a3c427a4cf1b02c63e4a79acf35140e3d22501cf931f36280c7654ce79f52339a769ced31f3a3c92757c04d008e3aba7a5c0030912122c7dc4f3d8ade4c7279dc78b0f22014c6d68dfd176537c6ae98df09e3b000c22292969dc3000c2228fa125f63e7c36092111e39271e2e08ac28d9758ac4e3441f883e03043654ed382ca058c78b4e69817203043034ce79e4a056476e4a718096012477048d38f32198c33488d31ca504a60018eed1f623ee40948ed28d1735d41e444f7ab4a2ec2171c2fd103a0eba12ac191296a49ba0b3c68b14e1028e67385d9155647446fb401782ce005c0288003088a1bdc37c86e905c60b6c734825509ee180c6738f3b01aa028a12ac5412e1a339c12a4f3b8c2e2f6a79bc27d0d952516037806d1289095ea9c82569e5f1cf477b412982525374a744d23927230f228cc73d0e3614649e48d228a33146439f85152d6a1db2796c75d26013c8637781cf04211fe63fc92508ac318942b0862695ef1fec1d58af69a471c0428f8d229e133c240d1819d223d3c268718199219d3b8e89c8195220d39de73b8ee320ba06848714ee3832e065481c436b9dc60daa050c0a10bba063a63fcc7f17ad33fe8b5834522b130f67418c3d176116ae49986190b5633fa77cc4971df13c1e38e873d2eb603ecaba4e858eae3a1267fccff17611afe35f91688bb7176c4074f058fc61f9c8f04f0189d6153277cc4eb2a9d3bde3b794ed0ed93bd6240848b1f653bbe840910b034244f2774c71b2fb93b963b6876f1a9b1cec3664c6598ca3532768c22b044a4652721c8db058d37de31096b70c49362e8e884b325560e9215bc2b70a3d16b649785ac8a6b17f439285349a570e8c1e94d0599f6))) (q (q (ReplayFast.packedGroup 6 0x3ed46e28166808b02bc4a286f10dd21d9c022412580aa01444a28d6b14823ce402986651492290c17085a5290d011608e80af001e000c2228def01460144008894500aa014c022804f0c5600ec19482e9024a3a2426680cb1e463bb475881550336145a174c04f00aa325c0078003088a37bc4a28fbd1d7213347338a3e815f003c20580ae823b003c20540af815e192408e41258cca198c3588d950d52366a08ec2e90de21ba405787670672003c00184451bde04740928fbd099a35dc4ba80a70c2609ba08ec0af05d20ce40078003088a37bc30792d10c16029c6ed8047296e04747448afe85d30ba40574339815e0ca600782e91f863eec37886630dd219943b387230eaa2d92174c6f10cc61ba4332826513b10b8633186651ae5049633186650e46557409285f50bd6360a094c6650cc61b1c00780031f7e3f0cade8ed6815f003c32b88170006198c33280af0a8614ec46986130c1e0ad47da8fbf025257246e283291722112c5ab4129801e000c3328338815f003c32b8817015e184c30781292b920ec2094c00f0cae02bc3c586f110421854307861307f6205c37c83c303224f0495b83b0815f205c05381292b9221ec17086650cc61b1c00795c9015e0ad4174977325a10fee0078657102e3bd4315878b0de2234c309860f0c2a20849eb83c3244a572420e8543056a3c9c7df8f0b1efa3bc46e2819502121f9c1fd441d801e195c40b83b08787003c32b8817000619941e18543056a3ed419c8fbe8787003c32b88170c56198c33286c707625204ac68a5b1daa140c6f08c272aba37644bb8df28763003c33186650d8e551473980af1e723caa19cced70ae60ca2174c00f0cc6199436380af2b1a011a170c00f0006111437b86630dd2199cbc485692a824b44314404798ea2f3a007c2e1008e1e6c00740a380a201544a28d6b14823ce433180a3002d0b863238047801e01ac03780470b8e02c4007428b93ea20dc4f140bf8bb24d82058cd6b128a015402886630cca27744fa89e713d61aac79c4047801e011c2fc8520814708c40928a8c808f003c03786430c8a3a2c00b804f00a21bec3079361165e282a00bcd6b128a015402886630cca29cc5448a930d523ce2007c6e90f0a011c40882e90146528c007828b002e527402380bf134a3b1a051c28b05d2005c007949d008e1e644d28334802f011c374878510220ba414588171d3a028c0078dfb008e107417080b1245237ec40b8e9d0162198c334947b0cca2104ac68bb117862f247c080171eda2c04727877f03fe2cd2170c2e9014656b41458101008e003c17080a302e256b420e828b102e294c0078dfb008e0ba46ba954109d60ce4302871f0c363c02145c0470dd21e14408800f083a1bc437487671331028e02386e90f0a204400782e9008e1e64051833511d63b1c05fcb15163e20dc58e40a385d2011c00780a30516205c20e86f90f3203046f8828d0c12599c26383b31e7602fc3bf868b2452098c1d88f291e4a3c743f18b8687632f14111863d1f81030608080c085c308fc3cc878529125ddca2089328517003c20f40a3808e1ba43c28811001e107437886e90ece2104aa28baf13e63ca2023c00f03760ba46fa800f083a000c01d84450cc619940238a6f014637ec40b8ed31d3a56345d88bbb1c8a06c431e8fc11e7e2edc35d40b19da6000c01d84450cc62104ac68bb1177639140d8863d1f821aec79f40a385d2011c537841d0de21ba43b395452b2a3ca2023c00f008e028c55580b10f161bc441085d90c4a14dc30040c1894628e2058c78b0de2208468240a38146030417480471e6e205c6fa800f083a1be43cc86650cd202c419b83d3076a2674145878b0f2242eca00947317650a2e00186652b1a0a345e18b872aee15cca4340b1801e0ba420e80471e6e028c14580c10f1602c48d280a705b320cc146428b8f161e5c3cc87910f0a0b646a990bb1461028e17480471e6e003c20e8003088a266414580a30006111437c879907ae0ec454f80b1105d0a2e02382e9001e266479b8003088a028c20e82e91bea003c4cc82db1f12011c79b828b05c2098c40b8a531d3a000c01d83c3072205440b681790022228c29786ad10b10f0e6f886090c06131c1e181b1178a4a5429743c38b563c92023c00f083a0ba400186f10dd21d9caa280471e523ef474889f30dda133c5ad404780064ea448f8df52a8a259476c8f291f7a3c347a08eb91f06581c023822710490ce6331866928f60b6c7b682630df21e641d986e90f0a20449659751061a0ce4499878b0de22084ae8835707851076174926301021094132800f24ee272c14643ef977a3d0c1158f4485d3003c0dd92910cc6199436395451ece10c479442d980060a34aa28fc11db215cc1f78b8683834a44363400f8c8a003a094c8270cca198c363800314121c8c72b411d8de21ba43b386ed00063ef474884cf12e9003e321800e816308fc3c587970f321e443c2947f28e628c2007c647016213842fe80c10dd21e14408800f08f257240e08e4f023a0b64a608aab1a425e0208ed5c90382393c9c486e90f0a2044060811d08ca0904040937d079a1b945978af528e6029c652882d0d822d8a007c0b10dd21e1440885fd09c2003c3c586f11556208405381291bea030417483cd14ca1d3c4168ee107c22d32174ce3d05d2) (ReplayFast.packedGroup 6 0xc3e54617800631ba1d2c003074909c600182708c13000c74c460780063072185c003061517de0018adc8beb000c5f445ef800658ca2e0c0032eb516ae00187288b3f000c511459d800636622cdc0031ad9046e001811a84e7000c13945978006239a2c2c003153915a60018a9a84db000c136410f8006043a2b1c0030b35147e001851e8a83000c96e409b8006026a106c003041914de0018a10889b000c22645338006286a297c0030f6d14a600196b48a43000c4c4451780064ad227dc003244513de001924e89c3000c2b144df80061a4a23cc0032efd11de00194c288eb000c8ed446f8006475a232c0032e25111600196c08873000c4ef40958006025218fc003063d10d600196168853000c98f44258006165a20fc0032a191076001950a8817000c4ed436f80060dba204c0032509100e00186d487f7000c2c243ef8006496a14dc0030e010a06001879c842308442fb829b05022e9a14dc003042217dc2f081f50fee0a6c5c4855d0c2a184c5638b7717324bf44ab895d127e4b941f78b4f02fe0f7c44b89a9279e2c0c58f8ae528821d2ca6f8b3709be24f49fb93d30f5e11d21f7c61317322b1c5c48213166e327c5e742a596d62dd455a941b164d0a6e0fa82110bc21854309829b07f61eac1f78839158a2e5c5a682a5288214a21f7c7ab167a2ad41f783bd02fe510436b97b115e10fee55b8b6916f62cfc1ef84af0abe0ef40bf97fb0db21dca14dc6130c2a17843a989c70e7a4ac471c86a705920fec132920f12b22344706826508061f4c97581a907b246b406293bf0535100e1328839172e25dc5e143fb90722e1a1f7cb3d16d62ad449e8b2687872fc461a421387fa47ac18183fd0fae184ca20944725d6439c1b58eb504250ec62338cb8869b10d42364211842207d219cc839172d0ca62338ac085d320b45b142e1891e16ec4a494ca857b24b4b4c42a991da2f22152cb97169a2a3c580428190722e92132c83916e909363be8044846341f4836834520750846307860683eb3a4c2e091ee83831c741268409278d06c67828edf23f104961f2834c814f049405341a9a5662bba0b3d2bd000603cc154413f87ca06a2094ca1911323882092c827189a20a4628411d846e0742066c7bf0f922e5a065c2d1170902c61409756815f355c59f40a798a620f462740a588060842051c2a51e41025e04b8438808f1f4454140458f9a0af2008c48508dd003e2428c208007000c0dd801080070114008800f0006111405740458022192c007840b001e011400886f7008e0ad4968860f2d4a2dbc053864d1daa3a244118d7a808b00440078003088a02947e180a3008a02be3268dee8147192c00840458006004400780451d1a028c267864d1f7501160088c67008a04a2052c00f0006111405880a51bde02ba058c6650cc61b1c0088655094e3a2a057c6650cc61b1c3a7862b0022003c0018fbf0916011474680a51f76133c0738533125624a44809309131e590c76b808b2e0e3c2a052c64d00210116001800f1f7e004437c879918ce2dbc76b92d11e1615cc02283b707662df459f817f156d011600780110de21ba47cb8dc10b15005e703884e80230044035806f002e171c0584011801e000c22280a51bde0114251801729b6000c06580cd1e521234022800f088a02946f784a3015e005c75f85c70aea05e40b68f1700223b74117887e8197032c00b80af0c6e5312065c0cb0c6e02ba065c00f0006111405284fb002e011405784c71bde128c065954103ea03342bd81b11e1a58f42c68ef2819b0114331866504ca0702065c0032802171c842816d1db23bcc46b813e814b005c05780cb0cc6199427b80a30bde02945c340cb815e011400b800f0b7a588ca0090851e52032c7de8d550c2e3c42065c003099a18d46b840af801e3c9c0d88045002e000c22285bd2c4650042bd80af019a02142518def002e1994331800f280242147e184f71f76000c0658aff089614942678b710d963a32066c003001e42147e1848d00761994334815102e605e40b68ed71efa3bc4082822f0f760cf41a282151ea9032e001866316c6112c5dd40af808a2e1c00b800f280242147e180a58cc619946ea40a395fe2d8a022c00f002e199433180451cde13da022c045001e005c7948e810519011600780170006111433186650cce1b1c02284c71bde150440c8425251a4e3423b8e6f1da60fbc5d880a51bce36bc051843510ce119c0d8859d1e49028e7d987e71ee101160078017008a4a342058e6f1762246c0078fbf0fce3df2022c00f002e55a4022811d1235011600b800f2ad235c47a586650cc6199c7938fbf1f7606c40b1811d008a597424d92c30af6498cb0c8f55177a217a022c00f0006005c5d880a51e4e3efc0b18fb5099e3a343c58797008a37442d9859f128e0334487886f1e1658fc7d784ff294e3ada022c017176202940078deb0006198c6f28f27099e3a343d18dc5019a4b446ee842915f5005e05780450c92251402a80510c56003c00186630f0a35ac0b380170a8604945208f39014617d42258bd71521028e010801f0cc6291c53486ab14c1005e0b3800f128a01540298051000611143c586f10146005c27d80cb05c25574118856f290e29ea170ca530022000c01d8fc11de626fc7db41679ad6251402a805300a2003c3328fc31eaa)) (q (ReplayFast.packedGroup 6 0x1b66623835918451b4e2ff85f312711b163e88cd88cc7107c938428382fe157ca0484af12aa2332058c663050602c2360c3cf242a1b02361c1050aea049a14fc3dd053e3952332c7cd0cc91abe97e92830f891aa61dc87f304920b5c308412582fe2a140924421829e0454210409da792027406b4683a76e17f42a18e390f6a2724baa876f0e76597c250802b0d9a01ec91d46758e321fd49db92150bfa38e43da852f13911996233865d0fe6157c25789972c3a54cc4908e0f0da516be2d78b3106b22e022d7c66506b22c1c2d78ace8ccb2c3c2d78ad68b4b0f7c0d98a988ab721dc4c6441b9c7e156c20b841b22b5156e71f94aa819b03345cd87c317a1032607085010191134e7388f2e88f3190c057443383565c72210c97915d20cd21f7c71d07dd0ca6bc08de92ea20cca168c7170d861d9a134c65b0f62011a128d42b27c506e66fc84650a1a4bd20d6cddf1a9e2f241ac8d16803b05fc3d582f30782201c00e89b10dc610ca04ec09d053502be35485fd0bf21fd405781ad0372184c39e8719042609445a18b5915762df45c687f3174a1e941ac85a50f862cb43eb8615288246945b686751d2a19142558739049603145368eb320ce3f3c84a86a7085e134cbd687ea84a306b435480af0bfa108405786a9035a06e430985fd0bc2094455b8ab90dca2b143eb86150f86169401e8ab5157e329c639832884a31aa405781ad0c2617f42f082d104d21574128426984d22dec30a94410abe11e45b442d18d521fd42fe80af035a06e438c82130e7a184c2fc8191167e2d044c88957126a24fc5a685a5193e50641688b23026e06540d0861528821b1474a906685a317842d289ef1ff61914267914c84271cf43328c56837317f42fc821316862e8c5ac8abb0fe61c1c1ef86830c2a51045b686750e5a12ac12582d1281223344788387065e1dec58981b91086156a341c2130bf22d0c5be8b2d06b22e921e1c3c3183d156e1e88c6a842717f4109842195662cec5aa855d08421854a208b5308f3225c33a442196762c941ac8b62842717f42f0821305cf23fc561421385ce1574109825184a25fe4bf2895712ba239444e92e508421854a208675112e2b541e88b0c88430f7c0bf861308f20f445838421162111e61ef817f159e2b64210c2f527ee04e43e88421027d084e5a582131646184c5a0899112ae24fca0d8b4c85cf2e1459f870704d21854a208b690cea0a9644b8779259109a659f83df02fe184c17383d10df1084e30a9441167a2a2c33a41d597f22fac1ac8c0e835b1aa405785fd0bf21b042ad821308f206b40ea867516b22df456d8b13165a091c16683c518120d2c5cf8da71741075635480af035a11e42fc82130bfa1b042ad867503aa2adc5598aa9155a2abc12382cd078a0d2c6048ac11b4e2afa0eac6a9015e184c2fc82130bfa1b042ad85e105ce15740ea8b0b164a2d5c3d993e3008e508447141d58bc21aa42fe85f9015e1b042ad8213035a184c23c867505ce157438c86af0db6091c16683c5181207545988b2b0f6a1b641c28b3506fe1694152916d13763b8a0eac715059a091c1a59315078a25644ab88c711ca09a49f181d517221a0c5c946db959e2b649f188e913211abe566899112b21854468869d16190b9e5aa8b0f16522dec2af93e311d24c520d6c5f9035a2e8c4218ba4835b17e42fe86c108f20b9c109855b0d5e2b0c5598aad155e06b41ba8615156a19141c291bc8d5f17f423c86af16c2210c5b144798bfa17e472c9459101a4a8c30a8a1308f11abe2fc85fd0d82156c10986db0d5e1ba433a82e7070a0a941bf837516690a9616687151eb227144c889570c2a184c49f82a48dd32c6c4218b1c8d5f1b045708ad30dd206a430987d315c6185456f86af14291ba630a8a8b15a91b6e5c283f390862e1a057c6a90bf202bc0f9c6f1175102be35486d703e617f42f083f304c60f4437686db02fe1bdc057942f12ba4b949bf83b90dd102be0bf8b55015e12b49fe937e8def2d9c5c582511ab50fce38c839707e61bb63768ac887e71b6c0bf86f726fe0fcc47b8be50df10e5e1db9443072d1be65aa8ad7095a4ff49e746f796ce2e2cbf28ae68db72bac5a841f38d521b5c2fe85f903e61b6c378c82d17491b6e36d86ed905a2b1236dc6c905d215743608ce5132225644ad932f137a1ba43d98d970b6e1b6c1f4882d0e5e2eec59a8bc305f31ed417c46db85e21b6a374c82d16391b264168b8683e717e42fe86c119ca1c645b38ba917162c8457384ad0fe21c541e286c9101626444ac895b265e231c5e8856d167216dc5df86d928ce2c1412386e903e62f1a374c65d0e6622a236cd2a32e06548217cc7db05f11b5e53286d5979a1b2e4218bd08d932c845738ba924563cc45df46c1879e1b022adc3cd2e32156a360d7190e4e094c2e795dd141a01ec11c8d0a8ab748ac4e98960808b2f0c59a8b87172e2dd439881ff08ce156c02246bb90862e52358c75316ca2f2a356cb9716562dec1ac8b408d53191410845cb980e3144614835917ed16163e685ca87f30fe449342bba6720aec2c2400380061fe215bc003056d1a4e0018af68d17000c7964669800629aa333c0031b1519960018f068a33000c28c43a980060ea2141c0030505198e0018ce2850f000c143463d80061d8a153c003054d18de0018ec48c53) (q (ReplayFast.packedGroup 6 0x7e41a8834f0eea108c57d4445969a211441c86151ab110fe21f844508a61864237861d098e0a3430093ab108a1152237cd67108a356222acd511a7a350c0fe8d5c88a7352422288451a8911163098b40887f008c3098506882301fc04086d10d4109d613a94f286df09d41b743ad851a168c75543a787421b2a1d2cb1d1ade2d321d0c74f14c90e464228b1c870f363432b438381ea167a194c5f917ad0a7e25580c50e72092c3f982cd0e2a1a7414f88cd0ef60e1a191c73d07dd083e353820f15dd046e08d8ef686170554985814086131bd437780f508110bae0b681b6858b1bb401ece15058a23fc561873d0c1e19d455b8abb156600f455f82d18f224eaa162cac505672114146401f803e0c22151c01f05a1070600f81c08183007c060428f803e0a8a145c01f19390a2600f830a84bf007c736425d803e28ea108c01f0b2d079600f876a837b007c43c41b7803e0e4200dc01f0035063600f8f1e8257007c208411d803e294208dc01f148902fe00f8a388163007c51b40a5803e06f2051c01f0985027e00f8a34812b007c5194085803e28ba038c01f145901be00f899a80d3007c25d4055803e49a2029c01f01090116022832319fd01164dc90e48067015401987f70e7a014c2a3854319ca516c38d804507420e8c2cf881d08de0a6c21c84db0b2a5b3469140458066014c2a196b719ca1cf4a2d8bef008a2e3c41f8b9880ab014c2a181ba80a700cc1e5873d28b61c6c3fb876d0ece090402980fd05ca32dc1ff9459088a4bacb5382c527ba0474163405385fa06ac3fb805507f6015401983cb19ca01a439e871b0eda00cc3fb83cb19ca516c0294069803e1cf438d8767094e1db412087f70a5e516cb18806925d6190c3668a2b09e219f4af783a680d31cf438d8767094e1db41ff97810b85015667282fd04220a3431f8055035615a4301405599ca00cc108871b0e7a1db41e5945b0fee014e38d8bef0a820a6c1d4852900a900ce00f82fd03561c6c39e87f70066014c034406d9d5a4612019c01f0e7a0bf40d5871b0fee00cc029c7d50ad214dc51a856509be063a019c01f0e7a38e4477871b0ed21db425287f700a64694975940f136e1e34a7196e10066586422988791bed014e17e81ab0fee014c035c81d050100ce00f84a505fa1c6c19a8333047a599474d86cd27a6296409581e50066182426f825f1c3d014e00f873d1c72516c0de805280d3007c17e93950e7a516c38d80692a125dc41d980a52f020ca437f97510d7a0ccc11c82e51d36514cb32876680d301a400f87f70e7a1c6c52684df0356207408d40698e7a26dca0791a50f1a4bac17e939528b61fdc04f93c72a5e0eb417e871b0cce007c194978108aa5d4423d833508a61b72022c7f70e7a1c6c14d854107de33942bd83a10752146402a87f70a324bac39e857b1c7223bc0dd828d15de16f461e83011cf204dc2d3804480ab0e8412f978101665d040a6830100aa150c61e4055ae8201c4b8782111879014e38d87f70c422fbc47783a5088a150412f8053074202cc975866680a71fdc222825d014631c424d873d0a2e23bc38d80530fa60254333405385fa06ac3fb843f0d7a0ca2028c4672361013e39e829a804b13142144023907230e2010c0c507ea08c200fc6f100a60f640db89f90fea01ac0348055004601b40378025003e27340108727009e48aca2a83d1141a205421389e70f0227d4264879d00a20bc457782eb0d1e47144f54051849e0a2414782b30161013e010801f036e27e4035806d07a20e0a010c0211cc62802010c06d003e01ac1c589f517fa27ac012805307b206dc4fc8069084e48ac17282ed13ce0ffc96686ab13a206ac2d7401f80a627d400f89d107fa02fa00fc38f13ea009402981b713f2008400f8e63140210044e0818d0516515c027402580a6008400f923f004a27d2027c9c300d2013c028806d15de0b941668c0a804b270402981b713f21fd40108025051620b40d58a01103a210c42282ab13c6184c140860f0ad50a2e0358069009e0144036806f09920e341bf8e7680a7014c010801f0de20634027805106022702029c053138102fe4168a0080a706dc4fc806b00d2014c027805100da01bc3788301017e5ab426489f50d460e341bf89cd07ca08c4bf0916a836f1b94035806900aa008400f804f00a22ff44f5828b0c2627744e081b70c2a183c4ea818f08ce374a184c1190612063235ec6bd2eb91e761bd837516391e6e2ae8e048f332cb42f68b2486970b341a545a39c52168a3cbc7b32fa11b164b182808ccb092c332439982fe157c17a83ed0d8a20041cc47918c8e11e239dc73b0ce91e2e4368bd08f0b457c8398197225d1d7e5ee83dd180518f6158863c8cc74f5471687d5083d164e331859327e518a608993d4886b19f453b86288297042c0a596b908690bbe24182ee854f1d7c153477faab21cfcaa7451b8a364ef23b9c32b2a691d8ea75868c8b7f05e49a785be8e630d14397c15529211ca628a809a886b161c21a4723894a2d7a093c4d10a5a5f5c093471fa97a5a52380c50f27791beea5d80312dbd17662ec810d27c11be61218a1c8def1c6427d454b8a9655d2128c7d104a11abe2f486ae812b1c6c259873f11de0254138952e8de301ac03481b68423084432b46e5904e2802371c5710b651b6e60c83591825) (ReplayFast.packedGroup 6 0x5740ab8f911d920e0477340579dfa016402b8e6b0cc2197c0318ec902be041c7c8815903de25ec0ecc1db109105660a98ee702be3e440968e6b0356164a031c12d00c639ac32f865d03b224440ac8ee7197648842bd81ab064211b42128f8a82b3016402b806300c20544330865f0cb605640848f91048e051445688b5109223ec047808b1d4e39fc078962b098e113c7c3849f21fa07ac029424783b225f40f7c12d00c6018432e865b2e163e649b286b5047e33220ecc061115e557c0a2c6610cb60512096c0610cc2197432d833d025a3e440af815902ca3b247738f6906b63d1c10288b9115e48840a2c30d06560762096c33d00b2015c0308e6b0cc2197c32e81451dce054c0ab8ec91ed207bc7a38205117222bc0968efd0212081e42581db811e022c753841d1cfd04b6330865b025a25fc0ed41ef828a3b9c0ab8f6902a63b2473581dd86ba11320edc30d03b307847994145867a016402b80610cc2197c32e81451d4e0764081811302163bf4764808f02ba212c7b488b906b608147a341d9867a018c03081511cd6198432f865d15da13f4936857b0b0e3e2c303846d122a22fc10281da828b018c03081511cd6197c32e80f1028a2bb427e926d0af6161c7c5860708da245445f81d903b73d1c1ad8f6924420574764414580c601840a886610cbe19740178027028a316408580d105223b2427f815d1ed20d6c1af8f470406230448b846b1f16126437c874483b3198432e8203040a0a4419e80cf004e49c20ebcebd0332067c82641c585b2075a0c1c1ef0272119c1264181907a210c5e78843074e07140c081830e0e223c3078ba524562eec0ec8b86838b223c0e287b50302060c38383a70c1e210c5dd8b87174a076622585e919aa5ac20e3c74f0f1507160e28791111d071644781bf876e0604255872d10860e845e8860f101e4eac5d286e70e4e2eec3f88ae30cb60b5c0df8b4d079a2c74a2d8611166a091c26581a90fa62eda0dfc24918aa23d496c803c8307149c0c0c84316e9048e05786568167370439280b3097200ac07c827d278a10a434584f32532116a090c571299500765df801d175102ae0558339173102ae5cb86bb02422e6c5a0818115de02ac5b58123024218545cd418182422e6ca2086ac824721145c74121905a2e5a055c24b07ba02ac5888d6f11ea234449282c50d3a502456c82c91d0e148c2828b8d0c1e2e3c4228b9681570e3c38c83d115b20e5c01e82cd053e268c5ab8ccb171902a63a48516811b194c057401d81562d4459086d5171615743358af9011a196c5e880a915ce00744fb83b90a861cec6fc8bc715de1f041ee8e04803b2d445908bd30e16007416240a997a227fc4fd84c703b61c3c05497a4815747c45e886d5011a27dc5908bd106fe19ac3c186750e762b9c34187411936076c0fb978125961d748cc40a9837e0a8412483b905e6157432d87f105a60b54054896b04c2112422388df11b2048446385531156048c3e79347073a11e421f818110d222ec0c1884c81530b5416981bf0e1e104c1be951b024223d422496aa803b17ac00e408d971602345a88b670bd2112c256855d015607143d88253038e25644ab895b265e24d44da8c810af20c543d480a917a5071e4c88b6681530f3c393975e811b2d9c1038931123211140e3866f038a0764336803905e602ac13187b1095a2e2c2ae85e928661ee40ee857709ae039c18a849313fe216498495cb01520234b7e42079716254c5b341c796ce36845c54183840e2182055c445038a1ec432d87f108aa2e2c2ae8461149e292c6308d370e1e076c17983bf049211bc0c1936b1c6a09ac1168121087e02ac0918869063625cc45d88df11b206049978553115619dca8d8447109a21841a48293040d060e1df82f303b615743d888c511ba162418b87e11b55048612483bf05e6076c387855d0f6221744278869116e11e4090849b04d62314461890d11ba16242a98317073a546c0c183430542081c33b81c7088e2122103c689040d126e21f80aa88f309241df82f303b61c3c3d889731246060c055446f8d6636aa21fc3bf011612c421f4461971607147988ae688ab07143d88b8b16ce2b9c0ed85b713da25bc0be88c911c20f14971949f15de519c59c44459716220c5b341c5997a071422241dd8aba17a422587b902be15da0e2c62b0e1a331c2f4844b095a2894513899111064e9c6d0895912ae08a4249891d126a135ca1987b901ce057c42c8067115e26040e287512656367471186b8838b071426c81dc888b337c6638a05197910fe2ae824905e625cc1ce88f511ee4cbc4ad89870aea17421a5cae3166a0d2c5e143f38f3a2cd43ce837f160d0e0e3ef86c917160fcc5be8383087e0b441e7843f088a330c6f68c630cb61c3c61284551a1209a43098dd688ab3094a208615191e27146d84445ae12184c2224453af025d02222c2c5161e2e04594826916f50e0e1c1843f96fe21145c3438387e62e141a7c79115790b3e3d287a70f46330208fc4b324be0a6a011cb4d0046047c1a788450c1e356208fcb4d059e047a1a8c7190c7a0e0c3b642cf859e11e432382cf969a016c5eb82ce80471ff41a7860f00450d3e5a78839088a10fc2bd94410e9633cc6b38d511a7a1f442f6855f2572255c472893f180a04e42c1846116ba1f4c97586a507b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd346f180dc80373c6403189791d92001c7c3865d02163e44245857301ba240c47d890f110a585468e8efd02064adc40d857b069a3e2a003c06300863e3402680071e3218ec43a8f90800f001c77e806312f23b2400d8f5d1cd605a471693d5005e00b401380df1f3201d40b08f6904ba22c4b6f888102b9037e0318e2d0af605a400d8f5d00863e3432f865d0cb608b424887590d6a25ec487846d0b323e2a026c06312f2010c7c6801b1eba197432d80df02d238b49ea804d125a22c40b08f99045a12443ac86b482c3009c016802f1d9239ac03a8f6904ba08ac0ad96df1e65013603180df27aa009c016802f1c5a05a40038efd12f23b247358881009a3e6403a8f6904ba5b7c0aed6071e6501d62b2838900ea0c7c3ec9664809b253403180df1c5a15ec4bc8ec9006e006c7ae80431f1a03b402b822d009a3e443f184e281bf006c7ae804b88623c62003c06312f23b2401b801b1eba010c7c680ed00ae18a49d195f1256e3c647b48f910af618ec115848f02ba253c4a688b312be001c963815b02a63e2c0258f331f323d1c0e496608087010c7c880df1e32195424e93e91479037e00d807188623d72030c08b1cfd010e24e801b1eba037c78c804300e205ac03040178cbe1974242801680e33c64031805325da03d477e80711d4d052e21b851109ce598434c81cf0a120a6a030c42b1ed1010e10d807f00f6037c78c849d00363d7403186610cbe4bb40a3814d12f23bf40138103022a15ec7648043006e3da40f28a211f323d1c249804b00c20cec753808f1091037e24e801b1eba018c02b86610cbe05a451e862901fe086c77e8e2d27aa25e42bd802702060454764803700863da40f28a211f323d1c249804b00c23a9c06f808f2535018633089e5139e3e2a021cec9004e086c32e865b00863e6411e87231e663d1c1898cdb05220a540678ea680873b24013857b1dfa1274735865f0cba124c0a9897b12fa243c43e88af08da52140ad8f8b1f2a3ccc27084e50cfd006e031801b093a010c7b481611e3205a451e80b1043608e47cc8f3300c23e440a9897d115e056c0a5406180c601849f941618036010c0a2c1451ed10186080816d05d602c466e821b04723e647a380611e65010e11f804282bb168402b80130dc602bc7ca4145835e0512051c7e909260af40a9401b81463da400d8145885e3c62038c1970589006e0518f6900c605747c8849f003601c40a28f99141e08e47a38f3327e6018601c865d0cb6018402683791229057607e816901463da47c680570cc21974247815d19ba014c7a3821b048208e40258f991e66054c01c897b1302257c03388b70d0e03841018e7f1d4e0a44ae7415d891e05a4031865f0cba128424a8f991f16054cb26897a829725e4764410b80c621d2051c16b00c64ba473581ab0ac5018e02b80631f22052c7a3815d02d60d5c7c281611f0e042c10d8223043e3e647ae80a3016203f407980f91f1a3c647538e7f0c76067c14c8a628217042c764803702c23e1c0ae816b02963d1c02580631f220cf402b86610cbe197410288c1116e22fc48b8163047607bc7ae80431f1a123ca7b885b1cfe03640708b451d4e54047c54043893a040402141ef82ba058c11d833d0cc219740a58f47040a22dc0858ec9006e05847c383571f0a012c0318f9100ae5bcc7c6849d147a106478c4163867a198432e814b1e8e081445c88af02c23e1c0ae816b00c63e4432d8f33096a098c0b1848f09263e347cc80b104863d7419682671cfd059645793090cb61554b248e7f098e1a520b1c33d0cc219740a58f47040a196c0ae810b1182260445f8ec9006e05847c3816b0096018c7c8805710b603640f28f990fc61ada085c15d02963d1c19e86610cba196c085922129de0c34799821d296505860b095c91d9105860318f91091605741ab8f8502963d1c19e80570cc219742b980dd121623ec45f8885040a082410f829105323d7475380f3274a52e477e415d82963d1c0318f91067a198432e8f690442081445c89052b923b240ae8f8702bf122c06e415d867a3da40a58f470442198432e82051172018c7c888c11302054c7cc95c91d9209e4457815b0df63cca0adc6610cb60c4c0f04159894221cc21a823d0cfa59aa0a9c65d0cb61fa411784930d6d037632f865b0ae61142031c16d01ba054c7a3835b1ed2018c11785872ca23e620a9c0dd1cd6088410e822302a63da47998f990fba161c2c88353094e08320a9c2210446041e7b496531f310376ae48ec9006e05b419e80570cc219740a58f470096081445b81531e3216340838ea701ba534442741078b1a0cf4330865d02963d1c10288b90096572476480370cbe4d7c77e81071096022c73f8e6b0839055625194c882a7163419e86610cba052c7a382051172012cae48ec9006e39ac32f840d1dfa041c103414b86b60d8c7b484171f0905161198070809b16447c5804d00ae01842439682825b03ac0748f8d1eba08cc0db40639cd6088411782271e8e3e64799836106ca1b12030c65f0cba15ec2c88f8b090e11b202cc21f04463d7400d8f9880af198432e806100ae3c640ad816102aa3b247b48ee700b20cf41ad92211e8e52c40a2405980ae3c640aa8ee702b63b240b08f6902c63e440a88e6b0295015e09680570c523b9c0a997071d91015e02b8f6902ca) (ReplayFast.packedGroup 6 0x122c22784c708a215bc7ca801b1e3200340038ee729823bf4084803b0092015c3308513092e3be4753854f1cfe341c0478101109621247ae887110b2219410082cb1319012e004800b1f22057c764865f0cb6122c228856f1f2a006c78c800d000e3b9ca608efd02121974008c4ff0022143c7c5401b8ca6544a005c01b1f1a128c0058f1902ee018a005c01b1f1a001c773800b1d920414004865f0cb60034025862b0c9e3e542ba96d900be1142006c007001a3b9a025c01b1f1a00fe251842f27423da200dc65f0cb60024244844f099e39fc0058ec919a215d47ca801b0ca23c6200dc65f0cb60024244844f099e39fc0058ec90076131c0038ee7020a012402b86610cbe58ac753819b003602d4043884b114221c44b6401b81f201c2005c0090076015c735865f0cb605cc0058f99091a113c263801b1e3200fc7b4804b1f1a133c0758e7f025e51dc22680b9005a009c186832b04c602d46ed8f33140e01ec3ee87d9042a3d1a025c0071dce012402b865d0cb603047ae822d01d2019c4c087570d6900fe0058f99045e006c78c865b0cbe0024246844f098e05cc01d80071dce012433095ef025e3bf4081803f1f1a133c3428e7f109658ac0478ea6807f128ca69401b8cb6197c004800b1f32123422784c702e6319c73f84cf09aa3e347ca86552c4237240aa400b82e6002c7c680b11eba5be432a804a8017006c7c5865b0cbe0024005844f098e05cc0038ee7099e39fc63394c11e323bf4b1581951d4e0dccb28401b82e639ac2c7844c8017129c0b986610cb6019424484811f1a3e2c0588f5d00163c6402680ff1172014c5ec88af1e6607840ef830d04c6099c22c8e7e8017001c773800b001b06540cd8efd2dc23a9a005c00b1d4e0abc0a2400b82e602c47ae84a7000e3b9c005818d16be3da40068f468017198432e80fb1cfe002c7a382950ab6080a005c0fb1cfe001c77380570d32002c29e90830289002e34c96e30d3600c42bd966119ae0cf41488e4d0281002601d80071dce242c48188fb117e21bc442801b1e32002c23f80650916122424684811f223e347cc8f8b007e3d740048ec900ea03d407d8ea71cfe066c4c6963505220a5427f8f472dc600c466b4009910e001c77380490cc2197c08280091092066c04389e51d4d01d60038ee70cc219740b9818d16be3da450b8f468013001c7738da300120cf418683752e163da201fc00b09023e2c2468f9909123e342458f9111f622140038ee700ae0404058876502e63b243618f950c9e4922005c01b1e32240c443890b116623ec01d80071dce002c7c88059007e3b240b9807501b203a4075812d015a3d747c68f471dfa03043988f6880eb00fc764803b11f6002c7c880071dce012402b8e6b00ce01d47ae822b043e08b41128f691e8e3e647998a1f0656077413d4075800e3b9c024805711f600ec033821b00163e4401f8ec902e6006c78c80591206221c48789050cbe19740db8f8d00ea3a9c0798bb512e2129c7c58f9908d64eb411484ff1e8e3ccc9c282ad2a323bf419e872e80eb002c7c8803f1d9205cc00d8f19120221a4481890f007601747c5807501f239fc25e95ef1df9017632f865d016d00fe01d88fb00363c6402c800b1f2224144508903110e243c0038ee70092015c330865f0cba0414424899f0af6017403380df018e3a9c7ae80891cfe03e401f8f69018202fc7c684991f1602de280846a807f001c7738da3067a089c110803f1e663d1c3c98f8480bb006c78c88fb110a242c45980071dce015c02e80e901c603ac7ae8e7f1f1a030400486c31ed20c347ca815b09d602dc79940df800e3b9c02c899f0af6368c19e88850092015c03380c71eba037c7c285311dfa0b0cb39830d06ee18ac2df8f6881bf03cc0038ee71b460cf4082813b068e3da47a382ad143e54647cc82291e65031e115822d020d01660038ee70092015c0ca819b033a3bf47538f850a623d7407480670456087c11682251ed23d1c7cc8f3303920d5415c93b08017006c78c88fb110a001c773800b1d9204142b98d1c808718ec057828c801719740038ee71206243c06e8f8b007623ec00d8f1900863bf4443886f1216257c459804900ae016403c81711ed2054c7cc80ad00ce089c110822b1e663d1c7ae81c90d32335c4ce8291055a3e14753819d0276002c06340dd8afa382a056c6610cb6017407480e31eba39fcb4f85b504c6077c79940598076240c00d8f190086530477e4043910e001c77380490cc2197c34681090afa21247c5808f01163a9cb438e7e803700ec02180591f2215cc764816f2982006c77e4059921622fc026890110d223ec481803b000e3b9c02480570cc2197cb698f8d0bce036407e80f101ee019c7ae8ea71cfe01641158225015a02247a38f691e66098c4248773020a3b2203ac8fb1216001c773804900ae197432d849912e2086c03380e101da3a9c7ae8d9319ba02fc11c8f991e8e3da41bc8f3280c719542e3404d800e3b9c32e848b091212342408f911f1a3e647c5817701fe1c8c1478bd91e8e3da46928f32808723ec44280071dce010ca658ec88087240c01d80071dce012473586610cbe5414081810d1092076c77e401b9206001c77380491cd6198432f810903b1001e00d8169000e3e1c031865d0b3225e471688751f163b242bd8f91090a)) (q (ReplayFast.packedGroup 6 0x39ac00680e3002e0c2c7c5833d068a052c7a34037802a004c0048f87000212740038ee70092015c0b8828f031a02c478c80d91eba003400b81b51f160594450401b802a004c0048f87000212740038ee7009239ac330865f0212006c0458f191096222403981a11d4e00d63268728802b15ec00a401b8c6258f402f8d2e802b00040048f87000e3b9c2be87011f15004e0048f87000200dc76480391e6600d473f80131f2203ec274865d13d212740038ee70aaa07a476d949b1f1601541f58f990afa3da43f48a74802703ec24e817303d2014a000c0091f0e39ac32e80011f22127c009803713d23b240b9844d0fb2170a009c2c50026005401d8f19000e3b9c0ce8f850a6201c2009c01500763c647c680071dce3a9c0cd801b1d92041405680891cfe004c0218f94802700047c88f8d00123e1c0038ee709de30dcb248f8b002615ec321921e8087001c773810500763c64753819b1f1a00247c380011f22015c2f08635199a227c452890f110e244cacb857b00863e2c9de9649121213fc263953b0b7a14ac30a874f014d010e241805c80370004af78f90802b00ec78c8f8d000e3b9c77e8109032a0054753808f0159005601d8f19000e3b9c77e81951f1a03ac0048f87002a021c0458e7f01de010c31a963d2bf215ec00d8f8d00763c6402b8ccd113e243c07580091f0e00047c8849f000e3b9c024865f0cba120c177846b0436031c27f8aa71eba034c0bc82b1055a0a12021c00900963e1a00ac03b1e32001c773819502120124330865f109600544508889112a010c397404bacaa3e52021c03b1e32001c773819502123e3402b86df0ef21b846668185030e3aec943403b80123e1c0008f91093e05dc32585c68027197c32e8e4a8003001c77380431e320004082810900ca3b22000c0431e32000402c8f8d091e001c77380490cc2197c01d804b1d92018477e80631d4e038431c8013128e25344248913018602242968e7f098e2dba031c0431e3259f47c680431e32000401d80611dfa015c0258ec91cd6107473f96a709fe018c7ca86470519018e073848f0c5a15c4093406180963b2402c848f000e3b9c0d08ea700c23b3c7ca4061891e00247c380071dce012402b86610cbe191c4f88f690c7216e44a38849010e022c031404b800e3b9c0258f952e0e3bf40d08ea701e2103a025c059091e00247c380071dce015c31697071dfa06847538061128e138c2dc804a80c3001c77380491cd6198432f8849083a018202cc0071dce39ac01b80351d9239fc20e8ea70342019201dc00100863c647c680091f0e001c773857b0afa00ec7c58ea7092a4ef428d925d034213fc77e967b1f2a016401b80b71d91016631680e1091e001c773804900ae39acb838ec90ae21c7c73f8b6f2d463224263827304e25d2c7688f5c8003010c78c8f8d00b23b240038ee70002042403240019f1a010c78c80591d9205bc24780091f0e001c773804900ae01d475380f1007601cc05c888d110e0004483970700163bf47c5808b168a242473f821b026a5bcc0f5812b1eb902e60b780091f0e001c77380490cc2197c0398889111a212c4838039006a002c79980b91cfd01d67c680431e320164764816f091e00247c380071dce01d40568039006a3ccc73f80f7016e01cc44680c90173079c24a8f8a816f010c78c80351cfe03dc01c8f3302de00247c380071dce15f47c58b4517b208e47cc876f1d0a3d72056c0e100123e1c0038ee70092015c330865f1096019c44484ff0a0204f47c5857b277901d602c8ec9011e0196b838efc80b300247c380071dce012401b810500b215ec2be803b1f163a9c24a93bd0a36497407084ff00ce022404780651cfe3bf47ca8b6f2d4618b42d5860d0519019e330865f17a901960048f87010e0224031d6571cfd01660038ee7020a00dc24780091f0e0124330865f0cba267c435888911223e2c4258951010e004c3168f952cae39fc044808b1d4e222c77e401380ae004c37186471f29012e3f18f6921fa3e62021cf8d091e03ac31d80431d9200dc0048f87000e3b9c0318e7f00b2012c2be8f8b00ca15c4b2484ef1f2901960038ee7020a49ca025c0071dce06bc4a5899f1f2a012c4484059800e3b9c0cd80591d4e245ca53800b0a3a3e2a031c0071dce00dc0d7805700c62544032819b1d4e00ec371804b1f2901960038ee7020a00dc02480570cc2197c0da889f110e21244cf808900763a9a031c057114e01640da404b8b42015c4a880af0025010e7c6863b091e001c7738e6b058a06540cd819d1dfa3a9c7c285d90a623e547ae841d1cfe00d426885ad00b100ee0048f87000e3b9c2bd857d003757947c5400b8cbe19742be846c8013197c32d800900163e44245815f089e114476484c70ade3e5400d8f8d099e39fc63380431e31006e004800b1f22057c76480071dce197400d816f1e3200340318efd021200ec0258f8a80c700240058f9102be3b2400d816f0cb6197c24584510ade3e5422784c7009b02bcb40403b8012002c7c8801b0cbe196c245844f098e00ec2878d90807700240058f910cb6197c24584510ade19147ca401b80163e4432d865f0012122c228856f1f2a057c76480071dce1974a608efd0212006c78c800d00963e2c057803a8097159ca7580dc8077012c004800b1f22057c764865f0cb6) (q (ReplayFast.packedGroup 6 0x2e43b740078a4602ec0d181a12cf605f400380b7018200e4040872129c213c4a7986eb02de01e403f8fc501663f5a060c0810e42538427894f30dd605dc03c807f1f9e02cc80b40b781021c84a7084f129e61bac03c807f011e3f44059d5f30312033c27c84f5023e5e1415c8679082100e605d81a102ea05443198571290a0b8444280c10165001e05d8109034259ec0be817502de05dc03c8081000e02dc7ee40078176068c0d08177000e031c7e74007807202ec0d0967b02fa05d40b7807901022d542b8856f1f8a02fc7ec95f308be5e1c9d585df000d03064a880c2817f1f9c7ea403982fa59ec05d81a1018204240ba817700f2020401c80b7a04a40440478fd11d1e1f9c31c898b017e407201cc17d2cf602ec0d080c102ea05dc0a884cd0c6602dc01c8fc91f9e52142b887e7196900e631980792be600e2063d01702ee05d4807807f017210b480340c382ea0544040848f0b6615ec2be8c3b0fce402a01cc039051902de319901b016e52142b88cb48073020422f9787275600e2060c16f00f202047ee8fc5099a57cc7ec845f2f0e4eac01c85df0be500e66548038817f117c22b86790056033c15b8188817759ec0b4817502de05dc0a88fd31fea3fa47fb94850ae222144a887e70c5e3cf42dd8be30b623fbc2428ff30af61c047f840b9a65a51ccad982b10e3a148205bc7e7201102ce3f38fc8816335fc8cb831523b102b685a90b3052a40c2053cbb72b0a2f22051d3750519026e36c8b48809f1fdc0274091a8e2592c3928e7a811f40640d18ffc81172c740458087810e1ba2046c55f1355021e58e808d010e2c4a046c08f161a1854046408f91fa0b1439e808f1622023433a8b1d0abe17245878e1b16164c544ab893f2836372c9dc8b0708ce2c5c17c8b18811f184c046c3910519022e4168b2081135b7434140878c1e0aca03ac6a52e221a7a039c191287212dcbc440718cea07dcb7580b280c34eac38c806080cf0174a3b865680cb1f9c58e406380fa01ec07f80fd1dc90186b7897570176315c3b7807d00f6353202fc609017603dc32b405d80ba06ac40787190e06204c1db83cd1c1213b49d5805f16c22d2c5dc8ae105560184599934711ea018c5b980650c1a2e8a032c05f0356203c38c8813079a13b45708061166638245b08b4b268e23dc4ad89911709018e124865b0fe612ac3f797a9179a2f0430780652485018640983cd0356203c38c805f169613b4570824927562ee432d8e0916c2017438183b700c22dcc0318bcd0c1e102c032cba3007a1564bfd4063876e0f8439a40618356203c38c805f00ba1854a13405f80ba06ac407871910263824532884317a22d8c30a81be80bb06ac40787191ca1016606a873f0811015e3fb821280ab1e54144404d832617da025c7f70cc501263c8966680871bf4184403f859e29e201dc307005a044c1b54039898e0ad201bcc651dd1006e3c683e2802f17d42e04015975600548588345214100561a0833f21390036662800c8027051c0a68565022a14da008c2ad257900368da8cc522260d148ef400b84864f72004c0910e41001e6c385eb1b5100060008007001200340dd8f18800f005c7c88015000e3b9c0058ec9020a004c03980111111004e000800d0c9a3c62008c0171f22001c773800b1d92000443e8121011a3e52004c0071dce002c7648105002e3e4400a80731112000432e80110cbe19840038ee700163b2408280130092212c43e80171f2200247c38001093a30ac73f812101123e5475384e52d85005e00d8001002e00fc78c4017806e005c75380091f0e000424e8e6b0caa026a01bc001002e145475340178cbe19840038ee700163b2408280130092005c73f8089109622244388849006e3e2c0008057007200ec4cf8da3131a15ec231833d052219640fd8f472a323ccc06382271eba03047b4403b8002192400695151e3100e632f8661000e3b9c0058ec9020a004c02480171cfe0224425891101b600dc7c580010cba019c238800d0af6589c78c403780020024a548f86802f00247c38001093a39ac27480fb002e006e3248000802f155c3bf85328017002c00080091f0e192473a400b800200247c380071dce3e4400a801b1cfe005c7ca84e52d8e578c7c5802f090a002ca8289171e322244346804d1df9006e00a800100123e1c0038ee709d215546338e9f1f163c6477e84850ec6002a00bc0171e66006c00b8f33006e00247c380071dce39ac330865d1ed200e401d8f99297619f4018843b086e073409889d71f160a040ac848500161a5c48a8f47117e285a01dc01500ae028c31895051e3100e600980091f0e001c77380490cc2197c0178103021a52ec77e8f99011621440a9403780123e1c735801b1ed208bc11582211f323d747a394bb005e09b200dc32b2abd005e0048f870002127400b8225044e3d747b481010515005e00980091f0e000424e80071dce012402b8e6b0cc2197c00b862b0c623c64b838efd0212022c00d88490b5219643948ea6802f005402b80171f32124c0518f69006e2534b3f4037802600247c38001093a001c773804900ae4b1c07280d905163d7200bc013000200247c380071dce0124330865f0cba00dc7b480171e3203fc0b797071d823bf47a3810901165eec6924017802a004c00080091f0e001c773804900ae) (ReplayFast.packedGroup 6 0xb4400e405385a200ec06780530d920b4401d80cf00a60184416852314ca150c29d809f0d5e2dd2030c82d1775014e2e4801c809b1fd490a85fd0d0601c44e4403b83e603ac01d808900e60b44305804d05d217e40308abd0e3201741e980ed0cae5d24b4780632f06117c0298ee501d20334bc040ed80c21c6402e97cd1b8e20ec6ed928105ca03a4066c6f703160fca026c60b0e3218342fc8abd011201cc02e82d10a4611cc324864d05d20b140668e4107a612ac02683f915de1bdc0c585dd07e60e1473b86c912f242e2075ca650075020e041807b0aa103a668f91e923cd039e0b9838681c71b4407140898bf2017404586c90bf21c9c407860d102a0f3c416805b16ea20ac30580aa80e701cc04486d681275d14b4f96a31bb6048a039c7250bf212dc2ed932705a21e0c260807304fa29947bd854325bd00ee36a82c505a22efc2fc805d01162af43068b8b17a22de42b68b3900762d441e78ae701122d9c2db896711961a74577818b0ded02262fc8bd70f0e5f7c04492c4807717e402e8bd1171615b459c860d16f22f5c3c38781157a0b141688bbf01160e3c1ef83d301d2039c5b384f72fbe4b1439d84070076024a074c7190fea09141258aef037237e416d8d390e820d442a486690afe4b5493240e789561c343f9865b065e23d499789832f52470c39c820f178d03965e18b4d170e19743e3879a8123592c61f809081c742e405280011e05038614680df908a178a05cc0b90b0246142b890a681bb0b140d9828c816f000405b40db98060d6461240d9a9c611ec2a4876e81a71f3463c40c98486134c84140c7932623e490440c387e2030623380c521110006421874f108e2ec406980c9108e2ec416280c10ea61d3c36b8ba5019e000416880c30cb62eea061c70909fe27140618e3b0351000658e83c50e12098c1e9922b0002031a064c84717620b14060875301922e944238bb10e9e034e30786d681930324067c79100b9032606480cb963a0f7c0bf89a911ee256cbde8b868193172457186c11699031e25783c50e5a271406394410c2603241ef839a819333cc6ae82691a91031e64186a91941030e0c08b628183211c5d881c70c2a2dd205fc9410b0502563e887ed07321ffc04a40bba3aa14048e940b98b0215bc2ba90a8814b297c05291ff0aea431a052c571014902de5e48839055102ce5e486cf036102962b790c4813f3de45b1409798ba0f6c17a86130c1e31a46788c6d0abe049204ac2f507da157c600922f0abe2eb2047d46500fe448a042c0cb15dd01de75e81d7226e065c83e40659e1244dcbb7916a80b3067c0cc904a8087025c14340399806031469d403596b206045d1401f808600e400f8e7105fa010c3b781ab0ff600d419a83fb2ca500d60b983fb0b85007e01a82fd003e06ac3fd80592bde0ecc1fd8ddb196d01660218039824600e431f828c8073010c0918ce5007200cc302965b05fa06ac3fd83af0baa01aa01cc043024600e201ac2fd066a007c02181ab006a1cf49ca970900b20e2ca73978103da1c74032876724861b3202cc2fd066a007cbb897810715010e672804303e901363fd850d01ea13ec02c40438086207402187d7006602140e082fd0fa61e3403b926f28221bfc02681bd190a183c30d96ef18be110c03d8b9d086502160218085011e043440e8254811f010c047881d278d023e02187d705fa0cd4bb59395010a32fc3e982ff006606ac9669777103a596c15a82970ee1021617180438ff606ac17e8281014a1fec0d582fd050201dc02186ef27ea0eca021c07703561fec021808502d617ba042c04300ee06ac96680330ff60bf41408085012a24dc2f993950c425c3428591a50d26023a04ac7fb0a76469415d920b0c9a1a4c15a808f927200f2042c7910bfd010e3fd81ab05fa0a0401992cd00ee278419981110882013c0268043010a193421340859b2204ba021d39500862f6c39e86150a7a14e414680850ed208f4741805302de1b4a042c3ab104101de17e81ab006a14dc2b287d5013e1cf42b48095278201944c282fd0ff6063cb8c810f03e2137a032c2fd03560fbc04281e30e0a074a026c2fd0202007c65b403999ca24ca01acce503e9007e11f8a5c801f1cf433a400782ea05a47f4800708463faa003c00f037600e40ba81691fd2001c7f0816f00f201fc032801f05da06ac02683a3006901360c8832907a9007e7f4826304ee09fc03b8fe3066e31dca1c822705f6046400f804d0132494c93d8fc71fda3f9414c81c328fa0cfcbd0406582ea05a47f4803902ee01947fa4039801e05d40b48fe902de3f4c0038fe100f201fc186831106263fac7f1827705ca0bb4b7b8d2b07ae54d40e587410e320b1cb5384752e05003e0b4800f1fcd00d620b8fec801f05d40b4842d1fd1001e162817d02ee0204b3d80bb0342001c0078fcf00724082007c0812cf602ec0d0800702ea05bc01a808f1f9a3f6c80694850ae21f9c3178885001e254480f85b10af630ea047c08f1f8a15c4326862f16fd023e0be80398c9a145439496c50fee158201acfd11d1e00d4811400782ee05d400385230176068c0d0807f0072403c7e79017204e1d543f280b2807305d400385230176068c0d0967b02fa01fc05b80392022023c7e890290fce1d5405940b782ea05bc03f8fc51fae02fc66780b39792)))) (q (q (ReplayFast.packedGroup 6 0x9c3c48d5f001e005c01b801d058a0a340138ba5169a005c0c8800f02fe169401a8624806f0f4401b8017003a0b145d28b4d0c3a032c5ba40379502009a01ac407080a1d34182830700d1009e00783d1011600741468017174a2e1c2f18027058a357c5a6805707723972013c027001e0f44045801d0f6a2eec00b802d051a178c5c38ba5058a18745ba84af03fa30545b1805b079e4f34b8c881f0421009e00783d1011600743da8bbb002e00b414685e3170e2e9401381bb00860b1430e8b75095e07f460a8b6300b6047412983cf27822bbc1c283f30ce5005e00b805f00c2003c06e81bb005a186467d800f2e1216f41d6838507e645b200bc05f00c2003c06e81bb00a6005c26081c5011600745a683b927562eec01a8b75001e2e1c3fa8619015616f41d68e490c7e3a5c8bf8b6307a6207c67d836f006d005e2eb85fb0bc2017c045801d00c2003c06e8053006a018c291854d0e32005c313804f169a0eb4122864110a60cba00bc01700c1018e0308063002f186400b40638bf60074030800f01ba06ec01a8b7516c616f41d6852523110186007828c80bf00bc0d582c500a6003c3fa874f005a18645eb828d0b7a17540d981bb075a0aac035917e80bb003c16c4057803a0f7c5a64053858a00741f283e900a62cd4a208bd080470f7c2f883e5004633a2029c3e715dd010e00780dc807f5e0420d40358c3600b2017c02f003a2f22017c00f0e9e0074198402d801e0714146401d801e0aca00bc1c5001f1e4400e860f0fea4eac02e8087001e005c39293b7242a1e7c1db8d790c2a00b4309864d058a5e0cba4968f15a201c404880630b9e09d413e805b1dca1b4421e80a7014a010c00083df103e02ca016c64b001d005e007864b001e01746bc801d2756183cbc197492d1e117c016838321720fccb848615002d00b6007801d2d1e5d2402e9783058a35e404393ab0c1e1fd430986150c9a02ac00b87190e7a2f5c55e8c7f1dca016c1db83d307b20b242ce82db05e612a45778d81049623d447b88d112b650249178b6c802f117c0718060801f00bc007801700ba4eac00e860f0fea184c30a802d0dce1c9c02f85a104de00d2016c00f003a1854017801700c20b143098053005a58ac9d587f5007e170405a881f0e8600ac01383010d8e029c22e9743014900fe07d8ddb0cad005e00e871900ad003e017801d00ba021c9d5860f0fea1c949db9215007e1e041db861500da184c1628d7d00e2003c16286130c2a021c00b86570b4209bc6e38ba316e62ee45ca8bc9289a4a042ae826912760dfc5998bc100ce39da00bc6130a46151426e801700021d0c5d18b73172a2f0405384af0b0901b60178063803a183c315861301461b04049402fa7560074307802f00a61c949db92150f024a8c9eb97890de62082029c05d27560074307862b00c61684309861501464a8c1378a1300a600d2031c05d2ac64eac00e860f0c56048c30a80a308e64a8c509806d00a71c6439e83a9157900be017802d003a017404393ab0fea014c23986490c261854162803f00da1c6455e8c7f05760edc0388063290219c449c85751961018e00e805d010e184c30a82c5275600fc55e83b700e2018c85c4071803a183c5be8b6907062cfc5bd8b8702fe157c25782f30f86174a031cbd7003a0b1430a861300ba183c1f997092882016c0558aef00c62df45478b6880db3634041838d00c242e4031c42f017101865c2818116a9014e017802d00ba4eac00e860f0fea195c2d08cb30c261854162826f006a1cf463f805306a205b450c86711272391c6584035806a2e145b08eaf17fe4bc2029c01d04de168402e93ab0c1e00fc2e184a714da00d45c28b611d5e4bc2017c02f1b7e195a017d215076e4edc29a93ab13921c94016801d00ba021c307805300c214fc4e486130c920b140a681492882511c0178aef00b602ac45e845b2f120fc44d093b32daa12a447b80a712b602949178b7c80c314fc01693ab003a183c03086130c920b1449c8cb100022e8c5c28b7317722f245ca93fb0ae215d449d806d178224249d94061a76e1e04392801d0fea5c3415d8cae80a72724bcc8781010e184c1628053070a05aca20944715de51a4b86805b01560fc460583010fe62684179808506aa000447987972eba2f02029c6490c262724bcc817b00a6053ca20946900ce5c34031806080cf1d0c97583630d3d018e0538aa280c30b1403b83632eba029c18c40538c92184c29f8523005e050c45e845b2f120fcc9d984a92172029c5b48b7b0b0a2e0a016c05d275600749108067058a014c9db92150a8614fc3c08789244a4df4099807f005e00b401388bd2cee4ecc73b88db06da0fca029c01d00ba0b1430a80672442183c3fa937d0266557c03f807901ce009c9b78abd18fe59dc1538e64809b2fec36d8bec80771f5c0d6401d803a014c067803b00c24edc90a83b70116018c026878300b60f844188bc90e7637e40728aee809b018c067801d00c20b44418804d17910186030801d069e2992030c0cf00c20f4c168801d00a600ec03884ad00c62d345dd8a651bf22bbc1d2873711e901c6174801c80c3027c00e82d100c2033c045803b0b920e0c2f4855d079e0b4401f844b00e225644ab932f126a261c8e185770fc62b8a038c03b0b9226441c14063905a0076067803b0b92) (ReplayFast.packedGroup 6 0x4bac309861500fe20e46238c2f180a02cc60c407f8106032c072807f10aa033a036c001011e02e430a861325d6021c39e96370f22183c8d287bd15de48cc95e82c900d201b412583f1010a02240629409211e23344028e3081130fc40448db3023e0a7440291b481130fc404a81391b7a36e40ff8124810b0b2459383f104960314a04908f20be233c4668805127e23c44d189691b02343468a81950efa505a036cb4900da33b46778ceb19e62bcc2f6897714aa33a2036c3f503fe4564836819b018a049469e406980d22d2407580df023202c2034c24b07e201a40738085050603a2034c06d012201a44d780dc80db0fc40368139024a07fc081808902fe031a05cc0870e7a58dc000808f021602e4076c83917bd02e6043873d2c6e000404782c925d620e46238bf501323012059c83910aa2fd2043c0010c2a4af40438b33016602e418082e681830f043d682f30cc902e6000860f011e064205bcaef07ce1d7a059c60f011e0b2430a9469022e102c082803d16e62bbc5d189a31695021e00092eb0c26185404340af83220c0204cc3bd0539023e97586130c2a004c8d2860f23d651a404780871665023e00992eb0c260c0ca23946506d5021e1628b7317822e5408c8aee8033184c42b87d725d6023c00c407383561e243a38cdd25960da2038c02d1aca02ba02cc55f2f1d00fe5d180930bda2d8201ac78500b244743c28059034a416a009c81d001b048408e87d70fa61e3c30a8099001a004c01a802f800200ba01ac3b504a61bd437784530b15004e09087d7001a02643c783b504a6185405b87d50f020b14180801315d200fa017cbc910722ccc035806100c6046402d400d8faa1f5c95b878f0242185404c80b70fa600349f58001023a1e342cd8385278e5ddc0178839179200cc3078791249603e414b8e3317bd00be1c293c72eee539c23d92b727d603cc01a924b005e10c482f915922f60a5407b406d80e201cc059806d023202e2013cc7b1a4e346468080270cba1c4c4e2400d82421f5c08e80990faa4adc095860f0f1e185405b87d323d64a8c10c847d00a200f441c87d7166a0f9441c81210f22183c08e800d027211a488280330f3901460798035010e049c038403580fe00d402880ce810f04b404380ed01820212096c37b0d0104ae0008bc9166620e41bd80f30d0201aa04cc1210c2a1f4c3c7874b04b25174307812b01324e14b9d807b23d6236a095c1210c1e47ac12c874b0fa62354163823311b5049e03980b3097e01b2092d0f510ea2ba48d987e723450486146883f108a02ea08fcdb303fe33f205bc0b727260ed2010cd0f1b6a0084648411d8faa0ce405140e381c620e4649411983fe1ccc0c1405580aa20e4699400599c244348f991f5202647640ab8004822b000435d8bc8816f09649e4400f801e02da04bc00f012d044600783c6821f003c154410d801e34c2085c00f0b95042600781f4820f003c6bb4105801e3aa2081c00f0b890406007850281ff003c1e440fb801e304207cc00f0cf503de0078c8c81e7003cb9940f1801e0ad2077c00f07a903b60078d2881d7003c67a40e9801e346a073c00f1a2503960078c3081c7003c64a40df801e34fa06ec00f1b6d033e0078c1a819b003c5f040cb801e2fda05dc00f179d02e60078dce816b003c70c40b3801e3142058c00f1a9502a60078ba6814f003c57240a5801e2cda051c00f1731027e0078b4e8137003c5bb4093801e2f2a048c00f1c0502260078e26810f003c63e4085801e340a041c00f180d01fe0078c4880e7003c72f4071801e34b2036c00f195901ae0078c4c80d3003c7094067801e385a031c00f1b9901860078caa80bf003c6b1405d801e38aa02dc00f1cb5015e00783d680ab003c69a4049801e0122029c00f0d61010e058830e808307545aa403781362fca01ac00f2ec900be93f8040805b4ce46b28656804f003c62e883918b5007605d907a802f2d4c0c08b72801f009c0078017051a21145714017802e00745c34017803a016c007828d002e2e5c01a97e912b2257446892e5005a1f54162869d005e06a45a64035802e2e5c007828d16ea18740e2402f8776092496c40178af600bc1ec8017001e0b141f29639003a2cd2017c01700ae00bc007828d108a00d42af800f051a014c0e2802715c6092439e8c7f2c6e178459a9245058900d6007831d001e0a34029805d006a31fc0e24035806e17842af817d0b9a257444e857b006a5c24021403780be022c00e80530af6009c44d8055076a091412c8aef006e28a4b84834a80ab1c6400b800f0f1e01548d2861e80bf003c14680532e2e071202ecafd00a7014c02dc01700af00745d2405380a600dc02b800f051a0b140bf823480af05f4007857b0fea0ff40dd82c501ba2584043801d005e1cf41a883f3070a2cd478a8e77008e053c40e879f083d014e029800f051a005c06f405380a6157c2e6895d25ca003c1468027108a2d349e78ae280a7157c2e6895d113a00dc1fe8043858a003c14680dd027e0fda01bc00f0af6005c3114035802e003c311402787a200d400b800f004e202201ac00f051a009c00b808b003a2e942f28b63169a12b460a82c4804f007400b8035004e003c310403580ba2f443fa80a908ee2d3457783dd07a2003c04582f307720a3400b8ba5170e178c3ad82c4804f)) (q (ReplayFast.packedGroup 6 0x3a947508019014a02ec05480a30f4e011a00cc08b004220e459a8ba5172e157c00c401784ca026a001c109058a00d41298001004e005c00e83fd002200940dd80030142044c0248c432b0e00cc0708e32802b022c00a8aee806b07b41e580392e925a3c0dd803b0c9a000401a403ba31e5d040b789e0806b009401a40398796000400f403380661fec28f936c805f000401740378c1e048200bc323002d00d677280168067013c00b401f803e005a018c11b002d00be0198016805b3cbc00b40299c72005a013c73d002d009638e801680471dbc00b40218f421eb458e401d87fa0c0c07d401b8f32029200cc2f104a1005e5b28092802b3584056831120fe469c14a91be80230ff4002400f81de10e402b400d8212048430a81090242184c055800f0176003404d80110c1e02a2008c4af000a0f642af82c5245e225c4ab8aef11ca100405282f5152d003e41c8109001e0044127883f051a00343fb80050c261d2ca2083d901560b1459a80530a960b6c232861526da0b0430781f9011a2e92008c109107e0a3430980ab001a0ef4577824b07ba185430782c510722dd402c8ba4801f04240908839001a0ef430980ab15c609243078ba50abe18545ba97fb058900365a68839013d002656d80a70bd62b5a003c3ff000b001c657800d2882003c00280090a925d240914005800e1fdc0dc8009195e00343c094410f22183c3a592eb0c26185423d801105ba097c0028015002e0b1c91b821500620064091816f27ba074407780ff064e010c1f9801d020100662a18024802f001c00882dd0c2a51043a58caf0f02003400487f70372097c002860f25d6184c00b864d0a86006400d92b715d201dc077842107e5006e30a861325d6001c3a594410c1e32bc00680af00330f0c01b8393009a042c71780410e2202f200bc615000e51046578781001a00243fb81b900220b7412f800505be1e4430781230096064420194f3058a03c46694015800e1d2c975802904b6390a002c7910c1e1fdca53863725a6059c091802b00521c8438b8761009605bc9ee84571bd203bc07880ff05ee0012008c00728824bac30a8257002a03d4068864d0052096cb22841a8013001ca2080090c264fcc3258caf001a183c05782c4801300240038caf001a51043c8860f0e964bac30986150fee005c7388cf702ce1c0c00883c3006e0e4c0268e2f017900460048017000e51043a58e7129ce185403e80d100521fdc0dc864901020a8c6f48011270a127c253879119ee529c30993f30c9632bc00681291b120194011842f082a01145508cf8802f001c30a94410c264fcc324864b0f22183c3fb8015270e059c38d82c501e2362200ac0070e964bac3b68f2f0ede08dc15f4009800e51040008b331792184c9f986490c9632bc00687910c1e185408780db1bb600ec0048e330bd6350404a8dd68013529c06893851b1217b408383250011001e97586130c2a000400a87d7234a183c003806b00c6019c030805b00ba12bc06287cd08ce1a441d8820b03f2248409b8371254e0c0c917805e800f001c00b80150c1e1f5c97591eb060600641b54017a6ea001e00b80150fae46943c8860f2c6e1cac373800700024bac30986150fee511c00d864d004e00bc010802d17ba05fc05b9146805f185430992eb00020054b1b87d7234a183c3c88017288e001c373872b0fee006c3268027100600f45a58aef054a2dca013c6e71a9e30cc64c8dbb004e0fc4062851b1366423c8459087099a361200dc01b005e353c6198c991b760fc46e1402f804200b45ee817f228e3b0c82c402d852e07e40168c45185a265460b402d82fe0fc48a3402195de2d2401c8d3b1596351a00dc7ff100a200c01089b3004e006c5778b49180600e469d8d470602119c3e681370415006e3f6802d17ba311460b8c2d0496197425780c110c62f9c00d8606805b0c040bf8137005a328c6458c9108ce12bc3e6855f128645041ca85d2805b05fc01a83f108624482013cd4f1bfe30cc64c8dbb01863892010c021060204dc013877d0ef61ddc0168d4f1bfe32646dd8e251b0a092c23389ad017d00b62f68c8700aa0a946b44027804e353c64c8dbb1c4a361412583f11b02197462540278bda321c02a8d691b3619945ab4021986617b46064017802a1f5c8d287910c1e58dc00092eb0c261854a53933900e253842d08ba317822e5400b803f01a5005697586130c2a00540178114802b0054003841b0c2a184c975860f234a003401e80150f22001c57480af005a4ce4064876e802b00f4003864d0ede002c97582171d0e184c71686151aca4694006860f01b217c400a80511072009c09c90fb085a441200ac6150c264bac6b291a5001a001c326876f042e1cf43c8860f1d0e38e40718b57052e005403480b1016a0b3404b4015907217b47004007a5d6184c30a87f700da021403f807300421cf43c8860f1c6e5d2423d864d0c9638b491982c9000e038c03488391a92344404c8e10800f17c491992bd00a220e4ba0815102de5e040c88b35021a005438e8cd31dde069c1cf823102722a9429785710e3e001a010c61300da01cc71692eb246601fc30a92bd00021d1c037812b004101ce07e86130fee1f5c8d294690e8e01cc2f7806f06cd01fe0368085010601fc3eb91a505cd021600991a52ec1020e07680cc80ff) (q (ReplayFast.packedGroup 3 0x1e4400b82c5006e03c449c400b8012003400b8003058a184c002803727ae4adc00f8111003900260068003000e00dc32697492d1e114c01680092e064a8c45e96ec8013009c00680070006114c014864d0016184c7168791002e0b1401b8aef0042006c07c800906f60b3489690f9034241c2010c2c514fe10b4010400ba31e002c01140178c2a001c0088613004e035495e8a9501ae01f403d80790056005c0184021a21241fc0d0913a803b0fcc1c286be80330e141f98e76802f1f4c03a401581160054a8c804280070484084803500061fec0008027000e1854309860f004a02741628aef070a0fcc0458017018a) (ReplayFast.packedGroup 2 0x8481210002000c008800c80070b143098037001a001c00180170f22002400580052f020534ba889391cee006401780f906f6006a002c00d00261e4400b8003000a001c3098037004e1fdc014801d12f252042ca8617001e03c400a401d804e00a40058009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33248 : (runProg 6 (evenMask 217) (s33248,get4 s33248 0) p33248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6059 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h96 h106 h111 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33248 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3171 64),Z6787,(R u1 Z4 1)⟩,⟨Z938,(R (R Z4048 u14 14) u78 78),Z7813,Z938⟩,⟨Z1597,(R Z4972 u79 79),Z1597,Z1597⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5793 u124 124),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z172 68),Z3417,Z6992,(R u68 Z172 68)⟩,⟨Z1118,Z4666,Z1118,Z1118⟩,⟨(R u4 Z1822 4),Z5231,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z5990,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z379 68),Z3620,Z7236,(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1984,(R Z5461 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6258,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z618,Z3799,Z7457,Z618⟩,⟨Z1418,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1418,Z1418⟩,⟨(R Z2212 u47 47),Z5680,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2930 121),Z6525,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3259 u128 128),Z6869,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z4302 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1618 32),(R (R Z5015 u79 79) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z5821,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3470,Z7044,(R u65 Z219 65)⟩,⟨Z1154,(R Z4726 u124 124),Z1154,Z1154⟩,⟨(R u68 Z1860 68),(R Z5300 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6057,Z2662,Z2662⟩⟩,⟨⟨Z450,Z3682,Z7298,Z450⟩,⟨Z1317,(R (R Z4798 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2026,Z5492,Z2026,Z2026⟩,⟨(R u117 Z2785 117),Z6322,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z716,Z3854,Z7578,Z716⟩,⟨Z1475,(R (R Z4878 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2242,Z5701,Z2242,Z2242⟩,⟨(R u57 Z2947 57),Z6582,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3281 64),Z6911,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4480,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1703 65),(R (R Z5044 u79 79) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2476 u47 47),Z5848,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨Z295,Z3506,Z7132,Z295⟩,⟨Z1178,(R (R (R Z4746 u14 14) u78 78) u79 79),Z1178,Z1178⟩,⟨(R u117 Z1914 117),(R Z5376 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,Z6114,Z2699,Z2699⟩⟩,⟨⟨Z518,Z3721,Z7363,Z518⟩,⟨Z1347,(R (R Z4817 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2068,(R Z5547 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2836 117),Z6394,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z3976 u14 14) u78 78) u79 79),Z7641,(R (R Z810 u78 78) u96 96)⟩,⟨Z1507,(R (R Z4894 u14 14) u78 78),Z1507,Z1507⟩,⟨(R (R Z2291 u106 106) u124 124),Z5734,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z6682,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3357,Z6938,(R u4 Z155 4)⟩,⟨Z1070,(R Z4568 u106 106),Z1070,Z1070⟩,⟨Z1765,Z5137,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5867 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3570,Z7190,(R u4 Z341 4)⟩,⟨Z1221,(R (R Z4764 u14 14) u78 78),Z1221,Z1221⟩,⟨Z1957,(R Z5405 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z6182,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3760,Z7426,(R u4 Z563 4)⟩,⟨Z1381,(R (R Z4845 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u121 Z2121 121),(R Z5581 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,Z6466,Z2898,Z2898⟩⟩,⟨⟨Z888,(R (R Z4022 u14 14) u78 78),Z7703,Z888⟩,⟨(R u32 Z1557 32),(R Z4935 u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2348,(R (R Z5765 u106 106) u124 124),Z2348,Z2348⟩,⟨Z3061,Z6748,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3201,Z6831,(R u1 Z11 1)⟩,⟨Z943,(R (R Z4110 u79 79) u124 124),Z943,Z943⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z4992 u79 79) u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5800,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3424,Z7002,(R u1 Z176 1)⟩,⟨Z1124,Z4680,Z1124,Z1124⟩,⟨(R u4 Z1831 4),Z5256,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2622,Z6006,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z398 1),Z3637,Z7244,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z4785 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2004,(R Z5469 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2757 53),Z6274,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z644,Z3805,Z7474,Z644⟩,⟨(R Z1444 u124 124),(R (R (R Z4866 u14 14) u78 78) u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u111 Z2220 111),Z5685,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2934 121),Z6538,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3269 64),Z6879,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4322,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5019 u79 79) u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z5832 u124 124),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨(R Z249 u14 14),Z3477,Z7077,(R Z249 u14 14)⟩,⟨Z1158,(R (R (R Z4733 u14 14) u78 78) u79 79),Z1158,Z1158⟩,⟨Z1871,(R Z5307 u124 124),Z1871,Z1871⟩,⟨Z2667,Z6062,Z2667,Z2667⟩⟩,⟨⟨Z464,Z3690,Z7302,Z464⟩,⟨Z1326,(R (R (R Z4803 u14 14) u78 78) u106 106),Z1326,Z1326⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨(R u117 Z2789 117),Z6342,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z728 u47 47),Z3861,Z7586,(R Z728 u47 47)⟩,⟨Z1481,(R (R Z4882 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2253,(R Z5705 u124 124),Z2253,Z2253⟩,⟨(R u57 Z2951 57),Z6610,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z6917,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4504 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1726,(R Z5049 u79 79),Z1726,Z1726⟩,⟨(R u111 Z2485 111),Z5852,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z303,Z3534,Z7168,Z303⟩,⟨Z1182,(R (R (R Z4750 u14 14) u78 78) u79 79),Z1182,Z1182⟩,⟨Z1925,Z5382,Z1925,Z1925⟩,⟨(R Z2714 u124 124),Z6129,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z541 u79 79),Z3726,Z7368,(R Z541 u79 79)⟩,⟨Z1359,(R (R Z4821 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2073,(R Z5556 u124 124),Z2073,Z2073⟩,⟨(R u117 Z2846 117),Z6410,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z3986 u14 14) u78 78),Z7656,(R u65 Z840 65)⟩,⟨(R u32 Z1515 32),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2295,Z5745,Z2295,Z2295⟩,⟨(R u57 Z3011 57),Z6720,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,Z6942,(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4580 u106 106) u124 124),Z1098,Z1098⟩,⟨Z1787,Z5163,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5872 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3579,Z7195,(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),(R (R Z4768 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1963,Z5419,Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3778,Z7434,(R u68 Z577 68)⟩,⟨Z1389,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1389,Z1389⟩,⟨(R u121 Z2128 121),Z5659,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),Z6493,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z903,(R (R Z4029 u14 14) u78 78),Z7719,Z903⟩,⟨(R u32 Z1563 32),(R Z4951 u79 79),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2353,(R (R Z5771 u106 106) u124 124),Z2353,Z2353⟩,⟨Z3072,Z6753,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3206 u128 128),Z6835,(R u1 Z15 1)⟩,⟨Z964,(R Z4178 u124 124),Z964,Z964⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5000 u79 79),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u111 Z2432 111),(R Z5808 u124 124),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3430,Z7007,(R u65 Z202 65)⟩,⟨Z1129,Z4688,Z1129,Z1129⟩,⟨(R u4 Z1837 4),Z5281,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z6022,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z422 65),Z3644,Z7260,(R u65 Z422 65)⟩,⟨Z1300,(R (R Z4790 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2009,(R Z5478 u124 124),Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z6298,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3823,Z7490,(R (R Z648 u78 78) u79 79)⟩,⟨Z1450,(R (R Z4870 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2224,Z5692,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z6549,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3273 32) 64),Z6897,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4346,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5027 u79 79),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2467,Z5838,Z2467,Z2467⟩⟩,⟨⟨Z264,Z3493,Z7098,Z264⟩,⟨Z1163,(R (R (R Z4737 u14 14) u78 78) u79 79),Z1163,Z1163⟩,⟨(R u53 Z1891 53),Z5320,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2677,Z6078,Z2677,Z2677⟩⟩,⟨⟨(R Z490 u106 106),Z3707,Z7337,(R Z490 u106 106)⟩,⟨Z1335,(R (R Z4807 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2055,Z5525,Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6359,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u32 Z766 32),Z3873,Z7598,(R u32 Z766 32)⟩,⟨Z1497,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1497,Z1497⟩,⟨Z2263,(R Z5713 u106 106),Z2263,Z2263⟩,⟨(R u57 Z2955 57),Z6630,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3325,Z6924,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4542 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1736,(R (R Z5054 u79 79) u124 124),Z1736,Z1736⟩,⟨Z2493,(R Z5857 u124 124),Z2493,Z2493⟩⟩,⟨⟨(R Z329 u79 79),Z3540,Z7179,(R Z329 u79 79)⟩,⟨(R u32 Z1191 32),(R (R Z4754 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1939,Z5389,Z1939,Z1939⟩,⟨(R Z2718 u124 124),Z6142,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z546,Z3732,Z7386,Z546⟩,⟨Z1367,(R (R Z4825 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2079,(R Z5563 u124 124),Z2079,Z2079⟩,⟨Z2865,Z6426,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z3996 u14 14) u78 78),Z7689,(R u65 Z851 65)⟩,⟨Z1544,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1544,Z1544⟩,⟨Z2320,(R Z5754 u106 106),Z2320,Z2320⟩,⟨(R u57 Z3015 57),Z6727,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3384,Z6971,(R u68 Z164 68)⟩,⟨Z1105,Z4604,Z1105,Z1105⟩,⟨Z1791,Z5176,Z1791,Z1791⟩,⟨Z2581,Z5962,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z365 68),Z3591,Z7200,(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R Z4773 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1970,Z5424,Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z6218,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3786,Z7444,(R u68 Z586 68)⟩,⟨Z1393,(R (R Z4853 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2149,(R Z5665 u106 106),Z2149,Z2149⟩,⟨(R Z2911 u128 128),Z6506,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z913,(R (R (R Z4038 u14 14) u78 78) u124 124),Z7743,Z913⟩,⟨Z1567,(R Z4958 u79 79),Z1567,Z1567⟩,⟨Z2360,(R Z5779 u106 106),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6757,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6852,(R u65 Z21 65)⟩,⟨Z969,Z4246,Z969,Z969⟩,⟨(R u32 Z1614 32),(R (R Z5009 u79 79) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2439 111),(R Z5814 u124 124),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3464,Z7037,(R u65 Z212 65)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨(R u68 Z1853 68),Z5288,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6042,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3671,Z7279,(R u65 Z430 65)⟩,⟨Z1311,(R (R Z4794 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u111 Z2018 111),(R Z5485 u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2781 117),Z6309,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z708,Z3837,Z7520,Z708⟩,⟨Z1470,(R (R Z4874 u14 14) u78 78),Z1470,Z1470⟩,⟨(R u111 Z2233 111),Z5697,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2943 121),Z6561,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u32 Z3277 32) 64),Z6906,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4398,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1692 65),(R Z5036 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2471 64),Z5842,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3500,Z7120,(R Z279 u78 78)⟩,⟨Z1172,(R (R (R Z4742 u14 14) u78 78) u79 79),Z1172,Z1172⟩,⟨(R u117 Z1907 117),Z5333,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2691,Z6094,Z2691,Z2691⟩⟩,⟨⟨Z512,Z3713,Z7348,Z512⟩,⟨Z1339,(R (R Z4812 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2062,Z5535,Z2062,Z2062⟩,⟨(R u53 Z2822 53),Z6370,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z3882,Z7634,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R (R Z4890 u14 14) u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2267,Z5727,Z2267,Z2267⟩,⟨(R u121 Z2981 121),Z6654,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3351,Z6928,(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R Z4558 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1761,Z5095,Z1761,Z1761⟩,⟨Z2507,(R Z5863 u124 124),Z2507,Z2507⟩⟩,⟨⟨Z334,Z3563,Z7183,Z334⟩,⟨Z1205,(R (R Z4759 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1949,Z5398,Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z6162,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3738,Z7414,(R u4 Z555 4)⟩,⟨Z1374,(R (R Z4841 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨Z2878,Z6449,Z2878,Z2878⟩⟩,⟨⟨Z879,(R (R Z4013 u14 14) u78 78),Z7693,Z879⟩,⟨Z1553,(R Z4919 u79 79),Z1553,Z1553⟩,⟨(R u111 Z2325 111),(R (R Z5758 u106 106) u124 124),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u121 Z3039 121),Z6740,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3390,Z6980,(R u68 Z168 68)⟩,⟨Z1114,Z4614,Z1114,Z1114⟩,⟨Z1815,Z5208,Z1815,Z1815⟩,⟨Z2598,Z5978,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z372 68),Z3596,Z7227,(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),(R (R Z4777 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6242,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3792,Z7453,(R u68 Z592 68)⟩,⟨Z1398,(R (R Z4858 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2161,(R (R Z5669 u106 106) u124 124),Z2161,Z2161⟩,⟨(R u57 Z2926 57),Z6515,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z917,(R (R Z4044 u14 14) u78 78),Z7789,Z917⟩,⟨Z1573,(R Z4967 u79 79),Z1573,Z1573⟩,⟨Z2377,(R (R Z5786 u106 106) u124 124),Z2377,Z2377⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6773,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3172 64),Z6791,(R u1 Z5 1)⟩,⟨Z940,(R Z4062 u79 79),Z7833,Z940⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z4975 u79 79),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5794,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3418,Z6996,(R u68 Z173 68)⟩,⟨Z1119,Z4674,Z1119,Z1119⟩,⟨(R u4 Z1825 4),(R Z5232 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z5994,Z2608,Z2608⟩⟩,⟨⟨Z387,Z3632,Z7238,Z387⟩,⟨(R u121 Z1274 121),(R (R Z4782 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1998 u47 47),Z5462,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2753,Z6262,Z2753,Z2753⟩⟩,⟨⟨Z619,Z3800,Z7459,Z619⟩,⟨(R Z1441 u96 96),(R (R (R Z4863 u14 14) u78 78) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2215 u47 47),Z5681,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2931 121),Z6526,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3265 64),Z6870,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4306,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5016 u79 79) u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z5825 u124 124),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z225,Z3471,Z7053,Z225⟩,⟨Z1155,(R Z4728 u124 124),Z1155,Z1155⟩,⟨(R u68 Z1862 68),Z5303,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6058,Z2663,Z2663⟩⟩,⟨⟨Z456,Z3683,Z7299,Z456⟩,⟨Z1320,(R (R Z4799 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z6326,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z717,Z3858,Z7579,Z717⟩,⟨Z1476,(R (R Z4879 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2243,(R Z5702 u124 124),Z2243,Z2243⟩,⟨(R u57 Z2948 57),Z6594,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u32 Z3282 32) 64),Z6912,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4496,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1706,(R Z5045 u79 79),Z1706,Z1706⟩,⟨(R u111 Z2481 111),Z5849,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z296,Z3527,Z7133,Z296⟩,⟨Z1179,(R (R (R Z4747 u14 14) u78 78) u79 79),Z1179,Z1179⟩,⟨(R u117 Z1917 117),(R Z5378 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2704,Z6118,Z2704,Z2704⟩⟩,⟨⟨Z522,Z3722,Z7364,Z522⟩,⟨Z1348,(R (R Z4818 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2070,(R (R Z5548 u106 106) u124 124),Z2070,Z2070⟩,⟨(R u117 Z2843 117),Z6402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z3980 u14 14) u78 78),Z7643,(R u1 Z814 1)⟩,⟨Z1509,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1509,Z1509⟩,⟨(R (R Z2292 u106 106) u124 124),Z5736,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),Z6694,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3359,Z6939,(R u4 Z156 4)⟩,⟨Z1076,(R Z4572 u106 106),Z1076,Z1076⟩,⟨Z1770,(R Z5153 u106 106),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5869 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3574,Z7191,(R u4 Z345 4)⟩,⟨Z1224,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1224,Z1224⟩,⟨Z1959,Z5407,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3762,Z7428,(R u4 Z564 4)⟩,⟨Z1384,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1384,Z1384⟩,⟨(R u121 Z2123 121),Z5582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,Z6470,Z2901,Z2901⟩⟩,⟨⟨Z895,(R (R Z4024 u14 14) u78 78),Z7706,Z895⟩,⟨(R u32 Z1558 32),(R Z4944 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2349,(R Z5766 u106 106),Z2349,Z2349⟩,⟨(R u64 Z3069 64),Z6750,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3203,Z6832,(R u1 Z12 1)⟩,⟨Z954,(R (R Z4112 u79 79) u124 124),Z954,Z954⟩,⟨(R u32 Z1607 32),(R Z4995 u79 79),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2428 111),Z5802,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3425,Z7003,(R u1 Z180 1)⟩,⟨Z1125,(R Z4682 u124 124),Z1125,Z1125⟩,⟨(R u4 Z1833 4),Z5264,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6010,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3639,Z7248,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z4787 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2005 111),(R (R Z5470 u106 106) u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2758 53),Z6278,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z645,Z3806,Z7475,Z645⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z4867 u14 14) u78 78) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u111 Z2221 111),Z5687,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2936 121),Z6541,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3270 64),Z6884,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4330 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1623 32),(R Z5023 u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,Z5833,Z2454,Z2454⟩⟩,⟨⟨(R Z250 u14 14),Z3481,Z7078,(R Z250 u14 14)⟩,⟨Z1160,(R (R (R Z4734 u14 14) u78 78) u79 79),Z1160,Z1160⟩,⟨(R u53 Z1874 53),Z5308,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6066,Z2668,Z2668⟩⟩,⟨⟨Z469,Z3691,Z7303,Z469⟩,⟨Z1328,(R (R Z4804 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2051,Z5504,Z2051,Z2051⟩,⟨Z2806,Z6350,Z2806,Z2806⟩⟩,⟨⟨(R Z729 u47 47),Z3862,Z7588,(R Z729 u47 47)⟩,⟨Z1487,(R (R Z4883 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2254,(R Z5706 u124 124),Z2254,Z2254⟩,⟨(R u57 Z2952 57),Z6611,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z6920,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4509,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1729,(R (R Z5051 u79 79) u124 124),Z1729,Z1729⟩,⟨(R u111 Z2487 111),(R Z5854 u124 124),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z306,Z3536,Z7173,Z306⟩,⟨Z1183,(R (R Z4751 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1931,Z5383,Z1931,Z1931⟩,⟨Z2715,Z6130,Z2715,Z2715⟩⟩,⟨⟨Z543,Z3727,Z7372,Z543⟩,⟨Z1363,(R (R Z4822 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2076,Z5557,Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6414,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z3988 u14 14) u78 78),Z7674,(R u65 Z843 65)⟩,⟨Z1531,(R (R Z4899 u14 14) u78 78),Z1531,Z1531⟩,⟨(R Z2316 u47 47),(R Z5747 u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 Z3012 57),Z6721,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,Z6944,(R u68 Z161 68)⟩,⟨Z1101,(R Z4582 u106 106),Z1101,Z1101⟩,⟨Z1788,(R Z5169 u124 124),Z1788,Z1788⟩,⟨Z2560,Z5914,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3581,Z7196,(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),(R (R Z4769 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1965,Z5420,Z1965,Z1965⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3780,Z7435,(R u68 Z580 68)⟩,⟨Z1390,(R (R Z4850 u14 14) u78 78),Z1390,Z1390⟩,⟨(R Z2131 u106 106),Z5661,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2908,Z6494,Z2908,Z2908⟩⟩,⟨⟨Z905,(R (R Z4032 u14 14) u78 78),Z7723,Z905⟩,⟨Z1564,(R Z4954 u79 79),Z1564,Z1564⟩,⟨Z2354,(R Z5772 u106 106),Z2354,Z2354⟩,⟨Z3076,Z6754,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3207 u128 128),Z6844,(R u1 Z17 1)⟩,⟨Z966,Z4182,Z966,Z966⟩,⟨(R u32 Z1611 32),(R (R Z5002 u79 79) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2433 111),Z5809,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3441,Z7011,(R u65 Z206 65)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨(R u4 Z1838 4),(R Z5282 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z6030,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z424 65),Z3647,Z7261,(R u65 Z424 65)⟩,⟨Z1302,(R (R Z4791 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2010,Z5479,Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z6302,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3830,Z7501,(R (R Z649 u78 78) u79 79)⟩,⟨Z1453,(R (R Z4871 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2225,Z5693,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6550,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u32 Z3274 32) 64),Z6901,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z4358 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 Z1627 32),(R Z5032 u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2468 64),Z5839,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3495,Z7103,(R Z275 u78 78)⟩,⟨Z1164,(R (R (R Z4739 u14 14) u78 78) u79 79),Z1164,Z1164⟩,⟨(R u117 Z1900 117),Z5322,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6081,Z2680,Z2680⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3708,Z7339,(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,(R (R Z4809 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2056,(R Z5529 u124 124),Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z6361,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u32 Z768 32),Z3875,Z7600,(R u32 Z768 32)⟩,⟨Z1498,(R (R Z4887 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2264,Z5720,Z2264,Z2264⟩,⟨(R u57 Z2956 57),Z6634,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3337,Z6925,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4546,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1744,(R Z5056 u79 79),Z1744,Z1744⟩,⟨Z2495,Z5858,Z2495,Z2495⟩⟩,⟨⟨Z330,Z3542,Z7180,Z330⟩,⟨(R u32 Z1193 32),(R (R Z4756 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1940,Z5390,Z1940,Z1940⟩,⟨(R u53 Z2722 53),Z6146,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3733,Z7388,(R u4 Z548 4)⟩,⟨Z1370,(R (R Z4838 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2080,Z5564,Z2080,Z2080⟩,⟨(R u64 Z2874 64),Z6430,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z859,(R (R Z4002 u14 14) u78 78),Z7690,Z859⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4903 u14 14) u78 78),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2321 u47 47),(R Z5755 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3036 121),Z6731,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3385,Z6973,(R u68 Z165 68)⟩,⟨Z1108,Z4608,Z1108,Z1108⟩,⟨Z1808,Z5177,Z1808,Z1808⟩,⟨Z2582,Z5966,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z366 68),Z3593,Z7217,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1971,(R Z5428 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2744 117),Z6226,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3787,Z7448,(R u68 Z587 68)⟩,⟨Z1394,(R (R Z4855 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2151,(R Z5666 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z6510,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z914,(R (R (R Z4039 u14 14) u78 78) u124 124),Z7744,Z914⟩,⟨Z1569,(R Z4961 u79 79),Z1569,Z1569⟩,⟨Z2362,(R (R Z5780 u106 106) u124 124),Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6758,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u47 47),Z6858,(R u65 Z22 65)⟩,⟨Z970,Z4247,Z970,Z970⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5010 u79 79),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2441 111),Z5817,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3465,Z7038,(R u65 Z213 65)⟩,⟨Z1150,Z4714,Z1150,Z1150⟩,⟨(R u68 Z1854 68),Z5290,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6046,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3674,Z7281,(R u65 Z431 65)⟩,⟨Z1313,(R (R Z4795 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u111 Z2020 111),Z5486,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2782 117),Z6310,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z710,Z3839,Z7527,Z710⟩,⟨Z1471,(R (R Z4875 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u111 Z2234 111),Z5698,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2944 121),Z6562,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3278 64),Z6908,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4410 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1694 65),(R Z5038 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5843,Z2472,Z2472⟩⟩,⟨⟨(R Z280 u78 78),Z3501,Z7123,(R Z280 u78 78)⟩,⟨Z1175,(R (R (R Z4743 u14 14) u78 78) u79 79),Z1175,Z1175⟩,⟨(R u117 Z1909 117),Z5356,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2692,Z6102,Z2692,Z2692⟩⟩,⟨⟨Z514,Z3716,Z7349,Z514⟩,⟨Z1340,(R (R Z4814 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2064,Z5538,Z2064,Z2064⟩,⟨(R u117 Z2833 117),Z6374,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z3884,Z7635,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2268,Z5728,Z2268,Z2268⟩,⟨(R (R Z2998 u106 106) u124 124),Z6658,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3352,Z6934,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R Z4561 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1762 u106 106),(R Z5099 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5864,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3564,Z7184,(R u4 Z335 4)⟩,⟨Z1212,(R (R Z4760 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1952,Z5399,Z1952,Z1952⟩,⟨(R u53 Z2726 53),Z6170,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3739,Z7423,(R u4 Z557 4)⟩,⟨Z1375,(R (R Z4842 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u57 Z2086 57),Z5571,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2879 64),Z6450,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z882,(R (R Z4014 u14 14) u78 78),Z7697,Z882⟩,⟨(R u32 Z1554 32),(R Z4930 u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2334 111),(R Z5759 u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 Z3040 121),Z6742,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3412,Z6982,(R u68 Z169 68)⟩,⟨Z1115,(R Z4638 u124 124),Z1115,Z1115⟩,⟨Z1816,(R Z5219 u124 124),Z1816,Z1816⟩,⟨Z2601,Z5982,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z373 68),Z3613,Z7229,(R u68 Z373 68)⟩,⟨(R u121 Z1265 121),(R (R Z4778 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,Z5452,Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z6250,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z595,Z3793,Z7454,Z595⟩,⟨(R u32 Z1401 32),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z6517,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z922,(R (R Z4045 u14 14) u78 78),Z7797,Z922⟩,⟨Z1590,(R Z4968 u79 79),Z1590,Z1590⟩,⟨Z2382,(R (R Z5787 u106 106) u124 124),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6774,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3174 64),Z6818,(R u1 Z8 1)⟩,⟨Z941,(R Z4066 u79 79),Z7838,Z941⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z4976 u79 79) u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2398 u78 78),Z5796,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u68 Z174 68),Z3420,Z6997,(R u68 Z174 68)⟩,⟨Z1121,Z4676,Z1121,Z1121⟩,⟨(R u4 Z1827 4),Z5233,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z5998,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z389 1),Z3633,Z7239,(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z4783 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2001 u47 47),(R Z5467 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2754 53),Z6266,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3801,Z7463,(R Z620 u14 14)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z4864 u14 14) u78 78) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u111 Z2216 111),Z5683,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2932 121),Z6533,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3267 64),Z6874,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4309,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1620 32),(R (R Z5017 u79 79) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z5828,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨Z228,Z3472,Z7063,Z228⟩,⟨Z1156,Z4730,Z1156,Z1156⟩,⟨(R u68 Z1863 68),Z5305,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6059,Z2665,Z2665⟩⟩,⟨⟨(R Z461 u14 14),Z3684,Z7300,(R Z461 u14 14)⟩,⟨Z1322,(R (R Z4801 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2032,(R Z5496 u124 124),Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z6330,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z719,Z3859,Z7580,Z719⟩,⟨Z1478,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1478,Z1478⟩,⟨Z2245,Z5703,Z2245,Z2245⟩,⟨(R u57 Z2949 57),Z6602,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u32 Z3283 32) 64),Z6913,Z88⟩,⟨Z1023,Z4498,Z1023,Z1023⟩,⟨Z1712,(R Z5047 u79 79),Z1712,Z1712⟩,⟨(R u111 Z2482 111),(R Z5850 u124 124),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z301,Z3530,Z7150,Z301⟩,⟨Z1180,(R (R (R (R Z4748 u14 14) u78 78) u79 79) u124 124),Z1180,Z1180⟩,⟨Z1919,(R (R Z5379 u106 106) u124 124),Z1919,Z1919⟩,⟨Z2705,Z6122,Z2705,Z2705⟩⟩,⟨⟨Z535,Z3724,Z7365,Z535⟩,⟨Z1349,(R (R Z4819 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2071,Z5552,Z2071,Z2071⟩,⟨(R u117 Z2844 117),Z6406,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z3982 u14 14) u78 78),Z7648,(R u1 Z817 1)⟩,⟨(R u32 Z1511 32),(R (R Z4896 u14 14) u78 78),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2293 u124 124),Z5739,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3003 57),Z6713,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3372,Z6940,(R u4 Z157 4)⟩,⟨Z1082,(R Z4574 u106 106),Z1082,Z1082⟩,⟨Z1773,Z5158,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5870 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3575,Z7193,(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R (R Z4766 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1961,Z5408,Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z6190,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3763,Z7430,(R u4 Z566 4)⟩,⟨Z1387,(R (R Z4847 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z5583,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,Z6474,Z2904,Z2904⟩⟩,⟨⟨Z899,(R (R Z4026 u14 14) u78 78),Z7707,Z899⟩,⟨(R u32 Z1559 32),(R Z4945 u79 79),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2350,(R Z5768 u106 106),Z2350,Z2350⟩,⟨(R u64 Z3070 64),Z6751,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3204,Z6833,(R u1 Z13 1)⟩,⟨Z958,(R Z4114 u79 79),Z958,Z958⟩,⟨(R u32 Z1608 32),(R Z4998 u79 79),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2429 111),(R Z5804 u124 124),(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u1 Z181 1),Z3427,Z7004,(R u1 Z181 1)⟩,⟨Z1126,(R Z4684 u124 124),Z1126,Z1126⟩,⟨(R u4 Z1834 4),Z5266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6014,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z3641,Z7253,(R u65 Z418 65)⟩,⟨Z1288,(R (R Z4788 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2007,Z5473,Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6286,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3808,Z7477,(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4868 u14 14) u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2222 111),Z5689,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2937 121),Z6545,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u32 Z3271 32) 64),Z6885,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4334,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5025 u79 79),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2465,Z5834,Z2465,Z2465⟩⟩,⟨⟨Z251,Z3488,Z7091,Z251⟩,⟨Z1161,(R (R (R Z4735 u14 14) u78 78) u79 79),Z1161,Z1161⟩,⟨(R u53 Z1879 53),(R Z5310 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z6070,Z2669,Z2669⟩⟩,⟨⟨(R Z487 u78 78),Z3692,Z7332,(R Z487 u78 78)⟩,⟨Z1329,(R (R Z4805 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2052,(R Z5506 u124 124),Z2052,Z2052⟩,⟨(R u53 Z2809 53),Z6354,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z730 u47 47),Z3866,Z7593,(R Z730 u47 47)⟩,⟨Z1495,(R (R Z4884 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2256,Z5707,Z2256,Z2256⟩,⟨(R u57 Z2953 57),Z6614,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,Z6921,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4510,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1734,(R Z5052 u79 79),Z1734,Z1734⟩,⟨(R u111 Z2489 111),Z5855,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z317,Z3538,Z7176,Z317⟩,⟨(R u32 Z1184 32),(R (R Z4752 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1935,Z5386,Z1935,Z1935⟩,⟨(R Z2716 u124 124),Z6134,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z544 u79 79),Z3729,Z7383,(R Z544 u79 79)⟩,⟨Z1364,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1364,Z1364⟩,⟨Z2077,Z5559,Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z6418,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z3992 u14 14) u78 78),Z7683,(R u65 Z845 65)⟩,⟨Z1533,(R (R Z4900 u14 14) u78 78),Z1533,Z1533⟩,⟨(R Z2318 u47 47),Z5748,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 Z3013 57),Z6725,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3380,Z6962,(R u68 Z162 68)⟩,⟨Z1103,(R Z4586 u106 106),Z1103,Z1103⟩,⟨Z1789,Z5170,Z1789,Z1789⟩,⟨Z2573,Z5954,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z353 4),Z3585,Z7197,(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R (R Z4770 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1966,Z5422,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3782,Z7439,(R u68 Z581 68)⟩,⟨Z1391,(R (R Z4851 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2141,(R Z5663 u106 106),Z2141,Z2141⟩,⟨(R Z2909 u128 128),Z6498,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4034 u14 14) u78 78),Z7728,Z908⟩,⟨Z1565,(R Z4955 u79 79),Z1565,Z1565⟩,⟨Z2356,(R Z5775 u106 106),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6755,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3208 u128 128),Z6848,(R u1 Z18 1)⟩,⟨Z967,(R Z4242 u124 124),Z967,Z967⟩,⟨(R u32 Z1612 32),(R Z5006 u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2435 111),(R Z5811 u124 124),(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3446,Z7022,(R u65 Z207 65)⟩,⟨Z1135,(R Z4700 u124 124),Z1135,Z1135⟩,⟨(R u68 Z1848 68),Z5283,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z6034,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z427 65),Z3649,Z7263,(R u65 Z427 65)⟩,⟨Z1305,(R (R Z4792 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u111 Z2012 111),Z5483,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2763 53),Z6305,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z706,Z3833,Z7512,Z706⟩,⟨Z1458,(R (R Z4872 u14 14) u78 78),Z1458,Z1458⟩,⟨(R u111 Z2228 111),Z5694,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2941 121),Z6553,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3275 64),Z6902,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4362,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u1 Z1663 1),(R (R Z5033 u79 79) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2469,(R Z5840 u124 124),Z2469,Z2469⟩⟩,⟨⟨(R Z276 u78 78),Z3496,Z7114,(R Z276 u78 78)⟩,⟨Z1165,(R (R (R Z4740 u14 14) u78 78) u79 79),Z1165,Z1165⟩,⟨(R u117 Z1903 117),(R Z5324 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2689,Z6082,Z2689,Z2689⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3710,Z7341,(R (R Z492 u78 78) u106 106)⟩,⟨Z1337,(R (R (R Z4810 u14 14) u78 78) u124 124),Z1337,Z1337⟩,⟨Z2058,Z5530,Z2058,Z2058⟩,⟨(R u53 Z2820 53),Z6362,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z780 u14 14),Z3878,Z7601,(R Z780 u14 14)⟩,⟨Z1499,(R (R Z4888 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2265,Z5721,Z2265,Z2265⟩,⟨(R u121 Z2977 121),Z6638,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3339,Z6926,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4554 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1750,Z5066,Z1750,Z1750⟩,⟨Z2498,(R Z5860 u124 124),Z2498,Z2498⟩⟩,⟨⟨(R Z332 u79 79),Z3543,Z7181,(R Z332 u79 79)⟩,⟨(R u32 Z1196 32),(R (R Z4757 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1942,Z5396,Z1942,Z1942⟩,⟨(R u53 Z2723 53),Z6150,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3735,Z7402,(R u4 Z551 4)⟩,⟨Z1372,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1372,Z1372⟩,⟨Z2081,Z5566,Z2081,Z2081⟩,⟨(R u64 Z2876 64),Z6434,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z864,(R (R Z4008 u14 14) u78 78),Z7691,Z864⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4904 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2322 111),(R Z5756 u106 106),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 Z3037 121),Z6737,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3386,Z6976,(R u68 Z166 68)⟩,⟨Z1110,(R Z4609 u124 124),Z1110,Z1110⟩,⟨Z1813,(R Z5187 u124 124),Z1813,Z1813⟩,⟨Z2584,Z5970,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z367 68),Z3594,Z7218,(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R Z4775 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1972,Z5429,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z6234,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3789,Z7449,(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2154,(R Z5667 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2918 57),Z6513,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z915,(R (R (R Z4040 u14 14) u78 78) u124 124),Z7755,Z915⟩,⟨Z1570,(R (R Z4963 u79 79) u124 124),Z1570,Z1570⟩,⟨Z2365,(R (R Z5783 u106 106) u124 124),Z2365,Z2365⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6759,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u111 Z3256 111),Z6859,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z4266,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5012 u79 79) u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2444 111),Z5818,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3467,Z7040,(R u65 Z214 65)⟩,⟨Z1151,(R Z4722 u124 124),Z1151,Z1151⟩,⟨(R u68 Z1857 68),Z5294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z6050,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3675,Z7295,Z436⟩,⟨Z1315,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1315,Z1315⟩,⟨(R u111 Z2021 111),Z5488,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2783 117),Z6314,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z711,Z3840,Z7562,Z711⟩,⟨Z1472,(R (R Z4876 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2235,(R Z5699 u124 124),Z2235,Z2235⟩,⟨(R u121 Z2945 121),Z6570,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u32 Z3279 32) 64),Z6909,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4414,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1698 65),(R Z5040 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2473 64),Z5845,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z281,Z3503,Z7124,Z281⟩,⟨Z1176,(R (R (R Z4744 u14 14) u78 78) u79 79),Z1176,Z1176⟩,⟨(R u117 Z1911 117),Z5362,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2693,Z6106,Z2693,Z2693⟩⟩,⟨⟨Z515,Z3718,Z7353,Z515⟩,⟨Z1341,(R (R Z4815 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2066,(R Z5539 u124 124),Z2066,Z2066⟩,⟨(R u117 Z2834 117),Z6378,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z3885,Z7637,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1504 32),(R (R Z4892 u14 14) u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5729 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z2999,Z6666,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3353,Z6935,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4562 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1763 u106 106),Z5100,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5865,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3566,Z7186,(R u4 Z339 4)⟩,⟨Z1215,(R (R Z4761 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1954,Z5401,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z6174,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3741,Z7424,(R u4 Z560 4)⟩,⟨Z1376,(R (R Z4843 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u57 Z2089 57),(R Z5574 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2892,Z6453,Z2892,Z2892⟩⟩,⟨⟨Z885,(R (R Z4016 u14 14) u78 78),Z7700,Z885⟩,⟨(R u32 Z1555 32),(R Z4933 u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2336 111),(R Z5761 u106 106),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 Z3041 121),Z6744,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3413,Z6983,(R u68 Z170 68)⟩,⟨Z1116,Z4657,Z1116,Z1116⟩,⟨Z1817,Z5220,Z1817,Z1817⟩,⟨Z2602,Z5986,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z377 68),Z3614,Z7233,(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R Z4779 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z5455,Z1976,Z1976⟩,⟨(R u117 Z2750 117),Z6253,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,Z3794,Z7455,Z599⟩,⟨(R u32 Z1406 32),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6518,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z924,(R (R Z4046 u14 14) u78 78),Z7801,Z924⟩,⟨Z1592,(R Z4970 u79 79),Z1592,Z1592⟩,⟨Z2388,Z5789,Z2388,Z2388⟩,⟨Z3158,Z6775,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3183,Z6824,(R u1 Z9 1)⟩,⟨Z942,(R (R Z4082 u79 79) u106 106),Z7844,Z942⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z4977 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5798,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z175,Z3422,Z7001,Z175⟩,⟨Z1122,Z4679,Z1122,Z1122⟩,⟨(R u4 Z1828 4),Z5254,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6002,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z392 1),Z3635,Z7243,(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z4784 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2003 u47 47),(R Z5468 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2756 53),Z6270,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3803,Z7464,(R Z621 u14 14)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2219,(R Z5684 u124 124),Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z6537,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u32 Z3268 32) 64),Z6876,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4311,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R (R Z5018 u79 79) u106 106) u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5830,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨Z244,Z3475,Z7074,Z244⟩,⟨Z1157,Z4732,Z1157,Z1157⟩,⟨(R u68 Z1864 68),Z5306,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6061,Z2666,Z2666⟩⟩,⟨⟨(R Z462 u14 14),Z3686,Z7301,(R Z462 u14 14)⟩,⟨Z1325,(R (R Z4802 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2033,(R Z5500 u124 124),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z6334,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z722,Z3860,Z7584,Z722⟩,⟨Z1479,(R (R Z4881 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2248,Z5704,Z2248,Z2248⟩,⟨(R u57 Z2950 57),Z6606,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 (R u32 Z3284 32) 64),Z6915,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4502 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1720,(R (R Z5048 u79 79) u124 124),Z1720,Z1720⟩,⟨(R u111 Z2484 111),(R Z5851 u124 124),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z302,Z3531,Z7165,Z302⟩,⟨Z1181,(R (R (R Z4749 u14 14) u78 78) u79 79),Z1181,Z1181⟩,⟨Z1924,(R Z5381 u106 106),Z1924,Z1924⟩,⟨(R Z2713 u124 124),Z6126,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z540 u79 79),Z3725,Z7366,(R Z540 u79 79)⟩,⟨Z1358,(R (R Z4820 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2072,Z5555,Z2072,Z2072⟩,⟨(R u117 Z2845 117),Z6409,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z833,(R (R Z3984 u14 14) u78 78),Z7655,Z833⟩,⟨(R u32 Z1513 32),(R (R Z4897 u14 14) u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5740 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),Z6714,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z6941,(R u4 Z158 4)⟩,⟨Z1088,(R (R Z4578 u106 106) u124 124),Z1088,Z1088⟩,⟨Z1782,Z5161,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5871,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3577,Z7194,(R u4 Z347 4)⟩,⟨(R Z1230 u96 96),(R (R Z4767 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨(R u117 Z2737 117),Z6193,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3775,Z7432,(R u68 Z574 68)⟩,⟨Z1388,(R (R Z4848 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u121 Z2126 121),(R Z5584 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),Z6486,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z901,(R (R Z4028 u14 14) u78 78),Z7708,Z901⟩,⟨(R u32 Z1561 32),(R Z4948 u79 79),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2351,(R Z5769 u106 106),Z2351,Z2351⟩,⟨(R u64 Z3071 64),Z6752,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3205 u128 128),Z6834,(R u1 Z14 1)⟩,⟨Z961,(R Z4116 u79 79),Z961,Z961⟩,⟨(R u32 Z1609 32),(R (R Z4999 u79 79) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2430 111),Z5807,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3428,Z7005,(R u1 Z186 1)⟩,⟨Z1127,Z4686,Z1127,Z1127⟩,⟨(R u4 Z1836 4),(R Z5273 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6016,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3642,Z7259,(R u65 Z421 65)⟩,⟨Z1299,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1299,Z1299⟩,⟨(R u111 Z2008 111),Z5477,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2760 53),Z6294,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3809,Z7479,(R (R Z647 u78 78) u79 79)⟩,⟨Z1447,(R (R Z4869 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2223,Z5691,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6546,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3272 64),Z6886,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4338,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5026 u79 79) u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2466 64),(R Z5835 u124 124),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z254 u14 14),Z3489,Z7096,(R Z254 u14 14)⟩,⟨Z1162,(R (R (R Z4736 u14 14) u78 78) u79 79),Z1162,Z1162⟩,⟨(R u53 Z1885 53),(R Z5317 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6074,Z2671,Z2671⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3696,Z7334,(R (R Z488 u78 78) u106 106)⟩,⟨Z1330,(R (R Z4806 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2054,Z5524,Z2054,Z2054⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z758,Z3868,Z7595,Z758⟩,⟨Z1496,(R (R Z4885 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2258,(R Z5710 u106 106),Z2258,Z2258⟩,⟨(R u57 Z2954 57),Z6622,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,Z6923,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z4511,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1735,(R Z5053 u79 79),Z1735,Z1735⟩,⟨Z2491,Z5856,Z2491,Z2491⟩⟩,⟨⟨(R Z328 u79 79),Z3539,Z7177,(R Z328 u79 79)⟩,⟨(R u32 Z1190 32),(R (R Z4753 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1937,(R Z5387 u124 124),Z1937,Z1937⟩,⟨(R Z2717 u124 124),Z6138,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z545 u79 79),Z3730,Z7384,(R Z545 u79 79)⟩,⟨Z1366,(R (R Z4824 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2078,Z5562,Z2078,Z2078⟩,⟨Z2859,Z6422,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z3994 u14 14) u78 78),Z7688,(R u65 Z849 65)⟩,⟨Z1535,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1535,Z1535⟩,⟨(R Z2319 u47 47),(R Z5750 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 Z3014 57),Z6726,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3382,Z6967,(R u68 Z163 68)⟩,⟨Z1104,Z4600,Z1104,Z1104⟩,⟨Z1790,Z5174,Z1790,Z1790⟩,⟨Z2576,Z5958,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z361 68),Z3589,Z7198,(R u68 Z361 68)⟩,⟨Z1235,(R (R Z4772 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1968,Z5423,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z6214,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3783,Z7442,(R u68 Z583 68)⟩,⟨Z1392,(R (R Z4852 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2147,(R Z5664 u106 106),Z2147,Z2147⟩,⟨(R Z2910 u128 128),Z6502,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z911,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7737,Z911⟩,⟨Z1566,(R Z4957 u79 79),Z1566,Z1566⟩,⟨Z2359,(R (R Z5776 u106 106) u124 124),Z2359,Z2359⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6756,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,Z6851,(R u65 Z20 65)⟩,⟨Z968,Z4245,Z968,Z968⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5008 u79 79),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2438 111),Z5812,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3462,Z7025,(R u65 Z208 65)⟩,⟨Z1137,Z4702,Z1137,Z1137⟩,⟨(R u68 Z1851 68),Z5285,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z6038,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z428 65),Z3651,Z7267,(R u65 Z428 65)⟩,⟨Z1310,(R (R Z4793 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u111 Z2014 111),Z5484,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2780 117),Z6306,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z707,Z3835,Z7518,Z707⟩,⟨Z1469,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1469,Z1469⟩,⟨Z2230,(R Z5695 u124 124),Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z6554,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3276 64),Z6905,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4382 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1689 65),(R Z5034 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2470 64),Z5841,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z277,Z3498,Z7119,Z277⟩,⟨Z1169,(R (R (R (R Z4741 u14 14) u78 78) u79 79) u106 106),Z1169,Z1169⟩,⟨(R u117 Z1905 117),Z5325,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2690,Z6086,Z2690,Z2690⟩⟩,⟨⟨Z493,Z3712,Z7344,Z493⟩,⟨Z1338,(R (R Z4811 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2059,Z5531,Z2059,Z2059⟩,⟨(R u53 Z2821 53),Z6366,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z3881,Z7633,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1500,(R (R Z4889 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2266,Z5723,Z2266,Z2266⟩,⟨(R u121 Z2979 121),Z6646,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3341,Z6927,(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z4556 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1760 u106 106),Z5081,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),(R Z5861 u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3550,Z7182,(R Z333 u79 79)⟩,⟨(R u32 Z1197 32),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1945,Z5397,Z1945,Z1945⟩,⟨(R u53 Z2724 53),Z6154,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3737,Z7412,(R u4 Z554 4)⟩,⟨Z1373,(R (R Z4840 u14 14) u78 78),Z1373,Z1373⟩,⟨Z2082,Z5568,Z2082,Z2082⟩,⟨(R u64 Z2877 64),Z6442,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z877,(R (R (R Z4010 u14 14) u78 78) u106 106),Z7692,Z877⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4914 u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2323 111),(R Z5757 u106 106),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u121 Z3038 121),Z6739,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3388,Z6978,(R u68 Z167 68)⟩,⟨Z1113,(R Z4610 u124 124),Z1113,Z1113⟩,⟨Z1814,Z5201,Z1814,Z1814⟩,⟨Z2585,Z5974,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z371 68),Z3595,Z7223,(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R (R Z4776 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1973,Z5447,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6238,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3791,Z7451,(R u68 Z590 68)⟩,⟨Z1396,(R (R Z4857 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2157,(R Z5668 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z6514,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z916,(R (R Z4042 u14 14) u78 78),Z7759,Z916⟩,⟨Z1572,(R Z4964 u79 79),Z1572,Z1572⟩,⟨Z2376,(R Z5784 u106 106),Z2376,Z2376⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6760,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u111 Z3257 111),Z6863,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4274 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1617 32),(R (R Z5013 u79 79) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2448 111),Z5819,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3469,Z7042,(R u65 Z218 65)⟩,⟨Z1153,(R Z4724 u124 124),Z1153,Z1153⟩,⟨(R u68 Z1859 68),Z5296,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6054,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3677,Z7296,Z440⟩,⟨Z1316,(R (R Z4797 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u111 Z2023 111),Z5490,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2784 117),Z6318,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z713,Z3841,Z7574,Z713⟩,⟨Z1473,(R (R Z4877 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2239,Z5700,Z2239,Z2239⟩,⟨Z2946,Z6578,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u32 Z3280 32) 64),Z6910,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4472,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1700 65),(R Z5042 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2474 64),(R Z5847 u124 124),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z289,Z3505,Z7129,Z289⟩,⟨Z1177,(R (R (R Z4745 u14 14) u78 78) u79 79),Z1177,Z1177⟩,⟨(R u117 Z1913 117),Z5369,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2698,Z6110,Z2698,Z2698⟩⟩,⟨⟨Z517,Z3719,Z7357,Z517⟩,⟨Z1346,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1346,Z1346⟩,⟨Z2067,Z5540,Z2067,Z2067⟩,⟨(R u117 Z2835 117),Z6382,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z3886,Z7639,(R (R Z809 u79 79) u96 96)⟩,⟨Z1505,(R (R Z4893 u14 14) u78 78),Z1505,Z1505⟩,⟨(R Z2290 u106 106),Z5730,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3000 57),Z6674,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3355,Z6937,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4563 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1764 u106 106),Z5108,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5866 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3568,Z7189,(R u4 Z340 4)⟩,⟨Z1218,(R (R Z4763 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1955,Z5402,Z1955,Z1955⟩,⟨(R u53 Z2731 53),Z6178,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3756,Z7425,(R u4 Z561 4)⟩,⟨Z1377,(R (R Z4844 u14 14) u78 78),Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z5577,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,Z6462,Z2895,Z2895⟩⟩,⟨⟨Z887,(R (R Z4018 u14 14) u78 78),Z7701,Z887⟩,⟨(R u32 Z1556 32),(R (R Z4934 u79 79) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2346,(R Z5764 u106 106),Z2346,Z2346⟩,⟨(R u64 Z3057 64),Z6746,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3415,Z6988,(R u68 Z171 68)⟩,⟨Z1117,(R Z4662 u124 124),Z1117,Z1117⟩,⟨Z1818,Z5228,Z1818,Z1818⟩,⟨Z2606,Z5989,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z378 68),Z3617,Z7234,(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R (R Z4780 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6254,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z615,Z3797,Z7456,Z615⟩,⟨(R u32 Z1407 32),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2210 u47 47),Z5678,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2929 57),Z6519,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z935,(R (R Z4047 u14 14) u78 78),Z7810,Z935⟩,⟨Z1594,(R Z4971 u79 79),Z1594,Z1594⟩,⟨(R Z2395 u106 106),Z5792,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3170 64),Z6785,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33248 ok33248)
