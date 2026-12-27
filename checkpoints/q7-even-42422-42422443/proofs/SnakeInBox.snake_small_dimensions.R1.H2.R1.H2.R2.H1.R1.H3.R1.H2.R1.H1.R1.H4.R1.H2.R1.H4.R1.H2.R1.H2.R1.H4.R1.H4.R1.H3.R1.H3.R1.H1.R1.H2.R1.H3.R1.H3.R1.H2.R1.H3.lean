import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 1135023666007539758) (lf 15637881001) (lf 15637881001)) (node (lf 14966988999) (lf 6051207674188580175886) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 999920075367235632) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 1080983764853276677) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 139654889193526) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 7969714097152671875092) (lf 134705007206597) (lf 134705007206597)) (lf 16712130791)) (node (node (lf 117110136283283) (lf 98967723868206) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 1130506871300915232) (lf 12416622761) (lf 12416622761)) (node (lf 8265118743802991411352) (lf 8191327228716233981974) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3195139)) (node (node (lf 53328528777233) (lf 16913399920) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548449) (lf 5903633720499123699724) (lf 1548449) (lf 1548449)) (node (lf 15101206689) (lf 7969840204539308245024) (lf 15101206689) (lf 15101206689)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1035926877187260468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192777) (lf 6936723447322287325198) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145137) (lf 8560145037491505184828) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961448974183116652550) (lf 15435874332) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 9150566961834990714964) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 6936804515414115024916) (lf 52232641372183) (lf 52232641372183)) (lf 136905775456441)) (node (node (lf 117657878806662) (lf 139650057355316) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399583387) (lf 1130525564609478712) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868826) (lf 7010510430214329516058) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162383)) (node (node (lf 801734203301724323) (lf 954857684640120876) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1614019) (lf 8559982881516640485388) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 1044956070567280672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 8855419039062914973748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 990910674807488526) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 990910679236673616) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 1144013269854748700) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1135043459901489238) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8191327227616722354196) (lf 122609976533143) (lf 122609976533143)) (lf 2072827)) (node (node (lf 10805780629) (lf 136351925076026) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1130525566220091472) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 8191201130125690634266) (lf 15101321435) (lf 15101321435)) (lf 3293463)) (node (node (lf 30239724199971) (lf 8855419034664868462636) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503909063) (lf 6789194529629104635916) (lf 15503909063) (lf 15503909063)) (node (lf 13282196222757367775272) (lf 1044956070835716132) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424597))) (node (node (node (lf 1384583) (lf 16643981319) (lf 1384583) (lf 1384583)) (node (lf 96218744414351) (lf 1008922871206674486) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544182333624451366932) (lf 7010456383720266088468) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16980549813)) (node (node (lf 10403094675) (lf 1144034160575987740) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 846758100450377748) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 7010501420816051503126) (lf 66526963769417) (lf 66526963769417)) (lf 17114783935)) (node (node (lf 119859250946186) (lf 123159932829786) (lf 119859250946186) (lf 119859250946186)) (node (lf 1432213954964701230) (lf 990869992742436876) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025212121) (lf 6494001599448057430048) (lf 123710025212121) (lf 123710025212121)) (lf 3260711)) (node (node (lf 3825541159) (lf 963865983540707374) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 990900779068473356) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8191183127821809025072) (lf 811051) (lf 811051)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3539315) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 8486484154289517969454) (lf 3959808043) (lf 3959808043)) (node (lf 14966988943) (lf 5903651735997144842254) (lf 14966988943) (lf 14966988943)) (node (lf 2089199) (lf 7674692312553558081592) (lf 2089199) (lf 2089199))) (node (node (lf 24740957888523) (lf 138553095921754) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686381) (lf 9150539925943575281722) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 6936714443421567451156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 7822230218758660702340) (lf 119858445107246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614280857) (lf 1130522264463933472) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187708924056) (lf 6493974574551758274586) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3416479)) (node (node (lf 1297089471455625232) (lf 17047715966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1450145) (lf 990874390789013516) (lf 1450145) (lf 1450145)) (node (lf 811043) (lf 990896382364074016) (lf 811043) (lf 811043)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 9371783757939645825076) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712329) (lf 7674638246268285353998) (lf 1712329) (lf 1712329)) (node (lf 958547) (lf 8191291220809935880252) (lf 958547) (lf 958547))) (node (node (lf 783705509597364358) (lf 17046683676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 1135030265627541588) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 7010609506107596963860) (lf 119311441748167) (lf 119311441748167)) (lf 16712114361)) (node (node (lf 3825410071) (lf 14630469686) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 1130522266342981692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 7010555466210603302938) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 10773096719422698307588) (lf 1135009372221947948) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1745093) (lf 6936696424625011425292) (lf 1745093) (lf 1745093)) (node (lf 135805324288199) (lf 6936768495413189017636) (lf 135805324288199) (lf 135805324288199)) (lf 3162439))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1135030263480057908) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 5682272796012252938260) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1044956074325377112) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1008922871206674460) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 1135033564565127258) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 5903651740395191353366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980549853)) (node (node (lf 14563942553) (lf 119860995244116) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 138003609256030) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 990906277566218266) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 88859811120682653817520134) (lf 8855446056262632734764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 990888684440387596) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 7674674288259443916838) (lf 15638257865) (lf 15638257865)) (lf 3178841))) (node (node (node (lf 1646737) (lf 2064391) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1035945568885194806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486509076) (lf 7969687075554907602964) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023543)) (node (node (lf 12013723795) (lf 138553900974108) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1130525562193559572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 990883187553255446) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17114833145)) (node (node (lf 18143888236557) (lf 16913219674) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 6124985642184786214924) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 6789194540624220913696) (lf 15101321433) (lf 15101321433)) (lf 3359023)) (node (node (lf 7046766629) (lf 1116988373153005614) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 8191327223218675843084) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 7674692308155511570480) (lf 2056363) (lf 2056363)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 8486511175887282241582) (lf 11611234467) (lf 11611234467)) (node (lf 16040648847) (lf 990876589946519566) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 990910677626060856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652990688889487364) (lf 11677319196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 9371954898024021098554) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 6494001592850987663380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66527500640313)) (node (node (lf 10256632912558071889926) (lf 16912859182) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 846773493613166640) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 7305631313796454940698) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227913)) (node (node (lf 1335331) (lf 1135002775152082988) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 6789095450437302304780) (lf 14161584323) (lf 14161584323)) (node (lf 16376463556) (lf 7969876233336327274528) (lf 16376463556) (lf 16376463556)) (lf 3506491))) (node (node (node (lf 303109) (lf 131948911755269) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 7305739393590442262542) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 1044956072446328892) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 138550008184860) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 9372026969911710318676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 8191201126827155750932) (lf 122610110881943) (lf 122610110881943)) (lf 16712016089)) (node (node (lf 5972893717) (lf 2064438) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 972881979761164350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 6936804518712649908250) (lf 16980353237) (lf 16980353237)) (lf 3227925)) (node (node (lf 11611185315) (lf 8486457131592242069548) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 7969714092754625363980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365787996358) (lf 990893084097576996) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3293511))) (node (node (node (lf 335889) (lf 14630838362) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1144052855897833524) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 7010438369321756573716) (lf 14698569923) (lf 14698569923)) (lf 8121131061)) (node (node (lf 14027071633) (lf 981902372551442460) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1144052858850623584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 990876590483390486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054572732)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 5903597691702104670220) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 999920073890840602) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 783718705347707014) (lf 1144052855360962604) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 7010609501709550452748) (lf 5973286981) (lf 5973286981)) (node (lf 16175145129) (lf 7674701309857208188966) (lf 16175145129) (lf 16175145129)) (lf 3342681))) (node (node (node (lf 7379454317793767374980) (lf 1008901983103090734) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1080983764853276726) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 6051252713483388846100) (lf 121510330785941) (lf 121510330785941)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1130517865746268182) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764505) (lf 6936804516513626652694) (lf 119311441764505) (lf 119311441764505)) (lf 2089185)) (node (node (lf 33537051025421) (lf 136354475212896) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 7010429357724455305228) (lf 1564861) (lf 1564861)) (node (lf 123709890961617) (lf 990888685782564896) (lf 123709890961617) (lf 123709890961617)) (lf 3260721)) (node (node (lf 11342766245) (lf 8264979110216524578862) (lf 11342766245) (lf 11342766245)) (node (lf 14027366541) (lf 6051198666989325418510) (lf 14027366541) (lf 14027366541)) (node (lf 7584211047) (lf 8560136023695180660784) (lf 7584211047) (lf 7584211047)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 1135039059170557998) (lf 12550791339) (lf 12550791339)) (node (lf 130855843971214) (lf 7969714093854136991758) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194345) (lf 7674701321951836094524) (lf 16175194345) (lf 16175194345))) (node (node (lf 11611021453) (lf 14227767324) (lf 11611021453) (lf 11611021453)) (node (lf 12550840499) (lf 8043744303011894837332) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 7010555462912068419604) (lf 52232775721031) (lf 52232775721031)) (lf 16712130793)) (node (node (lf 10256777044238822162438) (lf 123157382692916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178115550791936065562) (lf 138003474677808) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 8191075029336124031002) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 12013838499) (lf 8043591158634331406380) (lf 12013838499) (lf 12013838499)) (node (lf 1459205866317692932) (lf 7674539165976971395084) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16376168612) (lf 8191291205416773091360) (lf 16376168612) (lf 16376168612)) (lf 3162431))) (node (node (node (lf 1351813) (lf 11543830572) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 1135024765921837108) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 8191201123528620867598) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1044956072580546622) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 954862082686615580) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 9150566962934502342742) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 990900779605344276) (lf 122609976631495) (lf 122609976631495)) (lf 9187586568371679461560)) (node (node (lf 10268893333) (lf 119859250413626) (lf 10268893333) (lf 10268893333)) (node (lf 33539064438813) (lf 1130517868967493702) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 7231970438291049119770) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 6641602578041397330052) (lf 9150548925446248644652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 8191093036038052151308) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720617126) (lf 8191201135623248773156) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293521))) (node (node (node (lf 598057) (lf 15435874309) (lf 598057) (lf 598057)) (node (lf 97318524510375) (lf 1116994970222805046) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972369429) (lf 6125012668180596998164) (lf 48933972369429) (lf 48933972369429)) (lf 16712114389)) (node (node (lf 1543675923) (lf 1008926169741606940) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 138003474382860) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 7010483406417541988374) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902398014)) (node (node (lf 120409073868939) (lf 123159664394326) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576148527) (lf 6936615359831718608908) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 6493992592248802672672) (lf 53332287299617) (lf 53332287299617)) (lf 3260709)) (node (node (lf 1035923583015338118) (lf 8043591159733843034158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 8191201122429109239820) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 990910676418101286) (lf 909411) (lf 909411)) (lf 3473755))) (node (node (node (lf 9597722763) (lf 981901275925528660) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1144037459110920246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510599237781) (lf 6936696429023057936404) (lf 121510599237781) (lf 121510599237781)) (lf 7986798679)) (node (node (lf 83417800140907063963435012) (lf 123156845821996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 120956614631450) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762026649) (lf 990895282181341206) (lf 136903762026649) (lf 136903762026649)) (lf 2040049)) (node (node (lf 33537050976269) (lf 136354877866086) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564833) (lf 990873291277369356) (lf 1564833) (lf 1564833)) (node (lf 123709890896033) (lf 990893083829141536) (lf 123709890896033) (lf 123709890896033)) (lf 3391797)) (node (node (lf 11879653541) (lf 8043735274921919152174) (lf 11879653541) (lf 11879653541)) (node (lf 13960249484) (lf 7010429358823966933006) (lf 13960249484) (lf 13960249484)) (node (lf 7449927727) (lf 990906279042613296) (lf 7449927727) (lf 7449927727)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 8560118009301034123428) (lf 8265105211006091182126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040730823) (lf 6124994650483552600078) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 1044956071641022512) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 1080983766262743130) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 7896161328929044070458) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 990879888884105236) (lf 121510330671253) (lf 121510330671253)) (lf 16712130775)) (node (node (lf 117110136316053) (lf 11677384750) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1130511269347491872) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843240088) (lf 999920073622405142) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260675)) (node (node (lf 1297054836503805968) (lf 139654083887216) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12416589985) (lf 6124994649384040972300) (lf 12416589985) (lf 12416589985)) (node (lf 8302034753247350751392) (lf 990895282852429856) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 138550545137716) (lf 1417261) (lf 1417261)) (node (lf 1513262256791027728) (lf 990883187016384526) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132506789224625) (lf 7969876248729490063420) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1215997189231337478) (lf 16107044892) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 837768498751226002) (lf 1135026967092609108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 65426780905495) (lf 7674674278363839266836) (lf 65426780905495) (lf 65426780905495)) (lf 136905775325369)) (node (node (lf 1253401) (lf 12482723894) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1130511271226540092) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890978005) (lf 990883187821690906) (lf 123709890978005) (lf 123709890978005)) (lf 3211535)) (node (node (lf 1351717) (lf 981879282806997036) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 6125039685380314759180) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563297027211302) (lf 8560289137286418513952) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205))) (node (node (node (lf 581639) (lf 442373) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 1135026964945125428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430150867) (lf 8191327224318187470862) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 999920077514719312) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 126450682740764) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 8486511200076538052698) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 999920073488187412) (lf 135804653068439) (lf 135804653068439)) (lf 2089211)) (node (node (lf 12416393365) (lf 16912957498) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 120960775381080) (lf 12685107373) (lf 12685107373)) (node (lf 15101321431) (lf 8560136011600552755226) (lf 15101321431) (lf 15101321431)) (lf 3326231)) (node (node (lf 56628540203047) (lf 9150566939844758159404) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 6936768482219049484300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605859799080) (lf 6936768496512700645414) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3408215))) (node (node (node (lf 1646727) (lf 16644104312) (lf 1646727) (lf 1646727)) (node (lf 105015105904783) (lf 1080980466318344246) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623764) (lf 7231817312605183361044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007253)) (node (node (lf 12013707411) (lf 1080987063388209180) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1130511268542185492) (lf 65424767508503) (lf 65424767508503)) (node (lf 103971162662587912732344344) (lf 6936723451720333836310) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114718431)) (node (node (lf 981886983751221386) (lf 126458467762266) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964668462) (lf 5682263784414951669772) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101321437) (lf 7010510433512864399392) (lf 15101321437) (lf 15101321437)) (lf 3309863)) (node (node (lf 7046766631) (lf 981880382318624814) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 990906276626694156) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 7010609521500759752752) (lf 614443) (lf 614443)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 8855419035764380090414) (lf 3959775267) (lf 3959775267)) (node (lf 16040730767) (lf 6125012664882062114830) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 990895284463042616) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 138553095938138) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 8043744288718243676218) (lf 16174686377) (lf 16174686377)) (node (lf 8117540287063797563540) (lf 7231862348601457147924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050661371723990)) (node (node (lf 954862087049461892) (lf 123156980039726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622825) (lf 138003474546720) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 6789122479731647971354) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 10625756950164750401552) (lf 6641611587432091074604) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 855787295642878112) (lf 5903651734897633214476) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16443580613) (lf 8191210140623480274976) (lf 16443580613) (lf 16443580613)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 229381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 8043735278220454035508) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843409) (lf 7969786151448175050766) (lf 1843409) (lf 1843409)) (node (lf 958515) (lf 990910677894496316) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 810742494416699420) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9371954912317672259668) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 7674692292762348781588) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238745)) (node (node (lf 5972893719) (lf 15033172022) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 138003474776124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 7969786158045244817434) (lf 139103053766869) (lf 139103053766869)) (lf 3326223)) (node (node (lf 10773132748219717271556) (lf 7896161321232462676012) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 7010483400919983849484) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8191147092427720228900) (lf 135805324288167) (lf 135805324288167)) (lf 3211591))) (node (node (node (lf 1630343) (lf 14227767301) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 1135033562014990388) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 5903633724897170210836) (lf 14698602707) (lf 14698602707)) (node (lf 1126035163149123762) (lf 1044957174105440350) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 11879456909) (lf 1035944469373550620) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1135039062123348058) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 6125012669280108625942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980549821)) (node (node (lf 14564139161) (lf 123159530176596) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 138004280344680) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587355) (lf 8191291202118238208026) (lf 17114587355) (lf 17114587355)) (lf 3211553)) (node (node (lf 88859811120685952419553286) (lf 1135030262943186988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 8191147079233580695564) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 7010609516003201613862) (lf 136905372803303) (lf 136905372803303)) (lf 3211609))) (node (node (node (lf 1384601) (lf 2064519) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1117010363385823286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237843) (lf 990876590349172756) (lf 121510599237843) (lf 121510599237843)) (lf 8523817079)) (node (node (lf 14161207443) (lf 138554572144668) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1130491477466808342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 6936768487716607623190) (lf 123709622509781) (lf 123709622509781)) (lf 2089213)) (node (node (lf 33537319477275) (lf 139652607492186) (lf 33537319477275) (lf 33537319477275)) (node (lf 140200551866543) (lf 6493920523659648335884) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179297) (lf 6936768493214165762080) (lf 123710025179297) (lf 123710025179297)) (lf 3457327)) (node (node (lf 3825606697) (lf 138550142484526) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 999920072951316492) (lf 15638077641) (lf 15638077641)) (node (lf 16779165866) (lf 7969840213335401267248) (lf 16779165866) (lf 16779165866)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 8855446057362144362542) (lf 12550774955) (lf 12550774955)) (node (lf 16040845455) (lf 6125039686479826386958) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992464) (lf 8191327247407931654200) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652997286160605188) (lf 12080021532) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691421747) (lf 1135039059975864378) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 6936723450620822208532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13872496543863466164312)) (node (node (lf 10256777027746147745798) (lf 139649654702126) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 846773495223779376) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 7674566195271317061658) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681)) (node (node (lf 2617548835) (lf 9371729710346070769708) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 6936669403027247153164) (lf 14161600707) (lf 14161600707)) (node (lf 16376463524) (lf 990900780410650656) (lf 16376463524) (lf 16376463524)) (lf 3522875))) (node (node (node (lf 565253) (lf 131948911755271) (lf 565253) (lf 565253)) (node (lf 103915460059301) (lf 1135023666410192948) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948553) (lf 990893082621181966) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 990906279982137406) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 1144008871808172060) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 1135043459767271508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 8560136008302017871892) (lf 135804250415303) (lf 135804250415303)) (lf 16712016057)) (node (node (lf 3825475609) (lf 17046683702) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 138003474792510) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 7969822186842263846938) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3277077)) (node (node (lf 12148056227) (lf 9150539918246993887276) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504451858438) (lf 990879888347234316) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1108016365787996326) (lf 7674692301558441803812) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342663))) (node (node (node (lf 598033) (lf 15033171973) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 954865381221548086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 7969669061156398088212) (lf 14698569875) (lf 14698569875)) (lf 7852433461)) (node (node (lf 14027202705) (lf 1008923970718318620) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1135039062928654438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8559982887014198624278) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 50031738707987) (lf 16913170516) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971885) (lf 6051171644292049518604) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 1044956070164627482) (lf 53332690018385) (lf 53332690018385)) (lf 3178789)) (node (node (lf 8486285992611741450374) (lf 810743594062610478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 7674692288364302270476) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 990896382766727206) (lf 16712016073) (lf 16712016073)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 1080959577141149742) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 1117012562409111606) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 6125039689778361270292) (lf 117112149942421) (lf 117112149942421)) (lf 8523800679)) (node (node (lf 1220629) (lf 11543167020) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 138003474464790) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 7674674279463350894614) (lf 136903762043081) (lf 136903762043081)) (lf 2072825)) (node (node (lf 18143888187405) (lf 16913268832) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 7231790286609372577804) (lf 12819308705) (lf 12819308705)) (node (lf 15101305049) (lf 8191147090228696973344) (lf 15101305049) (lf 15101305049)) (lf 3309873)) (node (node (lf 11879653543) (lf 8855274920576303972398) (lf 11879653543) (lf 11879653543)) (node (lf 14832771213) (lf 6124985643284297842702) (lf 14832771213) (lf 14832771213)) (node (lf 8523751535) (lf 990896383437815856) (lf 8523751535) (lf 8523751535)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9372062977818008420398) (lf 11745452171) (lf 11745452171)) (node (lf 130856783577230) (lf 990879888481452046) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175194321) (lf 7969849227131725791292) (lf 16175194321) (lf 16175194321))) (node (node (lf 774698310208405636) (lf 14362001436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1135024768069320788) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 7969786154746709934100) (lf 52232775720983) (lf 52232775720983)) (lf 16712130777)) (node (node (lf 83573018345606) (lf 131953475846196) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124557991190806554) (lf 1130525564072607792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967399051474) (lf 8560009910810986151962) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244301)) (node (node (lf 11476983971) (lf 8264952087519248678956) (lf 11476983971) (lf 11476983971)) (node (lf 11953868501719538221060) (lf 7969687071156861091852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 990910676015448096) (lf 1892455) (lf 1892455)) (lf 3309887))) (node (node (node (lf 1613957) (lf 11677319173) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 9371909858729212428340) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 990896381156114446) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7969885260326791331908) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 981883680853491740) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1135026967226826838) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 990906277163565076) (lf 122609976631447) (lf 122609976631447)) (lf 1040507)) (node (node (lf 10805780631) (lf 123157785346106) (lf 10805780631) (lf 10805780631)) (node (lf 33538661785629) (lf 972891875365814352) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 7674692296060883664922) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 1368103) (lf 1135024765384966188) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 6936723446222775697420) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 8191210142822503530532) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 15436144742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 138550947823670) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 6493947549655459119124) (lf 48933972254741) (lf 48933972254741)) (lf 16712114357)) (node (node (lf 1812111379) (lf 1035947767908483100) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 1130525561656688652) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 7969714098252183502870) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544365527102)) (node (node (lf 102264984453258) (lf 136353804124246) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 7010402336126691033100) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 6789140497428692369440) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 1384489) (lf 1135006073821233198) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8560136003903971360780) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 8191327237512327004198) (lf 909387) (lf 909387)) (lf 3490139))) (node (node (node (lf 10403029131) (lf 981901276059746388) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 138553900974134) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 7010483405318030360596) (lf 134704738771141) (lf 134704738771141)) (lf 7986798647)) (node (node (lf 83418980732527781374738436) (lf 136350985551916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94300641405253634983526424) (lf 138003474497562) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930377) (lf 7674701301061115166742) (lf 136904298930377) (lf 136904298930377)) (lf 2040033)) (node (node (lf 10478020867438799962132) (lf 16913317990) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12685090977) (lf 8191020978444014092300) (lf 12685090977) (lf 12685090977)) (node (lf 15101304993) (lf 8191183119025716002848) (lf 15101304993) (lf 15101304993)) (lf 3424565)) (node (node (lf 12416524453) (lf 8265096203806836424750) (lf 12416524453) (lf 12416524453)) (node (lf 14765654156) (lf 7305577264003856629774) (lf 14765654156) (lf 14765654156)) (node (lf 8523735087) (lf 8191291214212866113584) (lf 8523735087) (lf 8523735087)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 1135024765519183918) (lf 3154485291) (lf 3154485291)) (node (lf 14027382927) (lf 6936651389728249266190) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 8560289146082511536176) (lf 1958119) (lf 1958119))) (node (node (lf 765696608578928779) (lf 1080983764853276679) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11879686313) (lf 8265096210403906191418) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 8191075026037589147668) (lf 134705007206549) (lf 134705007206549)) (lf 17114783975)) (node (node (lf 810731505810817156) (lf 102266258800686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 1130512368859136032) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 1044956069896192022) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293443)) (node (node (lf 10625756950164750401552) (lf 16913465464) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1515697) (lf 6936651388628737638412) (lf 1515697) (lf 1515697)) (node (lf 843875) (lf 8191201133424225517600) (lf 843875) (lf 843875)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 1144013269854765108) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513271052884049936) (lf 6936768483318561112078) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16174948529) (lf 7969930291925018607676) (lf 16174948529) (lf 16174948529))) (node (node (lf 11745239183) (lf 16643981340) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 8486511196778003169364) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7969822183543728963604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712114409)) (node (node (lf 1677910037) (lf 14227767350) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1130517868296405052) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 6789194537325686030362) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 29140078338083) (lf 1144008871808253996) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646789) (lf 6493974566855176880140) (lf 1646789) (lf 1646789)) (node (lf 131407277777095) (lf 6936723459416915230756) (lf 131407277777095) (lf 131407277777095)) (lf 3260741))) (node (node (node (lf 1171591) (lf 442375) (lf 1171591) (lf 1171591)) (node (lf 846771849111306380) (lf 9371927873127721943092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 999920073085534222) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1044956073788506192) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 138550947823644) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 8855446081551400173658) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1044956069761974292) (lf 135804116066455) (lf 135804116066455)) (lf 2056411)) (node (node (lf 14563877013) (lf 139650460008506) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 138003475005528) (lf 16980091067) (lf 16980091067)) (node (lf 17114603743) (lf 990896381961420826) (lf 17114603743) (lf 17114603743)) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 1135026964408254508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 7010555458514021908492) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 990888686185218086) (lf 16175145191) (lf 16175145191)) (lf 3424599))) (node (node (node (lf 1253521) (lf 2064389) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1117009263874179126) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974708232082422267924) (lf 7305604288900155785236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007221)) (node (node (lf 14161191059) (lf 138553498271772) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1130517865612050452) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 7305658333195195957270) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17114587327)) (node (node (lf 981886983751221386) (lf 131956025983066) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 5903624713299868942348) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 7969741125347505913888) (lf 123710025212065) (lf 123710025212065)) (lf 3326247)) (node (node (lf 3288670245) (lf 1008901980485500974) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 8191291194421656813580) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 7231970450385677025328) (lf 2056431) (lf 2056431)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 3959775243) (lf 9150566940944269787182) (lf 3959775243) (lf 3959775243)) (node (lf 16040845511) (lf 6936669404126758780942) (lf 16040845511) (lf 16040845511)) (node (lf 1958063) (lf 7674701319752812838968) (lf 1958063) (lf 1958063))) (node (node (lf 80999653353768227677749252) (lf 1144034161180262490) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 8855419042361449857082) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 7674584206371291693076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 954862087250813060) (lf 131953073193006) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622809) (lf 1130525562998865952) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844703002698) (lf 6936696432321592819738) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178761)) (node (node (lf 15100813457) (lf 783720896786710572) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 6125012663782550487052) (lf 4765294659) (lf 4765294659)) (node (lf 16443580581) (lf 8560145022098342395936) (lf 16443580581) (lf 16443580581)) (lf 3440955))) (node (node (node (lf 106501) (lf 229383) (lf 106501) (lf 106501)) (node (lf 90673421184014633310388236) (lf 8265096207105371308084) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1974481) (lf 990888684574605326) (lf 1974481) (lf 1974481)) (node (lf 974947) (lf 8191327249606954909756) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 94561624227868) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 9150621005030519259220) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 7969840197942238478356) (lf 122610110881991) (lf 122610110881991)) (lf 136905641238713)) (node (node (lf 2214797333) (lf 16107044918) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 1130525564877914172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 990888685379911706) (lf 16980353243) (lf 16980353243)) (lf 3178773)) (node (node (lf 10773132750418941878276) (lf 8043735273822407524396) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12027664485213765386246) (lf 7305631306099873546252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 6936804524210208047140) (lf 128108608413863) (lf 128108608413863)) (lf 3227975))) (node (node (node (lf 335877) (lf 14228185172) (lf 335877) (lf 335877)) (node (lf 26941189316623) (lf 1135039059573211188) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 6789077440436839301140) (lf 14430134467) (lf 14430134467)) (lf 2007157)) (node (node (lf 14026940557) (lf 1080980466318344220) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 9372026973210245202010) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 6936669408524805292054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980353213)) (node (node (lf 7969822190145161576596) (lf 126458065109076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058221) (lf 1130531064717836382) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 990910675612794906) (lf 17114587351) (lf 17114587351)) (lf 3244321)) (node (node (lf 127005338443943) (lf 1135033561478119468) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 6936804511016068513804) (lf 7047028807) (lf 7047028807)) (node (lf 16712081641) (lf 990895283255083046) (lf 16712081641) (lf 16712081641)) (lf 3227993))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 138552827101238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 8191048004439824875540) (lf 119311307530437) (lf 119311307530437)) (lf 8121147495)) (node (node (lf 12013756563) (lf 138555109081116) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1130494776001740822) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 990888685111476246) (lf 119311441764553) (lf 119311441764553)) (lf 2089209)) (node (node (lf 15944730714125) (lf 126458870415456) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044462) (lf 6789068428839538032652) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321425) (lf 7674638256163890004000) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 7046832169) (lf 7822257252446690033710) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1044956069225103372) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 990895283926171696) (lf 7584194605) (lf 7584194605)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 9371954891426951331886) (lf 11611234443) (lf 11611234443)) (node (lf 130856783577286) (lf 6493974567954688507918) (lf 130856783577286) (lf 130856783577286)) (node (lf 13577312605488510992432) (lf 999920075904106552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731940491) (lf 442396) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 9372062984415078187066) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 7010510426915794632724) (lf 1761367) (lf 1761367)) (lf 13872496543863466164280)) (node (node (lf 84023517546404981246148614) (lf 12080037940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 1130506872374657072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 7969714100451206758426) (lf 122610379350227) (lf 122610379350227)) (lf 3293449)) (node (node (lf 11208532131) (lf 7822230229749414133804) (lf 11208532131) (lf 11208532131)) (node (lf 115462010077379) (lf 7010456379322219577356) (lf 115462010077379) (lf 115462010077379)) (node (lf 15570862244) (lf 7969930276531855818784) (lf 15570862244) (lf 15570862244)) (lf 3277117))) (node (node (node (lf 1155205) (lf 16911663109) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 8043744285419708792884) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 7674692289463813898254) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 990910678028714046) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 138550142418972) (lf 2214731789) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 8265123247394833252438) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 990896381558767636) (lf 119311441649815) (lf 119311441649815)) (lf 16711884985)) (node (node (lf 5972959257) (lf 116560715481146) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 1130525565012131902) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 990893083426488346) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 11611218085) (lf 1135023665873322028) (lf 11611218085) (lf 11611218085)) (node (lf 12027736550504384708614) (lf 8191075021639542636556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071984270166769830) (lf 7969840206738331500580) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3244369))) (node (node (node (lf 335897) (lf 15033171975) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 981886979388424246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8043744303020015894674) (lf 990874391325884436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980582645)) (node (node (lf 7674638256168252850316) (lf 138552827101212) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1144052859253276774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 6125039690877872898070) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529118)) (node (node (lf 50031738707979) (lf 139652204838996) (lf 50031738707979) (lf 50031738707979)) (node (lf 1135011022429913260) (lf 6124958620587021942796) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 8560289133987883630618) (lf 53332690018337) (lf 53332690018337)) (lf 3195173)) (node (node (lf 1035920284480454790) (lf 6862999539014284247086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 7969840193544191967244) (lf 5973352521) (lf 5973352521)) (node (lf 16712016041) (lf 7969930279830390702118) (lf 16712016041) (lf 16712016041)) (lf 3391835))) (node (node (node (lf 1812045835) (lf 1080962874132037639) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 1035951066443415606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 6493974571253223391252) (lf 121510599237829) (lf 121510599237829)) (lf 8523800663)) (node (node (lf 46731190542357) (lf 102266124582956) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 1130506870898262042) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 990893083158052886) (lf 136903762043033) (lf 136903762043033)) (lf 2072817)) (node (node (lf 33537319477269) (lf 139653010145376) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564857) (lf 7674512144379207122956) (lf 1564857) (lf 1564857)) (node (lf 123709890961569) (lf 6936804522011184791584) (lf 123709890961569) (lf 123709890961569)) (lf 3326257)) (node (node (lf 12416524455) (lf 9150422825756193669166) (lf 12416524455) (lf 12416524455)) (node (lf 14832672909) (lf 6493920524759159963662) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 8191210149419573297200) (lf 7584210991) (lf 7584210991)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1144052855495180334) (lf 12550758563) (lf 12550758563)) (node (lf 130856783495310) (lf 7010501416418004992014) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194289) (lf 990896384243122236) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 14630469660) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 8486484175180238897236) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 990888684977258516) (lf 48934106488855) (lf 48934106488855)) (lf 16712130745)) (node (node (lf 963853893275631750) (lf 136351522422836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648939) (lf 1130506872911527992) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967399051418) (lf 7969732114849716273178) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3260685)) (node (node (lf 12013854883) (lf 8855247897879028072492) (lf 12013854883) (lf 12013854883)) (node (lf 1459212463588810756) (lf 990876589812301836) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 57731273252903) (lf 8191327234213792120864) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 122887) (lf 11678048302) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 8265123228703135580212) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 990900779202691086) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 999920076709412932) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1008905279020367900) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 9371927891819419615318) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 8191291198819703324692) (lf 118211661586583) (lf 118211661586583)) (lf 1007707)) (node (node (lf 12416393367) (lf 126456320278586) (lf 12416393367) (lf 12416393367)) (node (lf 11658617006051033448476) (lf 1130522267685158992) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 69825364451415) (lf 7969840201240773361690) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 30239724216359) (lf 8265123224305089069100) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777987) (lf 7010510422517748121612) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 990910676283883556) (lf 66528037642343) (lf 66528037642343)) (lf 3375445))) (node (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 1144016568389681206) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610133) (lf 6789095454835348815892) (lf 64327403610133) (lf 64327403610133)) (lf 2072821)) (node (node (lf 1812127763) (lf 1080983764853276700) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1130525561790906382) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769429) (lf 990879889018322966) (lf 66526963769429) (lf 66526963769429)) (lf 115457101795695841518534718)) (node (node (lf 119857170497674) (lf 16913186902) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705583) (lf 7305550241306580729868) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315872) (lf 6936714450018637217824) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162407)) (node (node (lf 2751782949) (lf 9371756733043346669614) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 990896381021896716) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 999920074696146982) (lf 909355) (lf 909355)) (lf 3539291))) (node (node (node (lf 11476770955) (lf 1008922873824018516) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849709) (lf 138555109081142) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 7305631310497920057364) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 83418980840614172431630340) (lf 16912842796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 1130525562596212762) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930329) (lf 990906277297782806) (lf 136904298930329) (lf 136904298930329)) (lf 1974497)) (node (node (lf 10478020865789331144716) (lf 139653412798566) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548473) (lf 8559955859918876213260) (lf 1548473) (lf 1548473)) (node (lf 15101272273) (lf 7010609512704666730528) (lf 15101272273) (lf 15101272273)) (lf 3473717)) (node (node (lf 15637749925) (lf 8855392014166615818286) (lf 15637749925) (lf 15637749925)) (node (lf 14765555852) (lf 990873291411587086) (lf 14765555852) (lf 14765555852)) (node (lf 16175194343) (lf 990910677089189936) (lf 16175194343) (lf 16175194343)) (lf 3457393))))) (node (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (node (lf 3959791659) (lf 8265123225404600696878) (lf 3959791659) (lf 3959791659)) (node (lf 16040845521) (lf 7305586271203111387150) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 7010609525898806263864) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1080983766396960858) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8855392020763685584954) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 8560009907512451268628) (lf 134704470204565) (lf 134704470204565)) (lf 17114783959)) (node (node (lf 954846693886673028) (lf 116559910174766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614280873) (lf 1130517866417356832) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843141784) (lf 6125039693076896153626) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326211)) (node (node (lf 1297089471455658008) (lf 139654620758136) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1515681) (lf 7010438364923710062604) (lf 1515681) (lf 1515681)) (node (lf 811075) (lf 8560136014899087638560) (lf 811075) (lf 811075)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1135009372758818868) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078722576) (lf 7305703364793423233038) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367650955440) (lf 990906279847919676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11745222795) (lf 2064412) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 8855446078252865290324) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 990893083023835156) (lf 122610110882003) (lf 122610110882003)) (lf 16712114393)) (node (node (lf 2214797335) (lf 14362001462) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 972880880249536572) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 6936768489915630878746) (lf 139103322218715) (lf 139103322218715)) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 7822257251347178405932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295834821) (lf 6789122472035066576908) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 7010510435711887654948) (lf 131407277777063) (lf 131407277777063)) (lf 3342661))) (node (node (node (lf 1237127) (lf 1105974) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 8855446060660679245876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 1044956069359321102) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 999920078051590232) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 981901273039798300) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 9150621008329054142554) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8560289130689348747284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 12416458905) (lf 117661971955796) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 1130525566756962392) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967070935) (lf 8560145018799807512602) (lf 14967070935) (lf 14967070935)) (lf 3473693)) (node (node (lf 88859811084653856798556166) (lf 9371927868729675431980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 7674638245168773726220) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 6936804525309719674918) (lf 16712016103) (lf 16712016103)) (lf 3490135))) (node (node (node (lf 1384593) (lf 2064517) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 981902372551442486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308434414017740820) (lf 7674539170375017906196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443416757)) (node (node (lf 10403111059) (lf 1144037459110920220) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 138003474448404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 7674593214670058078230) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9408965512754617893054)) (node (node (lf 18143888236565) (lf 136354072559706) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325179) (lf 6051198665889813790732) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 990883188224344096) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 3825541157) (lf 1080959575597170734) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 990910674673270796) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 7305757426680649449520) (lf 1958059) (lf 1958059)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 1135026964542472238) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 7010456380421731205134) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 990906279579484216) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 11543085084) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8855234388183685070992) (lf 1135030263882711098) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9002984002601856041108) (lf 990882087907393556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440164409)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 1116994424494424216) (lf 1130506871703568422) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696389844703002650) (lf 7010483408616565243930) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211529)) (node (node (lf 123156108083344) (lf 8855220876281263800364) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 6493947545257412608012) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 7674728328156437577760) (lf 15637979301) (lf 15637979301)) (lf 3473723))) (node (node (node (lf 172037) (lf 1105948) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 8486457135990288580660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712273) (lf 8191147080333092323342) (lf 1712273) (lf 1712273)) (node (lf 974931) (lf 999920076172542012) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 837764092583575580) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 1135039061720694868) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 990895282047123476) (lf 135804653084887) (lf 135804653084887)) (lf 136905641107641)) (node (node (lf 3825410069) (lf 16643981366) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 891817186468347966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 8191147086930162090010) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 99517413499043) (lf 8265096202707324796972) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736542807803314182) (lf 7674566187574735667212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 7674674287159932289060) (lf 135805189808295) (lf 135805189808295)) (lf 3260743))) (node (node (node (lf 204817) (lf 14362402902) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 1135043457619787828) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 6936651393026784149524) (lf 14430134419) (lf 14430134419)) (lf 8121131093)) (node (node (lf 11879587985) (lf 138552692867100) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1144052858447970394) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 7010456384819777716246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664395965)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 5534662810227242549260) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 8191327230915257237530) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277089)) (node (node (lf 127005338427555) (lf 1135039059036340268) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 990893082486964236) (lf 5436416069) (lf 5436416069)) (node (lf 16175145161) (lf 8191201136722760400934) (lf 16175145161) (lf 16175145161)) (lf 3277145))) (node (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1035947767908483126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 8559982885914686996500) (lf 119311307530389) (lf 119311307530389)) (lf 8121147479)) (node (node (lf 14161240211) (lf 139654889193500) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 1130506870629826582) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043093) (lf 8191147084731138834454) (lf 136903762043093) (lf 136903762043093)) (lf 2089201)) (node (node (lf 33537051025429) (lf 131956428636256) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819341497) (lf 6936642381429482881036) (lf 12819341497) (lf 12819341497)) (node (lf 123710025113761) (lf 7969786161343779700768) (lf 123710025113761) (lf 123710025113761)) (lf 3244337)) (node (node (lf 7046897705) (lf 8043618181331607306286) (lf 7046897705) (lf 7046897705)) (node (lf 14832771269) (lf 5903624714399380570126) (lf 14832771269) (lf 14832771269)) (node (lf 1957999) (lf 8191201142220318539824) (lf 1957999) (lf 1957999)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 1135033561612337198) (lf 11745452195) (lf 11745452195)) (node (lf 122059750949006) (lf 7674566188674247294990) (lf 122059750949006) (lf 122059750949006)) (node (lf 13577312605488510795824) (lf 1044956072177893432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11610988683) (lf 12482723868) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 1144052856300486714) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 6936768486617095995412) (lf 48934106587159) (lf 48934106587159)) (lf 13872496543863466033208)) (node (node (lf 10256777044238889312262) (lf 102266661453876) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665754) (lf 972874283179769904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 990879889286758426) (lf 122610379350171) (lf 122610379350171)) (lf 3326217)) (node (node (lf 11476967587) (lf 7896017206044386557996) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (node (lf 134155989450916) (lf 990906277968871456) (lf 134155989450916) (lf 134155989450916)) (lf 3309885))) (node (node (node (lf 1220741) (lf 16911663111) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 8855401024664405458996) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 990895281644470286) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 999920076306759742) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 98959670804508) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 8855419057754612645974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 8191210134026410508308) (lf 135804250415255) (lf 135804250415255)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 117660227125306) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 1130517868833275972) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 7010609509406131847194) (lf 53332690034775) (lf 53332690034775)) (lf 3326229)) (node (node (lf 12148121765) (lf 8043744281021662281772) (lf 12148121765) (lf 12148121765)) (node (lf 14430052551) (lf 8560009903114404757516) (lf 14430052551) (lf 14430052551)) (node (lf 1108013067185733798) (lf 990895283120865316) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260753))) (node (node (node (lf 598041) (lf 15033491552) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1008908577555300406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 5903651739295679725588) (lf 1744981) (lf 1744981)) (lf 2040053)) (node (node (lf 1204243) (lf 1144031961552699420) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1130506869958737932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 6789122477532624715798) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 6493893502061884063756) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 6125057710773940551712) (lf 53332689952801) (lf 53332689952801)) (lf 3227941)) (node (node (lf 1035923583082487942) (lf 7822230230848925761582) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 990895281510252556) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579047833768) (lf 990906278371524646) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440987))) (node (node (node (lf 1812062219) (lf 16911876101) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 138553498271798) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007239381) (lf 6789122476433113088020) (lf 134705007239381) (lf 134705007239381)) (lf 8523800631)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 1130517866014703642) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762026697) (lf 7010609507207108591638) (lf 136903762026697) (lf 136903762026697)) (lf 2072801)) (node (node (lf 33537319477261) (lf 131956831289446) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564849) (lf 7969660049559096819724) (lf 1564849) (lf 1564849)) (node (lf 15101305041) (lf 7969822190140798730272) (lf 15101305041) (lf 15101305041)) (lf 3375413)) (node (node (lf 15637749927) (lf 1135009372356165678) (lf 15637749927) (lf 15637749927)) (node (lf 14765654212) (lf 6936642382528994508814) (lf 14765654212) (lf 14765654212)) (node (lf 8523735143) (lf 7969876242132420296752) (lf 8523735143) (lf 8523735143)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 837768490630168628) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 7305649321597894688782) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 8191210156016643063868) (lf 16175145169) (lf 16175145169))) (node (node (lf 1215980696489771014) (lf 15033171996) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550824099) (lf 8855419056655101018196) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 8191147083631627206676) (lf 47834326425623) (lf 47834326425623)) (lf 136905775456473)) (node (node (lf 117657945956486) (lf 16912908340) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916399648923) (lf 138003474743352) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820241050) (lf 6936723453919357091866) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326221)) (node (node (lf 12013887651) (lf 1135006073687015468) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 8191048000041778364428) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 999920074293493792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 8486484157588052852788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5704933395) (lf 990906276760911886) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 999920076843630662) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 138550545121308) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1135039061854912598) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 990910675210141716) (lf 135804653068487) (lf 135804653068487)) (lf 1007675)) (node (node (lf 14563877015) (lf 131953878499386) (lf 14563877015) (lf 14563877015)) (node (lf 1423171020843745308) (lf 138003474939984) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 123710025195735) (lf 990895282449776666) (lf 123710025195735) (lf 123710025195735)) (lf 3277079)) (node (node (lf 56628540153895) (lf 8486484153190006341676) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 990883186882166796) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 999920074561929252) (lf 66528037642281) (lf 66528037642281)) (lf 3391829))) (node (node (node (lf 1253511) (lf 16643981317) (lf 1253511) (lf 1253511)) (node (lf 105015105904807) (lf 981901273039798326) (lf 105015105904807) (lf 105015105904807)) (node (lf 12544308436063486623812) (lf 6936669407425293664276) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16980549845)) (node (node (lf 10134659219) (lf 138553095569436) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 1130491477332590612) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332377) (lf 8191075027137100775446) (lf 53332287332377) (lf 53332287332377)) (lf 17114783967)) (node (node (lf 119859250946194) (lf 139652339056726) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216672815) (lf 7674485122781442850828) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 990882088712699936) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227943)) (node (node (lf 3288670247) (lf 954858784151748654) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 8191210129628363997196) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 6936804530807277813808) (lf 811083) (lf 811083)) (lf 3318163))) (node (node (node (lf 10403045515) (lf 1008926172358901850) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 1144050653250650166) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771093) (lf 7674566191972782178324) (lf 134704738771093) (lf 134704738771093)) (lf 17114800375)) (node (node (lf 83418980840616371656237060) (lf 139649520484396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 1130500274231050272) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843240136) (lf 990910675344359446) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 1144052860462170336)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 5682272791614206427148) (lf 1548465) (lf 1548465)) (node (lf 15101272225) (lf 7674692299359418548256) (lf 15101272225) (lf 15101272225)) (lf 3424567)) (node (node (lf 15637815465) (lf 9150539919346505515054) (lf 15637815465) (lf 15637815465)) (node (lf 120960239304844) (lf 5903633721598635327502) (lf 120960239304844) (lf 120960239304844)) (node (lf 1974511) (lf 8191327243009885143088) (lf 1974511) (lf 1974511)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p27431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e38a805a8e1b1c3c02d47078e1a016a00ac70700291c0e38180148e0b1c1400a47018e0200523c9c7930f3e20a436e43158d7e0c5218dc6bf06350c5e35f831686331afc18c46dd8d761b72288c6bd0a21143635e850c8a1f1af428745138d7a144a762c0471d8930262168c089e23083c788471383e21c4a760c0491d81026e065809a9ca71b047294edf808e3b7a75bc6c71d6d3a5601b8e949d1f07dc7474e9b806e3a6a0e8c04903a1074e02481d283ab01240ea41d9809207621e1c04b07851b9e36186e683af01240eb451d8d8a1472198c6c70661148636285208a371b1428d4f5b8a5a39a2085c0370215041e01b8106820b00dc082411d808e0472090c0470241047e023811e815301140544109806e042208dc0470235043601b810c837300e40dc43298d8e0ca2195c6c706550cb6363832c865f1b1c19746d18d821b4277dc6c51df53d6605480810bd53d5e28b815e87270f0c1c9864a9eab2e04625816d19913d4e10f821d0c963d46226844f00553d3e6e18ddf05c233aa7a6c045009209aa7a5c9730a7225a2567c6bd0d762b3a2e5c6830bfe172c7844f498096132250bc5fb0bee285a792c0231e493d1e1fa85330886123a27ecbdd196a05cc6c444fb89f613f27a2c16702e62e72604c5ff08352fbe6048b5102da2fba7a1c01b003a05727a0c5850bf219ec0e185a09a0f0a2412347678ffe1d9a639cd0918ea05b45d24ba39a0e2e8c0b68c729e7f110429e850e9e7b14f436a4ba997262ea40b68d0c9727059c0b98b929e771afc1048359062939fe73f86349e533ca402d47218bfa16ca04fc03d102e1c8404f4f39807a027a79bc5f70b3d3cd621381890f6e1fdc3a7471190161c4402d47518f7606143ce87509e67109c78acf1500b53cc609e80709e5f1f2439cc8170e7113f627e80709007206c40186349e5b061478fcf1f0e793cae3e5872f90321cba794cf1b0e1d062e3a6818a8e531dcc3ef87289e4f03640894ebd84ee0bf43c1876e8e333af438c4f25878610724f5ca5b13d62a023bfc8130efd201640988050c691de640d87789e471d24790c8170e411f363e68f1f90161d3278ec35915013c6e40c87189e330d6c4f5c35d13d53c5e0688070859b016c16687ce9e2b1c4440587b48eaf202c3ab4161818e01c20afc161003e057a789c28d051601c2788c27d09271804136448b891618ec249451f8a3e17ac2298451042a08440154f0f8d7e0d6c3f347c590261f12786c79f0f253c2e13d826c8fe31ffc3f84ec98d7e0d6c7644f09878216c2783c4410a6e1432782c6730bee1b52781c60d0bd53c061d483fc9dff10b420c4efd87ce01c277dc4450a52147a728c6c71c9e394277cc74f1def0b3402d4e4f8d8e087410f8e4e9deb1d343c1c80b0f053bce0fe85d68f0f1f7c3c34ef18be61b52777c6c704320d941964eed843217aa775c3a907ed3ba631e864909193b9e363821906d6182c19486430dcd3b96269848c8fa7207c3e94e738d8e05647398ee48db71aec36d4ee58d8e087c0ac832e9dc701a4036818e9dc317fc75047e78cee1b62385c70b0fcd3b7e07381208a0717cc33b86d489ff13fc0368502899f111c224802a8993133c32084c88daf17ec35d867706be1b5a76ec5ff0bd53b6e35d86730bee1b5a2d1c5850b453b6630283c10d1216e276bc1f703e2164a3edc70b0fb51f5640d87d48e131c243ea4ed5804e05723f7c7ef10453b4e40e87f88ed317b412986150ed2207c3fc4ed18be63b3e35d86d69d9b086413647ef90261fba129c20504e6094a765c5e70bca0d141944ec9852e0c52763c209052e0c6a762c13f02351b5635d86d49d8719742c9476b8ffe1daa760c1d10c0e0752389c04903a2181c1c142d785fa016c3c282cd8fee1c4a11dc2cd0c7a0b5a04dc0350476026a0c3c12d01b603e40c38ebf8e5e3af640c874a9d7702d40c14eb981ca038c3254eb785320ca275ac6010136086c2f54eb3806e196432d810c9d63190c32484c69d5f129c257864a9d5b00dc0a180709d1f16b41f08e8e9d5719941684ea98092083c10881d282cb3a842f586c502c93a9e0f981f1047d3a960cd82209d473a8c1e18401071e0fda751c3db07ba0fda750c6c71d3f084c2f54e9d8c0a17aa6abc1df03ca355a747c0491d1d3a6e07081049d3307ac17c4e9782b60c942f54e9581c2050c0824e938d8a3a14748c20f0bd53a3e0ea8029078512e625f84b90c953a3602583e100e13a2e222815c9d131b0c342864a9d0f08fc742c03501351d5640c8754870707c4742437b86e60e0c1bd8de29d0b01240ca81d4800b01240f981d68003003c002800100b60eb438687a9902e1ea2741c30b061a01c2740c3eb00e139fe40288130f1939f622285230d8a150428d4e7b80ca140273cc60d08391e2640f87889cef1aec14b86770636396436b4e759cca156a384c709104139ce32485209c9b393429047918d8e084c1a1832c8f171aec3c587910e121c2c41087db0daa176c2884e7186a2090a737c29905a939b639e880b0e4939ae362851e9cd31b04368863b0a3d399e18282d09ccb20743f04e63874200aa730c6c50896151c28d4e5f8d8a112c2a385209cbb06dc72dc3a90b3139664108e5790361e2a72ac3e70bad207640f881c9ca7197c3684e518a3e19241974e4f8a3e393622884530055) (q (ReplayFast.packedGroup 6 0x41ee07580e90c9541e603c80c11d0a02a483bc60d1d211cae3d9872a8f5b02cc047871b0f5a0eb283ac45b01b203f23a8c0bd0ea2108a839c29f043a0cba838c7870e6941661e3838d01f641641cd41c78b3a071a837c13d03ea0c3a3b2c59d038e0ecc3d98764a0db00b405c8706a0d716a425983c2a0d302d4016803f01b21c3439790689dfb051c0618efca0d305cc07d506781b6059c07d506588b6418e1c6839aa0c3180c373505f8bae41760358506a0b701942834011822200440e249b98c12106a4d5c9b909ba136c4d549b9936613544dc50598f3a1cda82bc1490a0d415639c87fea0a7039c7625051879a1c42827c3010715413633086d0a09704c406c849d022911ee28385010cb21a04325446d88da11ec3255049853a0c3a823c0ed0c95411606c80faa00703ec80187fea0870b0408250418b1a3ae281fc42b0a0140f60f881d0a0771254280503981c2041a81bc6b7061d40d606d816d01f51d4e041815c839307243ae8752a06701cc79c808f1e361c8a7fccff9011d40c603980a0a05f11e4083462d8c5a18c4816cecf1cb20c52815c127203e0374392873d022540a60c981aa9dfb00ec77e4ae3805e00cc5714aed808200fc57650278f821a52812c66f09b614dc2524e259c5a38942ab8d80a047199c267848ea04302c40578d6ca03f01dc79c501d817a02cc60a4df787aa0f3c6fb501b805e00cc0188c8aa03335c46fe85591bf11fbe3398edb0fde1ff240dc3db1035405e10885eaa02b1f0441150138326069a808c5911efa206a807c6db1cca157a806c1450219402e034818ea0130a84197500789aa03dc802c43908c5400e397873aa0030e540154fff80f605727fec07f02b93fee07b82b29ff31c743994ff784320cc27fac66b0db111560778455004605727f9c1a3072e16627f8c6670c953fbe33b892c82fb03dc0be4f098c0a1a247844fed852620127f5c3431f4d3fa610782429fcf083c1364fe58cca192a7f1c43b0a1d3f86305836b0dcd3f7e0db82d49fbb12e420c4f5385323d4c75b4fdb863e192a7b3c6651ecd3f661228fd787ea16627eac7bf10411ee63b987b89fa73d4c1974fd18d12192a7cec42b0c0a3e727e7c6650b213e3632b8f8c9f9b177c2864fcb8c121b9a7d6c60b1f593e6e1b28f9a9f9304e408d4fc7836e164a7a0c7ef1e813f162c2867b10093f0e10f832c9cbb198c72e4f9b84323e6a77ccef903053f0638887249ccf196c7334fbf852e0c5a549c13f023d2936526833715253ef60fa81d69f77019c035818e9f7316ec2c94fb7949a0cec4e74fb5828e063c033830e9f67198c2464fb185320b427d7c13b02353eb61b486e69f0710e47c14fab836e16627d4c0650a113e9e10983289f4b0a643254fa387ae07bc78acf1508493e861098f9a9f3f01f474241af835e08fa7c6c6811f193e761e084149f370d0475b4f9986ca3dc27cbc81d0a1a176c36a4f8d8b8e3e327cac7db0a1d3e362d885b70c0e3b5c7c681d09f27134c3494f91888a12227c7c19903713e360ca85929e0f14a42228f651e0e0ea41f68507028a12423e3c7c70e2d3e2e301868507be0fb42d84f89888612227c3c1f703a13e161cd879d00b53e0e26b84a49f03205c20c4f7f8fd220327bec3a50b213dee03f80a89ef308042eb4f7784da09bc10b81d49eeb1dcc3874f73828604127b8c21906513dbe14a83169edb0ea42478f6b9d7204127b4c70f0ee609da7b3c1b7059d3d9622285291ec70ea42444f61822a3d7e39c87069ebb198c2c84f598cba164279fc42b0a5e3baa79bc42b08290a06140827f00e13c9e29484450a353c963318f0787521642763c0d1031d3ad625685068993149428d42878a121322142c287050a01c2751c64f09ba1a4a73bc70f0ee609e2264c4c9098e113c08d4e4d8b22165431c866503f217ac11781b8972707fc2eb481f8f8a129240dc38f0785206626b86928a3f1b1428f4817808a3d62409c01b1e491da61398768830f059c0c34811806a3ad2405c6c51c9920260258ea2900f0d6c73b480182ea2e4a3ffc03f1e4d1ff62c28f368fef1aec79f47f58d7a3c1a129c5f504a51fae1ac8ec68fcf1aec3f340f9805e03e22cfc5850b3d06a601881a8835700c40d541a78062069a1ccc03307310e6e019839a812300b4048408d805a0232047c02d011d024e0168092822b00fc08a4113807e044a08cc03f0231045e01f8116822300fc08840fd805e03f2050c03d0141028e01e80a2838f01040e341c9808207220e2c041038903fe01780fe873b00cc1ce41ad806206b20e5c041039503ee01780fa875f010c1d743b180860ec21d6c04307590ed602183b48767010c1d946d98d761b622d0c5850b411d1640d87448f7f206c3df4715903e1c523f4c81f0fd51c0e3fb87028f4b1fdc3d247618fee1d823acc7f70eb11c763fb871c8ee31fdc3b847278fee1c9a3dbc7f70f6d1ebe3fb87ae8ebf202c3af473d90161cf2398c80b0e611eb640587ac8f8f1fa43e347df8ffe1ff23e0c81310211dee409877a8f4f204c3e0479d8f3a1e9a3e8c79d0fa11eee3ce87ba8f671e743d947a38fbe1fd23cdc7df0f351e5e3ef87968ee71f7c3b947638fbe1d8a3adc7df0eb51c0640c87008f3f20643d14799902e1e623aec8170eb918d640486348e2f201c31a4715900218d202dc71700b5) (ReplayFast.packedGroup 6 0x7546e181dd1b52163c6f2838d234a325c22d839b0f421ea439c83b1037e412a8d2c1431d721a84187519da1a233ac6f381db1cce37ac24e805900aa035c2cd83b3223b1ecc3a19138a06f0dd46f14e67829640da356c1bd1bce4344675805903b6009431b87c90d5a0c3c0a581431bd6325c24e858d1b5207746e181d50b36162c6f2838d08b644741d847c983b637c40f18dc303aa3b042d841bd837a195c0de81db004a1f246f881e31b86075434081d103d236a48d28b151d72399c0dc8591041e0f6c121809920e1399e0de829d1ccd1f260de868d03b6009458a86a107c21ab435b91a71d7237ac6e18c9703ba36a42c78de508b6171c6f590d100b20154028801f003a00640128027162a0f0c24a8f5109961394325840f0f9203b46128f212339469e2d681d4a34b0c340de519da03e349a0ded185233a06f46f547cd8f9a06220dec05500a2468c0c487490e7206f28d1c5590aaa37a42008dee837b434467580d7037a37bc24d90fe837b4344675805500a2076c06b8025081e10046128de90ab204440c487491e42028c12481bd234307446e1519f8a2e14ca8ced0d119d6015402881db01ae007400c814b07be443403885050aa2063424a919b9ad643fc8cccf1f0311465e02c838d075946561fa8bc3232705b48b9519187c20f0a8c1c14b07da460c8c7d15b0a0d46260b683f51785460e0a586b707da1412881d1030305434607480eb03b646246ef813d23060c3c1c390d0a31b007400c83e31e2d434658a837521a1462e357907aa313076c0128b1503c2079c0f78dc31b5237c40ea85ab22f9457e8af8c24a30f03247425183962a460c332907aa3070a9406f8c9701ce349c07480d70c6e0b448c19185870e35aa8c1c05500a2059c8c0c0f922ff1cbc3a58182a2fb163483d517b83b61ce43d480d7004a127408a83b30b3606fc8bcc1d51b8545de05c808ea2eb1a448b7517380ea023a8b8c6870a9a3f2a8b7c3871bbd45b61e483aca2d711147355169825207bc08882fd22cf1e1c3a051659bd2458e2028c24a2c301cc0568f38a2bf09946f14ef583063bd417e515da0f230928adc52f1bd9449606c803f005e35ac033915b01fa0a940c487490e9a1ce4388912505de0c3c6ef515b8e5e1d2c0c45159880a379c1c684a10759455e0fe8e8c90db21bc4368070a2ab003c047515383c207746ef82c51b51454603d8e86a05f0384817505180864142838c019003a01c20ccc1990545005e00b801b00e10b1e75c810685730b1c15c864a81ff41c407f514f807e3be208ed07b02391fb640187ed0b4545360828eb31d71452e341868107853e16021838d1f0913ee21884faa29318142d95067825a419a8a3c07d0bd5437e0f890dea28b01ac08f5121805e44828a1c02f02620f54890514180e6024289fc0c11d0900d601a80c900e1102e20585eaa27b0f1c1c6913b875a44761cd879f0f550d4e306911c84bb0d4c826425b84b609742f55065878a1e848325139893a044a89bc0db055603e2891c1e122451f363e684e2823b04fc258811c9e5b049c06e8f2d022144d60f382df05f140be0a2902e9cf701a473d513383ba40a2898c20103f6164a897c44309de196424740038f5e3bdc00183aca25b061475f80fa9d03034c740512b80660f4477b4b6385921214878480190022d8c0b58b6ea25322a444b835d112140ae057902aa24f0494892c0d90221448e16e82f8a2433bdc39980faa23f030488ec0790151415682a8706a23700e401a8244a2333bdc348878505fd445e0a284790a11445606491138282063a888c13901be041a887c7110e4a3ce2886c14b07be1422885c141021944260898f2f09c5441e070810aa1c704e487151059e420282881c74922031ce408850ff824e044a87ec7a50e7d43ee00f8104a1f3178c28950f782a243d629b84410a1d43ce78d808ca1e3050c08650ef80b61e741ce50ed9042395c18b4f759eea09d2875c479201943a632e86d0a1cf17cc3358ece9f8f19947e342cd859a138a872c3cb071a116c1d884e50f5e1f3a871c0df0209131609f84b507be141225ec4bd098a192a870c0df0272047286fc195037143760658e84a04b110481250db853e087419450d98b723e1c2d850d78b3207f42c850d5874216627e1c1591f85434e0a28e9a9b732f646dc82271bdd43461c5869d0d52192a867c43501920fea866c6250715399626e866b1cca1572865c0c31ef54326292851ca18f192429050c5843a087c40550c38cee3b3a860c5bb1e113fc63448ff0a17f123c1fa848c9fe3110c7f850bd901a1a5a85dc6490a2a14647278330a1730f0478490b109a216e476281f7216f00940e850b5827a047a859c44b098d42c61e08689098d3cf633a8f3c83171c440c550af8a62394a856c52b1ca542ae41187c10d2542a678688291d9d396e3318e5aa14f14fc26450a58ef2203a851cecf0bba0c52850c77b0f82201415984590d2d427e1498714a13b171c35c509b840e0c5284cc42b07ed425e32182cea12b0a6473782cf0286041a849c58f091d42460db823ea04f409c411508f87ee0ff42c880cd0baa174c038508d8c821ae2845c81d0da9399673286d4a1133b4c36a5087875212424f6c9ed13bf0d6c4ef4f538d8e3d4a842c0e901d6420e355869f0c95420615581a6a0ff3a741e1507d823a))) (q (q (ReplayFast.packedGroup 6 0xfb421847a1817a059c09680d70f410ae664b805119d6039c6938167025a061c06b806900ca02ac15c8de9086237ac3d0c45b0ab244b2391c40f1bdd10c664b805119d6039c6938167025a061c02680d7162a4214218845722b644842838043096a379a218c05119d62c548428505096e45f215cc0ab00ca01a40738d2702ce04b402680d7162a031c612803d2242115c22d8deb1bda42142b88508830f014467580e901d6009c58a83c5030e379c2c78de507a20f3c6f58de9027e12d483883c3086211ea028cc9700a2379c2c78de505720f3c6f49163024a0f446f58019004e0f3c6f483e10d4235ac3918e8d20461cfc393873b20d6014c0128b150f422f0c201901f0bd6349c11a80ef01da3f940dc47a180e61e82391c3cf1bd2014c06380cd184a2f0c03987a10e463ce23d0c17300a61e7678d808e8d4305240689070857301446f383e1192e049401f802f009a007401280270f3a41ac3d0806501561c1c38887390e360ae47b08d6b006a030c5e18c252282088c35081b88573007c00e8019004a2c5435b91831ea20ae418747a1824a00fc017804d00323a34811873f0f423bda811c1491ad6052c7b0c0d7021e43fc08884951d1e3d3a3d0c1491ec11e760288de70b1e379464b80251bd6116c82081b92046377c22d83e1024a00fc017804d01ae009c58a839d0f421e7c3ce87390f961c3439b907521a208d483f8495022a0bc427250d1978602e40569164a047049401f802f009a408c8775041992e163c6f2845b024a0a9483a87330f4a0e72811c01901563a340a38f619ad602f4057916485ef007c00e8019004a408a028cc97030e01446f582f700b13cb605c8de885ef12741c6845b22750b5e24e872d031b1ea41d64051830e014464b83ed0b1e37940c681bd821e007400c8025015601c40a581491bbe3d3c6b582df03a202bc8af418d871a0fb4092803f021e00bc02680250e0e1c4402d87a90e9a1e741cd8457037a41c416b81d51e9e1adc2848551031a06246b542d787da166c2e383b1092a14120dec10f02963d3c0ea859b075d061e1e3805880a3325c092803f005e01340288deb07da163c6f2838d030e377c17b81bd094237bc796805b0f3a0e6c22b8ded0ac213fc34682d69e5b007400c80ab00e205246b580bd015e37a42048c248ccf0fcc6f641bd871a035c0de42f7871a035c24a81bd822a1cfc3d783ac830f0fb401f804d01ae052c35b9071230602ac24a8f6080a3014402cc58f1bc901561f390651bc9013602c90d119d606f46ef81ef1be201341f083ed07ce379c6f58de500aa325c8aa82ef00a101560de8ddf03de37c40f38da903c2370c0ed8025162a0152026c1bd1bbe07bc6f881e71b5207846e181db004a2c540268055a32e4102026c1bd1bbe07846e181db004a01340ea405188b60e3482590fd073501360de8ddf03ce36a40f78df10b1e379464b81e11b86434467580550b3616b46f3804d1bd6455424e82f721c901360de8ddf03ce36a40f78df10cce163c6f281e11b8616b46f3838d0b8e16ac2cd858d192e43446758051009a2c548a9850509fe05242a88d6b1e5a192c07781869e5b06f46ef90d119d6014402680ed030f349c0b38f2d05de061a8a9d0d119d6016402a80d7092a0ec43d987430225418e0a480348d430a747554667803a0064012801f099e325c0de8ddf03de37c40f38da903c2370c0ed858d0b1e123c0ea915b037a377c0f38da903de37c42c78de5003a0064012801f099e115c0f08dc300b22c542cd85ad0b56171c6f3864b071a03b41cd8d270f421e743d487370762419c24a90571ad5169e11a85ea837f169c0e986010bad06f60df8f25037906fe00e8019004a007c0de84cf03b6009c58a86a1192e06fc6f383e1234e370c0ee8da920c6199c15c906b2125418e733858d21251a860a18101234a3acc18741bf803a0064012801f037a133c8688ceb03b603cc0df82a51cce37ac24e86a10f9b198c24746a183b6399c6f580f3003a0064012801f037a133c22b805900aa014406b8b150f9a1a3432c86a109ca123432587cb01da1cbc693918901f51f367338deb061e051c6b587cd0ab241266f487c987de37b20dfc0f3037a115c8688ceb00b201540ed80d701fa1cb40df8de50f9245ec6f547c982961adc2c58e672092163c16a41bf81ae01540de845701fa1ccc3d2805920c506f68688ceb00aa01440ed80d7037a379c0df82a5053a1f248a98c9723560b542c78de522aa37ac0a586b723060fb424a850920e215440c6919aa35719940df51538f9206fc14e81db004a2c5407282c922a6192c8d4cdc3232f16ac0ea5155893a015483a872d0f52465a1b9c37320f23f9a7fcc5751bd91f2601281bd0f9218dc2c883a5004a06f43e481db1be2078c6e181d50d0207a46d481bf036e4554344859b058a325c1528de721a233ac02c805500a2035c2828deb070e35ac7fc919d978644761fa8dec9ff3127488e8173076203e40078ff8a2ab00940de81db1be2078c6e181d50b3606fc86881e91b520b1464b82a51bce33ac02c805500a2035c032814b028e37ac6b5849d0d5a2f0c0b980f90e5a1ccc3d4871d22aa0ec2356c01f1d0906fe0ed8025162a06fc6f881e903c636a46e181b903a23b0474841bf8d5a06f46f390d119d601640ed8025162a399c6f5849d233a) (ReplayFast.packedGroup 6 0x13406b801d003203d435b8deb07da069c6b5871d00e2141405580c1019a12546128de90f5a1ffc67580e7096a349c6f380770792443a3d6c73b0e721cbc3a480fb030a115c2a885088e3b0fb402680d7004a04fc0a58ceb1bbe0aac07c872d0e661cd479087590f0e44d46f1871d0f5a06f40e8824904ca028c61247ad81ae03e4880872c8e3b40a46e146b7801e015464b80d71fca03ec39987a5223a37941e8839c886304ec0a38f4e81eb003c02a80511b52325c07a90630d1a013406b8f8481eb1a3402a80511b52325c02680d701f61cd43c380f51bd61adc6ef82ab05fd03d602880550d4a134c00786b3192e36a400f801d003200946ef823b055622e426790be801f325c02a82b9178603d400784311bd604c481180d701f61ccc0268efd0f5a41c46f5813100a602d405c80ad1ad637a438e8c24a047013406b83c507d63cb48904efd81ae04c407d87330572013405587ada256162c6f244318572013406b801d00320fb4355858b1bca10c4675812501f61cb439c87ad00e21414055849522420f3c6f486a121fe35aa3d6c125009a05248118d6b1bce0f1c8344505a31e1412218c3ed0572013406b801d003204fc03880ab086244841e38de7098b12d48c784c48863039c693807500320fb400e813f00e2015c096812f1ad6377c35080c3230637a46128495096a379c1c687ac801f325c58a800f024a04c40978ceb1bd6377c842843120f5003e5e180f500aa325c06b801d003203ec00780ab00a602d405c80ad1ad637a461283eb0d4201c46f5871d8276051c2b88ceb07d61cdc3e8872d0e72007c0128b15093a412c2728f4f0d1a02a40df82610bd5003e5e180f500aa325c028800f1b510b5e23a8dec801f0ae406b804d22420f1407d87330eb21c7400e8019004e2c54047800d001e01d40398d27184a039c07780ed19d6192c16b8deb20d6379c1e48de9018e01c40a58ddf0ea30aac0d542d781ae013407d914305ae37a42b8c4051bcd03d615c805500a236a464b802f009a035c00e80f51bd604c422d8de51bda0fbc6f480b907aa3bdc38687110e663c6c3da80f9011e0aac0398ddf184a3bf46b58559084503d622b805500a236a464b8ded07da2c5407a8ceb027e4214284808b098a15442b88d6b1bce37a409683c90ea103d602680d7024a03d43468f858d6e377c15580f903131cd43c382fe81eb04941f6802f01ae022c6b580b5031203e41558ddf0296142407a85512331062601f83ed009a035c39687330e723bdc07a90231bce0f1c1e4907481eb022c6b58f850a09022e2ba81490a1101560288da9192e2c54045845701ea03dc0c490e5178605b46938ded01ce03bc0768ceb00aa43f46f585750292420c28450fd807e00bc0268025162a116c6f283ef1bd2162c05c83d50c961c343aa91332351439600e81a720c737ac7f2c45b223a37920d3c3ed20c5062607a8457005e013406b8b151ad6059c0b98d27178637b407380ef01da37dc675803f030237ac84183f51bca0fcc6f483cf1dee1d3c39f90ff092a13fc0c3c5510311060622d83f51bc9022e0288da9192e00bc02680d7030e1e846758125011635ac0b381731a4e2f0c6f680ef01da069c6f581811bce37dc7f283d507a241d2868c3ef1bc93f96092803f005e013477b874f234606226fbc0bd07e637a20c0c03f0796127489c873f0e863bdc3e8818109c5069e6b58125005e01341fa8de5034e37dc6f34f85892a43fa6fbc3c707e63e1405e8de8834f2c54841812501ae009c835864b08ee069c811814b0e76377c39782ab01f9069e1fa8de5024a41c428480ab019a15446f483cf2249022e64b81870f4233ac09280511b5200bc0268b151bee349c07780ed1bda022c83880ab01a237a40d38deb210615d4284850708ee11d43258de509660f3c7c28de6834f03446f480ab024a00fc017804d01ae0f5477b873301fa0aac8b7408b992e01440c387a119d63f945e18ded024a00fc6d4802f009a035c0128149028e37ac6ef82ab01fa1ccc3ac808b034e404c0098dc305ae469c6f342d787960b5a045c04d01163bdc89583d520eb3794820c3ef1bd13f960928da9009a035c00f801d004a00d40648e85028e3a1c1118ddf041e0aac07e87330eb2404c8d04df78f4233ac092804d003e00740b68bc31bda00d40648e8507e646240a48147044637a46f28deb1bbe37dc15590750e661d643d281a700260e6a3d0c01d01ce349c0b3816d1ad62f0c09d8034830f0f141f083eb07da0f9c6f38de91bd63794098805500b233aa02ac3ed1bd60f9c6f283e11bce0e341f58de9093a01543d4916c80b300bc0268b1501ce349c0b68bc320f243446124051992e00bc026801d162a014467580e71a4e061c02c8d6b02761e848208fe502da2f0c6f6803520f20fcc8c483e1184a37a46f28de721a302cc7c2504182762c5422b858f1bca116c6f58ded210a0fb42ba85089fcb325c0288ceb0f420ae402c8d6b0276061c02680d70032163c8908de501563a3482c8de68f432c54098812f1bd6377c842917d086312dc8c142b9804a1e8202cc059192e014467580e71a4e059c0968187009a035c00e8019004a2c5415c84311bd20fac038813f1bd6116c3d09121016a02bc7b0d15d17851e8602180411bce469c6e1443180a233ac0738d27192e02f43d08deb027e)) (q (ReplayFast.packedGroup 6 0xe7208ac00f1be200046f583d900a2325c02680d719d600fc0c381151bca116c8909003093612746f784a51bcd04560c38ceb001e37c40008deb07b2014464b80d704be04546b590031bda0f6401f802f009a06041f78bc31bd202d42ac818a84bf00fc017804d01ae126c24e8def1bce12942008711224237a43da84d5084504568ce82651bce0f6c0c38ceb007e003c6f880011bd60f640288c97005e013408a8ddf028e41c405580c30e1a309478d825e822b0f64017804d01ae2c4c5888691059a117422c9049007e02e4836870f0e721e8c08a85c10b860b6c17082e30be21fb2166c0fb1e561392132cceb007e003c6f880011bd60f640288c97009a099482587391bda0fd45e1906d2081099664b800f1be201440008deb19d600fc1ec802f009a009421887c71786099461283f11bd202cc3e5405b8f66016a132cceb0e86325c0078df100a233ac0c382cd003e009458a8ec103a209946f182df1bbe0dcc74247c7804a003c6f8843119d600046f58051192e1f1c0e8882d017202b46f48c25231a09940a38de305be377a416c03f07b200bc02687cb8e0e1ea41d947c799d61d0e6e18f4f05ca0dea218c59b0b3a45e2166c02f009a02ac06480c320a22f0c612871b04bf01cc047418799d600fc0078df1000237ac1ec8051192e00bc0268025030e379c24e82cd1ad610c46f2825f0156032406190510e0e2f0c61287250f5240c41d982490b3a4682218c0011bd612740078df107b2014464b845b071a0e6c3cf87cb22ea139212fd049001e37c40008deb00a2325c3a1919d001e37c40008deb028e377c01f83d900a2013406b8025162a41b439c811508620b7c76081d11bc6097c2f54743807e0f64017804d1bda0fd45e180b91dee1f3c0c7855122ea139a166cdf11bd60f64166418799d6061c1ee83db1bd237942b580011bd6325c22d803f001e37c41ec8051005e0134877456b962a027e05c809e859b00bc02681730d6e2f0c6f68de91bee06042ac82cc830f33ac0c3803f001e37c40008deb07b2014464b802f009a007400c873f0e863bdc3e880ab00e212946f7849b0ad61c766f48405184a02b4333456b87b202f42a98d6b09ce051c3488dde894b100420781bd9bd202cc612418799d600fc0078df1000237ac1ec8051192e00bc02680d7004a044c088849b1bde10042078de9184a02cc3838f21014609240e8856a800301440078df1192e00bc02680d7004a009c58a80011ad6061c6f383df037a37a405e83d7094a1e840b98ceb178600fc3838f210e72044c08884950786181438e81d10492028c8ae471d9e9e16cc0a586a30a0912960078df1037a37a41eb80011ad602f40c38de709a6014464b802f009a129467580e71a4e20b4612803d0cfb3f0480f44a5817a00bc02680d716262c4401f87071dee448439c873301f2194c38e8113022210e433e84a505261f1a38ec0bd0aae1c72416cd6b017a325c017804d081e37bc2ab882d03151c7601f818a837b061c6f384050002014400781bd1be10e661f89033178506f66b58c25015e00f464b86b7009a37b40de83d321a106f60178ef8830f01440078df1192e00bc02681871bd20fa40de8ceb01ce04fc69390710156031c8288c250e4a407a0decc97000235ac0c38de90d6e0fa402880d7003a00640128b15073202ac05a81bd015e01c45e18111184a052c39d8ddf0e5e03e415282ab1b5206e411a840a873300046b581871bd2325c1cc86b782e6199e3338bc28d431a9c34d907a8733010c026800f1be20f340288c97005e000477c8d6a830f010c026800f1be20f340288c97005e00046b580bd1dee1ccc828871b030e052c6ef83991bca1a840b9919c8d4300046b580bd00a2325c06b802501f20a941558da90372088c049919c8733325c0178043001e37c41e6804d00a202f4386879f0731061e64b802f0086003c6f883cd009a01440008d6b017a1c343cf818720e20f946f28399871a0e620c3c04d001e37c40288c97005e00046b580bd20a21d340348187008601340078df1079a014464b80011ad602f406b8b150d4233ac3d0912108ae140428484b70d4e41ea350c043009a003c6f883cd00a2325c01780011ad602f477b87330e0e1ce406b86b71a4e1a846f784a121fd1ade83387ff08ae40ea350cc9700a200046b5800f1be20f3405e8043005e0134383873901da014406b80251bda3d5c7cc81d10222043c2b5cdc31e9e069e1729036800301440078df1009a007400c8149034e37a41eb86a119d600fc0008def0ad61adc0a4900a80031c746f386a119d600fc0078df1034e37a41eb814900a2325c017804d162a128400083e51bca0e341d687a911731c1c836809f81663d82000c4a1007e013400e8019006a01c45e180ab018641b4000809f18491c763508ceb007e003c6f881a71bd20f5c0a48051009a007400c83df0d6f00d40388bc30156030c8368c251e4201cc79c46a18292009c58a80eb01d21a846f383df096a0f0c7fc847a8d43003c6f881a71bd2014464b82b98086039c69383d7005e013415c8bc302da01d405c8f2922ed0ae60a480c91bda15d40c741a787d21a8207acb1507be12d402a918b0a09015635184b70a09014664b812f1bbe04b48c2400f992e00740078051025a04c46b581a71bd5014600782b900aa01446d48c97005e) (ReplayFast.packedGroup 6 0x4035806f009a2c540468c25015e0e6477b8de507a20f4c6f58df121061eb2046c4051bce1f246f283c7011d002606b90ff0e7e1ebc8158c25001237a40468053011e063204fc1930389023e20491591bdd02360048de9007e049c06b90ff0e7e40ac612804d0f9237940198ef7078e15c2004c03f024e035c87f873f00121cec78d804d017a37b40468de507ea0602046c033079e3bda004c04d004e059c0b48c97178637b407180e5223a37941f980331bd202f40078ef68003013406b800101be33ac01f80091ad6049c0468de9011e309405781851bd604540668bc3005a027c6f3818721fe1cfc77b83c7031b1f246f24187892a12846f785671cf611e46f6409f801235ac00080e11a4e02346f481851bd6051404f808f184a037c67580e501c6007400c8027162a40ac24a8505078613ec23d4185801235ac0478c25015e02346f4800101be33ac09380e11a4e00fc0268ded07de379401983d10cf9027e0048d6b011e3094057808d1bd2000406f8ceb024e00fc02680d707ba0fa41f18de71bd6379489c912b0e7d023e0468de9018e199c000808d1bd204546f5808f1bca037c67580091ad6049c0708d27007e013406b80b502d2027c0c2912b0e7e44e48d18de6822b007400c814507d201c204fc08f1bca00cc00080df19d600246b58127007e01343a6874f0e2244ac1e28deb028a41c2047d049011b023c0198de5009a00040708d2701be33ac0048d6b004e038c072800f011a4672047c0270002038c072800f001235ac05e80df19d6049c0708d27007e01343838f21011e407c612408f8002037c67580091ad6049c01f802701c6039400780bd009a1c1c0478de701c2349c0468bc3003a0064060809f1bd60514055c3df00e1027e06b804d0002037c67580091ad6009c07180e5001e049c01f80bd0e0e023c6f387390226126c391408f8002037c67580d7001235ac09380e11a4e1ce479087a9011e37c4026802701c60394007808d178602f400e8019004a44e42188deb028a407c61280c100e20f946f2838d075d023e013800101c6039400780091ad602f406f8ceb024e00fc02680d7162a027c3838739011e044c6f38495227237ac0a283ed2106141204fc033006237942c78da8811f0f8406b804d0002038469380df19d600246b5802701c60394007808d178602f4093801d004a3c8439c8111234e3d3c756901f01823092007c3c507ae0f246f8800f1bcd02360b4802d017a01d6093914e801f2c541e783d51bca02346f5400980020394071801d004e2c540a080091bd2003c8388035178601d41eb83cf07aa0f246f88de51bd6379c046c58b20d6192a03ac0e11a4e037c67580c3184a01d401680ab007e0394071804d162a3ce43928ded0e2204a40958ddf1bd62d8c23c8575222e192c3418e7a80a31a8c3578eb8801f003c6f58069000205042bf818e801f0f1403480091bd200040a080df19d6003c6f383db1bca014424d8def031e15946f640518066037c675812b007e013406b81130e7e15ac77b400f8002037c67583c5001237a4012849d001e37941f38df100a21ea421883b280a3003c6f280df19d604ac1e2803f009a41b48ce400f81be33ac24e83c5071a063401980df19d604ac01f804d162a22e2004c001028203446f68579031d000608a808f027600046f58c970012116c6f2800f008600f46f38c2507b6030c838400f992e04540738d27011e00046f5800908b637946f69189013e003c6f883d900a200bc026870d1e3602340648181a2e62f0a046cc9701ae007c08a80e71a4e023c0008deb0012116c6f28ded231201440078df107b2013404f802f1dee1ccc07c82a50e1a3c6c383875d1e4204ec00e8019004a01c41fa83db1786379c03a808d044606e46d482ab034a377c79c8c25015209240e38dc320de3e340ea4009813e04540738d27001e37c40008deb07b2014464b802f009a2c54004816d178637b483c83f5184a379401e90ee80130454047813b013e003c6f880011bd60f640288c97009a035c00e8019224203ec021803d00121ccc6f38c250f4a030c03883db07363792047c09f022a003c6f880011bd6014464b8d6b030e37a42ac80e71a4e059c06b912d1bda15640738d2702ce0f640c08bc300ea023c38f87bb0845061e64b811501ce349c6b58167013e003c6f880011bd60f64028802f009a06f45e18075030e1e7438641bd992e04540738d271ad6059c04f800f1be200046f583d900a2013406b83f11bca116c8908187808600f48b18de6813f04540008deb192e027c22d8de51bda061c6b580b503022f0a0c3c13b231a0fd40de409f830e379c0558115001e37c40008deb07b2014464b80d7003a006404f80710f4204f409d8ddf1ad61a4405e80af059a37a46128499081237ba04fc09f00da061c6f3800f1be200046f583d9192e00941f18de5071a41943d4826508620ec2132c0011bd6061c6f380ab093237bc2048c25015e35ac2b7818e813f2c5404f8de8830f00046f58c97030e097e22d8de51bda06041f781bd9e5a2f0a0c3c11501ce349c0288c9701ae2c540c380fb206a1e845e1907907ba06f20c5c0b31bd1061e0558115001e37c40008deb07b2014400e80190e6e1f440c38de507b601c409e813b1bbe35ac34891a309d1061e39987a5001e37c40008deb07b2)))) (q (q (ReplayFast.packedGroup 6 0x464c38d87310e2244dc0208ddf03ea370a02ac04f1bca014c0288deb0026379c0078009000633ac06f8c97005e000402680d701f60b3439987370d221f446ef84e303ea370c0208ef7094a37bc2a9904880a7000c67580df192e039c693816d2339013e029800319d601446f580df192e116c0098de7001e002401780e71a4e000402680d703f607c46ef8dc30d22010416684e502ce013c3e78d6b184a3bdc047818a80a70e5c2dd859480a3004c6f3800319d60004035806f004e2c5425a85052296195c83d400f800633ac07480eb000201ac0378027162a003c6f480511be20f641e98deb1bca12d481f8505229611b2028c027000633ac07580e9001e37a400480df192e000406b81f703fa08046e18da91bbe0aac00c8deb0232014c07e4019800633ac07480eb000201ac0378b1521061312009c00319d603a4075800100d601bc58a801307960f1c1e68deb1bca37c4841858b0a0a12dc83d40138012000c67580df192e039c69380010032370c0fb8df10026059c0b68d6b1bda2f0c8c483f31bca37a402c845b057237aa009c00319d6037c64b8009000200646e181f11b5207d46ef80e71a4e44dc0018ceb01be325c02687330eb21cb43d480010032370c0fa8ddf03e236a415583ad002606aa027c00319d6037c64b80e71a4e2c5402b4019809e377c00c8c250012000c67580df192e039c6938001162a01440fe8da900aa44dc02bc16d20f22f0a02ac00100a207f46d4800319d6037c64b804f1bbe0aac029c7330eb244ca028c04f1bbe0064612800100ce007c054860d049206ec004800319d6037c64b804d01ae37c4101859d07661eac3d8872f0ec61e8c0e5805101f20bc42e04051800633ac06f8c9701ce349c0b681151785013e00c8c25003e000403380a9049201340fd82011b5237c40c987648033000c67580430012037c64b802f009a006400983ad0f521c1c05780b31ad6023c6f44019808600240018ceb01be325c01780e71a4e0004033804d003e013c1d983ad0b3a0e346f88de503fa08046d48ddf00323bdc38787330eb644dc046816d1785006605980ad0031013e0018ceb01ce349c03b80430012037c64b802f009a035c3d587a90e021c1c1c680b3015a379400ccde907e22f0a004c00319d6037c64b80e71a4e0004035806700de013400f8b1500ae013c098812f1bd6377c0fa80f500aa07ec1008dc31bce41ec6d48df10b3a064c3578505092a002461280771e721cac1d94009815209243b24003800201ac0378b15000612540048125025204ac64b8ddf1bd60144282400980060004037849500d600246f585050d36061c6ef8003092a0004037806b001237ac282868d021e013406b8b15003207dc0fe86ab1e9e36a475c8c9705560bec88087808033000c24a80091bd6061c6f880190002009c037818503e2062402981a71a4e36a41e1859b1bbe01ac282868d00ce013400f8b150b821fcc3978755031a3ae464b82ab226e06b40b682231d0a2f0a0c4c00100de000c24a806b001237ac2828b15031206946934189800201bc00184951be200246f5806b03120f5c1e98de91bca0b5c81f41898002009c0378003092a00640c281f11b5200c41e181cd007e019c026801f0e221c9480f80a9184900660c38ddf00061254000806f00d600246f585050d1a013406b8b151bce12846f7801903e236a40d3818d1d72325c2b482ab0a02115c0c480fc831b000c24a800100de01ac0048deb0a0a043c0c641a7800201bc0358505162a1a9c0c040198006379c24a800100de01ac0048deb0a0a2c542db8019034b195c0c040199be2370c2ce81870002043c7a78003092a01bc03580091bd6141400c818d8c7618f432d8659021a03c200ccd27000612846f784a3093e061c6ef8495000201bc03580091bd6043c00f801d003200945898b11162a3ae464b85690a02133c0788291053a29d44618a2102ce0ab42ae870b0e2d061e0018495000201bc03580091bd61ad42824185a2920f0a0c0c0ef208d0026001803f0002013406b849d0936379c6f784a5080237a41ea80091a4e038464b802f1dee1cfc088818103ea069c6e141819bbe000c24d8def093a379c013800100de12542008de907aa013401f84a50012349c0708c97005e3bdc39f80ed01de0f0c08780d7162a04447a781f103ee16bc6d4823b1be2192c15586910cae2472004c003093637bc24e8de7000210046f483d5081e3094252803f021e013406b901f0e4a1cf43888111006236a40fd81f11e9d000e00180091ad6023e2c0808e8233116c0c6408f9f760002001c0091ad6000406b8de90006015c09281290256325c6ef8deb03ea370c047837b05ca0462047c001040207ec6d481f51b861d0439d875b0f3e023c6f2839d2266115c152910a811f11f488582c90b25000e2b58027011e325c07180e5001e0384693803f0002019c02680d7003e2c54089873f0e721c9c77b800320da407c0188de717863a146128da90822169a047c02f007e0004026808f0eb215ac77b83d71be207dc0fe82011b8636a46ef81930ea104560008067003e2c542d38e84811b0aac80982231d09002601f804d004e049c0048d2701de03b40708c97005e02346f480bd001e4152047c73f0ffd02360048d2701c2325c07680ef01ae43fc09386b701ae1cfc3d7802f007e) (q (ReplayFast.packedGroup 6 0x1a3c28985e30bbe39fc18c4f1f9e3e045a40fc81f10453eae0d1822c9f4b179c1214f8587420e522d1c5f70b453e0629e89588e2f132c88684d08d1f0a5432787d70fba1f6c3d3877b1e1a118c15983190d1e178438b4f6d86fe2c5a32dc1b907ce196a7b2c2bd0c953d860b38cac806f00e401b82d49ebf152c7e54f4f829e397a79cc3c10d12181486c4f2d8d121292795c5c51e113ca621d86349e2f070c2d14f078a5a1b4277ec8050faa3f3276ac5ff085a189a31ac6bb0c693ac62fd8ece8fe71fcc7354e81885a2c546f34e7b8f1a39ea31ac49b0c6a20147868e7b9046428a733cedb0f6a208224dc5e10935398e7a58ad09cab1804776409180e602b40484df78c023a423f6c1ad0fd937c632e85988f4724643d1892a9bd70c842f54de98b8a189a3f9c45108a61fcc2f54de7885a0fea6f2c42d07f1378e0d1865d1f71377e7af8112971705e45c54dc386d63dc26d4c671213d34ae30185b08fd31fa4089403b807600e42cc4d298186205a675c2ed0e3932660b38d2a984b135c5e2c7cb1727288422f4b1580f2106225ec04b1ea212f40784b13a18e192a588c6570af12b1e31d908c94eb05b45d94a218b760e5c2c849798c7a190c35c48ed82ce118a461c44b1cc215cc85848b98092012c2dc47ab8ce20a4c3d5482d8ffe25e208cc665023120664e18ac70fff070c129466d8be216f433685a08ffb1a1c85940f981b603e234ac5bd0cda1a523fcceb902151fce10d821700551fb60c0815a8fd703cc23147e98e061cfa3e8c1cb0c4d1f3e225864a805300a41d085788f97193c3e5471d8c9e1c723dac64f0f691f2e33788188f93059c69a47c78f1a144c2ef8804821f043c26847b58b0a19b42e147058eb61c123d8c5bb1f8d1ebe30186850b651eb635f87d70fba201478685e106351eae32790a08f53008c013815a8f4b19947ef47a38ce23fb2390c6890e411e8664c8d2902da2f123cfccaf17ae05cc6c1479d82f2360a3b4c14320711d960b78d0a8ec7084c14c8347065d1d7647588ed0b7a23a23acc21906591d5686290c7065d160633285808ea325ec49881c312211d3e64e8d2d02da2f223a6c36b1fed1d0e0d182b48e6f34d46bc8169179d0ae679082b88e6717d430a47318b8e1cae34085b28b0316442c085928e47008c76a471f8cae171c2c9471d8cde135c34b471b8b76068c2c947139ae232740b38d2c877f012c1df802a8e23033402647018fd21fe235bc60d04d11abe2f38f808d570f8431645aba1be16ac2c946a39d623b14268469b8cba0f9c5c982cd1d8519f614f84e90661199e03f80f48cb7175c2c9462da1ae175c2c841bfa1be06fc76143e78af201bc1f386238372164a2e1c6bd0876200a2e0ced70b6f164c72a85988b2f431486383308b0306cc73145798b32435c0dc45758c6e425a0d7c211035d15c610c8eb68adf19ac33b8a648ad7114428d4567842608fa288c4e920e5141681390e689f7112c85344e9804200940ae44e5852a0cd484d44e385e219c434a44c58cae423a252c6c71fa5128e3318f6c894318f47f5439380960e4a1cdc67707350e36332838c84cf04dc13340df81be3f2224fc3ed20bd126e2ec862c8933198c78344878bea1da218ac29706290e66301839888f717cc86142d78d0e0b5a0c3c047030d06fe0fb81be88e702b4819445d83ce42020d2c3eb03490d261a4904c85ef040417b44598402399a218c1dd2025108e0569030882302cc81043db817e40721e9c6631ec90f1e09287fe878b19cc3fe43b38d7e1faa1d8c0b104ee44143b6435381820d4a03cc079227d0ebe3429060875b19947d5439d832a1c4a1cdc35b21523b2218ac20706b60c521ccc68521b1063614e818c871b06dc7d583f504890dee13e8fe886e7054428842fb8a221c2436e42e38dea2a9a16dc3ed0a110b5e3019061098216e2166c1f903710b260a1810d05920b1a15cc3d5017e1c1a156c6630b2d09be23984870c95099e34882fc84cb1a242db425f8cae164a12dc60d0831080e09b871083e3032c02640c5818a3dea0e6c5e70839072e2f3823e838f1a0c26841bd83fe3a020d6c0830bd506ae3318592834f034c0ff8623051d06963118b92831b0a6c015418b832a40f20c4c80b02ae00aa0c3c13b1e2d04663638fa4822b096c07ec0c5102d002e79087391e72002c08840fb80d2416a07ac26f0bce099a075c5f504a903a64108e571f7d023e305836904320e24136408d8d8a451a02cc1b10341015e32b838f0c960a7c01540558506124a029c337062d01461c48626809f0324026c07b1d09006604b8013842a0212007c209100d002609290448007105c40d8605083500060008009092a000c8a28cea801300240018ceb01be325c0178001009a035c0098de7001e013c6f881f703fa080400c8dc31b52377c6f580410556014407e87330e6e3bdc3e884a509c637bc2a9871c80a300040278df103ee370c02080131bce00646f5800f0012000c67580df192e00bc0738d27009a097c7f2870d17863c6c8c9404f8026379c0078009000633ac06f8c97005e039c6938001009a035c0288deb009e3794029805503f607c46ef8dc30d220104166825f0e1a37b478d919480ab013c6f2805300a237ac0098de7001e00240018ceb01be325c01780e71a4e00040268da900aa097c6f683f51786) (ReplayFast.packedGroup 6 0x14fe199864f06b619c414b853f0dee1bf4444834d1e5215d64e28acb040e15d2444c6f70a7e0ccc327835b0ce20a5c79487ab14851ff6327829711c514fe327833306b619c414b86fd0dee18d43d584390a7e2afc51c85f3069a0e6c10389ba8a7f0ccc37b86fd0a7e1ff41a68889139e081c1cd85f711862b4a444c35b21ce208472b8f4f1f7d1ff63388333052e1eac10486c506220d5483b89da8f972f346ba81691a611ece107826a8aeb17cc1cd456d866e276a2b4c6890c0e16ca263c06700ca0c3a1dcc6890772131a117c22f0bd514162fe85b48477121c37e894306b615a411d8acb21ce141441187c115762564521450586b6439c4108e5710461f0455d87cb0b763f1c4e2902911bd08ee37e823b15960d6c87388230f82193c52182f109c61a542dd8f09159108ee1ad86710c9e115c3d990e7104620843e08e571112222c46f9029138a3f1c0db83ad0b76141434982ed09a63d9c2ba823b0c92444426684cb071e158c2b6818d012e0fea3d9c6fd15951dde51c87b311a915a6243894309f60d6c14b86bb0ce2193c3bb85f321ce208c3fe87c10c9e15a42b6895d166210e426b87cb06ee201459d8611162d1ff614b86bb0992432421b814f100a1784403475d8d1a22fc3ae84e28f8f0d6c81484e5117d1eb60c68f66801f17ec00747a38a863e7238dc71b00551e263328fb08eef1bf44c0471b87420fda318c64f1849121e00a892a88cf16f40e1848688cb1eb43e39002802b25cc3758014876b3f943fe401592ea26f44b98777068a00541b283570cba1bd41ba878910461dec3e083b5113e18c438d43b5802a0d5c3c482991ece3ec4079896f11f217cc4118465104a1f7c3f8864f0bda0ed421d8fc108cd0ed62f68a07156a09cc7e983b50c2918c641186bb0c9e18cc31887a28e37246432782f101ee138c38d82b48eef408449d89bd002a0dc41bb8776939306dc1d683f5048d1dde369801506ae0db43bb889f201625bc87388211cae40a447c49bd92e600541b8899a8f1319c481a4777802a0d5c327893b052e227c48c82f1066e03dc15987770f123efc4b6c15112c12566178871c91c70bc407b833705651a6e00e869a917b199445e4015802a24aa43fc60b1e151a6e02f81088ccf152c1d74015802a1bac4b94015802a25d2250c065051d0b4614c82d501c2425200ac2d1002a25cc1a290db0d8e1a3437a866704263fac3c884a10522192415089590da2053c10986710c9e3c1c7ec887f0346238c338864f104620843bd869b147a236417880f705692566368911b04f639c404b85eb07ea1644303862d00c60f84800487f94262b14597869b104121c604b815c8ccf1a3400a897305a21bd41a290db0cba199c196832b0bce087c32182a1007600a481d469b8faa10ec28985df0b85199e4b982d1002a0d1422b8fed0d1a1bd433388710cba3c1c471887f0d3626f243fc64f087621fa471cff921cd21fe0a786bb104620843ea85130bbe1e8a34dca3d11b21a6c5034871948e27244718a130d370cec07b835f1951199e1a290db0d8e08647778f99054219741f385eb0c0e1a6c0df866720610b4600a8f9b1ff225cc00a83451f360d247d082990cc21bd41958ecb1d6e087c168843b0a5a053c338864f10e217ec5978709104a20843b587d50a1e25bc29a875311f2256407782531fd2070c4b6487185320cac0a780370d7619c44388a130be6439c38488251046208450187f10f821f547a985130d12177c50888050cda0b6434a42d18cc200dc338852d10fe281c4de8ac506be17ec59785ed04e62094411876b0fbe1f0412986150376070c2dd8ac30b0216cc070868905a22ad281dd03b206140f63638edca07722e4015503787760e5281acb2f21ce284a819c2a102ae0caa818c03b0cb600a4030802a9ff30d7c4854147828e063a2d5c6370b55399e28484cc9cab1b1c10c8f02978b1b1c72a4b2f86be3ac245ec4d70c9e2f12429c27b201500564b986eb12ea24ac49d835b2062439c41085f3117a00523d9c3370f5500564b08e570faa0d6c14b843b002a3fe21dad0c115850056335864f12c22154429843b1cce170c675815302aa25b42c385890a7a00544ac87b30b0e166c1e083b5165d40c6810896e9fa3112c7e848bd917a24aa816c52d1e0e18ec28d48bd927625cc45e87ab0666266e32e8f068f570bc41ad82970cd61afc73d849b0f5522f649d835b204225cc32e902d148e439c41088bd1cae40a44cd83511e0d40b64b9902b8cba0d3c783405b80b645b2814c339062939661ad82970a3639ac29a814f1cb21b62811c02502b5408637a8972a03f41ec090501d88961482809c79306352cc63278b30a017083c848500382a23fe687c831a9fef3c3c67588230bb220127f6d10702160a841954b318872135c59888049cb3396418d4fe98d120f048588fe5a0a613427efc1f703ad3f4e0e1866c8fef19ac77847098fee1c2479e4fcd8be63cf277ec1ad02c533ae35e86d510463bf441042d18cc233ac1684fcb8a5a3982612c439184928863e087a70c9e11a45108692978b1c543de880d1789119626b84390c9e1e9c3e08fcb08c908261ae85fb041240b27e5ca210f953f260d6815a9f8309cc4854467904a208c3ef87a70c2a28842334fb9900a1f5c2864e7f84e62c5a347c43b01ee193c14a8151066e))) (q (q (ReplayFast.packedGroup 6 0x14ec2e28f091409078e32882f100a6081c1ad8671052e208c3bf87c105ce138c34b81e309b6097446a88b51e9e003a158c053040e13ac1ad8671052e214c29f82b10913290c17d88be856314fc275820f04f608fc0d1824300a615441038671052e0bc41588823092d0ac632885510ef61f0415a82b10d2e03cc19b84d309ba136c46788d50cc6110c7a384888a7f083c3628f028a4714ec72f8a38892f3d2c78744898ef61f0448c82b488cb17f46f4433f8bfa17142c883ef0c4d08ee3318f25075216ec7c9848882ab052c1c54053840e1b4c34686610c1e014c37f415382564422029c23b02aa054c330820700a60cfc72e88be867f0d6c873831790461f04174c65109c616ec792405386b613ac1038151052e439c4108e5700a6003c48f8853122108ee3308207114e0d6c87388211cae081c81488fc82ab054c1038155029e3bec4b44155847619840a98155040e13ac0078e7d10a6283a11dc1530cc2081c11d8e7d11bd08ee1ad90e71042395c10390291cfa27120aac35b21ce208472b82070f8e0554328835b21ce208c3bf82970ce20bc417382e90f821dec27186970b7616fc269823b11be11142918663091a164c07987428477208c3e086970ef60cdc1588635056614fc24b875a82ab081c18b41538cc21e3411d820709d615a40a9864f02a9054e1038569054a088c275815302ab233c0a8800f10a628020a9c35b21ce20842f982070ce20a5c21d84650b8618d441b8835067e17842c385890f2a201c0aa81530e0515a61ad8671052e1eb4328829706b6439c4108e570ce21eb402988cf05e2208c3e084e30b7607042b4405382a2014a2b4c35b21ce208c3bf82970ce20b9c0dd87c10c1e119438e875d116a15a43bb47ad9466119445f41c18a16208c3e0877f10420d6c3388297001e054447c815502a6233c41b883505e2170c38e8587038108ee10384eb062208ec10389528f1b0d6c330820709d619c414b83110f1a08ec23288a68f1b0d6c87388211cae26d481488ce8cc3198410389808f1744c41874661840e1bf44b9439b829e3bea18bce7d14850b8e32884e2840f13ac857820684bb208472b902910461dfc3bd835b0ce20a5c1788651066e238c15982e705d220a415841c18ce20b9c1748697038204ac3f442078dee081c171825d11320d6c87388211cae13ac338829702a20bec814800f062e27ec4d7833704f6402c516425d86b60b8c87388211cae081c44584eb118e21e443d9029135a0e6c330825c8737230c51542e3840e1bdc338839b05c61bd446642e386b60a5c17182fb82a214e43c582fa8737081c44586f5153d081e37b888b06b619c4327848709ba256410390e710461e9c3e086930d2e16ec2de82f1073622ec46d86610c623c24468439b890e1374327867106b6439c41187c10d2e0bc434985bd0b76208472b87a712b240a41cd86611f8e18c44db8f09137d0e6e51f865d0c623c2451a42078ce2193c37b848712b2137444584eb0dea221c44188dd11c6290433082071382097612e838d871a06dc4e4821521aa0e143d642078ce2193c4ac84dd06b60a5c103902906721e3431a839b0f8210e42fb8693156e43044bb4959852e1afc4ac446582a211924acc53908763fda478cd8902ee2f72461c35b0ce20a5c1788651066e39ec3bd87c11185238e1ad8671052e0bc432883370d2e1f0473d488b89d6266a382c6c120ed17766fb836c88cb1afc327843b08c915d61f2849083531c140d442fb863617742f182fa8a43083c11f44eb8a4213ac471857489d70ccc1ad82970ce213ac73d87c10efe1dec178865109c60acc15882e905ce1a5c0f1882989b614fc3adc741078d14fe0c9875a8a430ccc275855111c60c5478688291e1e3d2c29f88e309d60ccc103839b0bee0c5478688291e1e14ec29a8953088a14844ae8fe912f513ae47188f1111613ac52483330da60d344e583151e1a20a47878e63062a3c344148f0f0a6a3c9a275c88b11c613ac2bac8fd069a247a275c333062a3c344148f0f0a6a081c1cd85f70be623c473e88e30aea14f44ac844309d642c437e8ad292b31bf455f45758666088c47186fd0ae909f6107860104fa09a247cca4302a222fa478c8e30a7e0ccc4788aa90dfa2abc2f9839b040e0d344da48f191c614fc519888b8ca2222a3adc75b0351238e199853f06a20d3c471865112b225bc22288f091c70d3c1a8833306b60a5c3388e7b0f821dec47c88e312df0d6c14b86f70dea25bc103831507363c342f98829148e290429c8f0e92df2664455899d02a243b48734959932a081c1cd85f30dea28c247cc3330ce20d6c14b8635086e39ec3e0877b11f214ac32f88f105e20acc48cc69701e63b92478c52b069e0d443388e59040e23c247cc3330ce20d6c14b8635086e0d3c1a8853f11f2265410386cd1cb123e6199835b052e19c473d87c10ef6238e17888c389c6378c158488b866619c41ad82970c6a39ec3e0877f0ef614fc17884e305661a5c17480d9024a0f6424b91088f570f04268453f8d1a1b4c3d5853f0dfe14fc00a86710c9e1374199835b052e39ec3e086930b7622262ff842d06fe189a3d5c53f002a19c432784dd06660d6c14b8e7b0f821a4c2dd8635087210ec3d58351069e1bd444488211cae3efc18a814f132e397c4cc4889a1ce3b6c51b8f0912ed) (ReplayFast.packedGroup 6 0x1c92502c1e105c20712501c1671df128064778337152d22ce4fa88b28b0f161c51449f5952e0ce447749ef819619e600b8e8483a707dc0e945a18cf216824f4c2a9055636da4edc9db12e100de33280371ea5277627684cc93b7121c555416187d205824e7c48712e1273633585390c9e220c44390bc9393220c34b49c78a5a2706225851a937f17fc02580451dfd26f6301868511711dfe1ef83e9082900e601c91568d47011c02584d08a27195c32541c38c861a8a087c67303861b5c1af882510461fc43bf810f0a250aee15d8ff08157012c055438f87e20e3c20c49b7873e40da4dac92f06be243a4d7c9670a72261a3d6c2990f59267629686fe933738745ee81791969265e0f58ebc932b03b40ae497782e62f424b7c60908391a1e33286c5089615243438b1292b319cc36e491986b611ea47cc201061d23a6332818b03a207d416748e3a0e60cac196863d0c860a842f3821f0af243641c7802a91b70a7c10e83308137451c04d48d58ca603dc15b47a58216441c8044347868e1d8c14c87a51ece39743b447cf8d8a1f3a467c665059e0b2416a48c786e245c2461cea703ad10c600a89ee839324e400a89288327064c0e48430917b065c11048bb8cde3e0a446c00f1249222e542800f14c1221e3e98f9691071374243487b826a02f479a487986be2252429c0e102b520de0078930906b17cc2fd89fc90533e6c483481592863e6c488480789aa4012401cded186e09346e6445f93d20d6c4fa42eb8872135422f410f85d60eac08747fd89aa2b0236dc5f30db51fd613980ea8fd304b48c047dd877a43623ebc60521711f1e017803308d11eb61a0832a8f57244413988fc8f3b19ac81387f68f2b0f7c1e1478d8512090a3bbc53b0cea3bc23aec35121591d6e149865310051d0e010802502c5004639e875f00211c560a08e9a8e0705bc692467d8876117a333c42d07ed198634487f889333c9c24c8eaf07a518d630e91468c270ef434545fd81b244822f8c1730f39178610e867c8b671b142f5426783de099a24cce7d0931168e1a688528ad31b147e845138ce6168a244c6c11d21015e0258056871b1a14695433f8fae1f744028f0d0bc20c6217dc34d07190b9e0cd81d8802b005421c82fb0be20cfa00ac33f05ce15a400a84dd0dd6247c28988a685cf0b9c2c2833f05f6193c22b86710d1a15a400a84ff09ba2d0c37586ef0a6616cc751880f0f7e117c1cb83ad0912199c4bd45b38cca1bbc37585850b763f1c2c885b3139a0fbc4748ad306722cec59386111ed916ce34286030b66164c0c583691ebd0b9e19f864f0ce20a5c35f8803101e15a400a84dd0d2e0bc417386eb123d17c6375895c85cf19c414b8569002a1afc17345698de20cfa244c36906ee26044888e7f11f90cfe17d800f0bfa184c2f8856909120bec22b800f0ce21a3414b88ef0a26294431a84ff0cc216145a18ad50cca171419f8fc706fe274419c8b268cc31afc45e46358dfa1222309c6f5091115a624484dd0dfa121a244c489087217c2244c6130d1a0bec22b856909fe005426e86ff16861b3459386c90bbe122400786710a5a13ac01d87d70fea22344708513067229141c689c68c2715a400a84dd0c9e003c33882970d7e200c407869705e2184c52882e78cca0b9a309c569002a19c435f82970cba0b9a244c569002a137434682fb001e19c414b88d70a2628ec37f8497091214b455e42e789ba193c40182e689131afc24445fd8872257a2f8c2fb001e257a2cfc7a70f8218c21dac35912190bee31a86ef0c6a0bec2a486871f5a112c1da860321710ed62fe863505f61524343844b0ce2184c00a901d130225ec2f885bd1d4620543f8859f07560ed231ac635001e262231ac6f50bfa1a3437f861389f60bea2fecfcb05f5170e0348fa8892f0d3c82642fb892e0bec4b4458986d245c217dc6eb05f5125e17d86ef05f6115c33882970622162400a85c302a21bac299815f13022be424b45c385f616fe37588a68b131bc417d45138c9e19c417887fd214a1a5a17dc00f12d6144c2c480150dea0bea2c4c6fd0a25161e1ac89dc8a2715a434686ff002a19c400782970d7e22a4244c151087613ac3eb85130cba177c2444569801e1bdc4c4453f8ce216f47e98f7f1d45148e83d811a89d7197426e864f0f4e1f0415844e392f616f44c044978c9e170c4078ea30b7616f4784897a8913137421d864f0b860b9a17dc00f05f616147958ad485f7137417d4317852e3cea17dc43b0c9e003c33882970d7e170c38a880f0f7a1a4c34b845f0b760bc41cb8fcf14a10b9e38a880f0f7a0ac65c98ea284bb1a243d5420789b62a6a0e0c5ff0831003e0e0800f04b907061ad8207001e07041418edb085a11944bd400f840e208472b800f11fa40a445341e38be6184a0e0d0e71301014e36286071d21003e029820706b619c414b82b104ba208c3e081e305ce003c18b81c111f23f1c2dd8ea315460bec46741c1840e19c414b8209054a194419b81c111bd0c5e14b867106b6081c02982b103c6097418b8e5d09110b9e45a82fb141d078e158825d10461f0402982070ce2078c17384971f8e16ec7518952892f014c1038671052e276c45f8a330bf60824007816b029e148c73242e7856209740f182071cba247a12ec053040e0d6c33890e71d9e3c3c5978a19142e)) (q (ReplayFast.packedGroup 6 0xd6450a47e78fce27c41af8a568fcf0d741ad89e48e0f0d6c48946dd86ba0d6449945f98496240a21fc1510d3d0c664d2835913250ade1ae835b13190ace85789b0841b395c3ea815106e6143c2f18318841725dc65441a9852619dc35d882310421dec4028e5705660adc21e843f1d920bbc105820d035103a6074891881fb1c1c37b80fc8beb17e478b45278c9e272207ec6f30fce0d1485786eb13b61b742938511124225544c38f9b0dea19c448989830a7e25f448985f5130e2554441843b13b61b041a384eb11fe1fec13985ed0e66185c2dd841f1e7218147ac84ff0a9e257c001853701fa37fa3f3c6eb0a4e25aa36ec6eb068a197437b86f3215e24cc4aa89870dba22a210ec6051e7208742f54779842639c23adcc7b02ee2dc236ec88301ee0ad2293c34521d214ac375852712a90ad632982b48a4f149c34bc6eb0de6261a2c3ced703a1149e36e865d0a4e220c2c380f70ca61c1c15ac29305e219c434b880f0f7e1de42308ff305691c1e37589328dbb1bac45445878dd640ac4904575870617142c841098aea123202cc21100b103968b58e6b01ca0422273c58706b60d7c4ea4469859e0a6c0e8412b8256139c79784688db319ac29c86d48d2702f434b869316763e8a2ecc5db0bb23ee234fc31b0a723e5201bc341006d17de017812d01761c1a2efc1ed147500460ef80108b970b7c08b44998c861b1424c8f250d3e0f4a286c67706361f6c29c86bb087614342ed85df0dba1d6c410431b8a72209c36c8539104e1b6c7f785f706361bd441385390db21f9c33a85ca8bef1bd429c88270bee1f9c53d431b8dea256214bc29702a20c6a4acc539104e3fd44ac4a6d97be08ac6dd49598fce29f22e5c5cb14d917de2fb8958856313741584e6d9cda4582399c2730e65323e08280250371322e36385eb1d42087c014802a977f00b40188033005e323c5b383f5191516765f08bbf0b3a2fb2737c07b02b5399e019802f1106118218cc6330631398e09482df0222459c74c4161817628c201dc03b02c1238e01d88e2815700ec05545978076165a38dc03b0e351d5601d875485f700ec17d4e5980763cb23f9c03b0fe512f601d84bc877f00ec1df4581807616020c3c03b030d063601d818c831300ec0c440578076015a0dec03b0379394601d90ba898b00ec26244a580761292727c03b1ea10a0601d8280850b00ec1424de98076393a28fc03b0a3d378e01d8f129ba700ec72844cf8076133a405c03b101536ae01d8e8c805700ec0154071807601c26d4c6c70d8a057a135c38304d5296612182150426056a22fc45f06be0d7452c485785c6215c4064d5b8c82191431d901e822304a408849cd8aa2273243dc3d510f52c4e0a48b12946303745184a33828a28ca101c04304050bf60f082fc806f0a6401b41c38c92070a445c4871115126633184989a5717fc74046af8bd21aba62fc13b031d064e0ee8192987707dc8cb409f83ba027a226c44d206d26de22689b6971f152c4b7464d86d21932167c665059d0b5633282d49687110c5a1487f835a3a5a3ebc6890fad0b4633282d090df194c7fd468f8d7a1a3a42bc6511b511936107887e872716342d683928c5708e40f8434b80760ea4267809707f90bae329900684130114025841710de2e3c2a7804b008a096c02e801b10ae213c41e867507f621ac175864d0c563c1c199820910920d2c74242eb8096011420c85ff10ba1ddc1fb839710461e9c77582eb109930961a28e5298471a2445c4b8f9dd6012c02284190c0a398443784170a6a215c428885b109a10ec3398f05104621ac2758b8e8c6f195402f804b008e018c31b863b0cbe399a5c9c00f108d2e3e37988629687012c02384ef0d06133259dc13502661a5a0e3c04b008e112c0e3435388563cdc20b835307f52cc686e8464965f104c2f542d38cca0b4a501c4b11525256e01780bb1405251e4a3888312e213544ad49479296251c26d8950964f04f408d811f098641ea58bc03b1d052c4e771850688df05142378a328e1b00b438644df805a02b4383405b8086137c26a805a95f301ec28b815c95ab01a403385d695a71a74354818095971964246481380fe204a564d167022d2b0e127824d1ba52b066168c23049630ea55fc4491d150e7613d8fe701ea0e740e54abd8c8e3bb255dc12b02523842351c03b0c861924351903700552ade4ba892b06b624ea314c665053a0b52234c12b0225029e10d80a701091186234862908c12ad61ba8fea8e63181c39890df0e3d2abe01d80471e612aae05980a295470b7c893486782e6059c5c7403b8076219a54dc6651cdd18562f98614879700fc1e54a858a721fda53acde50dfd291e1148daa948b32045d8816d1a29290e6ad82af1ae929066418a751a2d28fe5b78c7902d2317a51ec133194900ee32e803a947718441eb8f68946f019c03590fb1d0928d67608fe703a128ce8068665058d28c6093910288df11bc23f864a9193273c4644a2d84623e7a515c54b1e4d1c7680a871c8e330b848b4470d8e1a3c6c0b4917281271c64049415381ba054a2fec2011d590ec603983b0879704942fe42038796080a514c2df22d1285e0a4818e942703240c74a11849e0ec2502c14507d2141a3b0c4790a650bf609482e1140a0bf43b08784941f1bcc2994a078186063a008c0a30022) (ReplayFast.packedGroup 6 0x1fc44a889250b7a0b8c7e989d683ff1bcc07e86db104a1fc40ff8a5f13f22a847e98a9c83ff24240ff8966844b252c29c89af1e7224244a481ff925214fc4b1413d84fe203c1a290e90a5a14440df8bb90dee03f437986db104a1fc409e8971139e27ec5308fd3172a2a9209ec6f301fa0d140df827f101e1b6c413870b10421f5441187c1104a1dac8748bb9039a1e9429686f50dee07fc1d5813d0c8619a434484b306520cbc1ab8379029e0ac41fa8779050e08943f78fe30b7a1ffa158c65d0d563d62143c3450de61de41128fe30566232c4ac8a2e844b257c40c8ea311061e742ad413d83fe197410e827f068a43a429685110dea1bcc09e84a50c920a8464582870996046c0368224850f08741a290e90a5a144432e82a1191609fc5dc86f50dee1bcc1ef8509044b01ac112877907ea025c1df862c844b196c0dc85a50b2504f60ff86f301fa0d140df865d04fe203c36d88210faa43a45dc81cd0f4a14b428886f70d8e053c0c0815d00f61de42bc83e707de08943248323027a1c5c265808b071504f608d813d02760e2a112c3450d8e0ca43258379086e12a4287889d118222ac5f48bb50ab22f920ffc1cd04fe2ee437b83450de607fc556832f044a01bc0358286844b07fc37980fd068a06fc32e827f101e1b6c41087d521d214b42888bb90d8e053c0c0815d038601ec3258779086e06e42878225135a270c4cc82b5113907fe0e6827f068a43a42968511037e197437a86f30c861a2419781ff0cb61de41f9911f082d07fe03390d71ef60fbc20b41cd8cba087413f834521d214b428881bf17721bd437b86f30d8e179c10f82131916393c150864b0d12196c033806b1f7602a408681ff064a03c425e84c3039909fe1a290e917720ac4883852d0dd61bdc2a7822b0de613fc10e880f0a2206fc32e80fd0db6208c41387c10e16252c318869b0af20fd413f8871059a164c3ad85bb136a0c643358ea305c62492438c38b02fe3eec2ae81b9044a26aa13fc34521d214b4288865d043a1bcc5dc86f709fe0ac488386310d3615e41f783e7037e1bac391854f0dea1b1c192907f1d3a09fa3cec6111bfe15646b9469b9dbe0d14874852d0e46144432e86eb0de61b1c1098fd9036a1a6c7f5837906ee05343bc83f50132025c7ac80710056172434581808d370d14874852d0cba0a840ae807b0ef20e240a68285074a3df40de83f88c630d148748bb90562441c29686eb0dee153c115880f0a2206fc32e80fd0de60bb41c283752262131c3188feb0ef20a844384631837201342c9875b0b761e72158c34521d214b437586f70a9e08ac4078511037e2ee432e86f501fa1bcc4a582b106ea44c45d487910cb50ac636d88230f821e9c2c382b10242047c00f82a100ca0cbc05482130af20fbc00142b18d3621f4497866b0c620ac4533469b89fe1a6c492487d89fe1a6e4a38d011bb60b84709421d81fa203c2f9834521d214b40df8bb90dee197437586f300be1a6c7a1878b14e6087451889cf10f928c6031805f0a12218c0248045008e28c4426421d8d8e0872539c34521d214b47a1806100c6144432e86f50de6196c316879107ea0ddc3bc4a31910608ac2a78e651a02310c6ed8cc11c5a384c6a780af05c205d451849cd88762732407c0fd068a1bd437986f7177229cc874852d037e24b44078aa6955b0a840e14aa79236253c28689649297273c4a54a73939e2a9a3ffc97f136629944ff87ff1559285650a891a8d3f10ec34f481994e625fc40c8a0c900328fc0bb88008f3b26d418c86510f392f7e34484cc8db71b6c3fb89b483ff44c41c582cd03fe164a13fc65b00ce3dec20b41bf868a0d9486d82190cba1bd437986c717960f9c2f58607037e09fa5e5c6c720ed2ee61a290ae84ff196c13f86b697530cac1968ba90c86179c45c4ba99dde1e444714b959caa3ce25b2c5850b7a215a5aec16f02e22d9251fcba9147d004612680109677307c613822716b92a7e29c88d08bb310ec29c85d919d50e7e1cf802a95232a442df88a906b62252548c299112d29f63328f6494f73d0436b4a7981c23ffa01dc045007529b611a8153832e06e2095c0dd07aa054c441812a94d307bc017812f20a1291e0988135026e31da51dc5e5083127162388532934701fc041826c8bfb012c1f085fc81b3036487f42b18876193c15842b5938a03dc26e865d056a268a50ac92d05e225fa250c06b094127c6012801f0441201e3bb8fd5100d277e26a87770a7639d24eacc611a1e05cc5ca49c99b1232d40b38d4492fb00844be42b7856e23d20cec19d03a9236609781331895234e469853d11b126c601281048ce719dc339867514d126960b6816918f525b644f896d127508ae3fd822b12e9264e3028418931b0d744ef497d803e0a8a4bbc7e10ab925ae02481f700e1258673a86da915705e40bb8c848eb732dc70f8bdf02f21d6a063c0c71ef60d940af422b9f022582112cdb9115608941158bca9157291c5dc475b996e387c6dd8a6d1155082e1058bab1afa05e463d420b841605d43ad495f94be2a744d68a9f0ffe27e24acc33b11832f6465881731b0922ae15788aa916f0cd419c88c106b622da4abc0d914512466034806f051d203e496835f12191fee3fd896b0a6e257a3fdc53b0a72255a18cc91506be240215bc2b706311f9e3f38a9114f2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc28042b385360b4a0aac1550dda13fa0c2c1d1030908c67a28c6b02d22de20aac60902aa2a8429889fb15b615cc3768aa708f20fcc36185eb0b4e08c415986430dc20b5451f8add82960c3a159c60f0dce0de41ba82b3137128fe56d857f071527ee55084770d8627ec3428adb02aa0ebc51f818106ee296251fc9fb15b62a842b98f8b0dda415c23c88010a62229a0aacaa113f6055423b860308ea1b0c117859882ab1b9456d8aa10ae627ec7c586ed02a920064008a3f16ba2e2c62b4adb954227ec301847508ee1b0c11985989587219c62d4aad972205cc62e4a5b866e296a553c06f20b92a960b3816916f927ee5508573154a01b427b89fa954b2a8423a84770c1e1bb4316495f88de0afc4af4aa18d86182478085a71cb529ce0bb8b9c94c3360c5d981711a2d297e5c4817318a9024e0498eba948736846b886111b2d28f611b85ea94632b0c560457f8afe1bb45894a2f82e62f82503cbaf02e2344a15ac2b5229927ee46c850707ca3d724fcc66308fa270c2cc4155a0ae055428349d7846217aa4e1c1451d72410c23749ad9b422fb40bb8e30914322842de88a48f3f32ac0b38d3a8be31e7c2f88c828f3f1e7c0bb817516f117c62f88bb293571c4c1c1861112b3365c4ac8d48870736846a98167198904961c1812493331b0c3f6498f990e2edc0b68d1a846708cc2f5497d88da0ffa4b1c16d175d257e0a28f6a92b3059c65d495182e62d8248cc2a100550b966788e0705ca371a484c97d0c95238601584cf07292366358870a91a31ac4460479d8f3a31c463b82a718f118c63188ebf20cd0abe46882af19560aac6d948d1855e0aa41538c8c919704cc77a42af9b5e328c1578e0891830fb477948ab9eb21cb61f6872c806700bc019802d16e521ce0d8802a817302e4439450180861402092c125189604a463b43cb83d60f2a43ec041007e335205cc0bb017121ce05c80bf016e2eba3d2c02f006200b45b343df87be3ad20f4c7a503d121c64388e0d19f60b846e8487190e233cc16e8ce690e30b7c1728dc8904f24642508506901f18c43a5872f0012419c66947b7807e1eda396c5d703fa166238cc03f101d0f6e05d83da843b08741ed4383825a1cb20c1c1271e3e060a10ec0bf070501ce0398ebb043a1d2c13990f281bb037438c481989be3c84211480f8086010467247b7808200f460141e99b6207a470b47a583ce07bc6e0475b807e1d6a3ceca4305520aac6ae42b38566447a3cbc1b300551d6e01e8bfe896707bc2594717948e28f2092c12f025a049466b40b9817202d405e8bc681732e9405c8d6c815b1c5c60a80ad17491cd639a875b0ef302e40598b508eb72ebc0568c168e6b02d405e80af16bd1cb609981271899104602280c100e10f6e20883db18511c5e05a80af16ad1c2e1f685068dbb32441288bf48d5704a446c40ff83d604bc07f82fe870702c460b419d833a0e0c16a469b81aa01c2318c12d0305169672285591c91140601e8c06899702c405b8b50897b0c1437f44bb824e04d462944b387b24462206c24b049e2fca1dfc4c102410ace1c583690dfd03e606e8e6281b3195c2c84035877e00d406c8b0d160e2c2c15986c50aa21b04299847915be03e4575847516060f3c22b86c3078e44f439f8b050f6e012c1ef822b0d861b0427784f10dfe183c6f18425017e2bfa1dfc0d9006a15443628b0d0d860efa07cc03501b22c3436285510d8603e41dfc495045503e601a80d9161a2c1c58582b30d8a1544360853308ea2c0c22b86c3227a2c1425a822a81b31b1436186c10aa20efc096840d0aaa155c07c8b3d0a66115c23a8b371b522bdc0b380db20ce41643968b390e72129406c8af1096a234429c88d6894b14ec29b88e0881b0efc36286c10aa22d242998b4108ae02f436286c7081a057c57e440d825a059c8bf9066877f1b143608551077e2d045748559168e1d845a443bf8d8a1b042a885550aae03e459e876115c90cf609f850681f3155c59f405186da0e2a01ac0350966191431c838906f20e1c1c0833d165a0efc0a08da9217e03e201ac4b3094a10342a8833d0712014482b86b1169a05242f28b1b0c4e18441bc8381166a12ec7dd803489771b0c2f485e50d8e21247a686dd10e500d65968b35163617a42f2803500e22b6c12180c304522b74136824f131d014636185e50d8213dc1f680510dfd12ce252840d0bca154425d8553097a052425944bd8d8a1b042998b448977154436286c10a662d22259c77f0a0103e656d8b1b16422bf45748b3504520aa409780f8894b0efc322863f0276052426543bf8bca0efa206cb41067b1b1436186450c7e17943fd833d099605241dfc41b0aa2281a19ec5510276281c2f2841a859b1b0c362854e856b0afc23742b3961a154c5844287976205c468a427f8c1a0db210ec1831e4602820ffd1471d09073625d8d5a81f305bc07c83130e6a1e5c19e41bf824a0b7c551916705f104f6379834501fa1bac37b90e9177206fc2968511101e09fc0e68225043a04f41bb832d029e2e540ff421d8de603f41a281bf0cba087413f880f0dd61bdc5dc90e90a5a144411281cd0d8e2cbc79c85eb081a0acc0a781ff83fe03f4379828683ff1bcc07e86db10421f544e78fe303fd0ace197864905423e140158019010a0fd42bc4287929a1b6c41187c1104a) (q (ReplayFast.packedGroup 6 0x1a342688645089e28cc83c80911ffa0612048c3db0951002e00584f509de1ca435383cd152a0242254ca7f12ae340c70a8e3701762b021e6c4f5096a0ad4350811a812313bc27a872911160e0405684ef1cc2002c37686a706e213d439486b50d061254393873b103202441ed83cd030a12a421143db913a22a429c889e812312542778e610d6a13d4394837107021bb420f868d09a60494056815f0e4e02441ed818503da1c9444b88a912c20d6c465400b89ea13bc39486a700162a561f88590801713d42778729111612c4256838106e213d427787290d6a1bcc4538125001529a6211815e93f7451c54f4961913a227c4548539113e258445449db808600f461e48d38c121bfa237c0bb017a37e215ac5e50839044e3468145222240340838eb3152a0a9406b846f056a2bcc58f8129022607ac8b382fe91171a9c80682cb0b251ca635882da84eb25c444589da814702c4051872904e902465f68d05188e331470b8e3901222a8a40ccbeb188a02445344727979233b464e872718591cee60d8c8319ba2ecc393ce6d078d17de06b89fa88471b1c7ed43db99062ecc60d8cdd078e024639d873f1e361c9c048827308450f3627e8a0507b6254446981ed007a093c1e680a31e4217dc5bc8ca70266206256fc2df05ba33a2534ccc31c2a340c5518e3692af362c66f8d7b190a255c6d14725986601cc5e742d5849a2ef2005c2d507b6281405684fd03da002c4698951079a093c05188190e4a2f3c5348b788017364c1e6800a953f28f47424a958c8e257a53fcaf71bc128be8b5854e9437198c84348e784c23a9222fc45f11ce2a541ac8a7e91cf117c50d48d3945e32e2318c8e7153e2c143188d2f11a6352a30ad11f0e0a01e22cdced11da618520c9c47d0c1e061455089ab00f2030483c83710b1e2344111896b0b36064a539ca731a912a7e6d18d730c223662473c8e7017a02ec6fd48e79ae602fc6cc419383262b9c46bc16715f5064e56f89c91af2359c6af82ab05ba064a0dac1b50355234e3088d54894b234c47384a511ad234e46984a5153d2c2605d80af185d2c1e7178d5102d6367a550cb071542320c0b58c6a95432c1c0ba8aa0960f32bc6c181671a7d2c1664f8cc70c2232f257bccef1bea327c4ab8e0495b704cc0938cf495872ba4572861113592b0616f88ca955b2cac0b58afa954f062c0ec829b059d29ce69686111aa5290673785f0946307c42f84a298d961a9c37f44df940a0f6c30884df148527ee5798b4b166628a458f4919831a0d5446d8918937306d412f469b84be06d411e869a92fb17cc3398963a112185a46cc33911f911be58c846e90cf2ff45b0816d1821209e010819b1d0d204e3c88f9f0659058e07081628f2b0a1486e477f83621662391ca8f066e29221edcac31b4102b61ed80ac8d6f2ab40b4816716d915fe2bf8c6715ee344a2bfc57f15ee05a45ba457f92c631fa2bec1530bd50c7e03d831f02b5132e0ba8cba893f066c0e8447f90ce31ca1edc0bb099509061088240843b0f6c10e446b855606fa20acdf9082a02c461f441594e637e21ffc16b02ce32ca156c16917c5096623f895e8463018c02f8506834b07f47c74185846229020aaca3115822b6c6f940ab8c1e055430489fb0dda1bc407d8aa70afe02ac1f4850702960694793818502be13a43918367104e0ebc1bf83210f2a075440986b7015210720c2c60f02aa1bb4378857f0156096407d857d0dd61b0c156849f1d3a3e7c0c24259834a1bb4378860f12f9069605584010dbe1b9437686f107d2141c0a5860f01f627ec2bf8aa70c12055436183ff07160a3c79281a50bd609642dc43ff8156100436f860f0de21bb407d89fb0c12055436182ad093e396c1d485eb0b723e7c86f83fd08d629f2156cf2513f502ae37886ed0c1202ac0a285070efe1bc4055814513f6236423f86c30dbe0ab2055c0ab0de21bb407d86090d8626e420a83ff06d202a401180811d3a1e521ffc6f10dda02ac4fd860f07fd25f64fd837107ff0ebc24f8f24815727ec37886ed01f618240aa86c30a961b7c055804d02be3d0c27483ff0c7a03b414c8c8a87ff25f423b846b0c9502ae2bf86f10dda03ec375860902aa1b0c05581ff030b200445340ab93f61bc43768aa702aa183c055849f0cc63bac2358e891cb60af47c740ab86fe02ac03686df0dca27ec37886ed154e03ec304815507fe061423b84750b21061620783fb1f3e3a14136818487ff27ec0aa8eeb08ea2c12055c6ed0de2141c1f280fb154e02ac46c89fb0c12055458383fe960b2c14583c4770b212c1630483ff962a0ffa0c2c023004206123adcd9709bf32ec0b98be280171d6c6d08d7919ba306c5d981ef05be002c26f4ae59bda2b946b84b0383160b4a539ccfd1c1e375c61f801182520042468c8d11cb529865308a7317ae05a469f4a7382d629ca561ccc502e62fb2156c47d13860ab2502caf11ae115f62be8a04904f0d9c773882707152a965528b0318dd219e561886702d22daa581c17317412bfe6a18cb302da2f6a57ec8f304e6240a57bc16702e62e624a8c95117f92bc65e4817319390e7e1cf88e095d7087c0154ae99b2e389c0bb8be295cb05dc5e44adb84a23712550c16f1a2d28fe0c68eaa93f71bb437884fe8dc3093461f401185c200420aac6f102a914060a2903885ab) (ReplayFast.packedGroup 6 0x9c62ab85811f6d069e44888a304e6223a0d0c809037a034c37f843506ee1464362836d0f5218340fc88a71302062412d81a101c240e4737806d1586171c1e141a18cae1ea452081a101da1cc435290108343290400f8a3e831341e403f88530be1034e40481890dfe0e2c0de86c501a6146c3248453158e069c3068f711f91034e40481890dfe0e2c0de80d31caa10047c6840704e2107c36281a10fda28c20d0c535114622a40d0897c83f31b143f68aca81a71bfc1c580d3034e0a3c250897903f20b3c74d8a31114d06862f688b0831306f438888090dfe09ec2b5851b08a62b1c2e385d5232206241b2815b00fe39e20c4c51b0c9215ac1b681d702b20c940c481a10b1e0ff213dc1bd0e221b1420388a70be2038443f41bd875a0e2c13d81bd10f6231c0ac815721b61c6a142ca8114b6159c1ae89d2837b20241d686ff07163b7c14288d7037a0f4c0a6851b220e19247b348d7958e146a142c6c5050921ce5008a508acf296c50f42859dbe101c2148ea11f920a14070814c875b1b141d6837720ee0db40ac81570ace06c438d46e1a03218443708dd68d4b1a9434c864a8997290c30884ca8953293447543ad90121bfc1bb865709520f4c43980e1220e29641f883ac90e71b1446b856b0a36114c52c83f100f621cc2cc48d7880e10a4217887f00e2039c0a648cb90121bfa339c6730da9231e43787268b4b16946d040af918e02ec0578c2a918f35bc0588c18916b38d42aa8d8890b30c642738a248b3b00b42ce8858896704dc259405584320d9402a48098d8a10b421a83fb116a202231ac63521b920262ff8d2b228e2cc440448b58d8a10b41fd843520f20a242ff841908ca2022450c4650d15227e894887a87c70c0c180843287bb0f8c1ee8394913b0b3c3248e6a911717ac8a388bc90f738d471985591b1121be78c8942906f0ef4470456d916a15b44fb47298e52261240cc66307463e42384c5f30e110c2656d8abb19b90c1e18483068fe738ac6c185551c5d155e7158d830ab2389a21ac4350fe615542ab8e40886b366c6cf85531b2d10ce21a843300e1203e108802a8fe7390c2ac8e468fdb03847e447798d8a3b7227ac4f5151d1cee4c38945126600544aa4733801e0054558472d920e240c00a89048e5320dc4a14727943a3c7454b40d5886a0352392c53308ea379238bca5f19b91c3604b839e8e0f254460d44f589ea2b4212cc25920191a6e34d8c85176a05b468c46d9801e24aa35ac6b505ab0b54125824f16a90b5616a8b5a8d6b10340b686a78d4e092c1278c0a8d4f303c1268d20881b103464a824d17f11a6e34d8c6d02d22dea34dc17302ce2e7a32ac21f07ee0ff421a8e8488af03c446d8aeb06610a8e30d85ea84830a8c22b824087d30fb41f486268a1314246b880b71765142605d80b517910f960a283e508fa142227ac00f14ed13ce022804b082d13be18e8edc860f0c1c03844e3910e1f82269c6f909a50ec612783b089bf008481144d380161bcc4c0446f852621ba201c53912c9005e27684f1002d0d6632a865f0a11002e1bf800a83270d641af89048017183c0c984030015115e53e81988847407429941938d62064c005860f08071b341edc8c70dfd0bf6271898483270e0400586cd09de14cc34186a708961b140c98e5f08460bf41aa8a7d0b250bf62a381c70d061b1472f81810896108c27a84f302b601fc34d419380161b342778193233e14cc36286a70d06112c21187ed03021f3c20181c28327002c36684ef1cbe14ca089ccfd1c1e0bf46eb400b9cc2231c1ed83ed0b760e04089800b0c1e134c37f8a290d820d441a7834506fa057c22b844309e211bc24884df03262344318c3c11325137e452889d113e22a444985f30cd61b6432890aa88df11f44af86890e59115e0af83ed0c1e0b6c2e1900d00d6175c30285f703fe06121edc8c709be0e04089800b0c1e1bfc1a2815f1e120f6c23e8f5c87b7115c4d583db114212c45218cc508de203a2fbc8a51152225c007889487b726ac1ed863089bf044c00588c70702183c37f834f068a40340af89ab114a2274449889907b622a444b864f052a10ec2f9866b19d5044e089800b0d6a0dc48b8860f11a21a242218381083e134c37f8a290d82257c53484df0bed1ad6089838107d2107c005860f09a614242e1806b028a175c302837122e21bfc360834513f6057c0c285f78d6a2292089c00b0c1e044c1b885f722e21bfa2fbc41f0bee134c45285bf0d6b227c45483db0cd639d477845f788860e0430786cb068a057c78484df08fa22aa26fc49107e20612089c38107d2002c3078509028a04fc784837122e21bfc514834502be044c0c283f11155044e0af88a51132225c45080151b42380c68281611aa5002e73086b109de13d4341800b0dda0824379837107021a9c35a868d092a229c08984df135601ec2748e4f14d1137e1638107222217da089c8a70226137a350c55910f5177e7de8aa689a304b438b435986b21c1a25dc5ed0e6512d604088e6863f03b418f44ab825a12ea05ec0bd0ef112a62ea89b8880b02d438643cd817e177a17dc66505f5024636287f280af1b1c02b400b801613bc1c086a71cc21bcc3418091095644444538a69030a41e40edcae711ae2c2a048c4ef1cc213d4005803b03b6101420486ed07020dc439486b50d06))) (q (q (ReplayFast.packedGroup 6 0x329c6bc8173179d147e5e08d2502d235a2228ca0913c6282c4ec84511419116e2de845a8a2701e460444d98b761682254c67509511356528833b13a1132e51c833b137513165338a99002a2ae225ec7bd11d912ae0078a70895319ac33b8a6a841719ac34741639afa2f44105816902c634da252cf190e4d128619b8339133d0d2e72d823b03620d2a24eca23001e293a0e7c607039e16e2244c1b70e3d116e7e98701097511462de82e28853181439544138752198c2bc43ff8ca603dc5708804867f1afc19f43e38b7629ea198c6b706610f762c885990c3215f21e5c3cb02d605bc64343cb98de05d468d43c79a860ffc6c343ad828a0f7a156cd97055a35221cec1850d9a20021c9c9d5134a2eac0b38b70866b14b428e433198ee2e9c0b68d0a85ab10340b982d4802302c400843279a6e32a40b68bd0864714ac8b540dd9a6e381c67b8e2101ba372a189cbcd194205b4698430d86620d52185c665203d0c167288e6a859335e464182ab1abd081e10384dd0ff9081e1038ab2805b00bc0168b6e855f07ec0dc42818f3a1564157427b9512136c541424d8e5a243a0fcc6c11f4a122440b41e78ba2173c038407780ee284207fc0ff123d077e07a8049012106f61ec83d51c89069e2098114834337bc61c824d1b9d064612581df1ee906261f980350bd5060e14180c482c33e9431341278bce189a088c2df022103fe47e83351285036e109878c801343a400440d391ca272c19c8a8e801300244b940c78e46239205dc4a1071502be4e588e506762922004d0e90011023606681fe80eb02bc6b78c191aee336c0088d6480130234004807503f202ec1bb838503221fcc3fd90e1160e354470a8cc306260aa444b87ad112502ee00481f9011a01d485a87fb160e43843f981891aa2367c6618e150176036c15487e8816b069c62040758012023403a81f906ee0e140c887fb160e340c70a82df112901ce5858073167d01d6004808d03f21fcc03a81910ff62c1c0c48d511b3e340c454831302c2225c1af8759112101d60fc8009011a0dd40c487fb160e367c7238d031c2a226c41580bb09b207ac03a4093955a2c2a039c5591689002676f808d001207e43f9843514f201cc0c880c7219a1bfc07f809302ee1fec6cf409386121a342528d031b3e391c5a48e15016a0b7c5608093030607bc0f381e1044612747258dbf1bba38fc1f5869907262a4486f40c79d2a0f8c25e40738fe603fc21a80e106ea0ddc06383090a1206246d487fb0ea6367c62282a302ee01cc4514009811a07e406985f101fe12946818d9f1c8e330c0938ebb0e921d2c39c872f078e135400440d383f210d404683f1034210d43f9837506ee031c06987fb0379034e0c484a501a6340c6cf8e471986385458484dd09c20f2a0fcc08d0a9d072e30786fe834f30fc2ac8c1a834310d421681a10dfe0e140a684c4834310b40d0838a831338046fe85551ae103fe5f58be70aaa2eca049c0b50125034e7008e471c2a330c71e82a908b603fa046c0d31eb6034c40486c5011a1bfc0c48aa11df639ac31d86490c820b243fc86b90396233a0c4c809011a1bfc2ab818901a6374c0d384bd113a39ac56381cb8b1e0fda0d3c8c5117e0cd4458408d8312034c362916b1cd6147431d8641114e2a841638065080e023453041a183f21bfa046c08d1d0906260698e6901a620240c48aa1034e068425e90f08343069c40480d303122a840d086ff0d8a39ac1fb863b0c822b1c3fc858f1139069e06981a1145e10d20d0c51d080e147a0c4c0d31ba6202436281890aae1bfc0d08385097a1a7435486b3061a406425485a520fa45340f6861114e6290c67e8cbb1c8212ac01f83d912b506860c488090dfe034c7358ac71ba61b141fb90770a3e163c0e58377113d0626069880922d6107c44d88a31152277c44c40d3a1d2034a089c6f30bed034e06988090d8a044c2ab86ff070a0dd425e86b30616406474a85a5031217c4265907909523edc1ce90db03a2055450c4189822610d428c86c510121bfc069869d0d52192c1ba887b06161acc25e83850aae06240d090db064e09c430682691d9a075420785b083430684477418982261b14069837510f641dc138411381a620240c48711034e044c13d88ca83f310bc0fc427b82ae05641ba90db005611441ee842f162d069e2f884bd1d29044e0c480d31012044c3f98375097a22cc0c881a1834e0682089c80901a61bfc18285190d8a044a0c4c0d3031209ec28d8649156909ee2038ea08313202406981890dfe0c1474a85f1019a07e62148b16837b367c0ba8cc28313034c1ba81891195064645a8e3683130c14362818904e20e7403f8ad302b5062636288b51c6e1464089cad30d3a1aa4484815a81a743a440481bd01a61bfc089838b10f606240ac815721b63b7c0158819032212841389039146106461c58f711f3625e488385d3029a0a020c4c1bd0226034c40486ff0cae21ec1c584350a32155c36287a9032218340fc827b1462062481c825b00da0f0c8a5909c84f7064430688b30342069c54887ed1d5509c644888791151069e45b88c4834322bc1ad88ac832321bc4fa82b68227202406986ff0d1a10d428c81bd0d8a0ddc76f81a102b2055c1b283230d4a169480c85130d02069c13886111586013403c871b00ce06440eb86e10225) (ReplayFast.packedGroup 6 0xfcc76a812b0eca13342fe87cc847b057c05a896d115d02de05b8355047a396a05bc15f016e03062a684ed09e212b437f85ff137e378c1e580c1019a10621e5c9bf00e20f2c550847d0ccd0f2e2ff83f31daa10640fe80790a42447a05bc54d02be1bfc05b86250512128427385570b8e18d205bc15f0dfe09ac221838b06ae02dc03380650182033476a85bb02562a840828025079613341d583c10fde155c331896d15ea3daa1e5c15f0d1207541e5412b819a0304032815f04d6110c04c81c1094212fc09584a284d7110c87184c115420fcc85f81c10c7241e205bc38b06ae1bfc30785ff0886057c76a85bb0c3e1d9426683ab081e0edc1e087ef016e155c4b68d0d1a7a1a8469d40b78716110c05b412b892a04aa05bc3f506da02dc0a688cb12d61ecc74240b787ea121405b81f70f6628da05bc0b704d6396a3f7c8730fde24f419b8a4a8ecb17fc31f84bf20f2106216ac24f04960b5239cc7650e7123c61098f9e85cb24241728cf705c2372a3e6c3a90f9922665cb8c6502e6344243bc89914891fee0eb81d900d626c23f9caa5131d1cfe31d86450c82110c3fc4089855602241138a1118010aae5a7807716fd004637087f30ff605b45c28b5900222eea0f4c1e90556307467080111b4d07a66288bf90022325205ec1e915d202f41eb81d10f6e05e470e855704a224244f2417991e2099c56f817910ee3bda133cd7902ee2f3a0bcc73f0f0a2b7c133811719fd05c64a2817102f231724a2cb6d02de2e42484c2e505be0b7467146ad89060fe2095c5c715ea2bbc594812b164916b62d6817702d62dfa2d6cb8102e233220e9c5ad03a510562f88e9507150b26086810b00ca1ab205ac415016a0b22483c3b11335239e1be83870be10ec67058ded186e2f5c0f583b085ab0b5460940b5a03202d42ac8cff1bb2004470842a38c3e239c151445988b22b740fd87d083eb07d451a48af915e34d224ec1e71e490a16142849c91f3076c76e48ed8c360232475cf111f3e124a2e5c5a103d6142445682790ede1cf42e588e599ba2e240b48cd091af0de41b88a608797235c47283ca91cf2bcc5a28b3316962c7c16f869122d12396457816b0591235e7058d7902d634d23f3c8d70fce2e9a46bc16b02ee2e42467cd771a66059c65247f3989e324c5fb8011192d1d963f981750ec91f9e0b88d0a89eb225c1e7816b02ea318a05bca6d0b3102c67b480b701622d62273c4f512e112963f384a50abd117e683858f07f10a1622f84e7050909f607a827d00f1232e2478639228d139e17884e6825f04dc0978cac918f02c405f8c34916b04bc45a468d828623e22a9ce250aa61a32413cf870316209a462cbbf15c6169a186c3710619127643987ef127a0cdc24e48bf807a22da40ec559079e0f2471d47278d8e37aa0eecd571ac207746ac44a58fc220744f584a50e4e1b5c4fb48b7849e3da2269d0eb073a200426986fe916b04a462747958f2a0e2a3cfc79f174522ce0aa856c8e472f5c3918d3e9163382c653816f1a6906f60de83d71c9122be6688c111a5a004469148ad9a8a36240b48bdc913f35345f381691b351986086806b00da19842eb42b990f625644ed80b5049e0ae444ec559197e059c6a642b99906366c555802f057111ae65f8e111b7a11ac67f42c99836359c66e8d79002235c20dfccdd059235e464181bf1b11226e1be84c7102601341099150913322645bb816918d122660b9816717351e7e3cf8b6902d231623cfc17302ce2e323acc7591a1116e62dc879e912f225c6ca83d11b1d225e1ea83cf1b2113462688a47112d214e4298d80806300bc0188c888ffb36043fe8d3c81bb037470d8e070d223882120c2410c95225e6bb812f0266320222ec45d183d16c62d8802a912700fc01e8c0490f335f469b8167195104c669e8bd502da32b2096c12d18f204c46c0413587aa0f3c7114041808200f4610412d826a04b4656479f8f3e35fa429cf611a7920ae6278ccd02da2e1240cc38721e220022e5c1290b952026348845e900b018402f830e8ffb05a45ea47fb999a30340088d1e8fe731740b58c768fd30d5448c84568e0734342ac8d3c85530aa438147c99eea06441278c208f1b34ec655816d17a51d660b78c748d6f1adc503816b02ee2e6235bcbd31a7605a435b4195832a209a3a9c1fd03711cc614087308b7316e40b5817518cd16e6689816f18fd0f2e61b85b919f10f1e1e583c68e9727cc4fe801513cd09466e68e1d04a230da3a4c043007a30c239ccd311942059c6ba45538aaa154c6bf4731995a0aac6da472f888a1232396cd41196205b45ec472b819628b42f5472382da32ba35cd0bf228e1ae48c3470182823daa370cc97178605b469346bf83fa15f235cd017099d090e1218247032e133c84946b79b2e1b346bf46b3910e25da106c20d10411aa654e801514dd13ae27588228d3b32fc6cd817317cd114e883810b08a639aa346ce290ab2361214ac33705291a0619c820c895712ac546460787923c5219fc7c10d250a56220829502a20cfa2eac53909ba10ec7f188ed1cc917461d48e5b047a0ff2250c5d10942289a2e8c33b066e26a219fc33f21e9171e5808af5165205a42ac8ad707e62c922dccded002237322d8c21103623f622d2c021003e104c08545a19ae234b40b48bc88acf35e43e48ca68a57)) (q (ReplayFast.packedGroup 6 0x133c3e6407382a2259a00cc0c9028d004e0af80730a9e0b3437586df0dc600641c08fbb0102025c00980c301463a4440b401382be00641c08387010201cc166854f0dd61bbc36f86e50712025c0718fbb0dc6004c051c4a10e460b34299857d1cb5004e5898ee302be088c00980b71336219c3a7824f03d6028a05bc5330cc63c941d4862d137a090a04bd10b0cc61c02040c01900e6153c37182cd0102451c8c34081803201cc1c483810a9e1b9437186eb0102153c88a82cd0192317c83c80b716263eec04b85a71d0e08440c9838f0916046a0c9c0970192063c02f91151f76057c078811b8236064a040c01900e6153c3719115059a03240c7805f16261bac29986630d710066040837f00e6153c37186df0dd60b340af81a714c220042998483003210241fc401982be200453084710906121400c8f6b0c9601ac7c78e5a803300647b58eb90c9608bc12283f900be067c20088e0834f0204039854f0dc60b34395412b8b4a3a12068c2cd13ad0206039854f0dde1bac04080ab1301020606880730a9e1bac04083550dc60b340af812b21c6069a0b8c6110afd04ae039854f0dd602041aa80d10dc60b340af81a700e6153c37586df0dca02041be80d1059a057c0b88737025622b20d3c1850a6608cc72d417186aa14cc24284711d720902068c08100e6153c37586e306aa08dc16685ea810301cc2a786e50dbe0b340af838b010229844008819090a050c7b5408180e6153c37182cd010201e4748911e810301cc2a786e5071642d4039854f0dca0e2c37186df0dd60b340af8081137a0344550853307e617ac4c99147077a03c40cb8e5a81e3133c01590bf0c7a03c2068c2cd21e2050c3318f6a8103057c0408aa10a660fcc20c87cd1e4a111c8c84081871643c40408201036a28da040c38b02860c3a039c54d00e6020450b80c30b8603440648149095a12bc253838706f20e247718fbb070205c451d81a70dfe0d64729864b08ea3e3c6f841a78c1e1bd439284a107623872040c54d0101065674890de832714cc09dc1550499046e0ca8a34816f1934136821b230d02060398381016e020409d84c3023505c67d2841882371b0408d907b0d9243a2071c17106250206039838906f20e1c05b86f503263eec1c0815f215e442c0408ec70812101c02f86c10bd6057c0d38ed901c6127c0cd80a71c9d069e857815f1eee0b9c0d340818d820e041fd86c9037e1a2476c8605117218c40718e9d0336020472741bfa15e442c3608fbb037e030c59781f902a616da0dfc2a303ae069e12686b50dc21e8436e82a910b1064e1c090e90c2a1b241f983f50c623b8c31640b78dfe02dc0b785331bcd05be1d48de481c70f045ef40dd9bca120c6f340b78dfe01cc1c3837907120e0421680c9222a3eec0af80b70a6622c4071907911d60372071cae715f605bc59540dd9daa18c40e085bb03ae0eac1428251049902de22187cc80e7057c03980dd016e0e74878865f02861e2a05bc15f00e603741ce86f50d8202dc1a886cd0d96058c071810b021a1984012806b0c45058e257825881c71cfc7b140b782be01cc06e839d0e7e438c37586f50d82125429a8a610d92134c0df810b021a1984012801f01ae038c035806502463c2411e84cd0cd209d40ea820b034e0ddc39d81db1de2208c3d38263016e101c1f78e4c816f057c39d87b70d6e1cd412d8421049a02dc0c983ca816f058c05b87e70b5a07bc6ef42639096399c42f420b8d820e2c13f820b0152098c597423d8d8212e2105ca6108320fbc7ac41bfa15e01ca06ec0730dea1b040af861504d603741be90f115421b241f983f50c622c9c455861502be43c455083f30c6206fc0af90f115420fd47ac8f7915aa3a1401083e6837f185455083f5012e0ac4382844d1542264c0df844f1eb23de403185b0837f133432180f1100a3ef402c802a81bb09ac03986eb0dea0f6c06e837106fe0d4436681bf001625fc4a7891b130624fc1058964837f057c2b3871303d6185436084d1037e130411e87130572252a0dfc15f0ace1c4c0f581bf047b101c04641bf837e437c11e41bf929621ec0df895881bb0f6c039815f15420fcc06e8aa107ea1b24212838b21ba00842bc44258c2a1bac37a836d04b60ac61e082b081bb01cc375815f07b62a8438283f506da03741c543db84d601cc37a82c906a243a436086c907ea19847ac43cb86ba248a135c07304d6197c37586f5215e0f2c00581da8797110c7b142a38c1a3dda135c53100e5076e4bf892d1306003c49f40dd847237c205bcd471b1a05ac06e407382be02dc299807311ae29840c288ad06fa438c39b812b91ca0b7c4984073825601cc1ed41bf837e11ac2ac894a80e702dc299812b06fa0d541b8815f0bfe01cc0ed8a3c80e717fc11b90e30216403406b894b054601cc51e412b816e14cc0af8aa10592042c13582890cce3b54216858f0b161d9411f85e91d7102de0af80b702560df41e5412b816e057c095837f0797298440084831bca09aa095c0b7092a057c095873714c206141aa90e304460f6c46b860f0b9504ae0af80b701820d5411183db0c1e1c946f2842d090602e4198887708fe15fc0f583d504f21ee421240c190020e2c24186e514e902de0af80b706fa0304095826b8a9a1bfa095c0b706fa0e1409583a90ccd04ae0af826b0886) (ReplayFast.packedGroup 6 0x200cc19f1219004e000832120790036054854701f50006009800100320034067806f008200bc085819300a20c8c10540518026000400c802f00a21b14310828b050618742f581530356028a017c06f000200640098289011606fc01786fe81170004144801300320034067806f0082064c105832300a101be0068f5721d2000400986c500320384028861d1f9101462a586fe8083051487580e4804f14b4229401980020e24009854b002600040068019004e098c3628031851218d2013c0010026003400c851703e2009c017c5490dc60342013c289004d006640085170be100361bf8001802600040068019005e3a5477d90f0805f003400080130d8a00c4263802f1f3e3bec1be8f5b0bd61b8c0da402f8026152c000803100260df40178f5b0dfd00be009803100020df4550817506ea088c02884c7001a1b143078df7223e0fcc2dc821d00821f441e381fb031607b41eb830f155e048c3db8e77005e103441d40418d8a37dc88f821d0b7211643078aa102ea088c02884c70c3208041208827061e2abc09187b707ea3bec462804109ea093473b803d03b90146036806f061d010680d80bf10f204b409a80410f9206440f28da4807b1a9c0b3840c8063004c2a5800106fa004c28b8027001a0004263804d06ea0df426f80130a2e1b1437a842d20f237dc0fa8459116638742ab8ab6805b03ec12285c2801b00040068e95070e0df453090f109062d8c3468590804b38643508d7c801b0df41c388e71eae2002000c0130a96004c00680251eb6000437f400d8026145c000800d0702009e87486fe80030034009802701921bd40008f9f0ef100060098001001a1b140bf85350a8e37dc77d8275040e1574126873b0fc217ec254908a804f1bd4000860f001a009c009802501c600c425086e1005a07ac028878d017e00f40618c5f142e22d409883d5011609247b4803f1055022e2ff86c5102d00f625086e10f1a02fc07181eb005a183c04f808b007a04bc09883d5116e0de4193408b8942027c39186e10f1a02fc07181eb005a183c7719057011612c423a88b511260de419388b700ee0f3c69c409f97ee2d640b68c0c80a300c40128001001a009c20484a11d8e052409880e31dc63eec0c388b50dc207ac016860f11260de430f8aff07b2014412480b080630094018845f02c100c6006802506f600040bf80270a6a107c76381490062187c0288873018e15b42fd886f201d014607183270262202457f403186f60db2000c6f500a2003402780130d8a000411a8edc8003004c362800d00a2013c7378fbb004e0e046fb90791426048c0648c5f0a2e08fc1bc842d000215b40aa84651d51000611180c9142e183c00088930062231c1178e771c4e0f5471540518026145c1fd800d004a014400985170dea128420480270c1e0de448340518026146428b800d1f76009c3628df7219601441c0816114b2091c2c7858d216e12441bc813a80a3003400986c51bee145c0bf80270a6a107c01286f506f212944cd402587020036009800d0a2e01441fd8013001a145c01380510be2027c37f83510812101c1b886ff0be21b2c3628fc9035a17ac0c08025044203d40ca85ab0b81027e009800d00a2145c6f340518026003428b85470d8a39bc012801d00a2027c026871100f2019c07d81b900120d5432e8ec30cb606042d48992813f004c00680511cde007428b854703be002437f875d09fd0146737801d0a2e151c028804d01f61bd41aa800880a317fc3628a3d0bfe39bc00e807b0a2e151c1c5800901f63a4c1b6400d804e0144006839d0dfd003601380511002004c00686f506a900362ff83311002151c36282331bee1de410a8211085a1e9411185ff0c1e11fc0f58801017215fc313827906e21dbc3b687750ebe3c843dd800d081e02a407d887707aa080c21388990ab202dc5d6400d872607ac0e081d30f3e1ad416e81c5013e00340508bef16a605cc5f841df86a21bfa028c2510026009c028826306aa1b3438983550d9a45ac1b8807904fe077c135427f8c1a09ae126809704e6076a131c99d1541014612886ff06a21c140284251885a17fc00980270dea09443628aa1147a0d52128c5ff0dea183c0098547004e1b14128807906aa128410e81c10e7205d42dc81eb1df60fd476a86bf09fe00c426881351e2a3a3c02042518bfe004c3628251147a0e2a128c6c50bb905ae3ce87390e620a040b582a71a390916257846c848318642d3417584821d640b5817518b5001e13c8e770ede1d5c021803d000e1d2422e8bfa8487207444b42419ad6325c0b38d26847b156464c8c9a846f120c24283dc845f07ac0f28dac83f3049c2d481c0820b041402f88370055009e01380130d8a07e429683fb08a63bec07084071f9107e601380130d8a1bfc0fc851701c20fec30d8fc88417151c4a341f9802607a677d81b4804f004c0298027037f042c1a88f5a804f004c029810b0dfe009c029810b046e1de205ac155016a242a0dac7290e75042e77d82c880a703847374027a22a0e2c013805306d9009e3628efb08a6042c08683f3004e01b42a383c320f207020d3c70d0a6501ce0398940833f002c05540cf819e444a0c9c7fd050e05dc0b58b9a828f0374299411b8f4207a435a8900816f05b463e40a393e2042a04bc8f511fe23cc00788fa8103)))) (q (q (ReplayFast.packedGroup 6 0x1bfc76e8001002202841f986ff0d8e41e44788065014e028400883f306fa004c000837111b61bfc363907900aa0dfc0938f87070223c4032893110e2261402e821f03820f7c05d85331296397c4a388cf00ea0bc411e803d120102ee77d80f10776153a053c11f09820702050c0a10026004400080a700d30d9c409806900ba019404a80c9098e1e52053c0a10026004400086c70dfe3b7433388f1219e019455083a902190286009801100021b1c83c834301420d9c46d83810dde0df437186df06fe023476680bb21c6159c053806700ca06e450181d1023e134416b8ad50e2607ac4ac821d13922efc4d581bd070622fc4bf86911881029e000801101421b8c05340bb8d8e41e41b38ecd0686023446d80a700ce074405d8259016902ee2b38a15033e02d2053c6c7068607fa050c0010686004c00886c70dfe23b410483f7111234ac76e84ef1bd2153c2c584b8811f12b40e0404f8d8e3a7c3884013800204f400080110026013c1a180c911e201ec04783671f4e03b43718164811f1bfc000801100260324478903c8027000409e80110002004c37f83670dc63a840f8804d098e1c9c1c5401380220004009802f03e20134263806f071500be7708000802300440178001011e1e440538ee31f7602ec77780a1065618f446d81b901a2164a05dc381014f00bc000808f0f22004436380a71dde2004195863d0c860a847b58f730175029e0178001011e236c00886c7068a1bfc36f837f06fa1b8c07180e504321d34134863d05423dac3fc806b03aa02f40538736817b03940088001068a1bfc1bf808f0dc63b3436380e30dbe00bc3a6863d1ed6236c871821904d201ac0ea81230ff20a8412482590da602f408b80a78906029c082411786fe0c442d081eb081222b428488e5055a227c1b082df07aa1e6c421870e81cb00440178001011e1e441a280e30dfe0df44c086df0d8e0dfc46d80e50a3e00440008345005e023c3c887ab1301039687180e5022e01ac0e88129926202de05b82df05ba2e0c665816919a902de05b82e1177a358c0b48d208237251c2a48532822f04342428f6a81cb168445688e505be2bf2071c01100020d1437f86e306fa0dfc017808f11b60cc423f8393142a036c55e874c81b7036c3cf82dd0bf1036e0ec8f8707321fcc2008170811f0004008808e81a3175c4de88e2815f152c29940118dde0042051c92f09b6249a008c001005e028c83986c701b63bbc37a80af1f760de47da838903a206e4195832d0c7a190c15085e70e0234a40718faf0236004426a8319067623f2057c6f5014600bc4008a61015e030e72f8146815f028c017880114c243ac0c990e30dea000477780db20e6153c0618fed1f8640cc2418f73020a1fec05782e51261030e051802f1002298487581930002036c83983770186251c2418578815f02bc26584db1309030e0618ed4819f1f9c3e540c7825204dc66d40bd908a20fc1788860816f33645c38169199d02c605886710cee261a058c92f0cd624ca051c0b121c60df41bf837100020d141c0860f005e1b1c05184951cbe051c2d081630e6e07ac456830911ca142416f81170e821dcc13b898512620bc41af89208147153c000802f016217fc36385eb016e0c745e2837f068622242a7861f017a103c05f80a30187162c6f240bf83f21a2a05ec6af00ce019411b810c816f37a402f80e481630e04017818500020dc41a286c70162397c2998de5137e110c4db848109de115c261864a816317fc1be8381005e0cc41bf847f06e20e4c00088db0686183c3638bc5016e047c501806b00ca048c43b81d1102e02c43cf80ad05aa0b744f084db132d02de000854f0bfe1b1c2f5831d043e2f141c0802f030a14541bf847f06fa0cc40f583710726236c1a283430c1e049405b8877016202f405c86270afe1d4c7c3855907aa1e943cf887d04963da205ec3930c3e1fcc34889b5130d02de11884ff0fd211dc23a864b0c260e52058c47f03d6183c4b886910fe6187c3a9857f0f4a0f5405c88551e6502a61f4833c8147192c22287f8805f000409e802f01061bfc371919f0a2e13a40008ea10825023e1b380a08083153c2168de500820702041c6f51bca0ea48cf406f8d8e0c9476e402f805e01bc0518389000204f400083790dfe020c865807f1ee2152c4ca40839f7600041bc90db0e2a1bfc3718ea103721b7c1c3808f0152020c4cd80b703a2055405e83990832053c058854b0a9a115205ec40107f502de7058ded195e2f5c61b8db713d2089c127898a8107000438a8ee90652020c55f8fb2816302bc7dd8ee302fe14d420f81870802157c266854b0fca1f8c26587c10faa43d422840a98dfe0de4771917120ad028e0378389014601bc01780011caa432c00086ef070e436c37a80db0c1e3eec38a81d1120e13544cd815506320cec4c840a386f201be000802f0be201bc05185f11dd6441a051d0db1d36017c88380e10802101c1cf8ea10b4901be000806f0dca028609e86fe80df00bc2f88e9b0246017c03590d31d2a438c00080db0dea1bbc004849500de105486d90cd050618840c181b9017a26b2037c5f10d8e01ba04fcae5135a07b41eb80ad0b3a0f3473b8803067608a413384b317cd022e30c887e80df03842ff887e80a3186c43f4041890212e2017c01300020d1437f86e30e4e) (q (ReplayFast.packedGroup 6 0x661668edc80270df4017801300f200041a0834f0cca1bfc00c83f3005a14cc2a78443011e42fa016cf5703d10066000834f0dfe001c47c8001069e0dc437f8007005e004c03c8493068201343888e6f063e36a41fb806701ce42dc01680b480270004017800706e20d04009834f00321bfc1be837f0dc61b7c02086c3165d01067ab847f06621b0c332826d008214cc0428069008e073483d83bf0c960a6c1cf406986620e4c05080db15fa0a6c58180b680831b0c7ab83930cca1454325829b01b6028200cc00100260d3c00c86c502de14ca00cc0071db9004e003800106820d3c332818502be36a41b884fd06fe281400986ff0dc61b7c0c0815b00fe268c383824f049a00643974013830a36a476e4011828a0f7c38585b4800f179c2f48001068200bc332800700f202347cf806500220afc16580531fae17a41fb801300661b7c01fc26f058d00ce2f385e91fba153a009c5e91cd645ac009401180020d3c003802f0bce17a400880331f3e01748a3804106fa1b7c01f404187ea000433282bd0b3100fe2f4866505a6192c0cb8515099e14ca019c011005e001c00083710bce17a41fa807901360d041a786650dfe007e2cc85e70bd2222c2ba80f4802300bc0038f9f00ca17a42f3809b00020d3c332801f00221b7c2914011805e00041a785e90bce001c8a38f9f002202341fb809b003e00cc01f805d06fa1b7c020829b053a1c6a020c5e70bd202344ac83f71f3e01748a386650c960b4c1c8819701e2393c4a58947113a366a01fc05d0b8601ac01640338bce17a48a3834106de0da44458068803f179c2f4808d07ee3e7c02e8079228e00043328419071e063425c881b08ca1bfa008c02f000e3e7c03385e70bd2023403c809b228e00041a0866509be056c11081810bce0dc407a8f770b5e264a003c37f00020d04019803d0112001c2f480df057e0b0c1a7802f0cca0a9437786df12be192c00887370b4207ac0208091096a007c05b82f90f0e2394456803f01f224ac49788430e1e13846a640918bd2037c01e80010cca192c00885a1012203d405b8afd125902462f480010cca192c0088eb90092066c048821b00560e441fe4091833600043328586807b179c2f487ec80670dfc0008341005e001c0198f5701120e4c36982a508fe02441be8331007a12d43cf824b05ba24b40cf84d122461e043cc8362807b00041a0834f000e00cc7ab86df0bd2199401e907b039a048453e8687014f396c299403d815a00041a0802f069e001c0198f57011202441be83310dbe11fc1c985e90cca0a940538249042e086c07a8049007a067c43b811b099e123c325806b8746246201ec33103d601ac01e40a78726028457e80db033602da050c92d076a24fa048c6ef000d0226372800680d30acc11040338bce000433281850dbe2662003c5e70bd200041a0834f0cca00cc00382bf0022192c03481150dfe3d5c204807781862282034c0010cca17a40198007057e0d3c008864b06820dfc37f8f57018610b405f405588f213fa020c133018d001e000834100663d5c2f3834f005e0a9437f860f06e20e4c1be837f066211fc0f58007096a1e7c125801f04ee1dbc3c191230d56134425880a8803f102405c400780020d040198f57069e0dc41bf847f06fa0cc40f583930dfe183c2f482a5015a007c1248217043603d413b80490ede1e0c01e8041000e1454727854e808311fc19881eb0bce000415284c3187602a43f9887709a21a4417f4007854a11fc3c1803d015a0cc40f583410cca29f4185811d0f4a2adc260887709a2080c17f889909c201dc59d8006807b0cc40f581251d320b7c7aa82ab02d205cc624401f80020d040198f57069e0dc41bf847f06fa0cc41c986ff0c1e17a4017801f0a9e14cc06a842d0082110c3578643098200f200fc001068200cc7ab837d0bd200bc02a80690c86130c16988bd003e0482035c7850ee209da034ce5f06150156019851500020d047ab834f06e20dfc23f837d06620e4c37f860f0bd200bc01e864305a6261472f85150002199402a8877128e1a44247858f0fe5015677d84fe807b07ac1a0834f14fa0adc49882df011100ce2f48001068219941528033030a0b0c15f80df0e6e00f42a784951d5e2394184837106fe22b42d082df15923a6201ec5e9030a179c735916b0c820b1c035805f00ca024440b837106fe127c09d40338bce17a40008341069e00bc33281ad09be056c11080d7053a039c070818104921bfc3078283140a0dc427e837d0a560b4c09281eb007a102425a81270eb602e42c785c5156e00cc34584b91d5e090c38c8f68807b28140f584fd015a09dc3b7873d02221c5a017c34d0001004e32082c6802314544e24001800204f401e801300220004034803d00260004008802f0dfe41cc7708413059100be37f802f002200f4009800120e61b1c31a80a100aa03241bc881281430dd4157889a80ab02840178011007a004c00086c70c6a0fcc83c9073014e252c76a86190d7e015474285c302d6247a053c3f30d8e3bec0e089bf1dba153c25684c1043e02ea017c02f0dfd01d619d891e80ab18648a3403d8026000401e801101421b1c37189fb00020d0c1b388db00ce06e472d80ae807b028400883f300260004363907906861bfc01e810b0592153c24281c109de12e201ec0010d8e) (ReplayFast.packedGroup 6 0x19dc18d87db06e6178c2ed8793052d02ce250872c815f1d2c4bf40ada0f63b12049c1f30125011e0238f488153145c534867f0d06153a053c3470279028e34187ce8143013c2c1409f887614e4359409b87a627e450d40998c9211c47554093831611a2048c6751e7a14f4220881e811b0854407408b8ac2013a044c0f300a10216354893c8107278c2188a0c807b00f44bf404f8dee013a00ac943130a254c00a893080ef05444a1404f914e1bc40274075898a2a2a027c52512d21bec4c487290df626240278525159e14bc37e8075104a208c41087f10f821e8c4bd898512a626043da866d0c9e1a5416c893080eb0c443d1897b05fa26144a98585087601d440a891f10ae24c203ac6d7126101ae4b381c9129100fe01f897e809f1bec0274069901a1a4a027c5630a4a14bc37e898912d226144a984a912ba013c4c0843b09ae193c3848887097a3672033c27304a9016e49b800f124d014e03a88fc80a30d043c4404f92ba14f44b4404d8206053201fc4ab159900f65318733150d00ce446893480631d541b88596805f39cc14f86a2805b0c1428e40258ca606a200cc2250455005e1e4805a802728c455040098012001c000866500261b1c06f8b270f11004e0048047000e00040098025005a1b0436282cd0126006425884c1085a0fd451d801705ee01e40d781a6805b001c000866500122c9c06f8eab053a0efc0098025154241e41f981c0804b039c73740138026037c40040139eae037c2f840098dde0022008c0b30c0d003600e805f020d0026004800d000e000433280110032004c14c8763065e179c03e88f10432023486e805d0c4e16ec012802d1cb21bd44888931131229ec4bd402d80021d8c0038299065e01f486e85e7011a41e42a78515017e0462012c0070032179c046907900021994016802f0065006636086c50a66024a009c00d00621bd400880130a66151c009800d000e000433286f500220fcc83c800909fe00640128f9f00ca251c04b80bf00de0b1c42940259daa41e40e08df701320db41c5904f060636aa009c00d00620034008802d000241e476e8ed5085a00f410782110382074c1b6813a8023002400680070002199400886c705321d8c19790790bce3bec046804c8023003400080130022009416683f3002f1914065866505120a2c03c90dd1476005c1db90bf020627ba012c01100620032011cf9f1db90046009800d000e0004008863f0c8a191c16689bf07e63b541fa802306020c0c0128411081e2772012c6450cca28ec25690bf058a1662011c9b71d560b3c080810308f2133401c80950f2d007e01191908023003400980110002199483c80251dba0fd400f4025800226fc17d401180020094332800d20f2004c1b683f31bee204402e809504b626dc008402580123bec2a74013801200340038093006200240038093000e00040048a2f1542003483c802506da0e2c82782bb03ae004a012ca2f004a37dc01e40258c0241dc0464009801a0094000807b000e00fc00482d1207201940db8e84801300040068025007e199400480e115f21b1c14c8eaf1f120fc47754009807e038457c86c720f2001c2ff89bf009e01ac004403f8d8e41e400082990cca00fc1f98517009b153c25c81c0807f001c0008a9b0c561e2414c8375156a3adc38886550b1e049a016c007137e00b2012c00d00f6001c00086651b523d5c0af815b0f5241e40298519003a0a743148a3f03f600940168569033a0dd400982391461004e13e8012805b13fc0044025891a04240a5804c8023063425c400d8dde00341c280070dea01a40088a610186001c00886f500d2019c866802d032600340678283004a062c05b80a312e50096003801100021bd40348067219a00b40c9800d019e1eb414482830516183c23480b701460092016c3e507f1004603486f500ee0044356919e802300341c280070002199437a800d05120a0c033805100ee2ba40c1873500d2038430e8621005a26b416783d7031600442c88083007e155c18484950f6e099c0f78178807f0024025805f0a0a1a2c01f408392e2121c7928aa88023000433289c31d5e0042016c1ad05360a64110802c80ef1894006406786ee003603480070002199437a800d14c2019c1c5904f02861bbc0418533020e1b1400e8eb9086601da041c00700ce00041c5800d14c201a433282c509061662012cab701a60092037c3391285019e003800d00d22984033842d07f20f94037819280ff220c13d406f8dea030c103894a80cf00341ba800714c21bd4060400d80d2001c006838b01ba1da2028cb0b165605dc56c401382aa240c4828913001e243a006c06901c2001c00086650c1e019c6d486ef06ea01440458ae90412004c14c8f9b059e062c006806b001212e4390806e801b001c03f8ffd001a151c004406f8f6e0c2404f406b875a0702009c06902be151c0094069800e17c4041880080cf01bc7ab40078702001a01ec665041217fc695914709720eec0c6402f889639aa008c0110d1500b62d98efc802700f400c4007805e00041a7800700260b2c01686c5014e00041a786c30dfe0dfc1b885e505860b3476a842d0cce0fec69583e500f213041e0826d1fbe02d2016c001000e0d3c76e802d0dfd0136757850680830a2c2194013800e004c361802d8dc617aa009c37f0025))) (q (q (ReplayFast.packedGroup 6 0x19cc41087d50a1e237a033c3a91e4a198c86b806700d30fac217801c80cf0ea41fc807900c214c479f8f2500ce0f842e985cf00d1019e1d483f91cb606cc01c866321ae3cfc792801d012a0204358804587f201e431680fb011e144a01cc0610cc60ea486b8f3f1e4a396c23884790072379421685cd0bfe144c03c80670832036c647809503660bdc160802b07760b3432586df0d1500e603084790a6214a433183a921ae3c9472d803907d610bc1f985d7008a007409181030272050420990df013e1b1c57683550e8603fc5948b01163a2c3c5918af515ae07841e88404813f396c79283eb0cc60ea486b842f003a040c0d284710d49022636186090d7d00e603084710a62198c1d490d71e7e3c9472d83f900ce323c160803915aa022436186a481130ea403084791cb6198c86b83f900ce323c17b81b31e4a3cfc29882c100720254061802b07762b5403c84710a521a942f2854f083500e603c86790072174c034c8d30831019e03281030255018633183a921ae3c941fe83f70cce033474283eb0cf200842eb84f91622040c24540378c123a8200cc345177201a400c80fd0dee1bcc375813d014e01844a4894b0a7215bc77888250ed614447cd829911d2183c4ff89b314ca17b4139820506be035c07580370ffd01864a5856f105224941af89490a723bc441287f10ed614447cd829911d217cc4928fd311ee25342f68273040a019c06b8037813a039200cc6f300321bdc4e74019827a3e6c5dc82990cca03f40348551068a1bcc375803706ea014416780f30366006436d882300c219ac4418a2080c33e6c07e806917721bcc375855105320d14053803706ea0b3c0d980190db620943b5835700c223ec487882d125d01861a2829901fa1bac3798bb900d2029c01b83570aa23e6c1bb8375059e062c0d9801912ce1a7c0a78665015a018427f88fb121e251c06440379f3615442f990db0f5a00dc00c814f0daa208c41087d51fc6259c3e086651106149c51082ed011100de3348037095101a63798bb90dee252c03486f7068a2ee407e86f30dea25fc72a894f02021374327866b013e22144408a0b0bf6034c36a409f89ba193c33586bb087617644e6809f01aa221c14882ed0f7a20343e384630d2603cc07b8eab10e901a637b8bb901fa1bcc46486f512fe233446e8833106219ac26e864f0a7210ec034809e820304042018ac4820314e405f4069910e01a406a40f98c9e1752068c54d078203443eb40b1816201ac4978925122a1a3c49140f5922e003c48a40f1866e3dba076c2150bd5034e7328823067e034a073c9a71342003c4d940e5883e1814056841a80770f0401d40dd914e03742df811281bb04f406e888f0b7e1bcc05385f68143158c2bb857b0ae6028206ec6650b7e22a437a86f3114622942f985ed0cd622542fb8f9b112209c436b8273040a20942cd87670ed616ec12a859308e63eaa006c00d069500de0068036806300340184041801a0102040c00d0101036e006849c819700340f3402d801a00b2063c00d060d030e00688e0811b003438d4071801a1d52031c00d05f501860068e5880bf00342c0405d801a378a025c00d1ba5012600684ce808f00344054045801a3ab2015c00d0055007600680708037003474e90170fba0232006c0450096003420b886b0dd621ac073801b001a0824296854e8037006c00680ca8037006c5a1801d008e1ba44354047801a283c104401d8036151c0e3401b801a006c2a684f2803726fc02f805d0096012403080630dfe03b4431886d17262124423801b06ae0d94873883d104a1fc43ef8fd310b609942dd84bb014e20e200dc9bf00361bfc431805f00c20174031886d1726212442380ed105e012c00e804710b616f453d883d0ae23dc400081c2808f308c2f38eb70279006e4df882f000e011c005885c801b017c02e80e7031e21ac07380c700ba1b04417801d00360374203854702ba030c00680e501b627ec0c240dd90d626fc07380c70c6e007400d804710ba002c81680dd0da1031e073805f00ba21ac00e801b031e031c29680dd82ba036a063c9bf00ba018c43580dd109e217402f8061018e21b441780bf0eee208c3d3834910820bac612884c81bb213c4df885d00be018402e8063018e21b441780bf0eee20843ea886b031e1b0400e801b02b6212406d90f710a214747ad8e6b080e27ec06e40c781e2031c42840f1809601145c740c7818e006c417801d0a160574435805f00ba15140c786e9000e0394857810681db26fc42e40e78dee21aa06dc82f07e614c406d40e5905e20041f98aa081c71bb400040dd905e1454222800d0309036e006839c81af17cc4b140d589c6156a069ce750da9032e2a184f2815b3b642a740a58cf617d201dc0cb1e120fb476c81f70d12181445c80d104ba04fc038803b082e02943eb403b81a2097409f8f0901a60b6c76c81f700760ad433180ac81a71ac478440d18c8a18ec76c8605083a17ac13080ba8197181479b40c984e637fa063c045009625ba045c5650115030e29890e90dd62ee437980070bed02b605684b7152502fe05f897281833c9c2f08412817f1bcc4a58bb90de625c437589750db224ea05ec4070bd502a605486590d9e467a05dc6051db217ac76b849e816f054421f831b0c5e18cc3ed83730bc6176c80940b586b6) (ReplayFast.packedGroup 6 0x1bb41b3801500363c9c02f401b800e1bbc02780d10035008637886ef009e0114376854b0a9a017c00dc06b01561bbc02780090c061a1400087df000e01a436180210b7612ec02080370036405c0768015089239743318081004e396a010c0bf000e1ebc1c68f2503160eac02e8595204a193c1cb87c30f7e0082022c06100021fc4377804f000e01a401cc0551fa6023a000c08900021e3c02280dd00b2182400380690d86020c80b80ed00c20ecc0a780390a96011a022c00700d2016418b806080031f6406e80530c1215441b3800122e23d7c0a7806b21ea017a000c0530dce1bb43d68000800f1bc4003858900d5001e003805f008a014c1b58f5e808b001c02f86ed14560052003c04500a63f8400380e301b9011602c8007009a02fc37680090cde194414a80dc800f02fc29b850b0dde013c24a80ab01ba3e6c02c803902be43dc3e987e10dda01e42ad855d1a9a353c0bf800700c60114381408f8dda0022006c04d0ca2198c7928e5b0752435c006823b0b7617240a980410af200a4322864120fe12ec0e78068811b1944338823a80a7014c030407989b60022029c6ef0c86014c1b386850cfe023430582191b863e6c1bf82690376013c004807900aa01343368f7f05c50236342867f009e021600480550082116c034405386ce3faa007c00f00a500e60078038808b003c0224083801e236200ac00f002901be007806e80ff003c394407b801e1eaa03cc00f05f901de007881480eb003c7a54073801e21a2036c00f10c901ae007895c80d3003c4884061801e24c202fc00f12d10176007895280b7003c4c44059801e250a02ac00f12f5013e0078980809b003c48f4041801e23f201fc2a1005500f600781ca806b003c3a8401f8d8e198c00f8e55017500ce294808e801f1bdc00740279d7206643254021910619f200cc1b100b218f42c9400980122612007c0350032008436986f3017e0374000803d01ba002401080f50ca219ac379800f12460bc41498027006603dc032880700d6271c02d4027804242bc793853112720df429c8e14801f037401086d30de600240078027215e3c9c1a889290082025a013c0dd00421b4c37980090066009c058403d8dea076a01ac13d003300d48158018806b0d3c857902b00120084379894b0dea037436986c1006a00fc4a4803d0a722a14410907701ce1a0449a403f801200841a786f31296220c035864f0cd614e4032843b139a0a4444382ed1d561ef43f5403580120084379894b0dea0d3c33280dd0cd61b4c36090e900c600d441a80e7129200f429c8a850bda20943b5803f00da2414529820504e6119c3fa80d7127a027420f80bb13262a0c03f8078807f26344f6835f14a500d600480210de6252c37a866b0da600fc15b804d0bf60d741af803514aa1b5421d84ea809b2414057808300830ce429c820d150900fe01086f3007e24140368082807f002401086f50cca19ac36986f30d8217ec758882310421e9c3e0859f0faa03e47518075007e16f405d808480431bac0208531092e42bc29886c10041010637980fd0e75009e81580270a5a002437986f71106000481683351382146c1c084ff01de39bc34e400981ba1a5c3798009123a1bdc4b8902b0032259c4a08067125d002637986f712e21bac152800100820064039815f135e0022020c2a5027a1bcc37a86eb0082053c4bf8941130e0cdc03b892e80831bdc37982a500020cd201aca5514ae14e452e402380d23baa009c33b02f900260268d51066e1b346a0400389f6150436285252192132484c835308560fec2b5807b01de0e9483f808d0006085c88f40058dfa02fc1c486f90dfa0024144800506fe004c312828d006a10d431a814514c201740308500800b0e2437c809105060014062861d0c4a106a002c041000a008a020c28d05123e7c1c486f901221bf430e8189017d001637a8005071243ac02780bf0df2024414480530c4a0dfc2a9400580be028405f800521c2189437a83890df202441418289006a0dfc1c283770c6a033c0498128800b1be41c4809100be1bd40508055017e0a0c1448423020611c402e83b9008200d406f837f070a0ddc31a80050252033a02ac055203a1d8202fcda9071240bc02780bf071240bc07086f901220a241bf861d0c421bd43128553035a017c029409181160022047c4450d8a126404d40219e4a396c2e886bf0c0a0082044c6f1017d01e61d5809080ef0d6c07440618cc60182036c539016d019e29c80b4807700ec85840658d7a176200ec4f709f20072030c3a701961642026c9410de6250a022c06f11f900e603b896880470dfc1c48800803f198c1d48f251e7e00e40118645091e0fb40268de5085a17342898079008a070474284ad003d013679280390cc60ea4011864511a2123a011c02100ce01b40328f250cc60ea486b80230bae031c030803909f21f3404c8699225e0e0480f804c8047008c6f2402180ce0194036803900c214c429486630752435c79f8f251cb6054c20981a521be02242be8edd004217bc30685d71d0a0a3c89784f907f208ac3e680bd0816023c274869b070241cc059408f886e2244115808f029e0c3483980ff0341019e01c80610a52198c1d490d71e7e3c9472d806907f201e40338a6d0052104c0448edd00423a1456a912f2322153c20b408f91de)) (q (ReplayFast.packedGroup 5 0x107c2c981a3045a021c1fd400180ba000c37d80090002017c030801b05e2001c035871d1f99001e00d86bb0002017c02e843b00c2000c37d800916ca1e8c02a40038002017c00d80610cee02fc001804d0526001c02e865300c9001e00380610036007c1d486631e4a39543bf85bb00d23ce453d8054800f01ac00d8061000201d405f85030006013402f88250fe217cc3638e5500d200541af82130a1a3a7402e8055006a136479240038036018400080750a0620947cd83470029000618880610036003c29a8f2700ba000c05f853b00d6112c01d805500020134332829900ee028c29f80088003002c007801b000602fc29d806b0a6a01840008293007a112c01d805500c2006c3418023021e001a005c00f0036000c05f853b00d614d479380dd0062053c02e806106660d0c1a0837f220e002c020804d052603dc00b87470efa004c0bd88d5044e155464d40178686000c72a8014801f037400d85f300c219dc36a88230ef6005c00783330682013400c8e7d00ba11bc1788020803301841a08343008220843a288230ef61e9c1bf8033017e01341498333029e037402e910705d603dc23788d5002605ec03582f1010e089c2258009193e009c578400f803617cc03086770daa005c0ac88250032003c00a8f9b1f3218f40148036801f39f427d806b003201042f6801b0be6018433b86d510461f1441287df0ed6017421c800f1f3201a403d835f0c2e1bec004820501d6107c04288bb013a0eac4c9400f80ba0374363801b0d7618f4148864305321fe4026800f07fd006600d85f300c219dc36a801702b2055c41287f10d8e084c5e58e9d0031008637d8008803301a4030801b00aa230c7e98a7b001216ec06c8019074200aa00bc8230f4e209406e8efb0062017400b8eef004202fc00a8763009a0bac2a3806a802b006c030806906be1f7c3b58001008212ec129803d0b76005200bcefb00ba208c3bd87a7104a1f7c3f880dd00c2006c35d806d06660d0c1a08041009a17b414980f70ca611bc46a82f105de068c00486570e3e097c1b886fb06fe0e0402a85990b7600b405f8fc5072e0fbc0f183c507ea10f423080b9002d0076307801c808b10b40274005800a013a021c465009d00fe37c804e80731bf40274037853e00fa017c07f0035009e04580a88023010c008402385421a0c2258547038639cc02b802e803b396c0d98f2503fa0ea40118a1b091619140248eeb07fa033403e801d1d3a2302011ce5b1e4a07f40818022800b001406e40218096022c038401b8002016a00ac1bb085200d2003cf9900d1000600087f10dde013c003806900c200e401086f1075e) (ReplayFast.packedGroup 4 0xd80610cee0004017803f00b20d6c76888211cae000c02684e500e601b4002805d01ba0cdc07b849b0049001606e8003009a006c0308677000200bc01f805906b63b444108e570df602fc03380f10736017a001c00300d2006c0308677000200bc01f805906b63b444108e570b46010418a806f01b9000e00d80610cee0004017803f00b20d6c76888250df6092400a800314f6122402a40038002016400d80610cee00bc01f835b1da2209437d82490f620052000c3110036018433b8001007e002400188230f82001c02e800b009a001403b400b85e200e42934005800201141a0801b00c20d7c2fd8249000e017400188230f8220943f8876b007e0024002867700da0d1c01c8043008202fc441852700aa177c01a82051d460bb417982f5014a095c2dd805100223f3c1f28dd4800f0004002831100c2006c003804d00ee01140218f2507c60152003c0610002000c41187c1007e0ba4004400380361b5c72a806880031b1c030801b00061bec00480010a5e001c005847b0dae1fdc1ab80690a6a41dc060400b809a0bc4328801b0cee209441187df0f821a54046805508860032003c003000214bc00e40018006006c2f9831100c219dc000804d0cca3e6c03b835f1d6220943b387df068e010403d85ed040a12ec05086170b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27431 : (runProg 6 (evenMask 217) (s27431,get4 s27431 0) p27431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h91 h96 h102 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u102 Z2785 102) 114) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R Z5275 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2008 103),Z6903,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2836 117),(R Z7682 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4633,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R (R Z5508 u62 62) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2179,Z7077,Z2179,Z2179⟩,(R u121 Z3027 121)⟩,⟨⟨Z476,(R (R Z4921 u15 15) u79 79),Z476,Z476⟩,⟨(R u96 Z1431 96),Z6312,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2290,Z7284,Z2290,Z2290⟩,Z3319⟩,⟨⟨Z773,(R (R (R Z5052 u15 15) u62 62) u79 79),Z773,Z773⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6749,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2500 128),Z7448,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R Z5322 u91 91),Z1070,Z1070⟩,⟨Z2047,Z6961,Z2047,Z2047⟩,⟨(R u128 Z2903 128),Z7739,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1280 121),Z5765,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7118,Z2207,Z2207⟩,Z3087⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4951 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1481,Z6524,Z1481,Z1481⟩,⟨(R Z2347 u101 101),Z7323,(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3382⟩,⟨⟨(R Z859 u113 113),(R Z5092 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z6777,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2635,(R Z7484 u46 46),Z2635,Z2635⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4060 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1125 u118 118),Z5393,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R Z7027 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7833 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4798 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z5814 u62 62),Z1322,Z1322⟩,⟨Z2233,Z7164,Z2233,Z2233⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z4976 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),Z6664,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 Z2429 103),Z7359,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3428⟩,⟨⟨Z928,Z5168,Z928,Z928⟩,⟨(R u103 Z1808 103),Z6818,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2690 u50 50),(R Z7562 u46 46),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4111 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1167,(R Z5466 u91 91),Z1167,Z1167⟩,⟨(R Z2158 u46 46),Z7059,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z418 65),(R Z4882 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,Z6129,Z1349,Z1349⟩,⟨Z2259,Z7206,Z2259,Z2259⟩,(R u128 Z3244 128)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5029 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z6727 u46 46),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2481,Z7411,Z2481,Z2481⟩,Z3503⟩,⟨⟨(R u4 Z978 4),(R Z5213 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z6865 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7640,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),Z5287,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2012 103),Z6917,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7691,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z236,(R Z4642 u62 62),Z236,Z236⟩,⟨(R u96 Z1223 96),Z5548,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2183,Z7085,Z2183,Z2183⟩,(R u121 Z3039 121)⟩,⟨⟨Z490,(R (R Z4929 u15 15) u79 79),Z490,Z490⟩,⟨Z1436,Z6332,Z1436,Z1436⟩,⟨Z2294,Z7295,Z2294,Z2294⟩,Z3331⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5056 u15 15) u62 62) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6760 u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7457 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z5339,Z1090,Z1090⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6976,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u57 Z2917 57),Z7756,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,(R Z5772 u62 62),Z1300,Z1300⟩,⟨Z2217,Z7128,Z2217,Z2217⟩,(R u128 Z3091 128)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,Z6552,Z1495,Z1495⟩,⟨(R u102 Z2379 102),Z7334,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3388⟩,⟨⟨(R Z887 u50 50),(R Z5113 u62 62),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6783,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2647,Z7502,Z2647,Z2647⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z5401 u62 62),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7037,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),(R Z7844 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4861 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,(R Z5830 u62 62),Z1330,Z1330⟩,⟨Z2237,Z7173,Z2237,Z2237⟩,(R u128 Z3196 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z5013 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R Z6692 u46 46),Z1533,Z1533⟩,⟨Z2439,(R Z7384 u46 46),Z2439,Z2439⟩,Z3469⟩,⟨⟨Z941,Z5174,Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z6825 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2695 114),Z7582,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,(R Z5476 u91 91),Z1177,Z1177⟩,⟨(R Z2162 u46 46),Z7063,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z2999⟩,⟨⟨(R u65 Z427 65),(R (R Z4896 u62 62) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,Z6160,Z1364,Z1364⟩,⟨Z2268,(R Z7223 u46 46),Z2268,Z2268⟩,(R u128 Z3291 128)⟩,⟨⟨Z654,(R (R (R Z5034 u15 15) u62 62) u79 79),Z654,Z654⟩,⟨(R u96 Z1588 96),Z6735,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2486 128),Z7423,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3536⟩,⟨⟨(R u4 Z986 4),(R Z5219 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z6875,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z7646,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5293,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2022 103),(R Z6928 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2878,(R Z7723 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R Z251 u38 38),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1235,Z5571,Z1235,Z1235⟩,⟨Z2187,Z7095,Z2187,Z2187⟩,Z3072⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4935 u15 15) u62 62) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z6453,Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z7300,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3353⟩,⟨⟨Z811,(R Z5071 u62 62),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z7463,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4033 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,Z5378,Z1105,Z1105⟩,⟨(R u103 Z2065 103),Z6985,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2927 57),(R Z7764 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4766 u62 62) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z5785,Z1310,Z1310⟩,⟨Z2222,Z7134,Z2222,Z2222⟩,(R u128 Z3095 128)⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,Z6581,Z1499,Z1499⟩,⟨(R u102 Z2391 102),Z7343,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3415⟩,⟨⟨(R u114 Z897 114),Z5152,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1789,Z6788,Z1789,Z1789⟩,⟨(R Z2660 u113 113),(R Z7518 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4092 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z5417 u62 62),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z7044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z378 68),(R Z4868 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R Z5852 u62 62),Z1337,Z1337⟩,⟨Z2241,(R Z7184 u46 46),Z2241,Z2241⟩,(R Z3209 u118 118)⟩,⟨⟨Z609,(R (R Z5018 u15 15) u79 79),Z609,Z609⟩,⟨(R u96 Z1541 96),Z6716,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2454,(R Z7392 u46 46),Z2454,Z2454⟩,Z3475⟩,⟨⟨(R Z964 u91 91),(R Z5192 u62 62),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z6839,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2705 114),Z7599,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4228,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5484 u91 91),Z1182,Z1182⟩,⟨Z2169,Z7068,Z2169,Z2169⟩,(R u57 Z3003 57)⟩,⟨⟨Z436,(R (R Z4905 u15 15) u79 79),Z436,Z436⟩,⟨Z1398,Z6212,Z1398,Z1398⟩,⟨Z2272,Z7238,Z2272,Z2272⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z660,(R (R Z5039 u15 15) u79 79),Z660,Z660⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6739,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2491,(R Z7430 u46 46),Z2491,Z2491⟩,Z3548⟩,⟨⟨(R u68 Z999 68),Z5228,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1963 102),Z6887,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2807 53),Z7650,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R Z5308 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6941,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u128 Z2890 128),Z7735,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u102 Z270 102),(R (R (R Z4741 u15 15) u78 78) u79 79),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u121 Z1268 121),Z5753,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z7109,Z2194,Z2194⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z519 u15 15),(R (R Z4945 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1472,(R Z6480 u46 46),Z1472,Z1472⟩,⟨Z2334,Z7304,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u65 Z845 65),Z5080,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6773,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z7476,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,Z3606⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R Z5388 u62 62),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R Z7792 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4789 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z5793,Z1316,Z1316⟩,⟨Z2226,(R Z7154 u46 46),Z2226,Z2226⟩,Z3102⟩,⟨⟨(R u68 Z574 68),(R (R Z4971 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1508,Z6632,Z1508,Z1508⟩,⟨Z2404,Z7354,Z2404,Z2404⟩,Z3422⟩,⟨⟨Z911,Z5162,Z911,Z911⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,⟨(R Z2665 u113 113),Z7528,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4101 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1156,(R Z5428 u91 91),Z1156,Z1156⟩,⟨Z2140,Z7055,Z2140,Z2140⟩,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z389 1),(R Z4876 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R Z6016 u46 46),Z1343,Z1343⟩,⟨Z2247,Z7193,Z2247,Z2247⟩,(R Z3234 u64 64)⟩,⟨⟨Z645,(R (R Z5022 u15 15) u79 79),Z645,Z645⟩,⟨Z1564,Z6721,Z1564,Z1564⟩,⟨Z2472,Z7399,Z2472,Z2472⟩,Z3493⟩,⟨⟨(R Z969 u91 91),Z5200,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z6845,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7623 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4558,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R Z5493 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2175,Z7072,Z2175,Z2175⟩,(R u57 Z3013 57)⟩,⟨⟨Z461,(R (R Z4914 u15 15) u79 79),Z461,Z461⟩,⟨(R Z1415 u32 32),(R Z6277 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2284,(R Z7253 u46 46),Z2284,Z2284⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z669,(R (R Z5048 u15 15) u79 79),Z669,Z669⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6744 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2495,(R Z7440 u46 46),Z2495,Z2495⟩,Z3564⟩,⟨⟨(R u68 Z1008 68),Z5269,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),Z6892,(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,⟨(R u53 Z2819 53),(R Z7674 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,Z5278,Z1018,Z1018⟩,⟨(R u103 Z2009 103),Z6904,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2843 117),(R Z7683 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4634,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),Z5542,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2180,(R Z7078 u46 46),Z2180,Z2180⟩,(R u121 Z3028 121)⟩,⟨⟨Z482,(R (R (R Z4922 u15 15) u79 79) u91 91),Z482,Z482⟩,⟨(R u96 Z1432 96),Z6320,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2291,(R Z7287 u46 46),Z2291,Z2291⟩,Z3323⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5053 u15 15) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z6751,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2502,(R Z7449 u46 46),Z2502,Z2502⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5325 u62 62) u91 91),Z1076,Z1076⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6967 u46 46),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2904,Z7743,Z2904,Z2904⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R Z4747 u15 15) u78 78) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1282 u91 91),(R Z5766 u62 62),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2209,Z7122,Z2209,Z2209⟩,Z3088⟩,⟨⟨Z546,(R (R (R Z4952 u15 15) u79 79) u91 91),Z546,Z546⟩,⟨Z1485,Z6540,Z1485,Z1485⟩,⟨Z2375,(R Z7328 u46 46),Z2375,Z2375⟩,Z3384⟩,⟨⟨Z864,(R Z5094 u91 91),Z864,Z864⟩,⟨(R u114 Z1746 114),Z6780,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2639,Z7486,Z2639,Z2639⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u118 118),(R Z5395 u62 62),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2112 121),Z7028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),(R Z7837 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4808 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,Z5818,Z1326,Z1326⟩,⟨Z2234,(R Z7167 u46 46),Z2234,Z2234⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1528 96),(R Z6673 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2432 103),Z7360,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3430⟩,⟨⟨Z935,Z5169,Z935,Z935⟩,⟨Z1815,Z6819,Z1815,Z1815⟩,⟨(R Z2692 u50 50),Z7568,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4112 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1169,(R Z5469 u91 91),Z1169,Z1169⟩,⟨(R Z2159 u46 46),Z7060,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4885 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1351,Z6140,Z1351,Z1351⟩,⟨Z2264,Z7217,Z2264,Z2264⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z650 u78 78),(R (R Z5031 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6732,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u128 Z2483 128),Z7414,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3505⟩,⟨⟨(R u4 Z980 4),(R Z5214 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z6870 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z7643,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),Z5288,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2013 103),Z6919,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2847 117),(R Z7693 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z242,(R Z4644 u62 62),Z242,Z242⟩,⟨(R u96 Z1226 96),Z5551,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2184,Z7087,Z2184,Z2184⟩,(R Z3050 u91 91)⟩,⟨⟨(R Z491 u78 78),(R (R Z4930 u15 15) u79 79),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 Z1438 96),(R Z6336 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2295,Z7296,Z2295,Z2295⟩,Z3337⟩,⟨⟨(R Z784 u32 32),Z5057,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1653 96),Z6764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 Z2600 114),Z7458,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z5374,Z1093,Z1093⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6977,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u57 Z2918 57),(R Z7759 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R Z4752 u78 78),Z334,Z334⟩,⟨Z1302,Z5773,Z1302,Z1302⟩,⟨Z2219,Z7131,Z2219,Z2219⟩,Z3092⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,(R Z6556 u46 46),Z1496,Z1496⟩,⟨Z2380,Z7338,Z2380,Z2380⟩,Z3390⟩,⟨⟨(R Z888 u50 50),Z5148,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1765,Z6784,Z1765,Z1765⟩,⟨Z2648,Z7509,Z2648,Z2648⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4081 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z5410 u62 62),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z7038,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7849 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4863 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R Z5833 u62 62),Z1331,Z1331⟩,⟨Z2238,Z7175,Z2238,Z2238⟩,(R u128 Z3197 128)⟩,⟨⟨(R u68 Z592 68),(R (R Z5014 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,(R Z6696 u46 46),Z1535,Z1535⟩,⟨(R u103 Z2441 103),Z7385,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3470⟩,⟨⟨Z942,(R Z5176 u62 62),Z942,Z942⟩,⟨(R u4 Z1827 4),Z6826,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z7588,Z2697,Z2697⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R Z5478 u91 91),Z1178,Z1178⟩,⟨Z2163,(R Z7064 u46 46),Z2163,Z2163⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4899 u62 62) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z6176,Z1367,Z1367⟩,⟨Z2269,Z7228,Z2269,Z2269⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z655,(R (R Z5035 u15 15) u79 79),Z655,Z655⟩,⟨Z1594,Z6736,Z1594,Z1594⟩,⟨Z2487,Z7424,Z2487,Z2487⟩,Z3540⟩,⟨⟨(R u4 Z987 4),(R (R Z5220 u62 62) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z6878 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118),Z7647,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u118 118)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),Z5294,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2023 103),Z6933,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2880 u64 64),Z7724,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z254 u38 38),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R u57 Z1239 57),(R Z5582 u62 62),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,Z7097,Z2188,Z2188⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z515 u15 15),(R (R Z4936 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1450,Z6455,Z1450,Z1450⟩,⟨(R Z2320 u46 46),Z7301,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355⟩,⟨⟨(R u1 Z814 1),Z5072,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6769,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),(R Z7470 u46 46),(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4035 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,(R Z5380 u62 62),Z1107,Z1107⟩,⟨(R u102 Z2068 102),(R Z6988 u46 46),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2928 57),(R Z7783 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4767 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R Z5786 u62 62),Z1311,Z1311⟩,⟨Z2223,Z7135,Z2223,Z2223⟩,(R u128 Z3096 128)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,(R Z6588 u46 46),Z1500,Z1500⟩,⟨(R Z2397 u78 78),Z7348,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3417⟩,⟨⟨(R u114 Z899 114),Z5154,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1790 u39 39),(R Z6789 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2661 u113 113),Z7525,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4093 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,(R Z5421 u91 91),Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z7048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z379 68),(R Z4869 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5864 u62 62),Z1338,Z1338⟩,⟨Z2242,Z7186,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z618,(R (R (R Z5019 u15 15) u62 62) u79 79),Z618,Z618⟩,⟨Z1544,Z6717,Z1544,Z1544⟩,⟨Z2459,(R Z7393 u46 46),Z2459,Z2459⟩,Z3488⟩,⟨⟨Z966,(R Z5193 u91 91),Z966,Z966⟩,⟨(R u4 Z1834 4),Z6842,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2706 114),(R Z7601 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4240,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z5485 u91 91),Z1186,Z1186⟩,⟨Z2171,Z7069,Z2171,Z2171⟩,(R u57 Z3010 57)⟩,⟨⟨Z440,(R (R (R Z4906 u15 15) u79 79) u91 91),Z440,Z440⟩,⟨Z1403,(R Z6220 u46 46),Z1403,Z1403⟩,⟨Z2276,Z7242,Z2276,Z2276⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z663,(R (R (R Z5040 u15 15) u62 62) u79 79),Z663,Z663⟩,⟨(R u96 Z1638 96),Z6740,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2492 128),Z7431,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3550⟩,⟨⟨(R u68 Z1002 68),Z5231,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1965 102),Z6888,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2808 53),(R Z7656 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5311,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z6942 u46 46),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u128 Z2893 128),Z7736,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5759 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z7113,Z2196,Z2196⟩,(R u128 Z3084 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4948 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1473,Z6484,Z1473,Z1473⟩,⟨(R Z2342 u101 101),Z7305,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3375⟩,⟨⟨(R u65 Z849 65),Z5081,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u50 50),Z6774,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,(R Z7479 u46 46),Z2613,Z2613⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4053 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,Z5389,Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z7005 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z7798,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4791 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R Z5794 u62 62),Z1317,Z1317⟩,⟨Z2228,(R Z7159 u46 46),Z2228,Z2228⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4972 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1517,Z6653,Z1517,Z1517⟩,⟨Z2407,Z7356,Z2407,Z2407⟩,Z3424⟩,⟨⟨Z917,(R Z5163 u62 62),Z917,Z917⟩,⟨(R u103 Z1802 103),Z6808,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,Z7536,Z2666,Z2666⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4104 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R (R Z5429 u62 62) u91 91),Z1158,Z1158⟩,⟨Z2151,Z7056,Z2151,Z2151⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z392 1),(R Z4878 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1344,Z6020,Z1344,Z1344⟩,⟨Z2248,Z7197,Z2248,Z2248⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5026 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,Z6722,Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z7400,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3495⟩,⟨⟨Z970,(R Z5206 u62 62),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6846,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7624,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4560,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z5501 u62 62) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2176,Z7073,Z2176,Z2176⟩,(R u57 Z3014 57)⟩,⟨⟨Z462,(R (R Z4918 u15 15) u79 79),Z462,Z462⟩,⟨Z1418,(R Z6280 u46 46),Z1418,Z1418⟩,⟨Z2285,Z7259,Z2285,Z2285⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5049 u15 15) u62 62) u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1644 96),Z6745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2496 128),Z7441,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3566⟩,⟨⟨(R u68 Z1010 68),Z5270,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u118 118),Z6894,(R (R u102 (R Z1974 u101 101) 102) u118 118),(R (R u102 (R Z1974 u101 101) 102) u118 118)⟩,⟨(R u53 Z2821 53),Z7675,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z5283 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2010 103),Z6907,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7685,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z225 u101 101),Z4635,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R u96 Z1219 96),Z5544,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2181,Z7079,Z2181,Z2181⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z4923 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1433 96),Z6324,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2292,(R Z7288 u46 46),Z2292,Z2292⟩,Z3325⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5054 u15 15) u62 62) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6754,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z5326 u91 91),Z1087,Z1087⟩,⟨(R (R Z2053 u38 38) u39 39),Z6972,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u128 Z2905 128),Z7754,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1288,Z5769,Z1288,Z1288⟩,⟨Z2210,Z7123,Z2210,Z2210⟩,(R u128 Z3089 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4956 u15 15) u79 79) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,Z6548,Z1487,Z1487⟩,⟨(R u102 Z2376 102),Z7332,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3385⟩,⟨⟨Z869,(R Z5101 u91 91),Z869,Z869⟩,⟨(R u114 (R u102 Z1750 102) 114),Z6781,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨Z2645,Z7491,Z2645,Z2645⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u118 118),Z5396,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),(R Z7031 u46 46),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),(R Z7838 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4824 u62 62) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z5819,Z1328,Z1328⟩,⟨Z2235,(R Z7168 u46 46),Z2235,Z2235⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z4978 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R Z6676 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2435 103),(R Z7366 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3452⟩,⟨⟨Z938,(R Z5170 u62 62),Z938,Z938⟩,⟨Z1818,Z6820,Z1818,Z1818⟩,⟨(R u114 Z2693 114),(R Z7574 u46 46),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4113 u15 15) u62 62) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z5470 u91 91),Z1172,Z1172⟩,⟨Z2160,Z7061,Z2160,Z2160⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4887 u62 62) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6148,Z1358,Z1358⟩,⟨Z2266,Z7220,Z2266,Z2266⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z651 u79 79),(R (R Z5032 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1581 96),Z6733,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2484,Z7418,Z2484,Z2484⟩,Z3506⟩,⟨⟨(R u4 Z982 4),(R Z5215 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6871,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z7644,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),Z5289,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2020 103),Z6922,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7699,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z249,Z4648,Z249,Z249⟩,⟨(R u96 Z1228 96),Z5562,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2185,Z7089,Z2185,Z2185⟩,Z3052⟩,⟨⟨(R Z492 u78 78),(R (R Z4933 u15 15) u79 79),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1439 96),Z6340,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2316 u46 46),Z7297,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3351⟩,⟨⟨(R u96 Z804 96),(R Z5058 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1663 1),Z6766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2601 114),Z7459,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,Z5375,Z1099,Z1099⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z6978 u46 46),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u57 Z2920 57),Z7760,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4753 u78 78) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1304,Z5780,Z1304,Z1304⟩,⟨Z2220,Z7132,Z2220,Z2220⟩,Z3093⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1497,Z6560,Z1497,Z1497⟩,⟨(R u102 Z2382 102),(R Z7339 u46 46),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3412⟩,⟨⟨(R Z890 u50 50),Z5149,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1787 u39 39),Z6786,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,Z7512,Z2649,Z2649⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4084 u15 15) u79 79),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1135,(R Z5413 u62 62),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z7042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2946⟩,⟨⟨(R u68 Z373 68),(R Z4864 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z5834,Z1335,Z1335⟩,⟨Z2239,Z7178,Z2239,Z2239⟩,(R u128 Z3200 128)⟩,⟨⟨Z595,(R (R Z5016 u15 15) u79 79),Z595,Z595⟩,⟨(R u96 Z1537 96),Z6704,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2444 103),(R Z7388 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3471⟩,⟨⟨Z950,(R Z5185 u62 62),Z950,Z950⟩,⟨(R u4 Z1828 4),Z6829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2703 114),(R Z7593 u46 46),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4118 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,(R (R Z5479 u62 62) u91 91),Z1179,Z1179⟩,⟨Z2164,Z7065,Z2164,Z2164⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4901 u62 62) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z6184,Z1394,Z1394⟩,⟨Z2270,(R Z7234 u46 46),Z2270,Z2270⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z657,(R (R Z5037 u15 15) u79 79),Z657,Z657⟩,⟨(R (R Z1605 u79 79) u91 91),Z6737,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u128 Z2488 128),Z7428,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3545⟩,⟨⟨(R u4 Z989 4),Z5225,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z6879 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z7648 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),Z5297,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6934,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R Z2881 u64 64),(R Z7727 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u102 Z258 102),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u57 Z1242 57),Z5585,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z7098,Z2189,Z2189⟩,(R Z3074 u64 64)⟩,⟨⟨Z517,(R (R (R Z4937 u15 15) u79 79) u91 91),Z517,Z517⟩,⟨Z1469,Z6456,Z1469,Z1469⟩,⟨Z2322,Z7302,Z2322,Z2322⟩,Z3357⟩,⟨⟨(R u65 Z840 65),Z5078,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1706 u101 101) u113 113),Z6770,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),Z7474,(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4041 u62 62) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z5382,Z1108,Z1108⟩,⟨(R u102 Z2072 102),Z6995,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2929 57),(R Z7787 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4782 u62 62) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1312,Z5789,Z1312,Z1312⟩,⟨Z2224,(R Z7141 u46 46),Z2224,Z2224⟩,(R u128 Z3097 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4969 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,Z6592,Z1505,Z1505⟩,⟨Z2401,(R Z7349 u46 46),Z2401,Z2401⟩,Z3418⟩,⟨⟨(R u114 Z903 114),(R Z5155 u62 62),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1791 u39 39),Z6790,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2662 u113 113),Z7526,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4095 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,(R Z5423 u91 91),Z1153,Z1153⟩,⟨Z2131,(R Z7049 u46 46),Z2131,Z2131⟩,(R u121 Z2973 121)⟩,⟨⟨Z384,(R (R Z4874 u62 62) u78 78),Z384,Z384⟩,⟨Z1339,(R Z5868 u62 62),Z1339,Z1339⟩,⟨Z2243,Z7189,Z2243,Z2243⟩,(R Z3232 u64 64)⟩,⟨⟨Z619,(R (R Z5020 u15 15) u79 79),Z619,Z619⟩,⟨(R Z1551 u78 78),Z6718,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2461,Z7395,Z2461,Z2461⟩,Z3489⟩,⟨⟨(R Z967 u91 91),Z5194,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z6843,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2707 114),Z7618,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4299,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),(R Z5489 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2173,Z7070,Z2173,Z2173⟩,(R u57 Z3011 57)⟩,⟨⟨Z453,(R (R Z4907 u15 15) u79 79),Z453,Z453⟩,⟨Z1404,Z6256,Z1404,Z1404⟩,⟨Z2278,(R Z7244 u46 46),Z2278,Z2278⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z664,(R (R Z5041 u15 15) u79 79),Z664,Z664⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6742,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2493,Z7434,Z2493,Z2493⟩,Z3551⟩,⟨⟨(R u68 Z1004 68),Z5232,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1968 102),Z6889,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2810 53),Z7657,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5312 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6950,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u128 Z2894 128),(R Z7737 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z281,(R (R (R Z4743 u15 15) u78 78) u79 79),Z281,Z281⟩,⟨(R u121 Z1271 121),Z5763,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z7114 u46 46),Z2198,Z2198⟩,(R u128 Z3085 128)⟩,⟨⟨(R Z543 u91 91),(R (R Z4949 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1478,Z6496,Z1478,Z1478⟩,⟨(R Z2345 u101 101),Z7315,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3376⟩,⟨⟨(R u65 Z851 65),Z5084,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6775 u46 46),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2623,Z7480,Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4056 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5390,Z1119,Z1119⟩,⟨(R u57 Z2091 57),(R Z7018 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),(R Z7812 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4792 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,Z5795,Z1319,Z1319⟩,⟨Z2230,Z7160,Z2230,Z2230⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4974 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1521 u32 32),Z6656,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2413,Z7357,Z2413,Z2413⟩,Z3425⟩,⟨⟨Z922,Z5165,Z922,Z922⟩,⟨(R u103 Z1803 103),Z6809,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2671,(R Z7557 u46 46),Z2671,Z2671⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,(R Z5430 u91 91),Z1165,Z1165⟩,⟨Z2152,Z7057,Z2152,Z2152⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u1 Z398 1),(R Z4879 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z6092,Z1346,Z1346⟩,⟨Z2254,(R Z7198 u46 46),Z2254,Z2254⟩,Z3237⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z5027 u15 15) u62 62) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1568,Z6724,Z1568,Z1568⟩,⟨(R (R Z2477 u46 46) u64 64),Z7401,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R u4 Z973 4),Z5207,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z6852 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z7627 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4564,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1212,(R (R Z5506 u62 62) u91 91),Z1212,Z1212⟩,⟨Z2177,Z7075,Z2177,Z2177⟩,(R u57 Z3015 57)⟩,⟨⟨Z464,(R (R (R Z4919 u15 15) u62 62) u79 79),Z464,Z464⟩,⟨(R Z1419 u32 32),Z6284,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2287,(R Z7279 u46 46),Z2287,Z2287⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R Z677 u46 46),(R (R Z5050 u15 15) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6746,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2497 128),Z7444,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3568⟩,⟨⟨(R u68 Z1012 68),Z5273,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u118 118),(R Z6897 u46 46),(R (R u102 (R Z1975 u101 101) 102) u118 118),(R (R u102 (R Z1975 u101 101) 102) u118 118)⟩,⟨(R u117 Z2833 117),(R Z7678 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),Z5285,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2011 103),Z6910,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2845 117),Z7688,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,Z4636,Z228,Z228⟩,⟨(R u96 Z1222 96),Z5547,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2182,Z7080,Z2182,Z2182⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z488 u78 78),(R (R Z4927 u15 15) u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1435,Z6328,Z1435,Z1435⟩,⟨Z2293,Z7294,Z2293,Z2293⟩,Z3327⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5055 u15 15) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6755,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7451,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5338 u62 62),Z1088,Z1088⟩,⟨(R Z2055 u39 39),Z6975,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2908 u118 118),(R Z7755 u46 46),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R u103 Z323 103),(R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1299,Z5770,Z1299,Z1299⟩,⟨Z2216,(R Z7124 u46 46),Z2216,Z2216⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1490,Z6549,Z1490,Z1490⟩,⟨Z2377,Z7333,Z2377,Z2377⟩,Z3386⟩,⟨⟨Z885,Z5105,Z885,Z885⟩,⟨(R u114 Z1752 114),Z6782,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z7492,Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u118 118),Z5399,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),(R Z7032 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),(R Z7843 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4860 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,Z5829,Z1329,Z1329⟩,⟨Z2236,Z7170,Z2236,Z2236⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z5012 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,Z6680,Z1531,Z1531⟩,⟨(R u103 Z2438 103),Z7368,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3455⟩,⟨⟨Z940,Z5171,Z940,Z940⟩,⟨(R u4 Z1822 4),Z6823,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2694 114),Z7578,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,(R Z5473 u91 91),Z1176,Z1176⟩,⟨(R Z2161 u46 46),Z7062,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z424 65),(R Z4888 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z6156 u46 46),Z1363,Z1363⟩,⟨Z2267,Z7221,Z2267,Z2267⟩,Z3263⟩,⟨⟨Z653,(R (R Z5033 u15 15) u79 79),Z653,Z653⟩,⟨(R u96 Z1583 96),Z6734,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2485,(R Z7419 u46 46),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u4 Z984 4),(R Z5218 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z6874 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z7645,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z5290 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2021 103),Z6923,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2859,(R Z7719 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z250 u38 38),(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1231,(R Z5570 u62 62),Z1231,Z1231⟩,⟨Z2186,(R Z7091 u46 46),Z2186,Z2186⟩,Z3062⟩,⟨⟨Z493,(R (R Z4934 u15 15) u79 79),Z493,Z493⟩,⟨(R Z1444 u91 91),Z6412,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2318 u46 46),Z7298,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3352⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5069,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z6767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),Z7462,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,Z5377,Z1103,Z1103⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6979,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u57 Z2921 57),(R Z7763 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4754 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z5784 u62 62),Z1305,Z1305⟩,⟨Z2221,(R Z7133 u46 46),Z2221,Z2221⟩,Z3094⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,Z6573,Z1498,Z1498⟩,⟨(R u102 Z2385 102),Z7340,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3413⟩,⟨⟨Z895,Z5150,Z895,Z895⟩,⟨(R Z1788 u39 39),Z6787,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,Z7516,Z2659,Z2659⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4088 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,(R Z5415 u62 62),Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z7043,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4866 u62 62) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5837 u62 62),Z1336,Z1336⟩,⟨Z2240,Z7179,Z2240,Z2240⟩,Z3203⟩,⟨⟨Z599,(R (R Z5017 u15 15) u79 79),Z599,Z599⟩,⟨(R u96 Z1539 96),Z6714,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2450 u79 79),Z7389,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3472⟩,⟨⟨Z956,(R Z5188 u62 62),Z956,Z956⟩,⟨(R u4 Z1831 4),(R Z6835 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2704 114),Z7594,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4120 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,(R Z5483 u91 91),Z1180,Z1180⟩,⟨Z2166,Z7066,Z2166,Z2166⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4903 u62 62) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1396,Z6196,Z1396,Z1396⟩,⟨Z2271,Z7235,Z2271,Z2271⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z658,(R (R Z5038 u15 15) u79 79),Z658,Z658⟩,⟨(R u96 Z1633 96),Z6738,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2489,Z7429,Z2489,Z2489⟩,Z3547⟩,⟨⟨(R u4 Z990 4),Z5227,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1961 102),Z6886,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2806,Z7649,Z2806,Z2806⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z5305 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6940,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2883 u64 64),(R Z7728 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u102 Z264 102),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u57 Z1248 57),(R Z5586 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,Z7108,Z2193,Z2193⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z518 u15 15),(R (R Z4938 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1470,Z6473,Z1470,Z1470⟩,⟨Z2325,(R Z7303 u46 46),Z2325,Z2325⟩,Z3359⟩,⟨⟨(R u65 Z843 65),Z5079,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6772,Z1712,Z1712⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7475 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4043 u62 62) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,Z5386,Z1110,Z1110⟩,⟨Z2083,(R Z6997 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z7791 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4784 u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,Z5792,Z1313,Z1313⟩,⟨Z2225,Z7142,Z2225,Z2225⟩,Z3098⟩,⟨⟨(R u4 Z566 4),(R (R Z4970 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1506,Z6608,Z1506,Z1506⟩,⟨Z2402,Z7353,Z2402,Z2402⟩,Z3420⟩,⟨⟨(R u114 Z908 114),Z5157,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 Z1796 103),Z6791,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2663 u113 113),(R Z7527 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4096 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,(R Z5424 u91 91),Z1155,Z1155⟩,⟨Z2136,Z7053,Z2136,Z2136⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z387,(R Z4875 u78 78),Z387,Z387⟩,⟨Z1340,Z5992,Z1340,Z1340⟩,⟨Z2245,Z7191,Z2245,Z2245⟩,(R Z3233 u64 64)⟩,⟨⟨Z644,(R (R Z5021 u15 15) u79 79),Z644,Z644⟩,⟨Z1553,Z6719,Z1553,Z1553⟩,⟨Z2463,Z7398,Z2463,Z2463⟩,Z3491⟩,⟨⟨(R Z968 u91 91),Z5198,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z6844 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2717,(R Z7619 u46 46),Z2717,Z2717⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4361 u62 62) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),(R (R Z5492 u62 62) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2174,Z7071,Z2174,Z2174⟩,(R u57 Z3012 57)⟩,⟨⟨Z459,(R (R Z4911 u15 15) u79 79),Z459,Z459⟩,⟨Z1409,Z6272,Z1409,Z1409⟩,⟨Z2282,Z7248,Z2282,Z2282⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z666,(R (R Z5047 u15 15) u79 79),Z666,Z666⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6743,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2494 128),Z7439,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3563⟩,⟨⟨(R u68 Z1006 68),(R Z5233 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),Z6891,(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,⟨(R u53 Z2817 53),Z7662,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z5313 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z6952,Z2030,Z2030⟩,⟨(R u128 Z2902 128),Z7738,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4744 u15 15) u78 78) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5764,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z7115,Z2204,Z2204⟩,Z3086⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4950 u15 15) u62 62) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1479,(R Z6520 u46 46),Z1479,Z1479⟩,⟨(R Z2346 u101 101),Z7322,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3380⟩,⟨⟨(R u65 Z854 65),(R Z5086 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1743 102),Z6776,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2634,(R Z7483 u46 46),Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4059 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1124 u118 118),Z5392,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2093 57),(R Z7023 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),(R Z7827 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4797 u62 62) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,(R Z5812 u62 62),Z1320,Z1320⟩,⟨Z2232,(R Z7163 u46 46),Z2232,Z2232⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4975 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1526 u32 32) u62 62),(R Z6660 u46 46),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨Z2428,(R Z7358 u46 46),Z2428,Z2428⟩,Z3427⟩,⟨⟨Z926,Z5167,Z926,Z926⟩,⟨Z1805,(R Z6814 u46 46),Z1805,Z1805⟩,⟨Z2684,(R Z7561 u46 46),Z2684,Z2684⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4109 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1166,(R Z5465 u91 91),Z1166,Z1166⟩,⟨(R Z2157 u46 46),Z7058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u62 62) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,Z6112,Z1347,Z1347⟩,⟨Z2255,Z7199,Z2255,Z2255⟩,(R u128 Z3243 128)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5028 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1571,Z6725,Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7407 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u4 Z976 4),(R Z5212 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6853,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z7633,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4624,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R Z5507 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2178,Z7076,Z2178,Z2178⟩,(R u121 Z3026 121)⟩,⟨⟨Z466,(R (R Z4920 u15 15) u79 79),Z466,Z466⟩,⟨(R Z1420 u32 32),Z6304,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2289,(R Z7283 u46 46),Z2289,Z2289⟩,(R u128 Z3311 128)⟩,⟨⟨Z758,(R (R Z5051 u15 15) u79 79),Z758,Z758⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6748,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2499 128),Z7447,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3575⟩,⟨⟨(R u68 Z1015 68),Z5274,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6902,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7679,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27431 ok27431)
