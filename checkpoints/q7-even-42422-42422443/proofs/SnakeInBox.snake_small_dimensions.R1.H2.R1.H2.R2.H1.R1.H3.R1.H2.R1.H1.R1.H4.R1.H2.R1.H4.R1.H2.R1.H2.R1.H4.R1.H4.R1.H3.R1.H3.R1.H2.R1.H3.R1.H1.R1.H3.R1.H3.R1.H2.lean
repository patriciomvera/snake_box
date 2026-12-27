import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s13312 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035937878814244998) (lf 3277113) (lf 14630649946)) (node (lf 1794203) (lf 9076798002144061571222) (lf 3449251) (lf 1794203)) (node (lf 33538393350157) (lf 62129454227529) (lf 117656670355534) (lf 33538393350157)) (node (lf 9076653869361651826838) (lf 2023603) (lf 11677974574) (lf 9076653869361651826838))) (node (node (lf 1630343) (lf 14698504331) (lf 3293521) (lf 96763667415072)) (node (lf 122058542629014) (lf 104576584816600607743361050) (lf 918828890909671468) (lf 122058542629014)) (node (lf 62125695688721) (lf 811083) (lf 14362001413) (lf 62125695688721)) (node (lf 34638576115755) (lf 16577781975) (lf 12214501430) (lf 34638576115755))) (node (node (lf 783705509597364358) (lf 62127843418129) (lf 3514795) (lf 6789140486433576091660)) (node (lf 8412526037914533249156) (lf 69825364451407) (lf 95666438078510) (lf 8412526037914533249156)) (node (lf 12148170915) (lf 7315693613) (lf 983045) (lf 12148170915)) (node (lf 69823216705583) (lf 14093884496544365527102) (lf 12483280954) (lf 69823216705583))) (node (node (lf 12282175639) (lf 48933972369429) (lf 3375473) (lf 7231952429390097743908)) (node (lf 15637881001) (lf 128108474179749) (lf 102263507550266) (lf 15637881001)) (node (lf 828761849185206420) (lf 7449731119) (lf 125355869110316) (lf 828761849185206420)) (node (lf 5570601027) (lf 3211553) (lf 983118) (lf 5570601027)))) (node (node (node (lf 172037) (lf 5973352521) (lf 3506491) (lf 15301738596)) (node (lf 14698111115) (lf 66526426882133) (lf 3416479) (lf 14698111115)) (node (lf 792728653582860428) (lf 66528037642313) (lf 126452763508814) (lf 792728653582860428)) (node (lf 66524279136297) (lf 2007269) (lf 12080234548) (lf 66524279136297))) (node (node (lf 1253509) (lf 100344827939109294114947140) (lf 3473749) (lf 114355853721632)) (node (lf 158331889188880) (lf 999920078253801626) (lf 11543085063) (lf 158331889188880)) (node (lf 11879702701) (lf 1958125) (lf 117656670568534) (lf 11879702701)) (node (lf 94905178115550791936065562) (lf 1693419988264484952) (lf 12214730806) (lf 94905178115550791936065562))) (node (node (lf 5436219409) (lf 14027423888) (lf 3457381) (lf 1044912086343712780)) (node (lf 127005338427555) (lf 827491) (lf 12080685108) (lf 127005338427555)) (node (lf 12282388627) (lf 15906676909) (lf 1032197) (lf 12282388627)) (node (lf 1564859) (lf 3293443) (lf 119860458373196) (lf 1564859))) (node (node (lf 14429905047) (lf 12544200349672429731908) (lf 3482023) (lf 8191210142822503530532)) (node (lf 3959808043) (lf 108203214782563847118798918) (lf 12482723847) (lf 3959808043)) (node (lf 1098979476296204436) (lf 13577312605488510795824) (lf 11543756844) (lf 1098979476296204436)) (node (lf 13624729795) (lf 3506477) (lf 15301640276) (lf 13624729795)))) (node (node (node (lf 1351813) (lf 15638012103) (lf 3547567) (lf 15436021862)) (node (lf 14832279693) (lf 14564376776) (lf 3441023) (lf 14832279693)) (node (lf 1062944631225090188) (lf 128108541542600) (lf 119855693643860) (lf 1062944631225090188)) (node (lf 12416639157) (lf 8523817079) (lf 125356405981236) (lf 12416639157))) (node (node (lf 1384601) (lf 8707854109071898132676) (lf 3277145) (lf 972874283179769904)) (node (lf 158331889188880) (lf 51133398294605) (lf 810743599364210734) (lf 158331889188880)) (node (lf 11879686289) (lf 1958059) (lf 1026940570734198874) (lf 11879686289)) (node (lf 104466155454618) (lf 1040507) (lf 12482887738) (lf 104466155454618))) (node (node (lf 1220629) (lf 5704933443) (lf 3424615) (lf 1044916484390223892)) (node (lf 3825606697) (lf 1876195) (lf 98964972896308) (lf 3825606697)) (node (lf 31339638579237) (lf 7584211047) (lf 125353251962980) (lf 31339638579237)) (node (lf 105015911309487) (lf 3383707) (lf 13691191372) (lf 105015911309487))) (node (node (lf 5973155865) (lf 1761367) (lf 3424627) (lf 828759092486406192)) (node (lf 11745452195) (lf 9076870068535266394278) (lf 102263507845178) (lf 11745452195)) (node (lf 34638441930775) (lf 974899) (lf 11677581358) (lf 34638441930775)) (node (lf 46734412161093) (lf 3457327) (lf 1032276) (lf 46734412161093)))) (node (node (node (lf 581639) (lf 6107537483) (lf 3457357) (lf 1032312)) (node (lf 120956615032972) (lf 52233044189259) (lf 783720902088310828) (lf 120956615032972)) (node (lf 8781505959783715651750) (lf 128108407095464) (lf 8926396500) (lf 8781505959783715651750)) (node (lf 34638710399019) (lf 8523800679) (lf 12080627764) (lf 34638710399019))) (node (node (lf 1155085) (lf 100949364644900102929465414) (lf 3473755) (lf 118753900298300)) (node (lf 55528894341157) (lf 1810637) (lf 11678031918) (lf 55528894341157)) (node (lf 3959857203) (lf 7584194661) (lf 15301910628) (lf 3959857203)) (node (lf 33539064504365) (lf 69826438225983) (lf 125356808634426) (lf 33539064504365))) (node (node (lf 810731505810817156) (lf 14698569923) (lf 3441003) (lf 6789194542823244169252)) (node (lf 11879653541) (lf 57731139018789) (lf 12214919222) (lf 11879653541)) (node (lf 33538930286613) (lf 8523735143) (lf 11543363628) (lf 33538930286613)) (node (lf 1564857) (lf 3195157) (lf 14630469710) (lf 1564857))) (node (node (lf 50031738707987) (lf 122609976631495) (lf 3252619) (lf 8117450202418946539582)) (node (lf 12550758539) (lf 62129454243941) (lf 13690830855) (lf 12550758539)) (node (lf 93696104730988573316399126) (lf 2023669) (lf 125356003328046) (lf 93696104730988573316399126)) (node (lf 56630687948871) (lf 3424565) (lf 14362280022) (lf 56630687948871))))) (node (node (node (node (lf 1138821) (lf 8486466154191170060422) (lf 3391803) (lf 14630715482)) (node (lf 12550627467) (lf 9076798002144061472918) (lf 3473785) (lf 12550627467)) (node (lf 33538124849165) (lf 62129454227497) (lf 119855693643854) (lf 33538124849165)) (node (lf 9076653868811560468630) (lf 1859763) (lf 100067638165556) (lf 9076653868811560468630))) (node (node (lf 204817) (lf 1679437) (lf 3375445) (lf 101161713991712)) (node (lf 122058542629006) (lf 104576584825607806998102042) (lf 94566926155820) (lf 122058542629006)) (node (lf 62125695672337) (lf 811051) (lf 14362001415) (lf 62125695672337)) (node (lf 34638576115739) (lf 16577781943) (lf 117659958689846) (lf 34638576115739))) (node (node (lf 2214731789) (lf 12396576851988690042896) (lf 3375461) (lf 6789194529629104635916)) (node (lf 8412526040113556504708) (lf 69825364418639) (lf 837768495663366196) (lf 8412526040113556504708)) (node (lf 12148170899) (lf 7315497005) (lf 1089656) (lf 12148170899)) (node (lf 69823216672815) (lf 115457101795695841518534718) (lf 13690847308) (lf 69823216672815))) (node (node (lf 14429659287) (lf 46734814781461) (lf 3408241) (lf 882795691481989156)) (node (lf 1400875) (lf 9003074085041039229124) (lf 981886982274367546) (lf 1400875)) (node (lf 1098979476296319140) (lf 16040911023) (lf 126455380754476) (lf 1098979476296319140)) (node (lf 13356277955) (lf 3244321) (lf 1032270) (lf 13356277955)))) (node (node (node (lf 565253) (lf 7047159881) (lf 3522875) (lf 15301804132)) (node (lf 14698373275) (lf 66526426865737) (lf 3359103) (lf 14698373275)) (node (lf 1062946280693907620) (lf 66528037642281) (lf 8926396494) (lf 1062946280693907620)) (node (lf 66524279136281) (lf 2007221) (lf 12080283700) (lf 66524279136281))) (node (node (lf 1384581) (lf 100344827939109294114947084) (lf 3490133) (lf 118753900298272)) (node (lf 158331889188880) (lf 990912328639266970) (lf 1026915281966759980) (lf 158331889188880)) (node (lf 11879702697) (lf 1941707) (lf 117656670683222) (lf 11879702697)) (node (lf 94905178124557991190806554) (lf 1693419988264484920) (lf 12214796342) (lf 94905178124557991190806554))) (node (node (lf 1543675923) (lf 1728595) (lf 3506533) (lf 8560172032700990390284)) (node (lf 127005875364007) (lf 843875) (lf 12080021511) (lf 127005875364007)) (node (lf 12550824099) (lf 1941709) (lf 1089662) (lf 12550824099)) (node (lf 12819292335) (lf 3416479) (lf 125358016593996) (lf 12819292335))) (node (node (lf 1677910037) (lf 12544200349672429731860) (lf 3539313) (lf 8560172045895129923620)) (node (lf 11745468587) (lf 108203214782563847118798886) (lf 12483354682) (lf 11745468587)) (node (lf 1499191) (lf 1007735) (lf 98967723868206) (lf 1499191)) (node (lf 14161600707) (lf 3522861) (lf 15435874388) (lf 14161600707)))) (node (node (node (lf 1613957) (lf 15638012101) (lf 3260741) (lf 15436071014)) (node (lf 10335977612) (lf 14564376728) (lf 3473791) (lf 10335977612)) (node (lf 1062946280693858444) (lf 128108541542568) (lf 1089620) (lf 1062946280693858444)) (node (lf 833265998702641304) (lf 8121147495) (lf 126455917625396) (lf 833265998702641304))) (node (node (lf 1646745) (lf 8117504253868195217548) (lf 3359067) (lf 101161714024504)) (node (lf 11208532131) (lf 14832853197) (lf 819750798618968110) (lf 11208532131)) (node (lf 797232803100295312) (lf 1663147) (lf 119855693824090) (lf 797232803100295312)) (node (lf 104466155389082) (lf 1007707) (lf 12482936890) (lf 104466155389082))) (node (node (lf 10182836929063844724740) (lf 6107619411) (lf 3457383) (lf 738672806287671318)) (node (lf 7046832169) (lf 1892579) (lf 98964972961844) (lf 7046832169)) (node (lf 31339638579221) (lf 8523751535) (lf 125353252028516) (lf 31339638579221)) (node (lf 12819325111) (lf 3178761) (lf 13691240524) (lf 12819325111))) (node (node (lf 14563877015) (lf 52232775721031) (lf 3473779) (lf 7231952435987167510576)) (node (lf 12550791339) (lf 9076843046387410583718) (lf 112159112151116) (lf 12550791339)) (node (lf 93696104730989123407855654) (lf 811091) (lf 11677630510) (lf 93696104730989123407855654)) (node (lf 55531042086981) (lf 3522863) (lf 119861129461846) (lf 55531042086981)))) (node (node (node (lf 1171591) (lf 6107553867) (lf 3490125) (lf 972854491970469900)) (node (lf 14765162636) (lf 52232909840411) (lf 810742499852582956) (lf 14765162636)) (node (lf 1450033) (lf 909411) (lf 8926462036) (lf 1450033)) (node (lf 34638710399003) (lf 8523800663) (lf 102266795671606) (lf 34638710399003))) (node (node (lf 13758734477) (lf 100949364644900102929465358) (lf 3490139) (lf 127550328954940)) (node (lf 125906229502117) (lf 1826911) (lf 11677319175) (lf 125906229502117)) (node (lf 3959873587) (lf 7584194637) (lf 15301640199) (lf 3959873587)) (node (lf 173726931255340) (lf 14093884496544902529118) (lf 126456320278586) (lf 173726931255340))) (node (node (lf 1237015) (lf 14698569875) (lf 3457387) (lf 792723698397610020)) (node (lf 12416524453) (lf 13134568226422340206660) (lf 1026920779524898870) (lf 12416524453)) (node (lf 31339638464533) (lf 7449927759) (lf 11543412780) (lf 31339638464533)) (node (lf 1564849) (lf 3211543) (lf 15301640270) (lf 1564849))) (node (node (lf 50031738707979) (lf 135804653068487) (lf 3375481) (lf 8560181070686570725444)) (node (lf 1417261) (lf 66527500755045) (lf 112159112495180) (lf 1417261)) (node (lf 7010591510958326464662) (lf 2007251) (lf 126455514972206) (lf 7010591510958326464662)) (node (lf 98530627489893313900199942) (lf 3473717) (lf 14362329174) (lf 98530627489893313900199942))))) (node (node (node (node (lf 1597573) (lf 5436416071) (lf 3440955) (lf 14630764634)) (node (lf 14698373275) (lf 9076798001593970114710) (lf 3187075) (lf 14698373275)) (node (lf 90673421238059478307651620) (lf 66527500738633) (lf 638983) (lf 90673421238059478307651620)) (node (lf 1515577) (lf 1728691) (lf 102266661453876) (lf 1515577))) (node (node (lf 79791760605869320014184452) (lf 44535388921925) (lf 3391829) (lf 6644269088)) (node (lf 122058542596238) (lf 999920078253867210) (lf 963864887183458348) (lf 122058542596238)) (node (lf 11215841098488869093392) (lf 614443) (lf 1026938371710943318) (lf 11215841098488869093392)) (node (lf 34638576050203) (lf 16577650871) (lf 119858981978166) (lf 34638576050203))) (node (node (lf 3288473613) (lf 14027423944) (lf 3391845) (lf 8560081960708442816524)) (node (lf 1368103) (lf 14967070935) (lf 98964972666932) (lf 1368103)) (node (lf 12550856883) (lf 1941733) (lf 983047) (lf 12550856883)) (node (lf 12819325111) (lf 3162371) (lf 13690896460) (lf 12819325111))) (node (node (lf 118209782161559) (lf 51133264076869) (lf 3441009) (lf 972867685371576356)) (node (lf 3154485291) (lf 9003074085041039229092) (lf 12482723845) (lf 3154485291)) (node (lf 1098979476296319124) (lf 13577312605488510992464) (lf 11543642156) (lf 1098979476296319124)) (node (lf 13624713411) (lf 3277089) (lf 14362001492) (lf 13624713411)))) (node (node (node (lf 1155205) (lf 13490512069) (lf 3277117) (lf 15301853284)) (node (lf 14832328853) (lf 66526426865689) (lf 3383707) (lf 14832328853)) (node (lf 8707655931444491223180) (lf 128108608659657) (lf 8926511182) (lf 8707655931444491223180)) (node (lf 66524279119897) (lf 16443547829) (lf 117659824472116) (lf 66524279119897))) (node (node (lf 1646725) (lf 100344827939107644646129676) (lf 3424599) (lf 828759095103651888)) (node (lf 19327623192) (lf 999919527894007962) (lf 94566926385196) (lf 19327623192)) (node (lf 11879702673) (lf 1941675) (lf 14630469637) (lf 11879702673)) (node (lf 105015911276699) (lf 1693419988264353848) (lf 12214845494) (lf 105015911276699))) (node (node (lf 1812111379) (lf 5839167571) (lf 3539301) (lf 738671706776043540)) (node (lf 6715398561535624495238) (lf 811075) (lf 1026919680013271092) (lf 6715398561535624495238)) (node (lf 12550824083) (lf 1941677) (lf 1032199) (lf 12550824083)) (node (lf 1564855) (lf 3514795) (lf 126457528238156) (lf 1564855))) (node (node (lf 2214797335) (lf 12544182333624451366932) (lf 3359091) (lf 855775192826740774)) (node (lf 11611234467) (lf 131407277777095) (lf 1026922978548154426) (lf 11611234467)) (node (lf 31339772796967) (lf 974947) (lf 102266258800686) (lf 31339772796967)) (node (lf 8338874188302428700867) (lf 3408175) (lf 917588) (lf 8338874188302428700867)))) (node (node (node (lf 188423) (lf 15638143177) (lf 3162439) (lf 983152)) (node (lf 14765211796) (lf 14564262040) (lf 3506559) (lf 14765211796)) (node (lf 1433647) (lf 1049465172316979368) (lf 1106004) (lf 1433647)) (node (lf 1531963) (lf 8121147479) (lf 12080513076) (lf 1531963))) (node (node (lf 1646761) (lf 8707854109071898083468) (lf 3391835) (lf 855785090914435128)) (node (lf 12013838499) (lf 14832853197) (lf 837765197128482862) (lf 12013838499)) (node (lf 1466419) (lf 1071986468854513834) (lf 119855693889626) (lf 1466419)) (node (lf 102816283967642) (lf 1007675) (lf 117660227125306) (lf 102816283967642))) (node (node (lf 10182981044251920580612) (lf 14698602707) (lf 3359083) (lf 90163980304416)) (node (lf 11342766245) (lf 1859779) (lf 100064484294710) (lf 11342766245)) (node (lf 29140480991253) (lf 7584211023) (lf 95669054717996) (lf 29140480991253)) (node (lf 12819325103) (lf 3260681) (lf 688206) (lf 12819325103))) (node (node (lf 14564139161) (lf 103367511432038939215151174) (lf 3506547) (lf 1044931877553012784)) (node (lf 11745452171) (lf 9076870067985174806694) (lf 963882479369502796) (lf 11745452171)) (node (lf 93696104730989123407855638) (lf 811059) (lf 117659421818926) (lf 93696104730989123407855638)) (node (lf 97926090784102505085681668) (lf 3309873) (lf 125358687682646) (lf 97926090784102505085681668)))) (node (node (node (lf 1237127) (lf 14698520779) (lf 3457359) (lf 972858890016981012)) (node (lf 14966546583) (lf 104576584825608357357961290) (lf 819749699107340332) (lf 14966546583)) (node (lf 62125695688749) (lf 909387) (lf 8926511188) (lf 62125695688749)) (node (lf 33539064487963) (lf 8523800631) (lf 112162400469046) (lf 33539064487963))) (node (node (lf 1171471) (lf 1712209) (lf 3539291) (lf 936853182742134846)) (node (lf 6641602578041397330052) (lf 52232909938767) (lf 1026916381478387758) (lf 6641602578041397330052)) (node (lf 12282405043) (lf 7584194605) (lf 917509) (lf 12282405043)) (node (lf 1564735) (lf 14093884496544902529086) (lf 12483166266) (lf 1564735))) (node (node (lf 10256632912558071889926) (lf 51133264076883) (lf 3506539) (lf 8560081973902582349860)) (node (lf 15637749925) (lf 13134568226422340206628) (lf 100064484524086) (lf 15637749925)) (node (lf 11363464596172608782372) (lf 8523735119) (lf 117659287601196) (lf 11363464596172608782372)) (node (lf 1515697) (lf 3227927) (lf 15435874382) (lf 1515697))) (node (node (lf 1269907) (lf 9076798002144061571270) (lf 3408249) (lf 8560226106682844512324)) (node (lf 33538393350181) (lf 66528037642343) (lf 112159112544332) (lf 33538393350181)) (node (lf 9076653869361651925158) (lf 2007219) (lf 11677859886) (lf 9076653869361651925158)) (node (lf 127008023044291) (lf 3522869) (lf 125358956118106) (lf 127008023044291))))) (node (node (node (node (lf 7158066364012550996100) (lf 5973286981) (lf 3473723) (lf 126459138850916)) (node (lf 14698111123) (lf 1777753) (lf 3219847) (lf 14698111123)) (node (lf 90673421238057828838834188) (lf 66527500738601) (lf 125353251864654) (lf 90673421238057828838834188)) (node (lf 66524279136309) (lf 1108019663920054450) (lf 112162266251316) (lf 66524279136309))) (node (node (lf 1187973) (lf 51132727140365) (lf 3424597) (lf 104460248924192)) (node (lf 999903581216882830) (lf 999920078253867162) (lf 981879285692973100) (lf 999903581216882830)) (node (lf 11216124826914795094032) (lf 109412288176133264657432618) (lf 1035945570965700694) (lf 11216124826914795094032)) (node (lf 94905178124558541550665770) (lf 66527500640313) (lf 125356540198966) (lf 94905178124558541550665770))) (node (node (lf 3288604689) (lf 114912656949392) (lf 3424613) (lf 7231952416195958210572)) (node (lf 56628540203047) (lf 14967062742) (lf 981883683739484212) (lf 56628540203047)) (node (lf 12282388643) (lf 15906676941) (lf 1106040) (lf 12282388643)) (node (lf 12819325103) (lf 3260675) (lf 117661435084876) (lf 12819325103))) (node (node (lf 118209782145171) (lf 48933972254741) (lf 3457393) (lf 999889283538452516)) (node (lf 3959791659) (lf 9003074083391570215076) (lf 12483338298) (lf 3959791659)) (node (lf 1098977826827436180) (lf 13577312605488510992432) (lf 11543707692) (lf 1098977826827436180)) (node (lf 14161584323) (lf 3457325) (lf 14630469716) (lf 14161584323)))) (node (node (node (lf 1220741) (lf 14564270279) (lf 3309885) (lf 15435956326)) (node (lf 14832328845) (lf 12691760790363645214744) (lf 3408255) (lf 14832328845)) (node (lf 1062946280693907596) (lf 128108608659625) (lf 117656670355540) (lf 1062946280693907596)) (node (lf 11511025036863824265240) (lf 2023543) (lf 119858847760436) (lf 11511025036863824265240))) (node (node (lf 1646737) (lf 112713566560397) (lf 3473751) (lf 855780692867924016)) (node (lf 19327623184) (lf 1810525) (lf 94566926450732) (lf 19327623184)) (node (lf 11879686313) (lf 1958091) (lf 14630469639) (lf 11879686313)) (node (lf 104466155454634) (lf 1693419987324829752) (lf 112162668904506) (lf 104466155454634))) (node (node (lf 1812127763) (lf 6107603027) (lf 3359079) (lf 8560027921910960783380)) (node (lf 8486322024707295297670) (lf 811043) (lf 1035926879268028468) (lf 8486322024707295297670)) (node (lf 1482805) (lf 15906480301) (lf 1106046) (lf 1482805)) (node (lf 1564847) (lf 3547567) (lf 13691125836) (lf 1564847))) (node (node (lf 2214797333) (lf 12544200348022960848916) (lf 3391859) (lf 7969849215037097885734)) (node (lf 12550774955) (lf 9076870068535266394310) (lf 102263507779642) (lf 12550774955)) (node (lf 34638441930791) (lf 974931) (lf 112161863598126) (lf 34638441930791)) (node (lf 1613893) (lf 3440943) (lf 983124) (lf 1613893)))) (node (node (node (lf 319495) (lf 5302231115) (lf 3440973) (lf 1032304)) (node (lf 14765211788) (lf 1794139) (lf 3539327) (lf 14765211788)) (node (lf 91277957943850287122169894) (lf 128108541313192) (lf 125353251864660) (lf 91277957943850287122169894)) (node (lf 34638710399027) (lf 8121147447) (lf 12080578612) (lf 34638710399027))) (node (node (lf 7379454317793767374980) (lf 52232238784587) (lf 3440987) (lf 972878681226281016)) (node (lf 1351717) (lf 1810651) (lf 95666437783598) (lf 1351717)) (node (lf 3691421747) (lf 1941613) (lf 15301640197) (lf 3691421747)) (node (lf 855786745484361882) (lf 16376496348) (lf 119859250413626) (lf 855786745484361882))) (node (node (lf 12147957909) (lf 14430134467) (lf 3391851) (lf 7010510435711887654948)) (node (lf 15637749927) (lf 1876069) (lf 12214902838) (lf 15637749927)) (node (lf 33538930286629) (lf 7584210991) (lf 112161729380396) (lf 33538930286629)) (node (lf 12819292335) (lf 3293449) (lf 14362001486) (lf 12819292335))) (node (node (lf 1269787) (lf 103367511432038939215151126) (lf 3539315) (lf 1044956066809086012)) (node (lf 12550758563) (lf 1908841) (lf 13690830853) (lf 12550758563)) (node (lf 93696104730989123407757334) (lf 13651140118577370775602) (lf 119858445107246) (lf 93696104730989123407757334)) (node (lf 918844288368394372) (lf 3391797) (lf 14362214486) (lf 918844288368394372)))) (node (node (node (lf 1368199) (lf 14698504387) (lf 3260753) (lf 972862188551864346)) (node (lf 104463940632718) (lf 104576584825608357357961242) (lf 837764097616855084) (lf 104463940632718)) (node (lf 62125695688745) (lf 909355) (lf 981902375437156438) (lf 62125695688745)) (node (lf 33539064422427) (lf 7986798679) (lf 12214452278) (lf 33539064422427))) (node (node (lf 11745239183) (lf 62127843434573) (lf 3318163) (lf 972881979761164350)) (node (lf 8412490009117514285188) (lf 69825364451415) (lf 95666438012974) (lf 8412490009117514285188)) (node (lf 12550840499) (lf 7315693645) (lf 917511) (lf 12550840499)) (node (lf 69823216705591) (lf 14093884496544902398014) (lf 12483231802) (lf 69823216705591))) (node (node (lf 10256777027746147745798) (lf 48933972369477) (lf 3285391) (lf 828752495416639524)) (node (lf 15637815465) (lf 13134568224772871192612) (lf 100064484589622) (lf 15637815465)) (node (lf 11363464596172608782356) (lf 8523735087) (lf 119858310889516) (lf 11363464596172608782356)) (node (lf 12752191664) (lf 3178785) (lf 917582) (lf 12752191664))) (node (node (lf 1532059) (lf 8191327264458147414166) (lf 3424633) (lf 1532059)) (node (lf 26941055082509) (lf 66528037642341) (lf 8926167118) (lf 26941055082509)) (node (lf 9076653869361651925142) (lf 2023635) (lf 11677925422) (lf 9076653869361651925142)) (node (lf 963880284776317062) (lf 3424567) (lf 126458467762266) (lf 963880284776317062))))))
set_option maxRecDepth 524288 in
private def p13312 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x33605980cc8d5b0d4c1c882ff0d5a1a52246c493092211bc22382dd075602dc24646f78dee124a37ec0bb0692042a220c44108c51bc637884908df70bfc16e86e307551be617f81f48dc7110423e412f88de1b8a02bc057025d1bde23383668db70d2436d46ad8d5a0d9211ac363023108ce11a832b046506d60a580f703690a9e04082a689130d3c244451187460d8c06582f087b70d340c0c38b076d05ee0c0838102f50f6627f82c10a2101561ed83d900a91bd61b683750de71a5434281a68de3111c1d546ef857e17f2376c3d708f51bae22384908cff0b2433f46e9867e0b7a373c21904591b960658182838b05140e281ae8dc702dc16e46e181720b7236fc137085d1a6e0c8813d0d35103e0dd83c9881e0f2236ec393085d1226075833485bf07cc16f4425871a1222210c26b084a123a1fac3f508411a86190829c838f071c35046db81760b9236cc13f03611a8607986a0821f00ec1a780eb0252043a054c16901511b5e05d834905cd1b561a683b68da703bc0d746d185720eda0f3c1e703ed11560e3812686530bbc179832906c6115436880cc84b7021412d46d181660b9206bc0d701991aae21a829c87970f2c1d4841f883e11ea33fc3e3091d12360c28162825b0d14096412781e606ba012c02507ea049a17dc2fb08d30cfc23444898176058a242c48f086a07ea096c38905c504ae096812b006d12060fa826908ff10ac2254477827210ba11dc41d047511d6127813184360a72097c131025e00da239c427086d11b612a82a488d307cc0fa445f81d206aa227c3c5078d111614483a883f708640fd443b876210ea13ac2cb04e902fe00880be87970e7c33f42e9837e0f2a16dc2cb05d10a7e1d8829e822f0d5c08b41fb87661aaa0fac2c905b5017e00581f4802b005402f405d802a017202ac00900a9006600c81fa877f0ec41df42eb85960baa212c48908491106244844487af12341eb441f891a113a000c45f0001104e22f84128823117c20f43fd88220ff21f5c41107d510ae220842a8837110420d445b88d2116a233c46908cd111e240847e87f312041fc44278902109a21fc481088d103e21f840e87eb10fc1fa43c5890a0f121bbc47706ed117623a837688b311cc1bb43d788da0dda193c45d064d0f4e22c8326804b0f5c01243c787a60092000c3c700010f261e480008d7307cc19f822d0072044405b82de8d5f0ec435c41a7876a069a0d5c3b5035506a61da81a887870ec41e142a387660a8a14ec3b305390a861d982a085bb0b2416e42df85920b7a0f5c02103d5115616884548d330d74357468781aa1a62066c01f0199033e00f80ce840700841014201804208020ffc02103fd0b56159868683db0b540f640418036010217ac2d305e90166007805885cb0b4417242f385a60bca178c2d305e10bbe16982ee817b004405e40c180220302061c011018507de00981f685cf0b4417343c5878a0002367c341017204121f3c46907cd0a7e12982bf053d1076234841c890f0afc1dd4449801e004434643fb82ba112423483fa88df11a422442e986b20ba21f1c48908de0dda1eec0ab07c60f721ecc48707b111e623c85e3057a17ea23cc2bf0582175a238c5d9058617ca1ffc48107fd10be240847106ed0fde24483f687c711e41f14275873e09d421782e88d9b07bc13441eb84aa07ac0ff46cb80fe1a4a205c40b082210f235bc3b5037e1ada216c481085910ee1a982bf073610ea364c4110815114e234845287e30ed40df83f08d8f0d9c08d81188cff07e4174425b84b606d433f814b029a1ad20b4c3e502d2009212dc33301ee03e412d46c580fe1afa030c061006d1b0e1a983ba88b7116c193421f870a052c0a6821f05591b0611f83688d7f03cc0e381b28d7b01fc14846bb869e00ec0874433891a10ca1e0c3b107811ae61ae83c08d6f0e741df4293830a046c0ef4291828a074c0d84033852200cc1494283874a01a40c1427f85060dfc13f43bd86be0ec41ce81c307791a061d8839906b20ef222ac0d701aa0b9221dc68107750f461e88455064d0f361e6843a886b122421a46b58442087e10f80068d670eec124c24908691ac612a82c505591abe1cd82c30775106623484188d5b122c23046ab849e0ac414e46a986a61a561d883bc87e70b441a4869482ff0e94034817e879f0f3c1f944518902114208bc0e5023a045a353c4910775115e22b8326885f114c234842e8d4b0c9c21c846908b50fc609d81a687c309541d282c500d20a121ddc3b107750f5623483f082d3117c1ea41618022035405980c080a705841be8168809b01bc0268053015a0f6424383e08d47095415346a1827e06ba34fc13d02fd0c4e1d183128d3b0e041c2827c817f02cc05f80bd0d370e340b24699816602fa34bc02103d207fa34ac0ef066909ee068818e84f309ec13c8386882b121420a408983921a4a043c0870112001a1e5c3b102760e740d58685077909261e5848e848b0914017824884b30964156469381de06ca348c18503bd1a3e1a6810e8d1b04fc0b342e385a20b8a345c1b103660df419683b68d1301a40504687869608741db837b05551a1624784038912100a341c213062d1a06193848f08af122422b448b891a122a33fc2ab070a06d212dc2ab04b3096412d800686270b4c1b180cb05e90c4618880350625) (ReplayFast.packedGroup 6 0x153c2a580068d671c042de41678022003c0b3448580ba0372187c2170bb10b4624283be851f106423782c9067e0d3c35c42798d6607ea01fc16b05a2174c2b483430c0a152c2a7858103ae0d6c309828f0a220174108830f01ba00fc0a38279058d0d6e12783b304320b2c1c9870d06b6178a212c42502ca058c3068051016e11fe0f9833f08fe0b7a3a0c2490e7f0b0423a46a1885e10d4350473987621ce239ec57d05fe15e239dc35f0d291a5e0eb8696826309240984261880a098239cc0d506ee10bc36482618922098239bc681087a123a06ac32301a91cd60ea848e8e67163c2cc82c10b1109fe16085b084af0a0413f825704011c9604282d48e0316d42d881ff0b751b7e2c286df0b3511b6040846c8ddb08d406b40e181c21c9236ec2f705fa144430346d98b0a16e42cd86f9026e0b241cb87008d9b0e542b1c6ed08890d2612783488abb004c00882e6875f15740d7856286df109c22383af075a0bdc1b786cd05c50246084809100a51b1e2d782b10b6d082e22382e082ef0b2c1ad821b08b505a616586dc81a711141b08268815701fc36c4015808e0e5c17083ab075a005410580d3051a05dc055801702d1050e0eb86c6828305040a1473185ee1102156c0b705bd032606482ac86c30bdc0f782e285eb0d8422d42eb8752097c244402185ee144200fc01f00420bd20afc397026e057a005c35105fa0e4c17540098012002c13741e985fa0e4c1d540a380a200e4049406183ae07a201fc0a3014200fc030472f849a1bb417046e785621b9a0a4c149000d1cb60a382828e57122413283ae8e5307cc2444727856208b2392c0cb02f90fae17f83ea81c3144407083128d070d2c1ee4445872a1112226c2e505ce037c02e83130d050fae19e82dd089a10fc1f58465020a0c7c1b3441d83e610742444723867a02e417f83f305ba0dc41fd471183e6122423fc47f04dd110611f836488370d5417f833903e608fc244844106c908b619c824f043207cc0e8848900ee112c20d842b045a09bc01c80510131102e20582ec86930d2417646a586720bfc38886f8887b0b2c1c981d4869f038c22d4349876a10dc21e842f0d920c8c0d542ed85620cd20fbc2b104321a92086c0eb03ee0d3c07582d1071a02ec08641f785a20d241c682ed03ed1c86008800d021107de1c68413042607da36fc3970dbd1a9635283348df70d0c22d46e586aa1b0220fc0c7083d0cd6127833487e70ce437d433584320a82197c33905fe0cbc24441d185620742197c44106cd0bb60f2833483a30ce417f824f03e608640fa87070541049e0e8812685c30e5414483ac846b00840fe800683db032c11a41e987461b920a5c3850702052c17081ed05da07a41f941ed81ae0cbc0f64317862e0b9238fc0dd006a084c05e82e48e3b01fc0d9471b80fe06c220fc39306a20bf4175841f07551c0623e81d58766093c1f140dd85ce037405e41b781e607540db46ab890e094c15f86ab091d04be17f83390dee10c408d8493025e042a070c0e104220c6235ac46f08ce0b7407e83668d2f032c1d1851102fa0bdc0c283aa855b0d8c08c870105e107ae2888313042207ac34b82aa82870e140a186b505591c4e17f87038de210c237bc353067210c417f86f68d8f0d8c28880cb05ee1b1a035c31300d6144237cc2ff0d0d1bd638983668dc70d0417f86870dc61b82375c2ff0db7070c34386eb08611b5e09c81b90e051a1e0c3839707550fc61be86d280bf081c02f404f873a0fc200ac04f0029096612c85b684730d7411c40d586361bd2026c009009902fe06a80be845f04ec117439f83220e7a1a3c3470db501d6070807489130ce437c42db87320b6a066c0d501990e361c686d687f3004434343f1837e0fe41f8422f81ce06fc0d3410d891208bc08646db85721b6a34fc2b7044111b610e82b505510f1e23685e9066e0e241e3446d867217b2205c40b03510f1e1db85ed06760ae42e242f3827a06442124215842a0a5206cc0d9017908261048049078d06be1d082f280bf06bc02f43dd857206021cfc13d02c50a3e2c085ad0626184a110c3450db50836369834d06fa0eda093c145024d08160c8869e83ff0e7c144822080ab0b14236404b80960152089c36306690426084832d022506be0d7828e80eb01d40c9406b842207fa02ec1e3041a07da00cc2050031005603683dd00290156035805500b902ce06a80b281b7038406d82e48e33011c054405d8096017238bc011001a0442388c71106cd083e03a820f05291ab619c86ac864b0c941504481867e07cc240447188f211c236dc389076d10c61a983910d29104e1c686da84b30afc2da41af882610c2059c0b30179052e1c0837d05c6078c19440f7829603dc0d740d785ea035c17740dd85ce037417140a7803a006c053421f8116087c0458259036d087e1c2821e84b30ccc07b80f904b10f2e10e82a484430d5416582fd0795087e1568221043d121e1cd84868e2b0bfc1d4449782ae0b721fcc6c9092e1a52130c695063e069a0afc3f9088e10bc0af826107591c4e1d58711888e1192387c0b908b211bc16e470d88b61162385c47d07551c260f381f703c609f2383c46f08711076116841b0895054e0a983d6847307e434c82c30926107411c417580b605d2382c13d070d1c0e07381a68e030bdc37fc11b06cd)) (q (ReplayFast.packedGroup 6 0x93c01e8391076205f415782b902ca047c30482c90a7e14f42e78595004a086409c856507ae11641a6828f088607fe1af826b0af905960be82b9055e051c083824f027a0e2c0c8816502c6173c02880b7023e11fc304411f828e041c0e6811e82fb051c083824f007a0e441d882210c1214fc29e82c902fa165409c81d507ae123c22180250aca0d34135857d038207fa135c10f025203ac2e7810b04770cfc1564025837200920ffc3b1059204e421784050dae1a54135856506be08ec2e7417d84421824127813d0d060e2c0c8817d0b9e059422581f305620144215826e828f07340a3417d8442182409e8683071606040c885cf066e0ab40b14147856e00f41c8814706a605f4110828d0272090417581c103fe04841dd82bb050e092c153428785fe0b241c883b107c60f5c23e84430752111439482870e02171a0ffc2b70af2020435185f50bb607ac0ff860685d704e41108353076210c4249848f0242119c2e5833b05be176c10b823f08ae0d9407486dd0e790b7e2e585db048a0a4e11f863c851b0adc11085910482161c20d8588828f0adc0be85950272088430482c9007a0e441d882410b9e07cc19f8689028e17da135c2c9076210bc1eb849108861a54340846906be183c17b85110af9090604082d48477043c2be417d856e08841ed813d071606040c8832b02c602041fc82ab06fe09d20a3c24d05120f5c221842308f60b7c136815b05c100860d3803d023e0d4c1278221055e0ae40ca83910762161c27b84f9027207e43a48147030a05f4248844702d200841d5417d87760b042e1414787120d140ef8129089a0364059814702fa0a0c1d1874283f304e41278391076210c4248848f088e10bc21a828d06420b341678627054202b403c807b0795069e01e811f06a6088415782b9072204f40c8869b00a2069c0fb8279058205fc2eb403f86ea068401f41f782fe171a0d3c24f05121084243418d867a0cec2ab411f849e00f411082af05720e441d885cf0432047c2ca8139031a069c18d83b9085e10dc14e41a784f2068e16085de831b0d24168807705760afc05080690bed047e11082af049e04f40c8869b02fe01442fb8289057e09ac239829c820f073401e86010722041c2c78139023e17f40908431038215dc0c6855f069a03ac094810b03be02dc0c283f2831b06e405c872305260faa090c2ff05920e441d88493092211bc22382eb085d047e083803d0c020d4c1c882210572172419d811f038215dc09081df030a06341d5848308ce06761b2823f0bb1063617b82fd0a2217fa090c345071218041a981dd0252113406c80b3028e05f40bf83a308e207e208fc60104420ae42e4833b020e163c01e835307220ec421884930922123c233844708060a3436b855f023e0dcc090857701d20c3c22d412183da1c7c2ff411f8862123c20186d70abe124c233849102720d4c297852d07220ec41f181690bfe07b42bb818d0c5e047c09086910e060c240548626831b0cec08d836706d2189c1858309048202a2083c03d0c021a0c2e4833b027a06440ef811b020e124c23386e50bb1041e1a98391077605fc238409587220ec416482ff0e1d01161d882cb06b21c3201fc1a303ed009609c80e707220ec41648341017211641bb846f07ce0ff436486e10d9e041c0ae81a7060e0c14022818d0382009201ec1cd0c2e00f415b80810d12088416a80950bf618342e98051049a0a2439481f3089610ac136403d839a1af42e08617076a1814127819d0b3204e401e80330bf60a241ca81150c1a0e241a28221007e0abc15c85810ba603a41ab821906761c3431c863f03360bb430f8437011a0dbc0ac861c822b0e542b1403d8c0a06742cc81cd0d7a170430b83b500d2109415782b90ba60cec051860d007e16040748357007a01dc17681f7087210dc1b68467088e0a3430b83570ba60cec2a4854d0bc6091411f86e50c520d9408f83090e3100f610c809f014200f415d81fb0bc610e411f823a81470cec10c824f03a21c4420e8077014500fe35e85c10c0a06742cc8139039a185c01f80e70ad207b4094861303be0e4c17e843d030a1c2a01fc6bd0b82185c15c85d3067618140ce8599027200fc03b808f081606e42b480eb02521a3a01fc345071204542e98605039a00fc1ad81ed0c25109630b82210c1a109439385d2884b073435e85c10c2e0884306833905fe0b2403483a5076a1d1c1a583b706f60df40bf8185041e0aec2f1835504360c9c1e983cd087e111c3958474833b093c0e686bd0b82185c1da8683027a06441c585d302fe05940b181df05620cec21280330bf6014405b811b0ad20a241ca826b01ce10a4211842b07ce10cc08282ed0336067431f845c865f0d5c15b82210c1a1a0c35c85d30ad207cc08e832e84eb04f40c8817c83f318042ff85d90be607e417e824d051209d22b1c2c905fe158a3a6c48f08061b5a17ac21b05e91d2e21b82ec816302c41e5c00107c90ad615a83ca804300842e647498b5e07042b7428d851a06341d64689858a0204344474781d2039c2c0810f0ad11d160428290841f0a0410782848e3f0bf40f4829306cd07b6075812903d90c5e19c845a817b02f438f83168e87171c2e785c303fe1732380c3a504aa01a416282808293051c0a446a381021a8a35cc2b707b51a8e16286a28a9f) (ReplayFast.packedGroup 6 0x50634f85a6824b008401e85a9056e0354351820f0b45035617f8339072200840908125026a160c05ac38b091900f634f803c815f061c0df813b07220ed413080d502bd00f601e8187001606fc1208141015e124c248846f088e02d409281e90c0d050615b800b027606fc01e8241030e0e441da80d108620494381849105ee0ffc223817305c20eb416f80c50bea10bc0d7825f04ba017433c40d1830e04ec1c883b50c120b24351872f0bed00f634f800b037e04ec01e8054816b18242e782fb0c1d021e1c581bf02760e4415b86b9076e018c19580e7010d02be21886810c1d01562ca80550b2100f600581bf027600f435c8062807b0e2c00581bf02760e441da80e7056e0edc19580870496095401e837707c61b2424781ab01a21ada043c1bf02760a9415582bb00ee063c1df40638aca158402ac12108610146127824d0be500f601982c90c7e0a242fa401980660e442c6858f0ad6069415f835f09220f0a005c0210b82006401e800b00a21aca005c5c1007a16ec010859b003216dc2de8073001610dc05f40518b760d642cd80550b5e16f417e833b001611941b2823f0b61002e17e839708a2111c005816f075500f62d8803d0b6e170416085bd028e01cc3a0403d8042166c2e08019007a16d42de8051058616c2028c24d028e12442168447015d00f6010859b0b8200640e1856d06c60b4c27384eb0742018c12a8055058a16c40fe805d0b5e0d742de841b0b720e241a28171070e0b8c173846505ee02d42238687010e05042c240198b820ec4010859b072e13a427285bd08620d4c2498491091e114c2338447007a09c402885bb05960bf40f4800b05b60ea40c5818902da04840ea842f0b7216dc1288221056616bc19d836706ca08fc104841500310146218848f086a01442db8073017f1cfc2d840738b6e008415786c706960f7411086d880a30ec42188491007a124c233846f06a601ca01ec4470042166c1cb80330b6a093414482e1034a111431f818502da04d417b82ff0dbe19bc2dc838b068a104c172803d00a202fa039c2d30042095402a82c5074216bc39485b907120d141c3817106521a741428073042905c62d7833b00ba16c439882e2815b000405640af872e0a24170817104ed02b61f28023815a008c057420f8d32167a064c0f10191018e1d082c504aa0a1413e82ef00c60852103c325035507de35b810709220c6c21741a7876a039c0d34055843a0acc02a41a7842e1bea0d2c24d051218fc217418f8d0a06aa0bfc0c70015051e1c886c2823f0a7c1248486820f0ecc1dd84910d42123a070c2ff06720b242228107090604e423784670e5212241b2858703de08f41a5821d01c1041e12686cc81c30acc11840d387ae108c23d80d281a301dc15d82a8807b0a241268427088e00f4136403f83820d7c07486f2807b0d8422240218042038401f80d1007a0abc15c80a3020d00f635e80d1007e0a5c01080e1007a1b1c11685ae807b034401f8297007a0e4401080e106a61a0c1a58585076e0de41bd837d024a10c41dd81bd0576047c12c412585fe0ce41c8814681a31af401f803d01c20d4c1c8802101a20ae4083827f04f10346010822101a100fe01e802101c200fc09286bd0b6e0adc0a8417d823a1bda0a8c5b702a216bc20d85b082a30bfc19c835307221a0c1a58585076e0dec15a82bb0776051e2498491024211bc22382dd02a20eaa01fc02104420adc01f41258bfa1d142dc411f82fe01a410741078d7a16ba070c0210d7a16f2068c6bd0b710256110860880e3054416e403f8d7a16da010c03d07220ec40b58147020e093c08f835300420b2419c82ff031e070401f8139024210bc0ea8095034a0eec232847d05820d9c1b283a90756012414580d1024a0fd4121403f82d600f40a38107023e00840c782ff06720b241a9824f07220ec401f8121085e07540d283bb08ca11f4160836706ca0ea41d5804900e20a2c0be827a807f00f40b58147020e047c010818f037a0bfc19c8353076204d401f81a701c20ae42c340e1838206f417f833905ae0b241a983b1026a06840d385870ad60d2c1db837901c2164c0fb83d108c211ec38f41f7843616220d3c3910d060e2c0c8848d090e07da0c7c2ff072210c438986f70d5a124c248848f02420344024846f088e10d409c84890e520ea4103807104ca063c39f817d880210441214021807a047c1a98147020e0e4413582b9050e00f414681c1037a051c083811f04d60ae41c8817d034e04e41a98389068a008419d827905820a3c2b885dd03da032c189805d08f21cb406e41a58432093c386842f03490a3e10c824f07220ec40228169034b06943a5428d839a09ac157803d07620e440a38107049e047c0be81a7027210c4248842f0642123c21a829d05760a8403b83530d56109c00480a103f201a4291426b807a0e440a38107023e05f40d38353049e088413582878b9609e416085da84d7088409c835307220d2c1db837906fa09ac0de81c10af21b74087856101ce06e419e80e1062219dc31d83b10e1a10bc14c86a684d704e41c883b108621ce4248848f037210bc2018561064600ec0d58077012d069e1a9859104420ae42c3873304f105f601e811f06a6051c083813d0d0606440be81cd034d05f62e582b104321aac2fa8165839a05fa08fc147020e))) (q (q (ReplayFast.packedGroup 6 0x123c2e5843505621cfc2ed4025804a1822018c00b037a1a0c03a82b9071201540ed81b900c600ec35d809701360424076807d00b200c4060406f801606f401086010aee0d4c2188121092617f4229846704420e241a2817f057217fc2e483a10676045417b819c80b7005c00581bd0b8216f42db80730862123c21a80be802f005c00581bd00b604ec04282b70d3e0d3435c83b706f6073c04082ab0666020c037812f086201542fa8491030e082a041c61701a2165200bc00b037a073c040805b0276021434f82d5002e020c0c6806f06a610c409084930af2172c2ed8467023a1b02037c3b50b0217ec197860d06ae038200bc2b702760ed41cb86170afa01bc04a8017049619fa042c2b70d45020e2ac85610836155a037c6170aca1a7c0438595037202ba02dc2970b8216f415b869f02a216e200cc2ff0d69002e00c8021001616942d6805b004200642d68391001616942d48353077609e406a859d068e169a005c0210032002c26c84d7007b0adc12d4019803200f42cc813700de002c01083f1069a0edc15786170d2601dc369814d01de03dc041808500ea023c2a786050ba6028c34781110766093c176860d025210dc0a581690c2501be00c8569007a166409b818700160e5c010806f06fa0e041c1814d0c2e0cf403a80ab0b020d5c08e80f303660cb420f86a50dea184c30682f7022903ce03f800a8157002c03a85d30c2e03dc07986bf00ee020c042854f0c0a0ecc12782ed03a210dc3068169068a037430981e5022501d61a586d080df1c6c005405d886a093c150832103a9011602e83ae803301bc127803d001603dc1cb802100ea0abc15c80ab00fe1a4c0d981b101c60cc407c81350702053400c81c3097215bc2be855504320d0c1a986ab008a15d4376857a8033002c07b839700fe06cc071833101f206c409a8381029a00640c3837d065a1a4c12783b100421cdc08380dd00ba035c30785cd017a0d4c19d821901b618d43864107801603dc1cb807f0366038c19880f9036204d41c0814d0032061c127810d06be005c083849105760ffc0ba80a0821b15bc2be80a30af10066127829707620e5c01084c90b2a161c2b5833b0432070c02280190dda164a055c08d001501d6005807f0d1501be01e800b072e00840378075056e163c3008187011a15dc00b86eb0db6107c24885fd05ee17fc2238389068a045417083a10be50236079871c80eb08343458221010a17f42c786010dc6157a037c7250572163c300820d0442157c37185fc8087005c1648734807b02ac005401783861cea005c00b0042005c2d6400b802e01d42fd82890066002c1da813b072e00f41c4834502be093c11082af01a618e42a685490572174c0b6819b0c3e0bb4047808d086e18ac30d861d084e0dbc037804304d206240f880a881a70a240694075802e185c0af800b027604342cc818700ea184c21e847d03d101d600b810d0b32061c01e82210572174c157861702be0d141c4800b02760e5c01083a1022a0bdc186868702e211f421a83f703aa07ec0ae8633057602dc03a870905cd04360af8017007a088415c85d30432185c19d82af049e0d141c4800b02760e5c1da8021021a184c16582fd087a0d44231870d06ce038c073811b0dfa15a2086c5d30a9a152409d83a1022a0bdc0b8810d06460b34167840b00f201ec1e283df00461892086c33b03aa05bc231831f01d2039c1b385810ad2046c1b1810c82e3093c09d83b502e210bc0b78437033e0cd20b8c33b02760c6c0b6819b05da10e42f18467088105b616782cd0a9a15240b6834882df086419d824f076a10bc1e983550bc5057e01e80170d3e181208ac2e300ba0ca2056c24f02760ed41cb82c907ae110c0ea847d015900f600b860d007a093c005813b076a0e5c16483d70886075423e8017015b185c39485d30d061be42cc403d802e185c302800b0276005c1da82b70c1a1a8c2fd824d0229005e01080170b520d4c01e85a5072202b42d382210572167402d8278815b008400b85a9007a169406a814700b70b042cf40398b4e123c1108435055e1cfc2cf401782de0884157800b037e057c218848f09220ffc2138353007a0e4415c80ad007205c42018435037e04ec12781d5020e081c03c807b00120b341678627057601dc01180a107be016c1e2801702f105c60df843109260d4c1da85c90aee0cec07482450bb2085c11f863d08b500e600581bf02be10c42478403086a12442138493083204ec01e8391031e00e412781d50e7e081c03c807b00121ce416682cf0a0a07e420740398676157c2ec812901d6085c11f868f007208aa056c16f04420ae4157800b037e057c218848f0922109c2498353027600f41c880e705d210d41a98245031e05c412781d50e7e01e403d8009059a0b3c3138505015905c62ec829302e1063e2e1873f0b9105c60d385d882df002c09d815f037e10c4090848f06a600f41c8853b0a6e17f40ea8323059a0b3c174816d80f201ec00083e50046189a0afc00b072200f4300824f02760ed40af8221055e068c0fb415f80160e4401e86010c1200942b2834d049e04ec1da82c907ae110c0ea848f037e07fc34a4025849e04ec1da839105920f5c221842f082e101429f853d0682009411785950d06173c0f986e902061b9a092c74d086100f6010803d024a) (ReplayFast.packedGroup 6 0x25c30a861906a6024424a8409009a16fc03985670dae06e411781bd038206a42d5857f00ee01241dd82bb014201a42f086990bf101ce30c8615092a01342df807305960db430886a9038206fc04a857e80e7025c30a861906a6024424a8409009a16fc1da80930ba2043c1a380750afe182c1bd81c1067202340d5832705760a6c0394093812e185430c8353009a16fc1da833b01260c9a04bc6190122112c02685bf076a038c19180e901ce15fc2b38129069a043c08585ef0ba202dc374860b0d3e180c127845d07320e743088095808a16aa048c04d0b7e02540cb8090812b186404880970ace01342df81a1012a04e42cb838b027616ac09a83e9038215fc0c88163016e041408d8078812f025402685bf0272165c1c5813b0b561854225861903820e7c179857f016e182c02282dd05f2184204ac61506720cec30583470ba1024604886188127085c2f0409186e2185424a86a880cf043c2b3404d8c3201fc026813f039206c2026c07f052216ac2cb81370d7e15fc0268611018e0e74033809107fe05cc0e481850b2e01fc35f857f052216ac30880c7036a033c03380650cda055c32b80d903bd024603f86bf0afe0a442d5804d0c22031c03380650ace0fbc08b8614809b0724048807f052206d435f85470a8606c40d98381029a04fc19880f90b2e1bb42fc85e10586013401e82c6812301fc14886bf00ca151c2a181c9036204fc003c1b5036206cc1be8381029a0cb419880f901ba035c0f18006809b053c03380650ace182c061804c811b1abc2f04021891610cc12982bf0042121a033c61900ce15fc0e186bd0b55019e0de808c80cb07243654049873a16ac1cc861106261444108836301960e6c2fc85470a8601240e5811903ba04ac032817a809318541ce85ab039a0cc41ce85ab073218441cd85f9071e151c2a180490afe0c4c06580f101ea07f411a814900ce060a024c39d0b560e64308833d06a6039c1c7836b06da070408e8049018a045c1f683d5079e115c249846b07820da411b85e080930cf413a82f10b2e0bdc36b804906cd023e110860b0c2a0d4c1d882c90d2a124c248846f085e04d409c813b0b2e16ac1c580310322174411d8162810f17bc12685f9049e1a8c3014083801617c203ec5b30012168203dc37d0d2d01e60e781de80e70ad4301406f81d20bd2031c09d0125017e12781f3056209ba02ec2c10bc1016e17c867c80b3073410240578322059202ac3910de2051a028c1fb0e0e1ba2026c0b90cd101262338406808f086422d4045839607b2021c1c90e3500ee1a086e080730d0437080b907f500ce03b809280630d2c0c04025868a1572011c03b021100660f782f70259005e1a98364801306fc01184310922111c1a98025072e00641c48345044201d400082af0b8a086435585e5002e156c28a855d072e05ac018858b030e1a1c0f482f7001217aa00bc0170ba900660df802308621244223849308de00941cb813b076a006400585e905921c4c2448715085e062c0f0825300bd00660118223003100c620980bb071a0bdc10983ab030a014c02b8048804b009400085e6804b090434f8023003306fc218848f0806124c1a983b5000217a41e38025003208ba012c431092611bc1a985e90b8a0f1c2ad82c90d5a12241a68225069e04ba00bc35d002e00c401284928063005c1608130804b0dcc0d34023800217b2010c31d0545005e1ae82c1078500561a8871e8017000401080150b4a002c0de85a90b5a10c400b8038802b008400080150b59005e000800b037a035421840158042000400581bd0b5210c406a814080130e8408a40018016072400b8397001606f4004803300a2016c1da813b000215242a68605015a17ec306828904420e241a282af0572034c0ec81db0ba60b3416786370c5618c41a4818b008e01e403d80b08003016c09d83b5002e00240288397001606f439c80250062010c11082af03b2076c0fb82bf0bee148c29085c70862073c1a484910aea01e403d842f059a0b3c00083e5081a008c00a4043872e002c0de81cf008610c409085f50b961bbc1684031827600c2012c13b076a01441cb800b037a18042f984310242124424785fd084e111c217840304420e241a2844505c20c8c0d582af03b2061c0264009802e0e5c00581bd00b60ed409d80090a92153430b8605015a093c3068221057207640ed85d304320cec1a4807900f6073c2c080e906ae1c3416682cf00020f9420680230c4a00563108623023a061c0dd4009802e016c09d83b5072e002c0de81cf00de093c39c8031004a03ec0228221055e07640ed81f70582177c2188491091e109c1ff8447085e017400482cd059e01e403d804900aa061c31680150c4501560dd84cb0791012605d8090808b002c0de813b072e0154021c57d00861822012c397001606f409d824f0e721cdc1da8271004200941108389068a0abc0ec81f70582177c218818d0922123c213842f00ba002416682cf00f201ec02482f7009a0b9417181b9019a0112024c00b037a10c424884470926119c1a983970e060ea41b2836700b2062c0c4828b009212a4227404d85ee0b8c0f7826f04d201341d3862280b3002c0de84310922111c249846706a60e5c38183a906ce062c0c4828b023a048c25d844e804b002c0de813b00c6009402ac4310242)) (q (ReplayFast.packedGroup 6 0xe2c16983a30e09007601780350265006e0e4868a802f0ecc0234007827e010a000c001000d004e000821e8023000401e400f8002096a006c00b00f900261c88712800704a403c40018a96008c0198025002600040148027001a0044015800302d6064c0048133001e154425584cd023a061c33886590206190a007c013001e005c08e86eb0935005e015802902d6064c006801109a212b405c81870cbe0404320400f804e0004015813300260ef42488447005205ac0c981c307221bdc26884ad030e0162004c0030012004c0e18033069a1c8438b811b01de013437b80368007003c001834d00a1000e001800f005600b40128319072200cc009835f0002009c0998017003a1af400d401d801a004419c82ff0cba1bd4322867502ae00e2001c00f0006005e35e84dc8007046c390800f00260d7c08e801d093a0b2419c82ff038a0a4407180770006022c25284a7023e008421d8219055e118400b400f805600b40128319072200cc009800f00220134025811b023a1c8400e849f09360bfc0e0805b0e06055c0ac864e809b0e440128013001e00342a884ef09a20b240e081390e76123c201845f0a3201dc0ea8099056e14ca025c025006614e4015802d004a0c641c8801306be003c19c82ff0dee0d9c37a81c108ca130c21f804d05b900ce009835f001e004402e804f0096014c0c280330722017c26e801b093a0ce417f811d0de9017e00981c3001213bc24f817d006d00ce007804b009e0174009835f001a12bc26f84f101ca00cc174405b827200fa02cc01100b2196416c83aa8027016c009405d801e004439081dd00a5016e1c58001001e0044027868d096612d400484c08027000425f8001096e00042588001004a12f419c8353001e0034008802b005a016c24c81090236130418c801307220bfc37a804d82ae013202dc001004a12f405c80138002009425e833905920ec40078011002600ac01684c106320e4417f83f305ba193c335844304c6054a028c0ef0e2d012e1c58448803b00942554017801a004c25084ad046608f400b400586a60d9a000c00100960074250800f001a0ae404d40018096000401285530016145a000c05b000a144c264854b07220d04012800f001a0044015802d00a6000418c818506a60bfc1f986f501fa03fc3244001809e000426e400580b60174028800509a90176005805b89f61a0c26980b90d06134c02d81b909e201d41be845480b7146c014800f0022004c01686630c9a099c14a8664809701040254059801a004400986610c8e03fc339404b8096152c28d84d5001213840e384c500a3009428b801d09461b8c28c404b80a2001602784c5003a128c09384e10372009428b80b9005600a4013802d000a05ac007800d0022199c326804b00c6194a028c02b0052009c0168005004a152c02c804f00b60074093806103f60f3424a81470aa200ac0148027005a00140fd8437084e10e4237824f0a960e441d882c903e60cfc02882fb03ea017c21782f702aa0172030c0250022004c2638531094e138c0f980b90372198a02ec511099d016e012855309a614d402880b9003a12ba02cc2b7001e003404d40578916121a01cc103093500de01284ec8037009426d400580ae006c01b805b07b2006c01b800500ba01a4008801307c20804030837d00b200e202ec05b00ae006c01b84ff0586143a02dc0570036147401b40598a220cac173831880af015c15d8295074a01a41408257070a018202bc01b006e015c02d805909fa0b0c2794059803600dc02b805b00b2152c15d82c308da140a02dc4f505760164236851e80af006c01b802500ad016602d82bf00b1016e29582c10a01015e00d803700ae017429281f30a4e149428082230026091c18a8529047e016a02ec01b006e015c2a580050406088c006801305860934284850703e6142c123831505f219f4325867b044e09cc2404059857a143202bc00500d500961c48024809f0e2c09e8166803b03ac1a687168037006c00e82bb03ae0292026c15b0ca1012604180228083002c011400380fe074c0a28069036e009c0018041013d00e604086b08047008c30180390482174201cc0390046180c15b804d0b7e186430a81bf038216ac2bf8081010a17e42f081eb042e08fc11c8610807301342df80230c060adc2f780870c32023c1cd86a30bf1008e30a86190bde01241e680230ba201740fd4023804618641a9804d0b7e0ed403a86830712165c30581b905920ce42b3810f0afe015c04683c1092601bc2f04023809a16fc01180e901ce019c2bf4023809a16fc30c835300e617e42a28541009e16ac1d281cd00d201642cb813900ea0df41c481650506182c0c281dd007205840118566807303ec05980b90072196c32a865306060c04091806d0151023602e861880e701cc2b38619057e0e6c1298049079a01342df85ef03f6174415c810f011e07042bf40738c2a01342df80e70c320d4c24384910736094c02685bf076a01cc19082190ba21a0c23b859680e718641a98487092601342df83b50d5601cc15782210c1501ce164831680af01342df81c10c31012630c8615092a01242cb86830ba2015c354836d0125015e02485970d0617441c586150c320d4c24a844b009a16fc0df85ab027a06440b180570bde02dc2fc86e9090e182c34f86028093) (q (ReplayFast.packedGroup 4 0x156c011800d07220734004848b0d52051c0cc81c1057615cc00d8003008a020401384828013065400a800d004606e42ad85ed0be20f1c221847b000615cc0e084310926002c2f4800905fe125a005c3530d3e0d1c1c485e70b8a086400540158be217b41a9814f078e00640de81bf038216842b98023072200a4221846108f6000c00a855b0bd6007c1d1807b02860c4c06485e900ea0cb424240298916051c15d801b010200862f382c10ba9006e0508069003500662f88139032a008c0068391024a00fc130855b0ae6111c001400b8baa1b541a382af00321712001c00b008a000c2f685eb030a07a2009c1c90025006611f8018803f0bfc01d40138116029c009401b8bca1a642ea400f801e008c00580490bca0b0c2ea400f8056006c011802b00920e441d8800f0016088403b85e7003e17941e385e904a6051c164802905fe008424881ad00aa02d4221842f00e2162a015c2210046002c0068049003e0f1c2f481cd00530bfc1a9814700aa124c0c284670dfe077a006c023001a0122013c3b1004d000603281c90001007e02085ec80030e241a280f700fe0a44000801f0179009e02083c70bce17540bb85ea803f036c0ef80d901be0b92000c1b1036600041c08331003d000635f86930001006619d8467083208a400c8364804b) (ReplayFast.packedGroup 3 0x8217c400185b300fe0004044855a8003002c0028573000e000c2d986bd0b42070c1af839d0786124c00080090bd1001e00180070b65002e15d80210006004c2d94009800a15cc072846f0046000c2d985150022179c1e382c9002e171415c80310b16007c2f6400580061b142d94003832a0034001858b027a06440b281cd03be046c00485e50bda0f1c28a85f1001e0d4c00282b708c2015c2f340098006162c0c8813d02ca07340ef85ed0a2a0bdc004802305fa0bfc00785eb0bd20ae4288812d004a00740f340098006162c2f682f30bd20bfc01140038be206542f680150372)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13312 : (runProg 5 (evenMask 217) (s13312,get4 s13312 0) p13312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h15 h48 h58 h62 h64 h78 h79 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s13312 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1814 u103 103),Z3585,(R (R (R Z5819 u48 48) u112 112) u120 120)⟩,⟨(R u79 (R u78 Z629 78) 79),Z2238,Z3861,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1090,Z2678,(R Z4518 u103 103),Z1090⟩,⟨Z1392,(R u121 Z2938 121),(R (R (R Z5297 u48 48) u112 112) u127 127),Z1392⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u117 Z1917 117),Z3694,(R Z6301 u80 80)⟩,⟨(R (R u79 Z754 79) u80 80),Z2320,Z4142,(R (R u79 Z754 79) u80 80)⟩,⟨Z1192,(R u53 Z2731 53),(R (R Z4593 u48 48) u112 112),Z1192⟩,⟨Z1458,(R u121 Z3039 121),(R (R (R Z5466 u48 48) u106 106) u112 112),Z1458⟩⟩,⟨⟨(R Z330 u103 103),Z2046,Z3763,Z6795⟩,⟨Z914,Z2415,(R Z4242 u124 124),Z914⟩,⟨(R u121 Z1270 121),(R u53 Z2760 53),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u121 Z1270 121)⟩,⟨Z1568,(R Z3235 u64 64),(R (R (R Z5571 u48 48) u112 112) u127 127),Z1568⟩⟩,⟨⟨(R u79 Z525 79),Z2140,Z3826,Z7514⟩,⟨(R u68 Z1016 68),Z2602,(R Z4382 u106 106),(R u68 Z1016 68)⟩,⟨(R Z1335 u94 94),(R u53 Z2822 53),(R (R Z5172 u48 48) u112 112),(R Z1335 u94 94)⟩,⟨(R u1 Z1668 1),Z3470,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),(R u1 Z1668 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u4 Z1836 4),Z3595,(R (R (R Z5839 u48 48) u112 112) u120 120)⟩,⟨(R u79 Z640 79),Z2245,Z3875,(R u79 Z640 79)⟩,⟨(R Z1123 u94 94),Z2683,(R Z4534 u103 103),(R Z1123 u94 94)⟩,⟨Z1403,(R u126 (R u121 Z2977 121) 126),(R (R (R Z5366 u48 48) u103 103) u112 112),Z1403⟩⟩,⟨⟨(R u68 Z165 68),Z1945,Z3712,(R Z6325 u80 80)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z2345 u125 125),(R (R Z4163 u48 48) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1210 96),(R u117 Z2737 117),(R Z4606 u120 120),(R u96 Z1210 96)⟩,⟨Z1472,(R (R Z3073 u58 58) u64 64),(R (R (R Z5490 u48 48) u112 112) u120 120),Z1472⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z2080 u103 103) u112 112) u120 120),Z3780,(R Z6846 u94 94)⟩,⟨Z956,(R u57 (R u53 Z2512 53) 57),(R (R Z4286 u48 48) u112 112),Z956⟩,⟨(R u121 Z1277 121),(R u117 Z2786 117),(R (R (R Z4669 u48 48) u112 112) u127 127),(R u121 Z1277 121)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z3325,(R (R Z5680 u48 48) u112 112),(R u96 (R u79 Z1582 79) 96)⟩⟩,⟨⟨(R u79 Z538 79),(R Z2157 u58 58),Z3830,Z7536⟩,⟨(R u53 Z1038 53),Z2634,(R (R Z4395 u48 48) u112 112),(R u53 Z1038 53)⟩,⟨(R Z1340 u94 94),(R Z2883 u64 64),(R (R (R Z5177 u48 48) u112 112) u127 127),(R Z1340 u94 94)⟩,⟨(R u65 Z1698 65),Z3533,(R (R (R Z5768 u48 48) u106 106) u112 112),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u68 Z1854 68),Z3620,(R (R (R Z5844 u48 48) u112 112) u124 124)⟩,⟨(R u78 Z696 78),(R (R (R Z2289 u106 106) u112 112) u124 124),Z3883,(R u78 Z696 78)⟩,⟨(R Z1127 u94 94),(R (R Z2713 u120 120) u124 124),(R Z4558 u106 106),(R Z1127 u94 94)⟩,⟨(R u96 Z1421 96),(R u57 Z3000 57),(R (R Z5397 u48 48) u112 112),(R u96 Z1421 96)⟩⟩,⟨⟨(R u68 Z171 68),Z1971,Z3729,Z6473⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z2353,Z4190,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1222 96),(R u117 Z2745 117),Z4626,(R u96 Z1222 96)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5535 u48 48) u103 103) u112 112),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨Z440,(R u57 Z2091 57),Z3787,(R Z7135 u94 94)⟩,⟨(R u4 Z987 4),(R u121 (R u117 Z2538 117) 121),(R Z4298 u120 120),(R u4 Z987 4)⟩,⟨Z1290,(R u53 Z2807 53),(R Z4678 u120 120),Z1290⟩,⟨Z1590,Z3341,(R (R (R Z5690 u48 48) u112 112) u124 124),Z1590⟩⟩,⟨⟨(R u4 Z566 4),Z2189,Z3837,(R Z7633 u94 94)⟩,⟨(R u117 Z1062 117),Z2661,(R Z4410 u124 124),(R u117 Z1062 117)⟩,⟨Z1347,(R u57 Z2922 57),(R (R (R Z5261 u48 48) u103 103) u112 112),Z1347⟩,⟨Z1723,Z3540,(R (R (R (R Z5773 u48 48) u106 106) u112 112) u127 127),Z1723⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u53 Z1879 53),Z3675,(R (R (R (R Z5851 u48 48) u112 112) u124 124) u127 127)⟩,⟨(R (R u78 Z703 78) u94 94),Z2297,Z4122,(R (R u78 Z703 78) u94 94)⟩,⟨Z1177,(R (R Z2718 u120 120) u124 124),(R (R Z4574 u106 106) u120 120),Z1177⟩,⟨Z1449,(R u57 Z3010 57),(R (R (R Z5402 u48 48) u112 112) u127 127),Z1449⟩⟩,⟨⟨Z228,Z1998,Z3738,(R Z6549 u94 94)⟩,⟨Z882,(R u126 (R u78 Z2394 78) 126),(R (R Z4226 u48 48) u112 112),Z882⟩,⟨(R u57 Z1242 57),(R u53 Z2754 53),(R (R Z4650 u48 48) u112 112),(R u57 Z1242 57)⟩,⟨Z1505,Z3231,(R (R Z5566 u48 48) u112 112),Z1505⟩⟩,⟨⟨(R Z490 u106 106),(R u121 Z2126 121),Z3805,Z7501⟩,⟨(R u68 Z1008 68),Z2576,(R (R Z4344 u48 48) u112 112),(R u68 Z1008 68)⟩,⟨Z1300,(R u53 Z2817 53),(R (R (R Z5141 u48 48) u103 103) u112 112),Z1300⟩,⟨(R u128 (R u96 Z1639 96) 128),Z3413,(R (R (R Z5725 u48 48) u103 103) u112 112),(R u128 (R u96 Z1639 96) 128)⟩⟩,⟨⟨Z618,Z2226,Z3854,Z7772⟩,⟨(R u117 Z1069 117),Z2667,(R (R Z4487 u48 48) u112 112),(R u117 Z1069 117)⟩,⟨Z1367,(R u121 Z2930 121),(R (R Z5292 u48 48) u112 112),Z1367⟩,⟨Z1782,Z3566,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1815,Z3591,(R (R (R Z5820 u48 48) u112 112) u124 124)⟩,⟨(R u78 Z633 78),Z2240,Z3862,(R u78 Z633 78)⟩,⟨Z1093,Z2679,(R Z4522 u103 103),Z1093⟩,⟨Z1393,(R u121 Z2943 121),(R (R Z5320 u48 48) u112 112),Z1393⟩⟩,⟨⟨(R u4 Z152 4),Z1924,Z3707,(R Z6305 u80 80)⟩,⟨(R (R u79 Z755 79) u80 80),Z2321,(R Z4150 u106 106),(R (R u79 Z755 79) u80 80)⟩,⟨Z1198,(R u53 Z2732 53),(R (R Z4595 u48 48) u112 112),Z1198⟩,⟨Z1459,(R u121 Z3040 121),(R (R Z5474 u48 48) u112 112),Z1459⟩⟩,⟨⟨(R u4 Z345 4),(R Z2052 u48 48),Z3775,Z6818⟩,⟨Z915,Z2418,Z4258,Z915⟩,⟨(R u121 Z1271 121),(R u53 Z2763 53),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u121 Z1271 121)⟩,⟨Z1571,Z3237,(R (R (R Z5656 u48 48) u103 103) u112 112),Z1571⟩⟩,⟨⟨(R u79 Z526 79),Z2145,Z3827,(R Z7523 u94 94)⟩,⟨Z1023,Z2607,Z4390,Z1023⟩,⟨(R Z1336 u94 94),(R u117 Z2845 117),(R (R Z5173 u48 48) u112 112),(R Z1336 u94 94)⟩,⟨(R u65 Z1689 65),Z3471,(R (R (R (R Z5737 u48 48) u103 103) u112 112) u127 127),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u4 Z1838 4),Z3596,(R (R (R Z5840 u48 48) u112 112) u124 124)⟩,⟨(R u79 Z641 79),Z2256,Z3880,(R u79 Z641 79)⟩,⟨(R Z1124 u94 94),Z2684,(R (R Z4538 u103 103) u120 120),(R Z1124 u94 94)⟩,⟨Z1404,(R u126 (R u121 Z2979 121) 126),(R (R (R Z5375 u48 48) u106 106) u112 112),Z1404⟩⟩,⟨⟨(R u68 Z166 68),Z1948,Z3713,(R Z6329 u80 80)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z2346 u125 125),Z4166,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1213 96),(R u117 Z2740 117),(R Z4618 u127 127),(R u96 Z1213 96)⟩,⟨Z1473,(R (R Z3074 u58 58) u64 64),(R (R (R Z5491 u48 48) u112 112) u124 124),Z1473⟩⟩,⟨⟨(R u1 Z389 1),Z2083,Z3782,Z6861⟩,⟨Z961,(R u57 (R u53 Z2518 53) 57),(R (R Z4287 u48 48) u112 112),Z961⟩,⟨(R u121 Z1279 121),(R u126 (R u117 Z2787 117) 126),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u121 Z1279 121)⟩,⟨(R u96 Z1584 96),Z3331,(R (R Z5687 u48 48) u112 112),(R u96 Z1584 96)⟩⟩,⟨⟨(R u4 Z548 4),(R Z2159 u58 58),Z3832,Z7544⟩,⟨(R u117 Z1053 117),Z2635,(R (R Z4396 u48 48) u112 112),(R u117 Z1053 117)⟩,⟨Z1341,(R u57 Z2919 57),(R (R Z5201 u48 48) u112 112),Z1341⟩,⟨(R u65 Z1700 65),Z3534,(R (R (R Z5769 u48 48) u106 106) u112 112),(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u68 Z1860 68),Z3637,(R (R (R Z5846 u48 48) u112 112) u127 127)⟩,⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3884,(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R Z1128 u94 94),(R (R Z2714 u120 120) u124 124),(R (R (R Z4562 u48 48) u106 106) u112 112),(R Z1128 u94 94)⟩,⟨(R Z1444 u124 124),(R u57 Z3001 57),(R (R Z5398 u48 48) u112 112),(R Z1444 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z1972,Z3733,(R Z6493 u94 94)⟩,⟨(R u65 Z840 65),(R u126 Z2382 126),Z4194,(R u65 Z840 65)⟩,⟨(R Z1231 u120 120),(R u117 Z2751 117),(R Z4634 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 (R u53 Z3122 53) 57),(R (R (R Z5544 u48 48) u106 106) u112 112),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R Z461 u14 14),(R u57 Z2095 57),Z3789,(R Z7205 u94 94)⟩,⟨(R u4 Z989 4),(R u121 (R u117 Z2544 117) 121),(R Z4302 u124 124),(R u4 Z989 4)⟩,⟨Z1291,(R u53 Z2808 53),(R Z4682 u124 124),Z1291⟩,⟨(R u79 Z1591 79),Z3351,(R (R (R Z5692 u48 48) u112 112) u127 127),(R u79 Z1591 79)⟩⟩,⟨⟨(R u68 Z581 68),Z2194,Z3839,Z7635⟩,⟨(R u117 Z1064 117),Z2663,(R Z4470 u103 103),(R u117 Z1064 117)⟩,⟨Z1363,(R u57 Z2926 57),(R (R (R Z5270 u48 48) u106 106) u112 112),Z1363⟩,⟨Z1729,Z3543,(R (R Z5789 u48 48) u112 112),Z1729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u53 Z1885 53),Z3677,Z6009⟩,⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z2310,Z4126,(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1182,(R u53 Z2726 53),(R (R Z4578 u106 106) u124 124),Z1182⟩,⟨Z1450,(R u57 Z3011 57),(R (R Z5424 u48 48) u112 112),Z1450⟩⟩,⟨⟨(R u78 Z274 78),Z2001,Z3739,(R Z6561 u94 94)⟩,⟨Z908,Z2401,(R (R Z4227 u48 48) u112 112),Z908⟩,⟨(R u57 Z1248 57),(R u53 Z2756 53),(R (R Z4651 u48 48) u112 112),(R u57 Z1248 57)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z3232 u64 64),(R (R Z5567 u48 48) u112 112),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩⟩,⟨⟨Z493,(R u121 Z2128 121),Z3806,(R Z7502 u94 94)⟩,⟨(R u68 Z1010 68),(R Z2581 u58 58),Z4346,(R u68 Z1010 68)⟩,⟨Z1302,(R u53 Z2818 53),(R (R (R Z5150 u48 48) u106 106) u112 112),Z1302⟩,⟨(R u128 (R u96 Z1641 96) 128),Z3424,(R (R (R Z5732 u48 48) u103 103) u112 112),(R u128 (R u96 Z1641 96) 128)⟩⟩,⟨⟨Z619,Z2232,Z3858,Z7801⟩,⟨Z1076,Z2668,(R Z4502 u124 124),Z1076⟩,⟨Z1388,(R u121 Z2933 121),(R (R Z5293 u48 48) u112 112),Z1388⟩,⟨Z1787,Z3568,(R (R (R Z5801 u48 48) u112 112) u127 127),Z1787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u4 Z1825 4),Z3593,(R (R (R Z5822 u48 48) u112 112) u127 127)⟩,⟨(R u78 Z635 78),Z2241,Z3866,(R u78 Z635 78)⟩,⟨Z1098,Z2680,(R (R (R Z4527 u48 48) u103 103) u112 112),Z1098⟩,⟨Z1394,(R u121 Z2944 121),(R (R Z5333 u48 48) u112 112),Z1394⟩⟩,⟨⟨(R u4 Z158 4),Z1925,Z3708,(R (R Z6309 u80 80) u94 94)⟩,⟨(R (R u79 Z756 79) u80 80),(R Z2342 u125 125),Z4154,(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1203 u32 32),(R u53 Z2735 53),Z4598,(R Z1203 u32 32)⟩,⟨Z1461,(R u121 Z3041 121),(R (R Z5481 u48 48) u112 112),Z1461⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z2077 u103 103) u112 112) u120 120),Z3776,Z6827⟩,⟨Z917,(R u79 Z2440 79),(R Z4274 u106 106),Z917⟩,⟨(R u121 Z1274 121),(R u126 (R u117 Z2784 117) 126),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u121 Z1274 121)⟩,⟨(R u96 Z1580 96),Z3317,(R (R (R Z5665 u48 48) u106 106) u112 112),(R u96 Z1580 96)⟩⟩,⟨⟨Z529,Z2147,Z3828,(R Z7526 u94 94)⟩,⟨(R u53 Z1027 53),Z2608,(R (R Z4393 u48 48) u112 112),(R u53 Z1027 53)⟩,⟨(R Z1337 u94 94),(R Z2880 u64 64),(R (R (R Z5174 u48 48) u112 112) u120 120),(R Z1337 u94 94)⟩,⟨(R u65 Z1692 65),Z3472,(R (R (R Z5754 u48 48) u106 106) u112 112),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u68 Z1848 68),Z3602,(R (R (R Z5842 u48 48) u112 112) u127 127)⟩,⟨(R u78 Z685 78),Z2258,Z3881,(R u78 Z685 78)⟩,⟨Z1125,Z2695,(R (R Z4550 u103 103) u127 127),Z1125⟩,⟨Z1410,(R u121 Z2981 121),(R (R Z5383 u48 48) u112 112),Z1410⟩⟩,⟨⟨(R u68 Z167 68),Z1949,Z3719,Z6449⟩,⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z2347 u125 125),(R Z4174 u120 120),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1216 96),(R u117 Z2741 117),(R (R Z4621 u48 48) u112 112),(R u96 Z1216 96)⟩,⟨Z1485,(R (R Z3075 u58 58) u64 64),(R (R (R Z5493 u48 48) u112 112) u127 127),Z1485⟩⟩,⟨⟨(R u1 Z392 1),(R u57 Z2086 57),Z3783,(R Z7085 u94 94)⟩,⟨Z964,(R u57 (R u53 Z2524 53) 57),Z4290,Z964⟩,⟨(R u121 Z1280 121),(R u126 (R u117 Z2788 117) 126),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u121 Z1280 121)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z3337,(R (R Z5688 u48 48) u112 112),(R u96 (R u79 Z1585 79) 96)⟩⟩,⟨⟨(R u4 Z551 4),(R Z2160 u58 58),Z3833,(R Z7588 u94 94)⟩,⟨(R u117 Z1056 117),Z2645,Z4398,(R u117 Z1056 117)⟩,⟨Z1343,(R u57 Z2920 57),(R (R Z5228 u48 48) u112 112),Z1343⟩,⟨Z1706,Z3538,(R (R (R (R Z5770 u48 48) u106 106) u112 112) u120 120),Z1706⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u68 Z1864 68),Z3642,(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124)⟩,⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R Z2294 u106 106) u112 112) u124 124),Z3885,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1129,(R Z2715 u120 120),(R (R (R Z4564 u48 48) u106 106) u112 112),Z1129⟩,⟨Z1447,(R u57 Z3002 57),(R (R (R Z5399 u48 48) u112 112) u120 120),Z1447⟩⟩,⟨⟨(R u68 Z173 68),Z1976,Z3735,Z6497⟩,⟨(R u65 Z845 65),(R u78 Z2383 78),Z4198,(R u65 Z845 65)⟩,⟨Z1235,(R (R u117 Z2752 117) u125 125),(R Z4638 u124 124),Z1235⟩,⟨(R (R Z1498 u94 94) u125 125),(R u57 (R u53 Z3123 53) 57),(R (R Z5552 u48 48) u112 112),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),(R u121 Z2121 121),Z3801,(R (R Z7401 u80 80) u94 94)⟩,⟨(R u68 Z999 68),(R u121 (R u117 Z2550 117) 121),(R Z4330 u106 106),(R u68 Z999 68)⟩,⟨Z1296,(R u53 Z2809 53),(R (R Z5066 u48 48) u112 112),Z1296⟩,⟨(R u79 Z1593 79),Z3355,(R (R (R (R Z5710 u48 48) u103 103) u106 106) u112 112),(R u79 Z1593 79)⟩⟩,⟨⟨(R u68 Z592 68),Z2210,Z3840,(R Z7650 u94 94)⟩,⟨(R u117 Z1065 117),Z2665,Z4478,(R u117 Z1065 117)⟩,⟨Z1364,(R u57 Z2927 57),(R (R Z5278 u48 48) u112 112),Z1364⟩,⟨Z1734,Z3550,(R (R Z5796 u48 48) u112 112),Z1734⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u117 Z1905 117),Z3684,Z6149⟩,⟨(R u79 Z744 79),Z2316,Z4130,(R u79 Z744 79)⟩,⟨Z1186,(R u53 Z2728 53),(R (R Z4586 u106 106) u127 127),Z1186⟩,⟨Z1453,(R u57 Z3012 57),(R (R Z5447 u48 48) u112 112),Z1453⟩⟩,⟨⟨Z281,Z2030,Z3741,Z6577⟩,⟨Z911,Z2412,Z4230,Z911⟩,⟨(R u121 Z1265 121),(R u53 Z2757 53),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u121 Z1265 121)⟩,⟨Z1553,(R Z3233 u64 64),(R (R (R Z5568 u48 48) u112 112) u120 120),Z1553⟩⟩,⟨⟨(R Z514 u15 15),Z2137,Z3808,Z7510⟩,⟨(R u68 Z1012 68),(R Z2582 u58 58),(R Z4354 u120 120),(R u68 Z1012 68)⟩,⟨(R Z1310 u58 58),(R u53 Z2820 53),(R (R Z5158 u48 48) u112 112),(R Z1310 u58 58)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3425,(R (R (R Z5733 u48 48) u103 103) u112 112),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z2236,Z3859,Z7806⟩,⟨Z1087,Z2671,(R Z4510 u127 127),Z1087⟩,⟨Z1389,(R u121 Z2934 121),(R (R (R Z5294 u48 48) u112 112) u120 120),Z1389⟩,⟨Z1805,Z3570,(R (R Z5817 u48 48) u112 112),Z1805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u4 Z1833 4),Z3594,(R (R Z5838 u48 48) u112 112)⟩,⟨(R u79 Z638 79),Z2242,Z3868,(R u79 Z638 79)⟩,⟨Z1101,Z2681,(R Z4530 u103 103),Z1101⟩,⟨Z1398,(R (R u121 Z2945 121) u125 125),(R (R Z5356 u48 48) u112 112),Z1398⟩⟩,⟨⟨(R u68 Z164 68),Z1939,Z3710,(R Z6313 u80 80)⟩,⟨(R u79 Z757 79),(R Z2344 u125 125),Z4158,(R u79 Z757 79)⟩,⟨(R Z1207 u32 32),(R u53 Z2736 53),Z4602,(R Z1207 u32 32)⟩,⟨Z1469,Z3072,(R (R Z5488 u48 48) u112 112),Z1469⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z2079 u103 103) u120 120),Z3778,Z6831⟩,⟨Z935,(R (R (R Z2448 u103 103) u112 112) u127 127),Z4282,Z935⟩,⟨(R u121 Z1276 121),(R u117 Z2785 117),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u121 Z1276 121)⟩,⟨(R u96 Z1581 96),Z3323,(R (R Z5673 u48 48) u112 112),(R u96 Z1581 96)⟩⟩,⟨⟨Z535,Z2151,Z3829,(R Z7528 u94 94)⟩,⟨(R u53 Z1032 53),Z2611,(R (R Z4394 u48 48) u112 112),(R u53 Z1032 53)⟩,⟨(R Z1339 u94 94),(R Z2881 u64 64),(R (R (R Z5175 u48 48) u112 112) u124 124),(R Z1339 u94 94)⟩,⟨(R u65 Z1694 65),Z3531,(R (R (R Z5761 u48 48) u106 106) u112 112),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u68 Z1853 68),Z3603,(R (R (R Z5843 u48 48) u112 112) u120 120)⟩,⟨(R u78 Z687 78),(R Z2264 u48 48),Z3882,(R u78 Z687 78)⟩,⟨(R Z1126 u94 94),Z2696,(R Z4554 u106 106),(R Z1126 u94 94)⟩,⟨(R Z1415 u32 32),Z2999,(R (R Z5390 u48 48) u112 112),(R Z1415 u32 32)⟩⟩,⟨⟨(R u68 Z170 68),Z1957,Z3721,Z6457⟩,⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z2348,(R Z4178 u124 124),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1219 96),(R u117 Z2744 117),(R (R Z4623 u48 48) u112 112),(R u96 Z1219 96)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z3078 u58 58) u64 64),(R (R Z5525 u48 48) u112 112),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2089 57),Z3784,Z7093⟩,⟨Z969,(R u57 (R u53 Z2525 53) 57),Z4294,Z969⟩,⟨Z1288,(R u117 Z2789 117),(R (R (R Z4672 u48 48) u112 112) u127 127),Z1288⟩,⟨(R u96 (R u79 Z1587 79) 96),Z3339,(R (R (R Z5689 u48 48) u112 112) u120 120),(R u96 (R u79 Z1587 79) 96)⟩⟩,⟨⟨(R u4 Z557 4),(R Z2161 u58 58),Z3835,Z7600⟩,⟨(R u117 Z1058 117),Z2660,(R Z4406 u120 120),(R u117 Z1058 117)⟩,⟨Z1346,(R u57 Z2921 57),(R (R Z5251 u48 48) u112 112),Z1346⟩,⟨Z1712,Z3539,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z1712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u53 Z1874 53),Z3674,(R (R (R (R Z5849 u48 48) u112 112) u120 120) u127 127)⟩,⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z2295,Z3886,(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1151,(R (R Z2717 u120 120) u124 124),(R Z4566 u106 106),Z1151⟩,⟨Z1448,(R u57 Z3003 57),(R (R (R Z5400 u48 48) u112 112) u124 124),Z1448⟩⟩,⟨⟨(R u68 Z174 68),Z1979,Z3737,Z6513⟩,⟨Z864,(R u126 (R u78 Z2384 78) 126),(R Z4214 u106 106),Z864⟩,⟨(R u57 Z1239 57),Z2753,(R (R Z4649 u48 48) u112 112),(R u57 Z1239 57)⟩,⟨(R Z1499 u125 125),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z5559 u48 48) u112 112),(R Z1499 u125 125)⟩⟩,⟨⟨(R u78 Z478 78),(R u121 Z2123 121),Z3803,Z7492⟩,⟨(R u68 Z1006 68),Z2560,(R (R Z4342 u48 48) u112 112),(R u68 Z1006 68)⟩,⟨Z1299,(R u53 Z2810 53),(R (R Z5131 u48 48) u112 112),Z1299⟩,⟨(R u79 Z1596 79),Z3357,(R (R (R Z5718 u48 48) u103 103) u112 112),(R u79 Z1596 79)⟩⟩,⟨⟨Z599,Z2212,Z3841,(R Z7764 u94 94)⟩,⟨(R u117 Z1067 117),Z2666,(R (R Z4485 u48 48) u112 112),(R u117 Z1067 117)⟩,⟨Z1366,(R (R u57 Z2929 57) u58 58),(R (R Z5285 u48 48) u112 112),Z1366⟩,⟨(R Z1760 u106 106),Z3564,(R (R (R Z5798 u48 48) u112 112) u120 120),(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u117 Z1914 117),Z3692,Z6273⟩,⟨(R (R u79 Z752 79) u80 80),Z2318,Z4134,(R (R u79 Z752 79) u80 80)⟩,⟨Z1189,(R u53 Z2729 53),Z4590,Z1189⟩,⟨Z1455,(R u57 Z3013 57),(R (R (R Z5457 u48 48) u103 103) u112 112),Z1455⟩⟩,⟨⟨(R u79 Z315 79),Z2033,Z3756,Z6581⟩,⟨Z913,Z2413,(R Z4238 u120 120),Z913⟩,⟨(R u121 Z1268 121),(R u53 Z2759 53),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u121 Z1268 121)⟩,⟨Z1566,(R Z3234 u64 64),(R (R (R Z5569 u48 48) u112 112) u124 124),Z1566⟩⟩,⟨⟨(R Z515 u15 15),Z2138,Z3823,(R Z7512 u94 94)⟩,⟨(R u68 Z1015 68),(R Z2585 u58 58),(R Z4358 u124 124),(R u68 Z1015 68)⟩,⟨(R Z1311 u58 58),(R u53 Z2821 53),(R (R Z5165 u48 48) u112 112),(R Z1311 u58 58)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z3469,(R (R (R (R Z5734 u48 48) u103 103) u112 112) u120 120),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z2237,Z3860,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1088,Z2677,(R (R Z4514 u103 103) u106 106),Z1088⟩,⟨Z1390,(R u121 Z2937 121),(R (R (R Z5295 u48 48) u112 112) u124 124),Z1390⟩,⟨(R Z1813 u103 103),Z3575,(R (R Z5818 u48 48) u112 112),(R Z1813 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13312 ok13312)
