import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33156 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 7010555469509138186272) (lf 90117)) (node (lf 1384489) (lf 112155823800325) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 9298194940028278063156) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 1022439174357893188) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3293509) (lf 846767994779959334) (lf 1646745)) (node (lf 34637770711055) (lf 1144039658738401380) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 1135026961187029076) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056429) (lf 8191246158425383026700) (lf 2056429) (lf 2056429))) (node (node (lf 3422740499) (lf 3482023) (lf 8191327249606954909756) (lf 3422740499)) (node (lf 12819259543) (lf 126457528238156) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 1044959917650018318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 7969885230639977381902) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 15301640197) (lf 6375612443) (lf 6375612443)) (node (lf 4228341807) (lf 927836086876094508) (lf 4228341807) (lf 4228341807)) (node (lf 6510338139) (lf 1130506871569350692) (lf 6510338139) (lf 6510338139)) (node (lf 9187586568371679461560) (lf 7231844335302459260950) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597575) (lf 3522851) (lf 8191210140623480274976) (lf 1597575)) (node (lf 15637749925) (lf 1144026463994478599) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 9298185936127558189114) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 1022439175968505948) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3490127) (lf 882802289357127728) (lf 11476885643)) (node (lf 1450129) (lf 123156845821996) (lf 1450129) (lf 1450129)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 7969669057857863204878) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981059645284720644) (lf 3416479) (lf 8560280146579838173246) (lf 10182981059645284720644)) (node (lf 1405189058262794264) (lf 15435874388) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454570696) (lf 1022439171136667668) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 8191075026037589147668) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858191) (lf 17046757502) (lf 6375858191) (lf 6375858191)) (node (lf 12685025441) (lf 9372080991117006307372) (lf 12685025441) (lf 12685025441)) (node (lf 8523604047) (lf 1022418282294476848) (lf 8523604047) (lf 8523604047)) (node (lf 114852565098911132447113276) (lf 855766397941694486) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3457327) (lf 8191102056431446442020) (lf 122887)) (node (lf 837764100167843978) (lf 126452763508820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 8117243009348296425484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 3490135) (lf 8560136028093227171896) (lf 918828891648401540)) (node (lf 33538930286613) (lf 16643981358) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 9372081016405773746266) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927727) (lf 6936696425724523053070) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 138547525812229) (lf 999917870841004112) (lf 5972893719)) (node (lf 34638710399003) (lf 139652607492186) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733373595) (lf 1130491477735243802) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147495) (lf 8191201126827155750932) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 102258474074117) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1144037459110920238) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 855787289937690684) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1148555360443678910) (lf 6493974574551758274586) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598041) (lf 3277113) (lf 8117414159328276348964) (lf 598041)) (node (lf 103915728511141) (lf 1026940570734198874) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 9298167932724164952142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712016073) (lf 7231952416195958210572) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957261) (lf 3457381) (lf 8560289150480558047288) (lf 5435957261)) (node (lf 134702322458773) (lf 113262180548666) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1022424876948422668) (lf 119311441748119) (lf 119311441748119)) (node (lf 15973810352) (lf 7969822180245194080270) (lf 15973810352) (lf 15973810352))) (node (node (lf 14564139161) (lf 13691314252) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 810742494416715820) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 1022420480244023328) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121147497) (lf 8191345242015231868948) (lf 8121147497) (lf 8121147497))) (node (node (lf 125906229469349) (lf 1026919680013271092) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1026919677798547508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288929) (lf 1044938474623098940) (lf 6510288929) (lf 6510288929)) (node (lf 3260675) (lf 8191201130125690634266) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 7010591498306157215776) (lf 548871)) (node (lf 7046766631) (lf 981896877879017548) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9298077849736501100602) (lf 7047028805) (lf 7047028805)) (node (lf 59930430971941) (lf 1022438074980466758) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1006739467) (lf 3227975) (lf 7231952435987167510576) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1135043454599921784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770998050958) (lf 1144037459110920276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056431) (lf 8191345237617185357836) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 3473779) (lf 7969876249829001691198) (lf 14161191059)) (node (lf 16577454231) (lf 13825114190) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 1022407285298987028) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 8191327224318187470862) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 15436144742) (lf 4228128783) (lf 4228128783)) (node (lf 1564859) (lf 1116987273641623596) (lf 1564859) (lf 1564859)) (node (lf 69825498701903) (lf 1130511269615927332) (lf 69825498701903) (lf 69825498701903)) (node (lf 1024123) (lf 8560009908611962896406) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3260709) (lf 8117450185926272122912) (lf 1335443)) (node (lf 1400875) (lf 1135020364117164037) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 8265069198701746569292) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 5534662810227242549260) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217707533) (lf 3260753) (lf 891809488611885104) (lf 42334217707533)) (node (lf 11289668610479358230546) (lf 138550008840236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 1941733) (lf 5903651735997144842254) (lf 1941733) (lf 1941733))) (node (node (lf 98966046916740) (lf 3539325) (lf 972885277557784644) (lf 98966046916740)) (node (lf 1515689) (lf 119861129461846) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 1130491477466808342) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564565) (lf 6789194534027151147028) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613844475918) (lf 837764092583575557) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 104466222547104) (lf 1116994970222805038) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025162959) (lf 1022438073504071728) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104127525053) (lf 882787995705966614) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1171591) (lf 3260721) (lf 8117360116132747804708) (lf 1171591)) (node (lf 26941055082509) (lf 138546787287047) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1117005965339295822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 7010483400919983849484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79174434898054) (lf 3342681) (lf 882806687403638840) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 9150621013826612281444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958119) (lf 720654011073822734) (lf 1958119) (lf 1958119))) (node (node (lf 3825475609) (lf 376837) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 138553498501216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1130507970409906202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798679) (lf 7969849205141493235732) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013854883) (lf 117653515911173) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1144040757645852718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 891816086956720188) (lf 53332690018385) (lf 53332690018385)) (node (lf 8523849849) (lf 7231844337501482516506) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1187975) (lf 3391803) (lf 7969849213937586257956) (lf 1187975)) (node (lf 130304007577741) (lf 1135026961791287386) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9150621001731984375886) (lf 1695823) (lf 1695823)) (node (lf 1007725) (lf 7010609501709550452748) (lf 1007725) (lf 1007725))) (node (node (lf 9731956877) (lf 3408231) (lf 7969849227131725791292) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 123157785346106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1044959917515800588) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 8117414147233648443406) (lf 958515) (lf 958515))) (node (node (lf 50031738707979) (lf 1089620) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 7527082324569524437036) (lf 12685107381) (lf 12685107381)) (node (lf 139103053766861) (lf 1022424878290599968) (lf 139103053766861) (lf 139103053766861)) (node (lf 8121032761) (lf 6936669408524805292054) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412526037914533249156) (lf 1144013270325116980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8265105214304626065460) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 972881979761164350) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 8191210137324945391642) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 846764696245076000) (lf 286739)) (node (lf 7046832169) (lf 1026932871938015239) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1116994970223018042) (lf 13490512069) (lf 13490512069)) (node (lf 107598678058756990325784612) (lf 124809334456400) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812062219) (lf 3375437) (lf 846773492338098224) (lf 1812062219)) (node (lf 1369121227842846736) (lf 11543101484) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750412361) (lf 1144040757645852756) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859755) (lf 5903633721598635327502) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3375481) (lf 8117459209618201296958) (lf 12013756563)) (node (lf 1107989974287270038) (lf 125358150811726) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103972048137830297584074776) (lf 1130506870495608852) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 16644104312) (lf 4228079639) (lf 4228079639)) (node (lf 12819341497) (lf 9298167914032467279916) (lf 12819341497) (lf 12819341497)) (node (lf 69825364451415) (lf 1130525563267301412) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072827) (lf 8191147084731138834454) (lf 2072827) (lf 2072827)))) (node (node (node (lf 106501) (lf 3227943) (lf 972865486348484640) (lf 106501)) (node (lf 3154468899) (lf 117653516222469) (lf 3154468899) (lf 3154468899)) (node (lf 13893198019) (lf 1008918473160163404) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 639588118269378572) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797121270329483268) (lf 3424597) (lf 999895880608383024) (lf 9887797121270329483268)) (node (lf 1466531) (lf 13690830894) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 7231817309306648477710) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893331) (lf 3441023) (lf 8191327254005001420868) (lf 10268893331)) (node (lf 12416622761) (lf 136353804124246) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1022424877619511318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114405) (lf 7231952420594004721684) (lf 16712114405) (lf 16712114405))) (node (node (lf 1297089471455625232) (lf 94566926155820) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 1135020364117164078) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 1022420481854636088) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548160517701820) (lf 7969885235038023893014) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 204807) (lf 3375413) (lf 7231952429390097743908) (lf 204807)) (node (lf 90671650296583557193433100) (lf 139647037456468) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849541) (lf 8265105228598277226574) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835916005) (lf 7231862344203410636812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113259295359110) (lf 3473755) (lf 7969885253729721565240) (lf 113259295359110)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 9298276032309361573990) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040911055) (lf 8560009904213916385294) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 12080685108) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817045) (lf 1130524463084568602) (lf 53332555817045) (lf 53332555817045)) (node (lf 2040055) (lf 8191237155624174780436) (lf 2040055) (lf 2040055))) (node (node (lf 55528894275619) (lf 138547391594542) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 8264979113515059462196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555800657) (lf 138001326407740) (lf 53332555800657) (lf 53332555800657)) (node (lf 1729451534465302624) (lf 8191075029336124031002) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1187973) (lf 3522875) (lf 7969876235535350530084) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1026943869403299936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 9372062995410194464846) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 7231979437793722482700) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3260777) (lf 7969876248729490063420) (lf 11879456909)) (node (lf 12416606359) (lf 138550948364346) (lf 12416606359) (lf 12416606359)) (node (lf 118211661586583) (lf 1022413881966198798) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 7969849201842958352398) (lf 811091) (lf 811091))) (node (node (lf 119857170497674) (lf 14362402902) (lf 119857170497674) (lf 119857170497674)) (node (lf 139100906021045) (lf 9150395803058917769260) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295962) (lf 1130524463487221792) (lf 138553499295962) (lf 138553499295962)) (node (lf 136905775456473) (lf 693636811356061718) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 56628003266595) (lf 102260219002885) (lf 56628003266595) (lf 56628003266595)) (node (lf 7896134315035445444742) (lf 9371927873127721943092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709958095008) (lf 999903577525436478) (lf 123709958095008) (lf 123709958095008)) (node (lf 3293449) (lf 999883785980477466) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 7305766425083811184672) (lf 1335429)) (node (lf 12416524455) (lf 1135019265209892940) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 9150566947541339553850) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644037) (lf 1022438076188426328) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624254603) (lf 3359055) (lf 7969849220534656024624) (lf 13624254603)) (node (lf 11879686289) (lf 113261241024556) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 9150566962934502342742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224444023323630321834) (lf 7010438366023221690382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 46732801122323) (lf 3187075) (lf 999903577189777470) (lf 46732801122323)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 1130512368053829652) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 6789122476433113088020) (lf 2007157) (lf 2007157))) (node (node (lf 6375858203) (lf 16912539772) (lf 6375858203) (lf 6375858203)) (node (lf 12819308705) (lf 9298194935630231552044) (lf 12819308705) (lf 12819308705)) (node (lf 8523604059) (lf 1022424878693253158) (lf 8523604059) (lf 8523604059)) (node (lf 2072701) (lf 8191183113528157863958) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3440941) (lf 8191327234213792120864) (lf 1155205)) (node (lf 12550774955) (lf 123151745449991) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 9371927886321861476428) (lf 14698504331) (lf 14698504331)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3359063) (lf 7010609525898806263864) (lf 112711552868493)) (node (lf 1482805) (lf 14630469678) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 9150621008329054142554) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906480301) (lf 8117261024846317568014) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 3277185) (lf 8191327255104513048646) (lf 1253401)) (node (lf 16711622825) (lf 125358956118106) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825607806998102042) (lf 1022438071759241238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443547829) (lf 7010609506107596963860) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 1135001672419213317) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1135024762163740718) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 1022424879901212728) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 69826975227999) (lf 8117540252421261557782) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 598021) (lf 3522869) (lf 7010609514903689986084) (lf 598021)) (node (lf 90673421238059478307602444) (lf 1135024762163740677) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 8265123242996786741326) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016101) (lf 792710505600253964) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473615) (lf 3514795) (lf 999900278654894136) (lf 3288473615)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1022413881831981068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15973843176) (lf 7305703364793423233038) (lf 15973843176) (lf 15973843176))) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 139653412798566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1022408385615937568) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577781975) (lf 990873288056635412) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 918833285130780677) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9150512901047276126260) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 1022438074309378108) (lf 53332555735073) (lf 53332555735073)) (node (lf 211114555015264) (lf 8191183115727181119514) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1253521) (lf 3178821) (lf 990882084149657636) (lf 1253521)) (node (lf 8707709976289488437388) (lf 1035953267681312868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 1135024762163740756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 614443) (lf 7305793435686459179020) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3441003) (lf 972880879511273532) (lf 1543675923)) (node (lf 12416508055) (lf 117661435084876) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 124804099866638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 882783597659455502) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 15033171973) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091053) (lf 9150422824656682041388) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1022413883442593828) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 6493974572352735019030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10847144907794593103878) (lf 1026922978682372154) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 9371954894725486215220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 124807723745348) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8560289133987883630618) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 7231916398394055458848) (lf 548869)) (node (lf 2751782949) (lf 112159112200268) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 9298276004821570879540) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3342661) (lf 8117414160427787976742) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1135033558861054054) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 1144034160575987796) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941707) (lf 972854491232206860) (lf 1941707) (lf 1941707))) (node (node (lf 10134659219) (lf 3359091) (lf 8560262131081817030716) (lf 10134659219)) (node (lf 12013854871) (lf 136353133035596) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 1022401787740766228) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 990869989521752078) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 15301910628) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705583) (lf 7896134299634698403884) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001999) (lf 1022421580024102948) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531562716496056) (lf 7305631311597431685142) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1204363) (lf 3178789) (lf 8560145022098342395936) (lf 1204363)) (node (lf 12416589993) (lf 1144026464598868044) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 9298276008120105762874) (lf 6107553867) (lf 6107553867)) (node (lf 9003074083391570215076) (lf 1130525567025397852) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3178833) (lf 7969876242132420296752) (lf 13624369291)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9298185951520720978006) (lf 6107603027) (lf 6107603027)) (node (lf 8389501005) (lf 8117243010447808053262) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 3441021) (lf 891820483728162884) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 16643981396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 1044959918052671508) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566565) (lf 6493992585651732906004) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960966120767406094) (lf 94566925844524) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12416589985) (lf 837768490630152238) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 846773493613166640) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 7969849206241004863510) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 188423) (lf 3506479) (lf 6789194542823244169252) (lf 188423)) (node (lf 1417261) (lf 126452897726548) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 9298276018015710412876) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3178841) (lf 855785089639366712) (lf 1171471)) (node (lf 31339638464533) (lf 16912449582) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 9298194964217533874272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 7010483402019495477262) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 11543085061) (lf 999920069864292432) (lf 2214797333)) (node (lf 34638576115755) (lf 125359358771296) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 1022407285701640218) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 7231979442191768993812) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476967587) (lf 102263507337262) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1135032458745249838) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1130507972691607612) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 6789122479731647971354) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598057) (lf 3309881) (lf 8191201135623248773156) (lf 598057)) (node (lf 97318390243469) (lf 1026940570868416602) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 9371954909019137376334) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712016041) (lf 828739302619283468) (lf 16712016041) (lf 16712016041))) (node (node (lf 3288604689) (lf 3506533) (lf 7231979464182001549372) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 12482936890) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1130511268005314572) (lf 122610110881991) (lf 122610110881991)) (node (lf 15839592624) (lf 8191183109130111352846) (lf 15839592624) (lf 15839592624))) (node (node (lf 1269787) (lf 13825515598) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 837764092583591980) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 1130506871300915232) (lf 68725718556749) (lf 68725718556749)) (node (lf 8121147481) (lf 5903651740395191353366) (lf 8121147481) (lf 8121147481))) (node (node (lf 125906229502117) (lf 1026919680147488820) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1116991671688134708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 1044959920737026108) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 855768596964950042) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 7969822190140798730272) (lf 155659)) (node (lf 3288670245) (lf 981896878013235276) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 9371864826031473524794) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1022439174492110918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3260743) (lf 8117396151526836600880) (lf 1812045835)) (node (lf 1450033) (lf 1144052852273938437) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 1135032458745249876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958091) (lf 7969660050658608447502) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3506547) (lf 8117450202418946539582) (lf 10403111059)) (node (lf 16577257623) (lf 117661569302606) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769429) (lf 1022418280415428628) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 8191345238716696985614) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 16643981317) (lf 6375612431) (lf 6375612431)) (node (lf 17114325179) (lf 1144008871808499756) (lf 17114325179) (lf 17114325179)) (node (lf 6510338127) (lf 124805576261668) (lf 6510338127) (lf 6510338127)) (node (lf 1040507) (lf 8191093041535610290198) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8191237162221244547104) (lf 1597587)) (node (lf 3154485291) (lf 1135020364721520718) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 9298086866831360507980) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 8191246178216592326704) (lf 9887652990688889487364)) (node (lf 1482931) (lf 139649520484396) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 9298276023513268551766) (lf 6107586579) (lf 6107586579)) (node (lf 2072813) (lf 6493947546356924235790) (lf 2072813) (lf 2072813))) (node (node (lf 98966248267908) (lf 3359103) (lf 990899676335702084) (lf 98966248267908)) (node (lf 1515673) (lf 123159664394326) (lf 1515673) (lf 1515673)) (node (lf 1117015867454455960) (lf 1130493676490096662) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564533) (lf 6936768486617095995412) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613441822734) (lf 837764097616855084) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 104465954111648) (lf 1135009369000722478) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862871) (lf 999895880944042032) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703836) (lf 7969876227838769135638) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1237127) (lf 3309873) (lf 8191147092427720228900) (lf 1237127)) (node (lf 33538393350157) (lf 138547525812308) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 1135020364117213262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738601) (lf 720652911562194956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927820697673220230) (lf 3359067) (lf 7969876246530466807864) (lf 927820697673220230)) (node (lf 93091568025198314593222676) (lf 113261777895476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 9298194966416557129828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089199) (lf 7969714093854136991758) (lf 2089199) (lf 2089199))) (node (node (lf 5972959257) (lf 1089582) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 139653010145376) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 1022424877887946778) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114800375) (lf 8117423157731438084116) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 125353251864622) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1135043453861691438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 1022425979681292348) (lf 6510338137) (lf 6510338137)) (node (lf 8523849825) (lf 7305631313796454940698) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1253511) (lf 3440955) (lf 8117423166527531106340) (lf 1253511)) (node (lf 103915460010125) (lf 1135026961925505114) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 9298194954321929224270) (lf 52232238784583) (lf 52232238784583)) (node (lf 893003) (lf 7969840193544191967244) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3424615) (lf 8117423179721670639676) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 125356808634426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 8191201123528620867598) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 1106004) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 7600869300864496861228) (lf 12685107373) (lf 12685107373)) (node (lf 139103322218701) (lf 124805307826208) (lf 139103322218701) (lf 139103322218701)) (node (lf 8120901689) (lf 7010456384819777716246) (lf 8120901689) (lf 8120901689))) (node (node (lf 8412526040113556504708) (lf 918836583665713157) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 9150548929844295155764) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961569) (lf 1022435875420307518) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 8117450182627737239578) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 7969840204539308245024) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1035940073407561804) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1135009369000935482) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 124809468690512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3440973) (lf 7969840213335401267248) (lf 9597722763)) (node (lf 1369121227708629008) (lf 98967589650476) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632502292552) (lf 1135043453861691476) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056395) (lf 6493929531958414721038) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 3424633) (lf 8191246185913173721150) (lf 14161240211)) (node (lf 1107986675349635222) (lf 136353267253326) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622509769) (lf 1022421578950361108) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 6789077440436839301140) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 16912449541) (lf 6375563287) (lf 6375563287)) (node (lf 12819341489) (lf 9371954890327439704108) (lf 12819341489) (lf 12819341489)) (node (lf 6376087639) (lf 1044959919126413348) (lf 6376087639) (lf 6376087639)) (node (lf 2089211) (lf 7305739397988488773654) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3309863) (lf 990879885126402080) (lf 172037)) (node (lf 3959808043) (lf 119855693643860) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 1135019264605585484) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 8117206980551277395980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95117487743115) (lf 3473749) (lf 8117540266714912718896) (lf 95117487743115)) (node (lf 1466515) (lf 13825065006) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 9298167939321234718810) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 7305604285601620901902) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429659287) (lf 3473791) (lf 8191345268403510935620) (lf 14429659287)) (node (lf 12416622745) (lf 138552827412566) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1022425977131155478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114357) (lf 7969822183543728963604) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813465) (lf 1008900880973791239) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 136347495596078) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1130506872911527992) (lf 140202699612367) (lf 140202699612367)) (node (lf 9335178535360133824700) (lf 8191246163922941165590) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 139269) (lf 3424565) (lf 7969822192339821985828) (lf 139269)) (node (lf 90673421238059478307651620) (lf 981902372551442437) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 9150548944137946316878) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 7969732107153134878732) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 3490139) (lf 8191246182614638837816) (lf 1187857)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 9372081032898448162936) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718415) (lf 6936714440123032567822) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393367) (lf 12080021511) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817037) (lf 1130525562596212762) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 8560172037099036901396) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894308389) (lf 138547525812270) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 9371783757939645825076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510321753) (lf 972880880249536572) (lf 6510321753) (lf 6510321753)) (node (lf 211114689265784) (lf 8191093043734633545754) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1253509) (lf 3350935) (lf 8117450188125295378468) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1135030260460388448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 9372081009808703979598) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 7969849200743446724620) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3342697) (lf 8117450201319434911804) (lf 11879587985)) (node (lf 12819308711) (lf 139650460008506) (lf 12819308711) (lf 12819308711)) (node (lf 122609976533143) (lf 846754801915494414) (lf 122609976533143) (lf 122609976533143)) (node (lf 811059) (lf 8117423154432903200782) (lf 811059) (lf 811059))) (node (node (lf 119859250946194) (lf 14630469637) (lf 119859250946194) (lf 119859250946194)) (node (lf 139100906021037) (lf 9371756731943835041836) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 1022439171941974048) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905641238745) (lf 7969687076654419230742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10846892702916925472774) (lf 102263507550266) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 8412724202890844700724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709958062240) (lf 1130525565012131902) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326217) (lf 8117540254620284813338) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3293473) (lf 855771895499833376) (lf 1138823)) (node (lf 15637749927) (lf 1135019265344110668) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9298140900131284402234) (lf 15638143177) (lf 15638143177)) (node (lf 134705812644005) (lf 1022439175700070488) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3408207) (lf 8117423173124600873008) (lf 10403045515)) (node (lf 1450157) (lf 11543412780) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502259728) (lf 9298140915524447191126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941613) (lf 7231799294908138962958) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3219847) (lf 8117540274411494113342) (lf 46732801155093)) (node (lf 66524279119897) (lf 14630469716) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 137998642053140) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389599349) (lf 7010483405318030360596) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 17046683653) (lf 4228046863) (lf 4228046863)) (node (lf 12819243169) (lf 9371981911925203976236) (lf 12819243169) (lf 12819243169)) (node (lf 69825364418639) (lf 1022425978204897318) (lf 69825364418639) (lf 69825364418639)) (node (lf 8389500989) (lf 7010609507207108591638) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1220741) (lf 3457325) (lf 8191345248612301635616) (lf 1220741)) (node (lf 11611234443) (lf 123154362794068) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3408215) (lf 7969840217733447778360) (lf 774698310208405636)) (node (lf 31339638579221) (lf 15033172014) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 9298194960918998990938) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 3309953) (lf 8191345269503022563398) (lf 1677910037)) (node (lf 16711622809) (lf 126458467762266) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350227) (lf 1022439171270885398) (lf 122610379350227) (lf 122610379350227)) (node (lf 1135043461982748852) (lf 7231970434992514236436) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3422855203) (lf 1135001673023848492) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 1117012562409111598) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479638) (lf 1022438074040942648) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457101795695841518534718) (lf 8191327228716233981974) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3178809) (lf 7231970443788607258660) (lf 335889)) (node (lf 97318390292645) (lf 1135024762902249558) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 9150566958536455831630) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241481) (lf 7969786150348663422988) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3375461) (lf 8117540271112959230008) (lf 5435957263)) (node (lf 134702591025317) (lf 138550545711156) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 846753702403866636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 130857723297968) (lf 792711605111881742) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14563877013) (lf 12483354682) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 138555109113976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 1022418281220735008) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023655) (lf 999880487445594132) (lf 2023655) (lf 2023655))) (node (node (lf 88255274414891845003001860) (lf 918833288956182580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9298086853637220974644) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510321697) (lf 1130524465366270012) (lf 6510321697) (lf 6510321697)) (node (lf 3162371) (lf 7010609509406131847194) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384593) (lf 3195205) (lf 999889283538616356) (lf 1384593)) (node (lf 34637904994343) (lf 1135032459349426276) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439695047) (lf 1144031961552699476) (lf 122609439695047) (lf 122609439695047)) (node (lf 109412288176133264657432618) (lf 7969876222341210996748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 3457387) (lf 990895278289190972) (lf 1812111379)) (node (lf 16577405095) (lf 119860458373196) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571222) (lf 1022438071222370318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056437) (lf 7969876223440722624526) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 15033475168) (lf 2214813719) (lf 2214813719)) (node (lf 139100905971885) (lf 9371783753541599313964) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034775) (lf 1022418281489170468) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933528) (lf 6789122477532624715798) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15503532199) (lf 1135009369605242938) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 9298185932829023305780) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 1022435875822960708) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 7010501426313609642016) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 8117360113933724549152) (lf 90119)) (node (lf 3288670247) (lf 112159246417996) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 9372062981116543303732) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 124807857963078) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3162439) (lf 8191201136722760400934) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1135033558995271782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998051014) (lf 1035951066443415636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941675) (lf 999876089399083020) (lf 1941675) (lf 1941675))) (node (node (lf 10403094675) (lf 3391859) (lf 8191345264005464424508) (lf 10403094675)) (node (lf 12819161239) (lf 138552156323916) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 1022405086275698708) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 999877188910710798) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 15301927012) (lf 4228128791) (lf 4228128791)) (node (lf 8523341883) (lf 9150512896649229615148) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 1022424878559035428) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121530463204868280) (lf 8117288050842128351254) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1335435) (lf 3195173) (lf 7305793446681575456800) (lf 1335435)) (node (lf 15637815465) (lf 981897977524863054) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 9372062984415078187066) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 8117450194722365145136) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 126455380754476) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 9371972927815693402198) (lf 5704933443) (lf 5704933443)) (node (lf 8389500973) (lf 8191029986742780477454) (lf 8389500973) (lf 8389500973))) (node (node (lf 83572884127876) (lf 3473789) (lf 8117459212916736180292) (lf 83572884127876)) (node (lf 1515701) (lf 16912449620) (lf 1515701) (lf 1515701)) (node (lf 1117015867454570648) (lf 1022401787874983958) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566549) (lf 7010501419716539875348) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844508694) (lf 810742499852582956) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 104466222612656) (lf 1116991671687872558) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025195727) (lf 1022424879364341808) (lf 123710025195727) (lf 123710025195727)) (node (lf 139104664527037) (lf 8117423158830949711894) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 319495) (lf 3211569) (lf 6936768495413189017636) (lf 319495)) (node (lf 24741897609229) (lf 136347495596037) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 9372062994310682837068) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755045) (lf 8117261023746805940236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5301723147) (lf 3211609) (lf 8117423177522647384120) (lf 5301723147)) (node (lf 33538661720085) (lf 17046683694) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 9372063005305799114848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735087) (lf 7231844330904412749838) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 11543814188) (lf 8191345279398627213400) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 126458870415456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1022418280818081818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 7305766418486741418004) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 112159112134702) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1117019159478976558) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051153) (lf 882808887701962812) (lf 53332690051153) (lf 53332690051153)) (node (lf 1148555359906676926) (lf 6936696432321592819738) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 79791760605869320014184452) (lf 3326265) (lf 7231979450987862016036) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1035947770123173978) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9298185947122674466894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 8117396131735627300876) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436088337) (lf 3539301) (lf 7305766440476973973564) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 117660227125306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 124803965648908) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 846754800640425998) (lf 958563) (lf 958563))) (node (node (lf 6107389979) (lf 13825531982) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 94563637510188) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 1022421579755667488) (lf 123709890977997) (lf 123709890977997)) (node (lf 66528440295481) (lf 6493947550754970746902) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6641602578041397330052) (lf 1135006070465789957) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 1135006070466052148) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212121) (lf 1022424880303865918) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 7969849208440028119066) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 8117396142730743578656) (lf 286731)) (node (lf 3825541157) (lf 1026932871938015237) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 9150512904345811009594) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 1130525565549002822) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885787659) (lf 3293511) (lf 8191183127821809025072) (lf 2885787659)) (node (lf 11215841098488869093392) (lf 1144052852743716988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 1144039658134208596) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958059) (lf 8191020979543525720078) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3539315) (lf 8191237178713918963774) (lf 12013723795)) (node (lf 855785096216887446) (lf 119860592590926) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426865689) (lf 846758100450377748) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056403) (lf 8560280120191559106574) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 16644087928) (lf 6375858209) (lf 6375858209)) (node (lf 2089151) (lf 9371909854331165917228) (lf 2089151) (lf 2089151)) (node (lf 8523620447) (lf 137999715794980) (lf 8523620447) (lf 8523620447)) (node (lf 1007707) (lf 8191102048734865047574) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3162407) (lf 891800692518862880) (lf 1597603)) (node (lf 3020251171) (lf 1135020364855738446) (lf 3020251171) (lf 3020251171)) (node (lf 14698520779) (lf 9371873843126332932172) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798886) (lf 6051171644292049518604) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 972874282441506864) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 12080021550) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 9372062999808240975958) (lf 14698602707) (lf 14698602707)) (node (lf 1941709) (lf 6789095451536813932558) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 3383707) (lf 999906875724660804) (lf 1237015)) (node (lf 2039993) (lf 125358687682646) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 1022418280549646358) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 8117360107336654782484) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 918828890909671468) (lf 1318945) (lf 1318945)) (node (lf 103366442483872) (lf 1135019264605519918) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202833862863) (lf 1044959919931719728) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548161054703804) (lf 8117450180428713984022) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1368199) (lf 3326257) (lf 6936804524210208047140) (lf 1368199)) (node (lf 33538124849165) (lf 139646433132549) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 1144027563506171982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751456828358694338600) (lf 8117288045344570212364) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 3391835) (lf 8117450199120411656248) (lf 927820697673220230)) (node (lf 101716973740197) (lf 12080283700) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 9298276031209849946212) (lf 1761367) (lf 1761367)) (node (lf 1958095) (lf 8117288046444081840142) (lf 1958095) (lf 1958095))) (node (node (lf 5973155865) (lf 1105966) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 1130522264061280282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 8191210134026410508308) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 125353386082350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1144050653250650158) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338129) (lf 103360737443900) (lf 6510338129) (lf 6510338129)) (node (lf 8523817057) (lf 7969714100451206758426) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384583) (lf 3473723) (lf 8191210142822503530532) (lf 1384583)) (node (lf 130303739076749) (lf 1144034161180262490) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 9371981930616901648462) (lf 44535523106831) (lf 44535523106831)) (node (lf 892971) (lf 8117414146134136815628) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3457383) (lf 8191210156016643063868) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 126456320278586) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1022401787338113038) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 7231979438893234110478) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 14362001413) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 810742496564248620) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520908) (lf 1022435873407041568) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 66527500640313) (lf 7231817313704694988822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526040113757855876) (lf 918836587491065914) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 9371909858729212428340) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709958095064) (lf 1130522266477199422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227913) (lf 972862187813601306) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 8191201133424225517600) (lf 1138821)) (node (lf 11342766245) (lf 1035940073541779532) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9298122885732774887482) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 138003608223824) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403029131) (lf 3457357) (lf 8117414165925346115632) (lf 10403029131)) (node (lf 11879686313) (lf 102266124582956) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 1144050653250650196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056363) (lf 6789077437138304417806) (lf 2056363) (lf 2056363))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 972881979022901310) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 138552290541646) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136904298930391) (lf 1022424877485293588) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 7969669061156398088212) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 16912523388) (lf 4228079631) (lf 4228079631)) (node (lf 12819341473) (lf 9298185928430976794668) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451407) (lf 846767996055027750) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056411) (lf 7969822184643240591382) (lf 2056411) (lf 2056411)))) (node (node (node (lf 303109) (lf 3326247) (lf 999887084515360800) (lf 303109)) (node (lf 3959775267) (lf 119855827861588) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 8265123241897275113548) (lf 13893197963) (lf 13893197963)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112709673787531) (lf 3490133) (lf 8191327243009885143088) (lf 112709673787531)) (node (lf 12550824099) (lf 688174) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 9371954915616207143002) (lf 14698569875) (lf 14698569875)) (node (lf 16980484301) (lf 693632413309550606) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 3506559) (lf 8560280149878373056580) (lf 14429642899)) (node (lf 16711622837) (lf 139652339056726) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 137998776270870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549861) (lf 8117396136133673811988) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100813457) (lf 1008900883591462956) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 138546787287086) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 1022421581366280248) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 990874387568263190) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204805) (lf 3473717) (lf 8117396144929766834212) (lf 204805)) (node (lf 90673421238059478307651596) (lf 1026938371710943318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 9298122896727891165262) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257865) (lf 8191093036038052151308) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140973581) (lf 3539291) (lf 972878680488017976) (lf 1140973581)) (node (lf 103916265447573) (lf 125356405981236) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 138001326563388) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040927409) (lf 8191093037137563779086) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 12080701492) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 1022407286104293408) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 8191246162823429537812) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894341157) (lf 139646903238702) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 8265060178308352278580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555800609) (lf 1022435875286089788) (lf 53332555800609) (lf 53332555800609)) (node (lf 211114689265760) (lf 8191147086930162090010) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 1384581) (lf 3547567) (lf 8191237164420267802660) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1144037459110920199) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1008923970718318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811083) (lf 8117423153333391573004) (lf 811083) (lf 811083))) (node (node (lf 792721505079378060) (lf 3359083) (lf 8191237177614407335996) (lf 792721505079378060)) (node (lf 12819308695) (lf 113263388508236) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 1022420479036063758) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 8191210130727875624974) (lf 679987) (lf 679987))) (node (node (lf 119859250946186) (lf 14630821978) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685058221) (lf 8264979109117012951084) (lf 12685058221) (lf 12685058221)) (node (lf 138553297944780) (lf 1130525562998865952) (lf 138553297944780) (lf 138553297944780)) (node (lf 136905641238713) (lf 8117261029244364079126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10847144904496058220550) (lf 1026922976333217797) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 8486511179185817124916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709823844512) (lf 1044959920871243838) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 7969849211738563002400) (lf 1204359)) (node (lf 11879653541) (lf 1144026463994478597) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 128108474179749) (lf 999917872787210328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3440975) (lf 8191210149419573297200) (lf 11476787339)) (node (lf 11879686289) (lf 117659287601196) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632368042000) (lf 9371927891819419615318) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 8191327250706466537534) (lf 10182836929063844724740)) (node (lf 1405154423310975000) (lf 15033172052) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930377) (lf 1022435872601735188) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131109) (lf 7969714097152671875092) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 17046741118) (lf 6375530511) (lf 6375530511)) (node (lf 12685090993) (lf 9298276000423524368428) (lf 12685090993) (lf 12685090993)) (node (lf 6376054863) (lf 124805710479398) (lf 6376054863) (lf 6376054863)) (node (lf 8389369917) (lf 846759198686937110) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1351813) (lf 3522861) (lf 8560289137286418513952) (lf 1351813)) (node (lf 12550758563) (lf 125353251864660) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 7231799293808627335180) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3424599) (lf 8117414170323392626744) (lf 918813498284261508)) (node (lf 33538661834773) (lf 15301640238) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076821) (lf 9371981937213971415130) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735143) (lf 6493974567954688507918) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 3342721) (lf 8560280150977884684358) (lf 2214797335)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1130525562327777302) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 7969840197942238478356) (lf 2023543) (lf 2023543))) (node (node (lf 3422904355) (lf 1144008871808172037) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 1135026961187029038) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479630) (lf 1130524465097834552) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 140204310257855) (lf 8191345243114743496726) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598033) (lf 3211577) (lf 7305757420083579682852) (lf 598033)) (node (lf 97318390292621) (lf 1144031961552699397) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 9298140911126400680014) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15638241449) (lf 8117360102938608271372) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731789) (lf 3391845) (lf 8191327247407931654200) (lf 2214731789)) (node (lf 134702591025301) (lf 139650057355316) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 1022420478901846028) (lf 122610110882003) (lf 122610110882003)) (node (lf 130857723297968) (lf 7969786151448175050766) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12416458905) (lf 13690830853) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 139654620758136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 1130504672277626912) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023639) (lf 8117540251321749930004) (lf 2023639) (lf 2023639))) (node (node (lf 125906229436579) (lf 98961684070405) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 963869282075836468) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 999902478013808700) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 846761397710192666) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646737) (lf 3227973) (lf 8191345250811324891172) (lf 1646737)) (node (lf 26941189316623) (lf 1135032459483644004) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 1008926169741606996) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958125) (lf 8191237151226128269324) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 3506539) (lf 999902477678149692) (lf 3422724115)) (node (lf 16577405079) (lf 123158993305676) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 1022439170734014478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 8117450176030667472910) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 15033171975) (lf 2214813711) (lf 2214813711)) (node (lf 1135011022429913260) (lf 918828887621337132) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690034767) (lf 846766896543399972) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521933496) (lf 6936696430122569564182) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15503515811) (lf 1144016568860000314) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 9371972909123995729972) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 1022438074846249028) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 8191093047033168429088) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 8191147090228696973344) (lf 155655)) (node (lf 3825541159) (lf 981896874993221637) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3211591) (lf 6936804530807277813808) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 1135043453861691397) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 1135030259721961556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958115) (lf 8191327223218675843084) (lf 1958115) (lf 1958115))) (node (node (lf 12013707411) (lf 3424627) (lf 882809985938522174) (lf 12013707411)) (node (lf 16577454247) (lf 139651667968076) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882133) (lf 1130491477332590612) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 8117540248023215046670) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 15435874309) (lf 6375612439) (lf 6375612439)) (node (lf 8523341871) (lf 1035922479140995116) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 882795695173042212) (lf 6510338135) (lf 6510338135)) (node (lf 2056315) (lf 8191075027137100775446) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3227941) (lf 882793493264105504) (lf 1597579)) (node (lf 15637881001) (lf 1008919575289135182) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 9372080998813587701818) (lf 6107521035) (lf 6107521035)) (node (lf 65427989127207) (lf 1044957166320771166) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1155085) (lf 3244369) (lf 8191237171017337569328) (lf 1155085)) (node (lf 3557187619) (lf 136350985551916) (lf 3557187619) (lf 3557187619)) (node (lf 5704933395) (lf 9150621006130030886998) (lf 5704933395) (lf 5704933395)) (node (lf 7315497005) (lf 8559964868217642598414) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3506557) (lf 8191246189211708604484) (lf 810731505810817156)) (node (lf 16711622837) (lf 17046683732) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 1022405086409916438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566517) (lf 8191093040436098662420) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844508686) (lf 810742499986800684) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 104466222612640) (lf 1144013269854748718) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862875) (lf 124806381568048) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 8191210135125922136086) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 581639) (lf 3244337) (lf 7969786163542802956324) (lf 581639)) (node (lf 33538393350181) (lf 138546787287045) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 9372081008709192351820) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498697) (lf 8191048000041778364428) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301985295) (lf 3277145) (lf 8191210153817619808312) (lf 5301985295)) (node (lf 93091568025198314593337380) (lf 102266661453876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 9372081019704308629600) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449731119) (lf 7305631307199385174030) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 11543830572) (lf 8560289170271767347292) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 846761398985261082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 855765298430066708) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 8926167086) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1135033558256893998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338141) (lf 1022424880169648188) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 7010483408616565243930) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1106053) (lf 3359035) (lf 855774094523088932) (lf 1106053)) (node (lf 103915728511117) (lf 1135026961187028997) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097415308) (lf 9371972923417646891086) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 893027) (lf 8191183108030599725068) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3359079) (lf 855787288662622268) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 119859250413626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1022438071088152588) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 7969840194643703595022) (lf 958547) (lf 958547))) (node (node (lf 50031738707987) (lf 688133) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570810925) (lf 1116987273641312300) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 1130507970812559392) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121032793) (lf 6789095455934860443670) (lf 8121032793) (lf 8121032793))) (node (node (lf 8412490009117514285188) (lf 1135006071204577332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 1144013269855010868) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212065) (lf 124807321092158) (lf 123710025212065) (lf 123710025212065)) (node (lf 3383707) (lf 8117423161029972967450) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3408159) (lf 8191183119025716002848) (lf 548875)) (node (lf 3825606697) (lf 1026932874152804428) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9298086856935755857978) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 124809065988176) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033271307) (lf 3342663) (lf 7010609521500759752752) (lf 5033271307)) (node (lf 11215841098488869093392) (lf 1144052852877934716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523155985) (lf 1135033558256894036) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859787) (lf 5682272792713718054926) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3252619) (lf 7969885257028256448574) (lf 14161207443)) (node (lf 1107989974287270054) (lf 123159127523406) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103971162662587912732344344) (lf 1022420479438716948) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 16643981319) (lf 1812127759) (lf 1812127759)) (node (lf 17114325179) (lf 9371927868729675431980) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 1022438072698765348) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007675) (lf 7231916392896497319958) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8117459193125526880288) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144027564110495822) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563297027211302) (lf 6936615359831718608908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 990888681219424304) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 12482723886) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 9372081014206750490710) (lf 14430134467) (lf 14430134467)) (node (lf 1941677) (lf 7010456380421731205134) (lf 1941677) (lf 1941677))) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 8117540277710028996676) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 126458199326806) (lf 16711622809) (lf 16711622809)) (node (lf 52233044189211) (lf 846759199962005526) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980582645) (lf 7010591491709087449108) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509830169) (lf 918828887084204039) (lf 6509830169) (lf 6509830169)) (node (lf 4765294659) (lf 1117005965339246638) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 846777891659677752) (lf 122610245099727) (lf 122610245099727)) (node (lf 1139548161054572732) (lf 8191237156723686408214) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1630343) (lf 3309875) (lf 7010591500505180471332) (lf 1630343)) (node (lf 59926403915789) (lf 139646903238740) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 8043744299713359953998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257893) (lf 8191075021639542636556) (lf 15638257893) (lf 15638257893))) (node (node (lf 113259362508934) (lf 3440987) (lf 8191237175415384080440) (lf 113259362508934)) (node (lf 103915996995749) (lf 117659824472116) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 9372081021903331885156) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718439) (lf 8191075022739054264334) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 12080021509) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1022438072027676698) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 8117450179329202356244) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 138546786975749) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1144052852273938478) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510338081) (lf 124807186874428) (lf 6510338081) (lf 6510338081)) (node (lf 8389599329) (lf 8117288053041151606810) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1646727) (lf 3506491) (lf 882795692287361060) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1026943869269082208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271347279) (lf 9298276019115222040654) (lf 61029271347279) (lf 61029271347279)) (node (lf 909411) (lf 8191201122429109239820) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3506535) (lf 8560145037491505184828) (lf 10805715085)) (node (lf 12819308723) (lf 136351925076026) (lf 12819308723) (lf 12819308723)) (node (lf 122609976631447) (lf 1022405085873045518) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 855761999895183374) (lf 974899) (lf 974899))) (node (node (lf 102264984453258) (lf 14362001415) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 8264952087519248678956) (lf 103916399665325) (lf 103916399665325)) (node (lf 123160135155916) (lf 1022438072430329888) (lf 123160135155916) (lf 123160135155916)) (node (lf 113643491687329514818043960) (lf 7305604289999667413014) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 927843783054671877) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 1130524465500487742) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260681) (lf 990876586591518746) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7231979448788838760480) (lf 1204357)) (node (lf 11879653543) (lf 1135019264605519877) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 9371909862027747311674) (lf 14564270277) (lf 14564270277)) (node (lf 130307766132901) (lf 127558583386192) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476770955) (lf 3490125) (lf 8191201142220318539824) (lf 11476770955)) (node (lf 11879686313) (lf 112161729380396) (lf 11879686313) (lf 11879686313)) (node (lf 12396576851988690042896) (lf 8265123247394833252438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1663147) (lf 6936651389728249266190) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 3473785) (lf 990896377800818750) (lf 1220629)) (node (lf 1107989973884518550) (lf 139651802185806) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509721) (lf 1130511268542185492) (lf 123709622509721) (lf 123709622509721)) (node (lf 9224480056518695862450) (lf 8191048004439824875540) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 16912449543) (lf 6375563279) (lf 6375563279)) (node (lf 12819308721) (lf 9150620983040286703660) (lf 12819308721) (lf 12819308721)) (node (lf 6376087631) (lf 1022420480646676518) (lf 6376087631) (lf 6376087631)) (node (lf 2056379) (lf 8117396137233185439766) (lf 2056379) (lf 2056379)))) (node (node (node (lf 565253) (lf 3375405) (lf 8117540257918819696672) (lf 565253)) (node (lf 11611234467) (lf 123151745449989) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 9298140910026889052236) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 3539285) (lf 8191345257408394657840) (lf 112711552835723)) (node (lf 12550824083) (lf 14362001454) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 9298185953719744233562) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980484269) (lf 7969687072256372719630) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 3539327) (lf 990900775847329862) (lf 963853893275631750)) (node (lf 136901614280857) (lf 123159932829786) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584816600607743361050) (lf 1022435872735952918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16980549813) (lf 8191183112428646236180) (lf 16980549813) (lf 16980549813))) (node (node (lf 123156108083344) (lf 1026915281966759980) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161584323) (lf 1117010363385823278) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194702) (lf 1130507972423172152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523604031) (lf 999881586957221910) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 335877) (lf 3506485) (lf 8191183121224739258404) (lf 335877)) (node (lf 90673421238057828838834188) (lf 1026938371845161046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 9371909873022863589454) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 7231916387398939181068) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214731791) (lf 3318163) (lf 990893079265935416) (lf 2214731791)) (node (lf 134702859493557) (lf 126455917625396) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 1022405085738827788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906709681) (lf 7231916388498450808846) (lf 15906709681) (lf 15906709681))) (node (node (lf 10805780629) (lf 12482723845) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 138553901154406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 1130493677161185312) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089207) (lf 972858889278717972) (lf 2089207) (lf 2089207))) (node (node (lf 88253503491431971867082756) (lf 837768495663366196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 9298077846437966217268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510321745) (lf 990895278759051324) (lf 6510321745) (lf 6510321745)) (node (lf 211114689232992) (lf 8117396139432208695322) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 1646725) (lf 3490115) (lf 8191246171619522560036) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1144037459715145824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1117010363385823316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811051) (lf 8191210129628363997196) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3391851) (lf 8560172059089269456956) (lf 1204243)) (node (lf 16577454265) (lf 13690896460) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002144061571270) (lf 1022424877082640398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 7305793436785970806798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983751221386) (lf 14630838362) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091061) (lf 8412553061706957799468) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 1044959918857977888) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 8191048005539336503318) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10847144907794660253702) (lf 1026922978548154426) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489772093574) (lf 9298167918430513791028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 8191345245313766752282) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3359011) (lf 8117423164328507850784) (lf 1335431)) (node (lf 12416524453) (lf 1144026464464650316) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 9371954898024021098554) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 1044959922616074328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3457359) (lf 7305793455477668479024) (lf 13624270987)) (node (lf 1450153) (lf 119858310889516) (lf 1450153) (lf 1450153)) (node (lf 1728595) (lf 9298167937122211463254) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 675618014800035854) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 8191345265104976052286) (lf 10182981044251920580612)) (node (lf 11511308765289616048152) (lf 15301640276) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930329) (lf 1022438071625023508) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131093) (lf 8117288049742616723476) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375858199) (lf 17046683655) (lf 6375858199) (lf 6375858199)) (node (lf 12685090977) (lf 9372062976718496792620) (lf 12685090977) (lf 12685090977)) (node (lf 8523604055) (lf 1022438072832983078) (lf 8523604055) (lf 8523604055)) (node (lf 68726792364093) (lf 8191201127926667378710) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1613957) (lf 3408175) (lf 7231871364596804927524) (lf 1613957)) (node (lf 12550758539) (lf 125353386082388) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 9298194953222417596492) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 675616915288408076) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891447050372) (lf 3473751) (lf 8191201146618365050936) (lf 918828891447050372)) (node (lf 33538930286629) (lf 15435874350) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 9372063002007264231514) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 6789122473134578204686) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 9060384773) (lf 990910671452045392) (lf 3825410071)) (node (lf 34638710399027) (lf 138553095848026) (lf 34638710399027) (lf 34638710399027)) (node (lf 121510733439131) (lf 1022405086678351898) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523817079) (lf 8117414150532183326740) (lf 8523817079) (lf 8523817079))) (node (node (lf 87650737709102135901454371) (lf 1144008871808172039) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 1135030259721961518) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621446862) (lf 1044959920468590648) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1148555360443678942) (lf 8560289131788860375062) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 335897) (lf 3227961) (lf 7969840206738331500580) (lf 335897)) (node (lf 95119232770189) (lf 1008926172358901850) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 9371927887421373104206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899561) (lf 8191147079233580695564) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 3424613) (lf 8191345261806441168952) (lf 3288473613)) (node (lf 103915996881045) (lf 112162668904506) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1022421578413490188) (lf 119311441748167) (lf 119311441748167)) (node (lf 15973843120) (lf 8191147080333092323342) (lf 15973843120) (lf 15973843120))) (node (node (lf 14563942553) (lf 13691297868) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 846764697520144416) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 8191327227616722354196) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 1008905281637974068) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1008905279020630068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1130525564877914172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 8117414153830718210074) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384601) (lf 3260741) (lf 8191183122324250886182) (lf 1384601)) (node (lf 34637904994319) (lf 1144039658604183652) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491847) (lf 1035947767908483156) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941731) (lf 8117459182130410602508) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 3285391) (lf 8117540273311982485564) (lf 1812127763)) (node (lf 12819259559) (lf 125358016593996) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061472918) (lf 1130525561790906382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 8191237152325639897102) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 15033491552) (lf 4228128795) (lf 4228128795)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1022420480512458788) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521802424) (lf 7010483406417541988374) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1035920284480454790) (lf 927853682484691020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 9150620987438333214772) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 990899678416175172) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 7010510433512864399392) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344451f8a5594f629f49254a3f8f2a1e4c1508a6124a61f2c5378515147e15646ed85e51bbe164452b8a550109344634486de972b29c45bb86fb0e061df43308d11172a358e1b18b509a231a243cb925f0dbd2e5638786890df62b54173803b172a29f49304b9586ca2a8c344829b0dbd2dde5ca865916ed2e5638186fb0ef605843be4b7794e21a2436f8b9506761c0c37d877f0a3e057c0ad829b0f261c3c37d82e71ac601cc03f879703da34441b1836716ed358e5fe87cb17e5344638786fb05ce36cc6b18d111ba236042f182c317e52e563448a710dbe01cc03f870f0e061e5c37d8c2106761dfc0ad82e717f60a6c5ca81ed06c236046d982c31a2129c637d870324ba1df4330877f24a22d445388793150229fc38787030d121b7c1c98def2495498692586de94e31bec381877d0cc2198c3bf86890f961b7c3878703072629c46f7c155062129c61508def14df29bc53880849bdf1e54530879724be27341c18515147e15646f7859114ae29549254a6194c629849254a3f947e28f492549cd939a272c925525f93f227dc9254def9be617946f7525d8d12496e1ce86de8fdf01943f788c6a4b31fb448788a6a4af0a740425255873a1b6a413c90f104d494e53f8a810109494638186890df6196436d839d0ef9493e0f78312a49b24cc476922c91a71e543cb817282eb1d1c2c884a90a66234c46c886f126a0d2433987ba82e705d40118172a4970a8414f8084a49308bc1b28348a48f0d249218538a48b082c0eb52398f2a15242a3868b2471490e438887511a949063c987530d9e1f0211ac22f046a075a90dd21b0f8122f648a88bc91432364450523f90ea21c2476c90111d948f61f7863aa477462448e52398e0e1f1a91bc4a90af614c291ac78f02ca160429a5233a3d21a6244cc92d113148c607680caa45f1a3c388854aa45b0f74315522b8d561eb2914c797055e0e241ae52278a9e46128f9c4190109454e3cb915106b6454c15a82b723e546163cb87af0f621c048c252258fde01928a8c7970d2e08f411f9150a447205c910c90f10bd218e46b8862a43f18dc332521d8d5a1b6227fc7970d9613fa90dc70906ad486647d867aa42f1b2c3df52158d5e484e2199204a423159c3d786ff0a8947be3cb8715056a0adc8f7854ca41f12f488e491f8f2e151c38a835c8fc71f8c48f48cb925a232a906c797047e05b41ad520b80fa02040db52098d56472e36686d88f8b1b2c3e2452580ca472c19145218a420204292520786da15c227fc38b0f8913e627f870709f148163668698a40710d4218802e8c5f17e431752018c021b441f787590c8147fe3aa87bea3fb086c10a8620a3f7180430281fe91eb06cc19583a68fcf1f9c47a867aa3f31e848fbc67b123a24b447a47e58fca234a8fac921119947ce21c91eea3e3028c0b591ef886e00ba217c42f085600ba8c3d187119947b60158170a3d7479c49851e98c0618140174895920222528bbc56b22ed475625185570a6124ae8ea892aa3bb0abc1b691dca3cf245447551e584660a0a8aed15d0cf5478e1bc9198917f23b448088bea3a31eec8e88282a3c314d48efc67b11a2240447d51dd8d1a1a241c48356a3b70a6c13851d98942135a8ebc8cb23ab24b448e42878f161eec8e882869083240442051d38f1608cc1c182890f76474642089011265473e06880cf004601e409b51cd864201948e5c8610fdf23fc3f751c987660fca319c04d0c6607fa176c03d042a07040f442e385c61c0417640bb8072099c05d51c7895a151a083c109020e1c5a8e2c2ad06ad470e3ae8136a3830aac18851bf80761ccc09551bd89ba139438b51bb8226150c25b51b98076056404246398c0218e434c51b78382079c0f2873905cd46d60e081e6a05b0b9c17187330e72088433243b9809e0ee421483f0a04f013411b81fea04b40941ff83fd204d40968168405204946ce23d83b907e146c61aa81c7048145368a691af07ea0ecc22e51af882211728a6c47b229900060078001097e0f1a091c105024546b6107831ca35710b434c51a9923621128d3c04f082a02128d2c10505b2048a8d1d19f017a1ae413851a1869e05ba8cfc0390175209648d8824a11f0e641d1839f211d221648c888490d321a4490880e8dcf1e24433886f0fce1f9448e88d30a6614d4373866b0f4146761c080c7034d466e11c827704e20d6c04a80f1017946663c886b10e6a1eb219cc339067602128cbd1950f4224743f3886712060d1433b86f6a32b199c33691938dee0d148c8c907122a21aa8c7c103025145be3ca85a522dd463603c8522a317225c33d87e511f94586256879522c2153421b83f2a31324b443351878fc624ba8a7d14f0a9939a68718e690882439a8b2c5f70e561a848b251858d0a0d5a8c1c2ad05d546062ff861ea2ff1d7438b517d839e0a2c129517b8f2a10b42a551798f2a45828bbc6b50f6145d619a82e6a2e705941a651718f2a12b42d7916f886615128b6c795095a16bc219854ca2d724bc8b4c92110d1459e1528344a2cb0754309516382ca08cc29986f50699458621984ad0a99457e33d892f22bb248447b515b8f1a128c2ac8530a2b30ecc208873107a5455e3c6816506914556496892aa2a7152c38a835aa2a3152c8a7c4b3096a00ba8a6c3b907f1452e3ab87c6a293160c20f83dd08e9) (ReplayFast.packedGroup 6 0x20ee1bf878903aa20ec4e182a5045e0d14433892d1362271a41dc1d50bee0dfc39386a50f1208ac4f687a1124a2404470883b0c1e094c32189f385161b8a4f6c22b03aa17dc39386a50f12153c54189ed054a2984433892d11b620dc4d8861304ae111c50149ed93da158c4f94cff92a20dfc4d6c06719fe1e2401f861f134626ac4db8a6110ce24b448e89ac99ff00e401e8ce3853627341394a3d8dfe13843bf406780ce01d400c8ce2941f28f435287270f121e842a785631506283a4d8c7230d3a17dc3c488db10a2247430982c909821e824d6c9b10e461a743c487a10a9e158c54189ac94af180452b4ce38ea20abc47d81ff18fb194c627c6c90db130e63a5880097f32154546c90110752a0e01c803f08cd29a6211915a89171b342454a618466459a52bc6530e9a18f2520c6cd0dbd28ce3298a2b8d921b6a50fc38f1001286630982c90f4213045274a1389521644299489f9202227a504c4df0e2d23de39988f693f70b1c4fcc8e1120221524edc25313a3237c48a8838939b1a3436f49c5908221b24ddd1910ded26ce2d485f291ef00ec01e82ab11ed269663e806491f70cb4475c389061d200636587c08c7b1b2431e47878e9e14543bd470f865a1d443be461f8bfe1cc432c861e8d27240447040cd819a00e401f8a570ca6190c4e685f70f2a1e4c3c386930d121e5c36f846110021a74391829b0e1e27cc4d88a03149e29045198365045e1af4210855b23f11c3e391803b007a1e543c987870e1e1e5c37d88eb143e284c4f689ad141227143a283650ab2128c1c19197054a276c47bc32d05d123ae391869d007600e401e803f0bee1e1c38786fb078a158c3068ce31a2e362446f891512461e841af824d058a0bac4d24801851617dc5348a8d13f62a0c50c87450d7a0a6c34f84211376274411783830cf623e447d88f7122a240449088eb126620fc5f787bb050a0f642ca80c3090e28aa066ca570cc6190c4e689f90e061a2437d875f14c21b7c6ef924d019a0a6c150924b067204e43bf8d5d02aa147c0ad8d291a0e26cc01980f91002355a5fac15506252fbe35e862a8fdb243c3f6806497d3126c42fd25900c9033606689cd14ae29846ef86890dbe194c331864313f21c3c38186fb0ebe0a6c150924b067204e43bf85030a36055428f815b13660ba442f87950f2e0df42b88db30f3a36f24d9c7230d3a181c2fb87950f0e1c3c34986fb039e079c0f6860f005a0b9c46f83d306be24542b8892308ba30e43d0485f8e1e1bec174885f1a6a346c6c680f900662006161820d0646217448d88010239217e3ca87930bc6039442f8d2b030e16ec6c8485f8c0e17dc3ca879310be0ffc20289b305862fa45fc8bef17ea12a435e8591117d26ce68b8d1907660f4a42fc20d006a126c453890f10be1fb4191806503aa26ca2c1c8df122a248a066c469139a295c5308ddf0d121b7c329860713f21e543c987030d261bec150924b06721dfc28d851f07ee16dc2c18dd11c2a11b467f80cd004e024c1e984610ada313a926cb771bde1dfa404c919101146a611991de9c1b147c0424dd18f2a1e4c6e84def82ba29ea482c921120a1bda6efc04d00961c3c381832d062523164628ddb923620026e8c5b71ba11fde3fb91a9052537462c18e0c96eb0d8c5ba4dc396e62dee1b18b7a9b0301940558c7d993e1faa40bc8170361313e7118c39987216162aa858498731e5461c8c3598fa158c61a4c398f2a1e4c2b087cb187116162ad85591861160e3c985830b0a15ec2be857f18ad16162c28c630b1e32822c2c5910b2a31422c1c7950f26160c65a8c590b36325a2c1c7950f26161464e858318bd16162c28589189d29863448a610dbd326e64d8c3b9b0230ec2ab8c869b0315442a98c32993732cc61b855d19012e56910884694e31cac483c915120e1bda530ca6114e12a3e3a286bd0912121c2bc83d90f7647ac3154a718e061bec535c32d0efd298652b866314c227e43c98a8f16ee29ac6638a710f2a0a846c08084917f1d2426b88bf0c5529c63c9879519821a4c3448b950afa15ec6398caf090a122428d80ed234d29ae4fc879314c22a3c28f924a94c3295c3bc86530cc6190c4e685f713f21e54349868914c2147c28a8a6b1936492c3a387870d261a24024804d009e2a1453884870d7a1eec9268a2c9a23229464fc91b0fed326e52d924a94d715e453585910b2a296c62a808501da1222535c57914d6326c042859b01da122462e4a6194ae198c4fc87950d261a245308cb314d634442bc85890b0a317464d84890a3603b40424a6194ae1de432989f914c2330c6e1851b02aa327c2c887450d7a1e5c60e828b0f0e1c3c381829b17222efc1178383249e47426e1ca732495298652b877913f21c3c3818a612496295c2bf87030e1e1de453089f90cc62ddc5ca87950f26360628d85ba9a2327e452b866316ee2e543ca87930b76146c9254b959c2a178c6ba4b7782be29ee079808494e31c3c381837f061d2986025804d0625295e34486d894ab0d941b189a4939b1a244e68a3f8cb21b624e6c9f90d1228fc4e682230cc61b6a4fcc68913c7198436c49cd947e2ddc5388d1114aa1e4c3cb89e324be0a844e6839724a60e0c6e149e385420cd44f1833913ee0d8c4f049e393f20d8c4f14a3f972a29c45bb86fb0e061df433186610efe)) (q (ReplayFast.packedGroup 6 0x22fa0bac78f02e90a1e3628286a2931e548a74e15807a46da6f7c039234519a633491949b131d249164d198f2a48425f7c7932435298636291d2947b013c8a64a1f809e4582509c78f22e526c635f9148927b1e2c70a493b8bf23622496c78b1a310cbe3a7832e92431c1c51e491b8f26287a48cc78f14c124562fc8bee92271abc4d8490f844637ba47dc2af11f524363c58a12846b00d411a490b8f1e4922484c78d246d240e01a92449203012c8e748ff8f1a4752000c407000123f626e91ba91e305648d248e7812a46821a4c78f069118362fb860c823b00cc08e462b8bf218aa0ecc03503b1076e01a81da83af00d40eb43c9806e0f221e3c037078d0f2e01b83ca815f00c405740ab806202aa056c031015902c601880b0825f010c09741f5808a07d20f9c04503e507e602281f8824300cc09041f7808a07da08fc033023d0f8602383e087c7011c1f143df808e0f7a316c5f90c5922be49088ae91bb248446e481f925a207a3f8c92d0fe1236649688e6917324b445c401391fe004a43fc8ff10fd20a647f88288ff723fc3fd48a991fe23c2424c8ff1091222e47f88a8911323fc44547df921e1f7a43ec90f10f920c6487883090eb243c44441bf90ea06fa42cc87510b120f643a883c902721d440943b191b20ec2460c8d9118122d646c88b4912f236444b481191b2204247cc9012431237e48a891290a7245442948b1922a22c2441c91511bd21ce439888291e721cc47948c990e62322455c8731155235e439893c911f21cc44742a991ae0aa2425c8d7109520ce46b88329057235c415487b91ae24ea3eec91b0fb921de48d887a8fb724643ed482d923220b237bc90d0ded213e48586f69043242437b481f92061bda33dc8fd0cf51fce47c867a876321dc1d842a9909e0aa20dfc821037d1fc640f81be80cb1fcc03247eb8fe201923f4c7eb00c91f863f4806480271f8400947df8fbe004a3eec7dd002547e61e2869f0e5211340538277039e184a438c87110ea472649b87baa38f16641c28165068e1bd43c583490cf21bbc33987bb119b24bc49088cd0a710d163c78344869b1e3c1a643478f1e0d1a1a5c78f06951e863c487a08f771e2c3dd45358f1a14d229cc78d0a7114c63c685308a671e3429945378f1a14da307c5f70c1d18462fb86108c2717dc3094a7f8c0629fa61cc793187120063c98800a38b0124918463d8c0218f28e1c6ad14812a0e3568a82819b1e4406647c58f261f128dac791245546ce3c99216a3631e4c8ff51918096470a319c2170c6502ee07880baa31f17fc8fe5177809e47228b3c79122ed456e3ca91c6a2b31e5c8e2514b809e46ca8a3c215236941f605091b0824700ec09141ff809a07fa1fac04f07e90fe602783f887e7013c1f943f1809e0fc21fbc04f07ed1f0e3c987c28f831e4c3e047bf8f261efa3e3c7930f8d404e3c9914a83cf00f40f345498f2a15222a3c7950a8d0d763cb835c8a9b1e542a645458f2a15122a5c7950a951ebe3c887ae817f00e405f40bd807202f20e6c60503990efe30183be825300ec094412580760492068c04901a1190630086409f9300ec8c74137809604da067c049019d032602480c88197012406540c180720302093c03b024d04ae01d812a8c4317fc310463f8c0218fa31dc6010c75079601e81e483db00f40f641e9807a07a20f5c03d03d50f4601f83d0879f00fc1e743d5807e0f521e9c03f07a50f5e01f83d686af1e5c1ab43598f2e0d621adc79706b5188e2ff86228f671e443d947b18f221ec23d6c7910f591eae3c887aa9abb1e246ae49d7807a275a30fc6a90c3d3e063ca922e9eab01348fd4ec5807e4562746c36502ca1b9c8ab4e15870e167c68c47db8fb6004a706c0e72399377e1ff8be89ba3032404e809f0d3136f629e817287770fd430183bb0e2d36ce348823f047a1c5c258c4af096200ba6c8cd91202217748094d918bc6178487c4d8d8d221a3c05291e89b131af43164d5d8f1a1e3c60d4d578b42167c62a4d358e6219643bd4d2b8d4207541294cb38b1a16646594d298e9e1b3430086532479346e02784f89a331b043a287ba9a0f107c246847698c3451c83e860b22650cbe197813306251e16630878499ff1b1435e8bc698c316242bf8c5c8f0b31842ca8cb28f071e0c37c878499c729542fa4a7f8826105c1df4a558a3a383250cc8671609283e0aa81530efd280e3668429091127b64e18029021607fc18b49e39ffa3c84161900e93af01b400f81e893ab14742fa853d0be5271e7ad8e8d08da3d524e1c04b009a0c5a4d6cec51f02063c7e449ab9f9e3e140c78ecc9347006c00e817090cf2c942ab8b3e90771b344f1406791ee2544066883b1872265403389ab0f1200fc30f89a3135a272c4fb8a7f0706219a4d6c0cd132a019c4d5883b1346075461c89c7138627541c282431359271e0ea89950d4a090c0668c39135608ac4eb89c7054a0e0c19689ed04a60a2c1be83a493db17dc3938789107220f448a887511be214c4948a1893af07544ca8243135626b601e837d20b1268e01c803d135a338c4d149ad80ce26b41c08c39138f0e1c4fe483b932a019c41d89ab807200f41af89b114aa275c1b389aa93630a6c13c483b80ce33fc41d895091c305148e6483b86fe1e2401f861f1076272c4fb886794c2219c496891d141d) (ReplayFast.packedGroup 6 0x13b69b4901d03960fec6b28d6722ee148c7bf84e109d94dd61fd83cf26e70ecc9b8d01907fe406a276c52309da0c0c38b5177a6d240740e5806100c60fec291852b099a1d7c3bc91772012216c190536fa642047a9b6c61d07a54dae07d811e8397072c80e93698816406a406c0950179072e03183fb02c2056c8048f1b0396203480d83ff080a103480c9017204646541f686370c4a3ffc1e986070c3a3fec16181b926b7076c411c1f5105a208a8bbc061101204ba415c3b3232a19441e9480d8396406c26fc3fb07fe101480c928b202d072e1fd81cb20360ffc2029019202e0ecc1e741cba03620342149365202e05547bf806b00e60fec6b28d6707fe103480c902309be13a427183b320424d6c35687170d9a280c34c809d039600bc08881931f8d20369b29017099a05547bf815b1e3603e40b0900900c2018c1fd901b07fe103480c9023076645dc1e986370c0e18747ff8ffb03720b0c09781db105620329b3c19d1d854d96202901aa6c713ac0ce8f7ea6c31de41d5535f87f611a46b28d6707fe102c2069019203a408c8bb83b307e218c4271902108e23b0c068809f013a1a649aec61507a54d6e30c83d2a6b3024c07480caa6af1c4c3828312a6ab08740f45353843e079a8f9c751061d345e01f91f297d3102c2ef80e517d132c601980371a2d31fe6588c850aaa31fa658c55f0ab232c29a8c7430a1215ec26b449993762462249c49300ba1262641c4a90942320a9a7cbe7180a1cb464a4be78e3e1c845f3534d8e2a13ea9a5c23305094656208919491bf237c49853498372075a9a3c26303cd4d1669182c51b254d0e1e9845c90d30e04119919d10d20d228bfc797055e45fa9a0c15b02554cfe0af852300fa06da99ec36d260e08e4380835aa67703bc060533981d6033a99bc6d103fa190299ac6d10d314cce04d8170a66303a4060532f870e4cb636287baa657063c76153298e6e0dc415687ad0d0a0d6a44cc89911214c9e1b69324a5931c949645325855e0e241ac52678e4a499a991c69f25b54c863fd8802a63f1084226531d8d6e0dcc3d6531b8ea24b0a98ccd11015d4c5e0858136a62b27b40ff802502e1498e1939262a6271d5c1c787c0a6231a341ae530f8466455a986c3710f594c2e1578716a613177422452938a064a4a983c6b7260b0de43d651638d8a458a981c2af07120d5a980c6d10eb20fbc31d52ff83aa1cac30752fd8cf20d32509d16914254bee37787baa5f30d8c48c52638556498a97bc389064a0da41d352a986d64aa297ac7370f5948ce321860e97df0e2c1b6923317de1eb2979c32d0e5e1dfa978c741120d4bbe39b83770f594bb615881fea5d70e04974c23314254b9e33687a0a5cb0aac19382e4a5c705941a552e183aa0b1a96fc52d0ae14b762518532a5b70f1430952d988461b1c23c52d786a21c5a96ac8af125d4b4e28a92caa53b1b4494e52c18e4e1a9496052d18e961f0a967c093005d4b363a692c2a5971d3c96152c98d461e8226cc50709b14b1e28384c2a58b1a8c8eb52c38e660cd43bf52c186ce1e828cbc6c7232d4afe14592bd818e1b1c14252bb810601fc29552b9818e1b1c68352b7a48614d28bac73322e911de21180c70d8e11da95ac0ef08c14ace03d807f036d2fbe33e868517dd48ce37c87010f821a341ab435582da05ac1aa9232972b2e5414952b1855a0b9a957c34f02e54a0e2509282a55b1acc1e952ab8942130a954c23906ad4a9e156871690bf217c24b52a5813a0342951c23922b14a8604b919ea53f05740425211885a484294ec3ef090945661b49158a5371c5c94cc3b7079d1b3e3a986cf0f7d4a5e396890690eb21d445352958d261832949c6430ef54a461e2869f0e52128426188b3115a1a4c45c860d09ae190c1ec863aa51f1f94299528d838a0792945c3b307e14a261e284c308922254459471d8e3a12a42839276a4bf15ac92f5179810212b48bc83e50a2613dc27c928782164642942c3c710e60192941c50709ad4a0635887350f5549fe26d8d88a4fb374424343cd8d660f348c0527b8f160e1415287bb120a24ba93cc7e5109d49de1e291d2a21f026c06448c1895a153226dc423095223a447791f51142230429c8479031e136a7d8cfb10336443a93ac4d7117a233a939c159024d49c68eb8534a4df0e1443891c6a4db026c06842918fd6212c148526b8c8a468e34f91a2a3a7155c8e988fea4d324bc8fa88fea3af475c3d052678d4a1e82932c213040e24ea931c73305cd498609788090fc1497e35a87aaa4bb026c06552598d061eaa929c5eb0f0549463a587bea4931d24499893111da22f448a84d70c86140c3c149098aa6108448452478c1a4916261923d916a238a91bc6b50ad21eaa4d8c48d136148c61b69198a45f10cc2b38544a45b227c468522b8da646c290dc6b50f614866254855b242f108429852118aca15128ffc6d30b5a1efa8fec21d03d947ee397877ca3ab128c14cc4230a610a5614c82950109474e26191d19162233a8e7c7eb10960a4a8ddc6430c1946de2d191a5895a15128d1c3c50c194686119834ca3371d2c36987bea32f08ac47c519587660fd247fc42111fd2a3e3c58a8e9bbf011c6ef51738f1e491a8b1c78b23a145863cb919aa29f0e048b1514d8f12465a746c22f1d1937460248dd093db0acc4f648bf8bf2))) (q (q (ReplayFast.packedGroup 6 0x147c371d24b0dc31b8c33e86e0a78f19649e2c7310e1d4f0e1658ac30d361a743528abd1522196414d86e2a783169c2d28ac50d862aca6c4c5f91b114eee55d93bb158a4efe3e687cb15822b0c1b693bd8e5e46d29ddcabb17de0e2c5618c390f9e2b029dcc151026d4ede38a853b0a8645441ae527f8bf215e42d68ab307ba49fa9dac7550f8547be2a6843923dd4ece25684f6a7630fbc3ac84f6902f1fb440b53af86da4c0a9d6c7892712168c2d585a915722b14559855908461b0c8ea88d10fca23e449382290f424eae1af9302a74b194c387530b8f2e4c2a0f1c73903c64e861ba82e4a63b168c8ad516183fe0c3a713c433090927ce2d192108ccf0b2c561428d81be0a34055838f993e2112165c6670f4a27cc55782cb0e6a2af455a866722ce2ac41e2869f0e6e2ab438093890a9e1e8c2b38ab909461084713861311b6232c47f853702c60d641c793a09c4f252c0e781d522c22a424f9c9f305961cdc55682a50f1e1cd455e8ab50cce459c55883c50d3e1cbc560919b0bee4e243d185671572128c40f88db275618324f9c6670f4b1aac3d8466785961cd455e85f70e5e2b0439b8aad156a1bfc9c4835f0f4e1e948cd837906da199c5488aaf0d4208bc0ea89f311b620dc30782530c8619141458a2b157d27ce3c793892312207c1a584a30942058c55c8ab70b46151a165c2cb15824e2492f8ab10d561eac3d68ab50a9e159c1af8ab90946389c3218377260e0db43338aad15222abc9d5822f274a2af48c083c1263a1a9c54689f304a54eae3218645189e2afa9d2c1cf03aa188455e4e27a4be2ac435587ab0ace2ae42108ab509461e343d6854f05962b048cd9389274a2af471385790a62233c9d48abf0bf2199c48353a98c9e313a713c2cb1582497c55886ab156a1eac2a787ad0ace2ae49d28abd0842128c3c6919b27124ea429887e506ee0db45568aaf054a213c2fc8e270c9e2afa9d4c599158a4e8c2c98ab6a74f145c2f953a58842128c9c4869f078a183446d88e3119622d429884c30af2141c55b93a127471b2c8d8519b8e82466c55f531d90aa22cc163876d0985466e3a1873f156e2b142d586ce921f23e4410466786ee0db455682a5155d0b2e92f8ab1156a0b2c1e083c50c3e2af2165c6ab0f5a497c55882cb0ace2ae42108ab509461e342a79389121e199c353869f15222af41bd931d27462ab4557853123a60a943f28503109e1cf469a490f8d560b2c2b38ab90a9e2ad492f8ab1129625349d2857923362adc3a7851523661dfc3bd8ac50cc216545598a41121e17ca9d2c42109464e2429891d311a2140c3498751271234d43bd91bb15794bce3a892f2a74715e48cd8ab70a2a4e843a7877f07221f0a8cdc5790b22163c562919b15654e862cc8ac4a73f1a4c468539d87461dfa828c60d0892361e44b88e28597497c3d587af0cfa1a6c35b86b106be0ddc55a8ab1157a0f142fb8a9127122ab40ea861311b6238c47288b510b21d4416585030a3a14541eb8ab70942130c263855715724e6c56287471b0e0cb43be4d878ef24e646c390510576207a9cdc5a70f7d4e6611081ec85971dec165939388320f5a165c77b0efe0c6411382cb03da41cc25e9070a7134e249c9539786ee1eba9cac41907a14e269ca8ac30d624e223c0c6510f014e563928ab4a7272af43948ab4a7134e249778aaca7230f7445f538f85561c5a9c6c22f06894e2e35a92eea7131cb455a5387845e2a429c2c3c108c94e0e38482e4a703168c27b537f855a460c172815902494df63a8832723814dee0ad8522a6ef4ddc0aa813709c20c049b953798cc6019c0425377821a043c9b9c7730ee21c5a9b8c107204507ce14081f2a6d3043c0868716a6cf024c9b1c0e901914d8607580c883b305540ec44678cfa1a2c230445b88ce1a0c22f445588b6115434c535d856a08f41ad51f3823a0c744318804a047055c092501982ba03ac68b4001800202b280bc2d9024d40063bc8fb38d52199226fc04700863eca147c7eb10960a3a18ac41507ed0c3633e868b08c5072e15591f280c71cdc3d9405d862a1c24186400d87f6406c1ff84052032405c1d983cf001a400402e901b01da3b0c1ff901926d240740e584df0bca018a26fc3fb26d24074006900100ba406c2029017081a408c1ff90190766072c9ae80f108c60ee427185f08397406c1ff901926d240740e583fb09be138c29144df801a400402e901b01da3b0c1ff901926d24074031d02100c64d8c26f4063a0420034800805d2036101480b80ed1d86103481183ff20324da480e8429091218c49b1919480bb01740069001039600fc80d83ff081a40648118225234d00369b8800d1c924da480e936109c613ac8108f7f26ce018a9b2c8ed1041018e0068e4900c6072c01c9364a6c3018c1459369203a072c1fd93610a4d4d9e0749366a6cb469c113828b07550036031800d1ff60fec9b2901726e64db29bac1110e2d4d7e07c811ea2ef07140f44fff8c3607a2249c11d001602aa0ecc4eb026d00360068063a046103480d400d801a01769b29016801b092402e806307f6124c006901b07fe40641d983d3079e181c21d81d9104e1fe405844ed820a0492249c49307f64dcc1e944938492017403186070c324dd421d80af0ff21ff441388ab03b200440dc8fff09da170c80d935f0925) (ReplayFast.packedGroup 6 0x57c98c54a38a7a15c2a50c61d0cc9527e011919e90ff21fc287549d88320f4aa4dc41507e9526607784570179525e0b087790836149aa4ac0ef0179524e077919ea9230ecc20883cea91f038422080aca8bf022c05645b58eaa16d4a2f548d87fe0f7aa45c6590d521b6aa44d369026d521e18083090e2d52162348494a907104c1f85481887e0f1a074c09301d202f217bc103026d0bbe17b82ef0e2d51fe11091a6a8fb089c1d6547b820a514aa3cc017003a021200ac015003602128dfd1bf0249041e0838124859b0b6c1668716a8ef0ffc23584948927327c249547580f201f42955473a6d2515aa38c3b507a123a648288e90c5d51be09391bfa37e041aa36c2cd03d151ae11386649bbf083401a814901ca377aa34c09701321a62a33c4e728c94db620c936ca7bf08549ef4d6395d6358c56a40af8112110405754078d5e501aa32c155262d518e074919ea63300e40778084892f101406d844101124c6424b546187fa0ebc1ef83c710ee221aa2fc6d30f8d48ae2da922a99370edc1ea4c2fa8be30ba61ac6a9239530be64d8c350abe1584617545f8b0a326a50cca1928be51842b18afaa8c32c6ca2fc5590ab62bda23ec47d09061a62a2ec0fb0586047212cc249015d0946128866d04b1516e2f381b6a8b3186c176545782aa139c09b54558fd6218c18e48c580fa01ec1e9802d03d1047e07d8147097a047c462850ea8a7056c092518d80fa4632a28c227043e1882444c48124b9000e444922500060f7aa27c6ad08c9513620884812515512e01b84072449512639b873503d14c1635b86fd2609511e138827701e202f2a22c0dd0161510e04d91e8a8831a44a204d0b809601349ab4d099a1235ec6d882c51a1533e606b8cf8a88309dc9aa82749adb34140a38d6ca87f0b040a2811ca85750ac70184051c2d4d261629348a87b052c0a18d1ca877024c0645439807a00e413b5437a44a1db44308322a86b022c05553558bfe18149aa543382b614aaa18c0e701b233e2a17c41707a5343e0a7810302493426a178d0f057e3422a17c2c1058635fa43ac3af10e950b601b80351b0950ae20684091bf150a606e80e519c9124e6ed8492a84f2c043228afea84b006c03480bca8470b64a0b53ff88264ffaa10c8f910da0d2a690c4bf1a41507e68984bf1bc92f761618bdca83b055c0954875899e21d2a0dc10502515066091806b1b7d505e2ff860527e950565a28645168535168c488509a87008c05e4d039a8a350c1618d02a827038c8e75411808e010c699540f9642191458f5401883619929f9d4011ade4fcc6b65401a802177c2ec8e18a80338442ea8e0ea7fb4ff4a00540d8bfe181411081e8a817088413952478d3e0f149235405a80a35a2a04cd69097e35b2a03c29d0dbd50162f18df8a80717fc30183d2a80335ac2ee8d6ca7ff180430184e307e90a3e13e828ea7fb17842f18e0e92a325444aa80849297252c4a68084a7f70a5c11386daa7e717446b54dbf80764fca691cd931a460b0c6df53f982b204aa118c23115994fde38287130c02181403f816103fe0c4a628c5a118a14fd610f81e8854f1cac30582c68463356c6aa82c31a0907c67058e1b09a634ea0e8c21703fd06fe11881f103a20a9c0df53f3820a02548f453f18dfa1eaa1a3c8d5247e0d1a9f7c7350f65487e20a921e8fdf1fbc28748758816172423583df10ea12529f6c7eb10c646b29f5c889118d4fa60aa84eb27cf104c293521f8436487a9f2c3b307a521fe43f88c6a7c710cc24453e187d2021227ac4f109ea1c5a9efc1c103c94f76078919ea6a312a49a853db855e1d6c18853d9856a08f41ab53d78c4608848c053d59cde418c1249096a7a703c423053d18d5a03bc23153cf8d5a121c9b38462a79b03ac88751ef8e2a47ba9e1c697047a08fc8a453bf895214e246ec8dd09fe2b149df8abb05964f0c9e08ac2a78723744a5894d2786147428f924b0dc2198c3bc8085036a0e241d553c39296253497a53ad8a2a4bd62f981b3036a4bd4330930d8dc20e8c3c152f5867202143318782a0a30f14828527f8a2a1a2c34185f30dbe1b640d9927e957b10b42a248dda5ea2b1455e88dd15824eb49e18ac30d564c329e1d2f5158a23749e0c7c915814eb639b87c9158523763cb88dd156e2af41568733129a252c3a78db30e660ab41b492cb066a0d6c28d84ed05cd2af646e8ab725ea2b149df8abb05962b0c3e48ac127822af42fb93c30af24eb455a53c18e9e1e5c2ff86a90e62196469a86210efa46f410f82b527770794989c29b0dc148ce37081cf24654bd646e8ab70eaa246a1b8c6ab06e24bd2962c751062149fe330924aa3cf48642ad92c491bb13344a5894d27760b2c56188dd0d764f048f38ac50b821f2435e8ac1157e194c9e5874d0c761b8419d83e72495479e46e93bb0b5a2acc35f8abf0716490246ed19b11ba4eec1658ac31296253456287c915820cb49e5519b8d964c4a46ec64311ba2ae49dd82cb1586479c56087c923362b141c5927f24822afa8f3c8dd0ca6198c1c4875111f64c540ff823d245123769dd82cb158615e49c4894b129a1e5c2d385a5158a2acc3a387c915824f0c9e38abd065a4f2c32186530cc62afc6c488e923ce2374498860f0f760dfc157875111f64edc9548f550e2e2a4439981d515594f2e3c1851d2793)) (q (ReplayFast.packedGroup 6 0x156c9384b7d8d3e1a845be4d198f621a0c68c551b86c2546a9c6c2a506c24e32a8ec72b10da21ac34988530c1e1da4163551b854a08bc1a2886d10d62a34429872b03aa34ac163828b06320e92474c5f911d14de6330937886ab1e5c1aa4a8f8bf22a3a001c047000547ce0a291f297d3052c5f444db8b2e136a6d9c7971b650eee02783baa29f1e3c8a74fab8e4a3eaaa58c209296149be2cc926ea3a7128c8e952778e5249da70ac2151c293b861928ee0a8bb0514a2e425981be0962057c0db015d537e21b94dea693080c9a441bf8bee06fa9fdc6af27f540661139018a003106c800482b883220aa95cc58b257145e62d291788fe317f43f85519882e149a1d8c5fb07614fae11093eaa9fb1054a7e43c784420f1a7ffc2211ffd51b610f946c85ef053c17b54418cfe51029fbc15527ed405e0ac901683970c9c0e54d898d7e36229d4c6a927514cde3ad9336a68f08749a352658e8a4992917c5a5245d24ee3a2893a922b1d1448a48fb8ea223ea47ec3b711f923c601d88f0955f237455754638126518aa8bc15709d94f9620893e4aa2b105ca01528b88224a2a066c6810199451e01e9146aa27060c0c38ee2aa2321bc3f2853688ef165c23b550f8e9646ca1e6c65b07995436a48863aaa17490c1a55509a30e1eeaa83c1c103fd078e155832503c554163ad8640aa07106c2955501843a079243fc5d110fd52f61e794bd07a5528620580e70fc14fae20c94a087bf133c2e483df27d6143a1efc4cf08d60f7aa7fc7310c4153f631b83f2a9f71a0c24443c78c3a07a2004c03710fa1fb400483c6a9f303c4a6c54f781da443aa7ac15f036d53ce3bc83aca9e3079c016936ca9d719f43468270a9cb062c74b54e3876a0f3a090d4a902415356a638b371636157c59f54d38e9e1402a67c7ad0aed532605180a10d31463e8c781fea7df2b6c3e48adca55b1b3421486ad0d314aae8a492a982d600ba953c6a30842156c224487f880a12ec21f887f078d483e3cb92a6a35f1ab45018fb181da37427d5c56325553c5620f84489dc30aac9d04edd8e5e497a62fc6ff0e0e1dfa434c86918ae165c64e48698b3a164c62f445f8d624fba0d1c1a308be2c723dec5490a9612b42df4781855a0da48ba47538ca61e0a2d9d4cf08b9117e0d18edd0f02531c59b8b491dc21d4c5a3854f29a2117c2a581630a9e53443de81ad0f3a538c2bc874b0b662aec587886912362ba2780c2af07124aa222fc97f08bd1ef64bf854508bf1bfc38384b308be05743bf445fa4164acc98c845e8ea7068c7708b491dba531c59b87811656141ca68854f0ea6539c3e48b4a8ea74f440db81510d5a2cac3ca87070e0a152c2a291af161e16fc36587bd0ea61a645a28a3d1e013b860d18b4929a2153c76e94c7166e1e04a758b4b1dc2534a773c36515d13b863a784ad0a8a16bc2a587951dc2537c77384fd02a206dc03e80ef08bf117c95684629dcf3c5403e80ef1dcd3c560db808107e618047738095233e05bc35c81131d8a1172773c45f08c61acc9f24ee18e9e12b42a5879512fe25ec0b5816d1e2a13f4770845d08b61ae4a494ee1a3d23b141d98717056a00ba76ed4c7166e2d2421694d08f03057c0db854f16924f44a6841a3a98e153ca64855f0aba2cfc582842d0346057c3c04e8b855e0e24a6a41a38ba653242af920f298e2cfc2a7855d160a53a47d581a316be10b425685450b5e2c542a593d1036e057409c810929e22b0c9368fb11d163b841ca839b01f23b9c76e82c1041e47ca0d3d4e5034d53c621684ad0a8a16bca6ed4f116293eae2168f1582a21e020d1d4c90abe483ca638b3f0a9e1574582842d095a15142d78b150a96058ca748b5f02123c542608fab03461e069e881b6834702040ae81a30e7a1cfc3a284fd16b62d5c9f28ec50f01068e2c681ad29ba24d440881a329e3031c56154dd8d8616343dd87cd06fe1d74a6e8b5aa41f53242af94e916be1634a638b3f0aba2c14216854f267e2ccc282920f27a206dc0a894e31f75483ea64855f1666141499f94e916be153ca638b3f0aba2c14216810929c6157c2c6855d160a10b42a785450dfe1c54383920f07321dfc3e68b5aa41f04b4188920f02ba066c0db80eb1e1153be3ab8800a9db03ac92e54c9964a53a4a6454eb895a16c42a254e98eae539e1c68800a9cb204449a54e3a35e16faa70c325238104260ab812509da04242a554df804e00ac259816f0a95537619693d1036e1dfc0a893cf8e020c428d7c6ad0d9a4f3c22e83b3235e0fd49d493e49f63031c1c38ef09e0302841ee80cb1f623c02a6dc0ef29b302548cf54c7a98e15442aa8b24a9af1ab41128d1708b953561968310a9a71f245a354d1963a158c57e520fa41e3d3289ccf09228211b489c54cf8d72467c22d54cd8d9218eaa65c3dd0c8a22faa64c7cb164d531e5a4855916394d7e09d935ea98b122c8ca949107721b4424454c3810601fc2915375993e517a089c11326e9530622194bf811252faa58c281296152fe06a80aca97b1acc310425f84be1a62a46c3af291952ee235948ca97300dc2029224a96f104c04254b5911e0192a59c5e70a7a36f41c585baa96318a40fb54af8826057c27185e90a4552b604580e1134a523aa55c023019152a640288630645529e2f5815f0a5509e620d94a484df09bc3428278a94b) (ReplayFast.packedGroup 6 0x2bf43538ad30bfe1e2c3ae84ad2a1a1c5c5a282b10bf21af4a9b956d070a45b49c68b0f2b3621b2b17c6d325022d0ab16d4e9169558ae37b8b42ac5312b48bf54c9a99205bab13c59924d24cbab12c7e5126a4cbab11c6b70f6158861b0831aaa3b1a84a8e51d1898a4744298561f8d3e4b6c8d181cf0c8653ac36d551d854a0d849c681d52a391bde8cc86d286370a94117873f0f1617dc35081d510421bdc3498a8d10b248fc97f8d2b04ae0b1c1a2864b0c92037c18d8383052158768a3805cac37462446d561985560c941875617854a45f2ab9c1650f1e4bacaa9886b2ae614e2369cb490f921b4c1c68b4aa3271b1c20f87e69bd337a48c955f786ca57dc9335615ab2e2342b09c1650ab2455c437923f0fca24a4b0955978846565a369c7c929de2d2a2dcc7570f821f0c36985b8ac271e84335953eac231a3413a560f8d5e09caa70c7152aee10dc2a65183a5460abca708369064a456437c875b27b20d648c1868505ce463c687805cac1b191449d560b8d5e09d2abcc5f92af1582632292feac0f2c3c9808b448c5f1af4317557da7b207faa70cf01055e0da419294e1061e343cabe41dd8e72077417453ed841e4fb2b02c1650dce4c3ab01c0fb23e558068c492e2a61f0e049875577856255da1bdc7370d6e0dec3d6555f8d3e557aa1cc697086e10e4a1c802eabff552c36f55fd8b624e8aafdcafd078a2d0aafcc6ab0f5557de91d890aabeb0b3c38b55f3a2d219dc8ae55f1a9a22d22af7c16322d9557e18c83c50e3e220c45892db2346073c3b682e3022e132aa86c6c92a1947e644a86930bee1a7caaf91f883c3193c98041dd83c207740ff4bf3878a2fcaaf6c5910e395436327950d2301325e2cf8c96abd74e4c36c55e98c861b6290dc5692435579e2ca91d4abab1e3c8b495d4abcb1d6c31e55b3ab66573aaf1c21503fd31462cf8c50abc30a2c8e15187a30e0a6262cd5e10b42166462c55e1996a165c63155df8846465aaeec41509f1576e2fc84232af146be8d791c2abb305b40b591e8a36316c48d855d786a61a62aeac6771209574e32786dcaba3031c2ce8f08ab9f1ab4ab555cda4864b72ae5cef31f4a060c80f55c988521182ae3c1651e694e160539384ab7f1544adf55c5882e0f5a8c5d18b1e29188e39a86b10c45570e01f803d0c4557060758dd0ab7f15f48ea5277894649da26cc4a109b156f60e08272ab771ab42b2842d08c556e62b18b06a5e317e435f842311f145f62fc92f08c4345f431055b78e1a1c4495655b58eba36caad9d463090d56c6a489180ab5f1a3c38b55ad8e4a1e24ad5c4a12acd19de33b86f3068956a60b28b40ab4f21dc45255a58ab24b72a9fc5592a7d568e09b8310ab4315645a0559f8dfe152aa0fc3c51e2937aea0f8deaab3b1d3431d55858a065612acdc41f11f156660c78f0aab2f1b1c47c4827904e1fe4a1a4641809a013c32055958ab25642ac9c08303fd56462cb91d49a23344424a558f855e0d72ac6c033006e1322ac5c8a710fa0f22ab3c5f92acd562621985a50a91215e45a8856ab0f044c0b7523da47a184a972c73325c9561608b84c4ab0723b46c455819b0e4c7a427c4c3116a213aabfc5f90d7e23e2abece1505c555ee2568716aaf31afc3f3531f8aae4c7aabbc2b3005d4b1e25092c6aaeb0f4c22d4e6380460492730ce63087e3982a85d50b1e6955ce33a8906aacf1d24483555f845223e2aa9c78f119e2354483923f0cee0d3281ec417079d3cd62ab955289b70f7426d8d889e63557c7988f349f13155c21095669da340f4768819d1f1155c601e803904dd55be0b28b3eaa23128c0b28557084254448ab556d804e00ac0b744d98e861362ab5c42908c505e601581789ccb435c2208e64a3571ab48d5554d8aae5532ab4c41f0899559e8ef9552aacb401c7e081931ef1558e95e955b23ea20faab0c6a711f13b067608f7d033a4052aafcf35097a1304865555d9d9a3e140ce903aa9cb5574a728f9eaabb061c0c18eeaaa27544caae4f319e6212ec799555da01e3dec0ce8ebeaa27544c7cc818b1d290dbe11c82ad06de0d6aaadc4a30b2e108c29c55598b2e23faaabc18b1d2547be9e191ef06b53d262608f4888a7114c22c8698aa9b1ca41e2954d2aa7128caa955558d2622548fc5553884214daaa8d4690179511ea23809504ed553e40f88daaa9b4e7c309554b81e20302aa4c67d0d1611721dac3b507a954de8599537079d47b601391ecaa8f51a49ee554580ca22ac24a554382b6049aaa0c21903fd49f634686910d2e49f2868c155026d3e5686e8f9509aa434286dc0a3012a118a79ad0db1e6a12fc866553f894614daa9ec2e71a1e47021dec3bd096d247e48f86970a9154ee15a951f06b954de8598083083254daa9cc1ff00b954de0f28620a7af4f0c8f7835ca167188c9eb81e49e5b42cc79684bf21494dfe35686cd0852280c242946327ca1182994c737260e4ca4a8f9182a6a7025405f5183855a4dfc082918326a60b9a9bfc2ad26fe079c03f821f024a0b9aa9ac29b2a671abc36f53838df24e0aa98c153026d54be93680d1013a0d6aa96c28b0dc154ae34e87230c1d54a625984370a89549e36685a509115496357823904e1548ea8f935ca8431e3ca105521882a0fc20d3c6c50b42031c0d387ba93e712b44f9551f804a00a40b852718842)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce4b65c7c916a55b2637c94e6ad8f0da41ac56c58d964e6ab61c56522f55926a9394f720025922a84c5912a122432610c7370e722d42604cc2124ee3022b60c5e70bd64bd2b5fc6590dc15af6122844cad771b2c51f530991fe234444a8421078a1a7c9849276ad7323fc9cf9322ad6f1214b5ac41307e9582e14d960a947f1aa451f56b38b520bdab58c32d0ea21dfab57c64325fd02d605a80f487cb0f9424556ad8d565aae39787aaad531ddc2708716ad4f099ca7c412382ae048a7cbc1931f2d5a968d183c52b010f7e20083de8b1f12a42c78298ad4753e437046218d5225ec3278620aca31ab436f52e7884223e214bc29725cd58263509608abb71e34aed553b847a54ea8d5c795235557263a39650a6471ca4991462f8e8a18baa36c6ad2b91468e39491a2a5ff1a8497f5019809240620e2c1c528d927ee35092ff03aa27eab50c6ad0db55a7e59a8b5309422082b4ec69f1e295a6e8cc8b52ad331b0448748218e3e17dc42783c50d3e20829c3c233270d0c36231845b061a10aca4e921cad2f10b435a856927f5535e35686d929ae1b7ab4acac90aae2b42b49cb330ac62be2b48c5a724215a3e1b08ba0ad1b1b2ca9a568b843a0eb2b44c6010d921b74a34829b27b94e5e39b9396ab871ac4ae14f15878a3c52b43c5a308664a72031c37700c5462e20f918a9e2b123478a5685845e542ab41c5ab27455a061198344acb31d64b2c43b387660f4297ed16923ea4bf2b3fc6cd090d59f63618674acf71a8c34e8afea5fb4bf429c56798bee1a7cb3556778d9254d2b3acb5715520a6c4bd5673853659c63578a40acdf10ccb36c5a50a9959ae3c786c5046623e2934d2690f75461eb298595230d40062f983ad14821b843419000ac9359241d6463f8d9218fa800d29d044e4002b34c68b2a69599e2ba85f0accb16a42f656638e6e46d2b30c29b29d753aca9a4d198ace3462b2fc5670f49597691f893710de1f9425485910f7619c429c565b8f922c9294ac6ab148120864108767252959661f78500acaf1b3490e565596ae4ea45a856538d8616543dd52598a8e152437f9258aca31b0c2cd87baac9f16942f8564d886645b4a7b9526ac8f1b14b23564b8d061a2c36d56498dc2525c2f942658dc2525c2fa425b84b6099434c56478d862ec2b22c7c9167d590e32a87590d920fa431d484f8bee0f144275641818e168477a563d818e4b62b17c4292c5d58ee119923aac4b462448c53fba7f61eaab10c6cd235d581e35786daa4770d1491d87a092f71b244bd51df8bf21b048ef55d3a38653dc24355b18d4e3e221f5c3eb077d55ce3e48b48aac305740db463f8d52193c31f53fb8dfe1512973c21f29d64fea31fd5b10c7d49ae15092a0a44f00a40b74de982aa540a60fc64324391b4e3698c1c92fb12b42a6897d22b526ee8b487e325ce0d124bec42d0aed25ee35495d28def08cc8c946d38f92307a33ac41f2ac116e638f926a849f091412788f886370c6c4dd84a30da62ba45f78389264e2d2c0b18abb0e7e19d459585910b7258944864675a3062b4c1578abb1e022a84993816317de2d2c9d78229071225fc4bd875d1b661cd45a185b90cea23442cc85328ceb1a842fb878d0d26565c97f96090c86581a2dcc36d244d0c6e33a963b1376128c38f8ad316560a943a1831b06fe0e3455d8b4b0b3255ca18dc6d3137614b425186751656141c2dc8b4b0e8658ec56982a512fa25e43af85210e3e0c6c251878d0e6a4664983835f154208bc6f48383157519d6b1d89bb09461c7c56982a50cea0dfc1c68abb1696166439f95728ceb58ec56982a512fa25e43ae89bb09461b4c38f963d169619d418dcb430dee0d7c1bc831b15411bdeb1d8ad3054a26ec251871f0f1a1cfc2fb8907119e14b436986f72bce2c3c4be89790f4a58842b78aa12c7f0a6c8e146f78da6153c3d246758e3e1b4c4dd84a30eba58ec56982a52c7a2d2c39f878d2c821bdc1af8379154208bc1a5886b10de58fc48387e50cea14dab20c165137558fe2a79280ac7b1f0c9208abb0af22d141c087412ae558ee36996398e6e0ddc8da563782ae06dab1ac75b2bc70704af15631a28e0c4a4e8c9d11a554bbe04a9494a5b70a9416451838712460a8eec28b06320eaa832c377233127e60ea92ff13f20b224ddc9bb2c5a2cdc96d90651e022ba2832d2db0da658c435592ef0c0e2ba45508ad32bf64ebc8ee838903aa08f4af58aaf03d60e1c8325631a5b658c2b19c38720b158c636985690f4a0db4574562f8d9a56cc9f2845ca5b74b6c36983790d6e1cfc38f829b0f4a4bbc2b4878b0bee2b4c57e8abb054a1a7cb0f83830466236c8c4881f23260d342508b0f02c645b459552db8da61aac977962f0f4a1eac1af86ff25b53516152822f03aa0d2c6a282c8a5b71cfc3c585f70e3e25e44be8aa115a6588411786a103aa0a942508b2b22e22c3c3619631083a10b43f38afd11b64b6ab18d171161e1b0c2a5854502c615e41c28871069558be36985690d564bbc38f8afd15422b4c34f81d525b658ae46d91892bab0e149c6552d8c8654b24ddd62b2c5a26ec59b559b8e6a48da4ddc6d306da2ba4369837706f20db41af962f0ad21e9c5a186d30d561cfc3c587910e3e2a8456982a52b362cac25083852baa4e3433789baabab0e142cf95d5125e1eeaacdcaa1045e) (ReplayFast.packedGroup 6 0x31c77f41a5976e1cdc0d2918315e140b6b3785a508665924a934f1591fe49dc468876719331a4c8d14c0d8d42465a5dec6c924392ece4f98ae4907f1bfc37c9380834b02dc3e481a50e6e2b0a0d2c1a5016e2ecc5dd831b0e7e30842fb87370dfe1b1411983830f7624cc49791690692058c3e4956f2d862c1434f967925f61074b368b14835305240d892230639069605b873f181a4cbc499883f177606a428385030e6e30845d9831b176e0e142fb86ff177a06b464c8aa90d4259ac599841d034a058cb6f956e834b4cbc49a88110dfe1be40d381a5162a04b42d484fa994f10cca934c99816e2ecc5dd831b176e20fc5de81ad0e7e30349978935102224cc34981a90a0e308439b87190d5e587c5208b33160a2c544f9956f2339303639b8bb715852ef61af8867864a0eb20d4c1a9107f0a6c1458737184202dc5dd8bb306362edc1c2873f0bee2b0c55493870d8a4cbc3508933125e59ac42091f5083a4d2c95e80c3162a0b6ca938b0510ce30320d4c0b717662eec18d873718422edc1c2835f0e7e1c6438086f9107e0b6cb2896470d921eec6538933126224d464c88ed117a204418c960d075a07bc0d68313025a069426c81a902ca2ef4599483f9e2a02dc39b8c21176e0e141af87191932329c19283ad2cee2c1439b8c21016e2eec5d9831b176e0e1437f9277155208bc59f8ac3107e2c548b785a50bd6437278ac737184202dc5dd8bb306362edc1c2835f0e7e1bfc582927715862cfc119932f107e24c458a955f0a9e45ba653c73716ad326639f86450d7a1dbc46f87ba977b1cdc16d89f318ba031c5de4c77883e59e2624d4f92d9130462d48b14981b55bc96e8b3e97771cdc5928bb78f9202da5d9c7cd016d2ebe88f81891e152e262de911e816f5b9405b87cb17112ea66c38f1497131ccc1704b858b024c22496c5972df502de39980b705c353a45ae42dbac7e0b82141c5792ddd02de3998b89050602dc5a387330dfe0b6c1708b85125a15e4908859918b524b63998baf04563124b7287192dd64cbc3a3918318a630344f983652c26316a170c6ad0e721bf437d86cd255a470c150927d27ca551ca3642db85b6572435687390e661bfc37e82e1085a48444f985652d8611742bc8bb721b624b465391830d922ecc8d54b798b421eea170cc212dca1a743c485f70e66460c59e8595164615645bc82e11d1a2d9a5bcc5950f1229a42ac88d12dfe0b8216dd6e50e662ea45bc96fd05b52ea61bf86ad0aca1bfcb61842d08c6117439c8ba92d4655b4a4e4bb38d1a090436c802d29392ea635685652d86436c216846322b24f74346965096f31ccc5dd83832306306216dc37f0d863084b72869d0f1217dc39987190e02108c2ca82db05c20e0c5d98b6706ca5bea170cc1116f22ea4af3822b2c290b6e8ac96c70452058c8f040b785062e24b7386ad18425b9434e87330e321c0437f86f905360dd4a9a96bd0dc25c1cb1f94eb2ae21a3434586c9036a06cc46d82db05c2077c13a93eb205a469c46583a5016e16cc20d837f0a9e15942f384f718ee2ebc6348c5b0b3224b263bd5c918ee579c64c4ee9a12a3ba413e90829973108436195e723f22342141c733168e5b8c5c48c212dca1a743998719050624948dd8cb92cd22a9c39987370e020a6cb3082db05c20e941bf95350dc21aec364902d083623e42bc87bb0e8a2d52b81c173101a08e413a56698dfe5c34357829b2d7a59a40da96df101a09d43469534adbf15342f3854aad7b1bfc37e86fb0df20a6c1d682cd29d546ee1af96df0f4132e6b728c210d3a1ccc38c97032e161e8247cc5750bd90a0e5c488950d263084b72869d0f1217dc39991bb2e0a0f14991970f2d7a5c2458986931842468c32191cb0dc21a0c14582830e661b14560428390823084b72869d0f1217dc39986f911f2108456086cd070e0a1414180c303de549c244863d0af224b465c570f8e323084349961f2e1b1ccc55356bd912a107cb5e967cac3f1abc14d83752c3d5c2633c96bcae0b1ccc58151bbadca1cccb854b89926624bcb7387e30d263084b72869d0f121ce439987190dfe5c143d0854f2e125c2c356830d2c5e029c5c48559167a27ccb6194d900fa01e40da85270be92e263568a8d0d2617dc5c48c491766465c115841d04aa117414583c123761b82b85d6df16455c2661096e50d3a1c64b83c37524655c161af869318425b9434e87330e3248cc5539703adca1ccc1b2918315dd48ce14d923329d54cdeb2c83ef253a4cdc09a9202ae0312fc79c56ff8466565ab7ec55916455bee534855923ad5be6aa98538addb0f1434f855d2dd95bde2438fb123855bd6a7b86e0ade7443c03d952d8cca1b8241fc69f0d8a1e2c2fb841f2326457446d883f234654b495e51638e8e458ab78c4a3078a155c26456efac7e4dfa97dc78b0d86107c47c886d12664bec1a256ed891a462aac0c3c52b024c8ab75c387175d5ba619283a4a353108c36391a8adcf1ccc5a356e58e661cdc5ad44db8e92136ab71c73316455b862c99218adbf158c58156dd8ac6468c2c187a0ab07560c4685649ac9206d48874c218e7230843998b4eadb7232c8c4914eadb310cc2a656d7885a1532b6ac6d70d315b4e468889f25b15b461c692408c5f011c022862ead9f00cc01b84caad9b1f3c18d56c9a93a1b82610d6c91842)) (q (ReplayFast.packedGroup 6 0x2d1a786c5910952597497e834d125e3c1e33987ba993332644994efb854a1c9c91d4e7b86ea5ba26ffc7952b5e15326f4c7450f7533160fe9504997b4e348b595c8995b128c94b49c584664af44e29156889f1bc437286eb0de64532225c44f0cd6112a654c6010bfe1992648c92519071a4c97f4c6da48207fa62bc69f0e4631262ad87a098431d1c2cf87ba982f08840f34c0d856a08f41ae4bc9a8d202ea5dec70123692eee15780b7064a0da417245359196455429a85330ce21bb43dd4ba9812a00ba5bcc7952af5293e1bc962290e31bd4376838310e246824fec38516f1204e2858cc50a0a32b2407c38d0f891d8679e84c121e11ce635f94ca8e6f17dcb764539885212120efc78f03bd12e63228d888923059497186f50a650b6e25481650a7102dea7480b681fb03f429c41df8b2e059421196ff10da23440d7c1df25d506962c5838102ca108c0dd81af10da23440d241df8dea14e20d7c1af018e1b1c211838104661e3c420889f0c7a4af41448477040a1244a0941bb82ca108c8ce880f23ea45a40d2c5390dea468207ec8d5102606aa05bc1a5164e02dc16d84b90ac606ec3e7831b03be03f40d28b170e3202dc61082db0972158c0dd81df0f9e0c6c0d286ff22de2d042518f15248e15e428185ec85b706945839183016e12e43e7831b05b6077c0d28c210e721bfc3b094df07ce1cdca4e93128ec356843b047378d5a0c34a6f96c318920f9a0efc1a5149e2c1c38c80b718420f142a781bb2346238c45a92c709721a74b6e835f11b6460c3e7831b034a17dc37f8ba90e6e2eec4fe8c1705365af4b3081b5036617ac0ef883f234e1b825ddc35f158a0fa48168b1697531a74b6e8af306ca2aaa39bca4f0e6e15d2527c0b7034a12e461087cf0636159416d854f23061d8634e85f70ec22bca413c69324651d863c48b41162e2b148d495908e67031cac885972da5192e20a83f28c7b17dc606450d885a1ab4a9a86df24d61182265c69f234615745d443e98f1e1bda1f3c6ad066710b42b2845c85bb09749ee42d78946491a0ddc7330972190c0d280b718421ce439b82b90e321be416b82dd0d9218f4320863b17760f649f281bb0f9e1d843b4876719120f9c1999535228e0fa463d85172196182c82943e98a5a320c2c992752dc10f9e52783e9189a0f9c37143e98a5a11a4371841307d2170447c41bb878a128c2ad869d0f12192c3b087671042130c45988ad11621a4c44a88cb12464c8c953931f1e6a1e840dd80e1049a209c0eb42dd8d3a19146208c910aae128c1e28767098622cc4588693112a248c991961f05ba4c7a16bcc21016e19140d282d716b10b763d0824d17350b5e0d2850d177a2d0436482d70b4a0b7216bc73317761b2432186ff09960b5c2a286830db1132e26581a5162d132e32184cb08665bd4a9344cb8d921bfcb3782dd0a9a1a0caf442dd89721ccc5dd856318420f1439c86f90c8618ec9f281a5016e15e42d184cb18ae0b5c3b4832521990b5e05b876709720b5c16e4bbd834a2c9a399c643177a1ccc25c8c21016e191432181a50e3232f46488559179232a4ac88c6c9953190cb2b4bc98d3a1e242fb88d10d26595cb838c6d1736577c5e44733816e30840d286450e662d62481cecd0bd23c1a399c6f90c861ccca6648938e864a0a399c73927ca10b432186fb0d5a5a24230450d8972069405b96cd0f9e3222265c5070e864a4225cc1a50e6e2d7a16bc54f0a060b5c0d2873716be308434f871909710b5e0d2873716be308405b86450a9e107c1e2869f034a132c449844d1bd222cc3499323049a0b5a265c35f1842190c1e281a50e32220c458932309963eac0e7811705c605844ce89a1166a144c37142dd984202dc32286430a9e1a7c38c82dd09731e8449188b11bd10b762a7841f18420f1434f843b034a0b74226889311623eac65491291cf603a477d84712262168c59a42dd98420f140d287390df22d6416b86c90c7a090c126863b228e4f9483842d796b259dc55540fd8e32308405b80fd0dda1d8c92340fd98420f1439c843b0dfe1a7c8d188e3112e507c78693931bfe107c22680e10d26245c45a88db08d202dc2fb82b90e321bf437d86f905ba491c264850d0ed6433416b82cd21e641cc126881f01fa047440187fb105206ec0558903010e022485291c51df90b762e180b70e660ae438c84a1094e0b74265876f225e051408e87ff1bb6202440a81b1205217a4899846b224a4fa40978fac85bb02dc3b584b9219a0b747a74f0d88d244d49f283d507ae44f4013807d08da032c7864de98ac6308438c8789016e0f140d287390df2190c32287610ece130c37a899d13422d64b4f86e10d92168c14f82a10c7647849f04ca9834a1ce437f93e5076a0f541eb8a7f0df220fca668ca897775b4458381a5816e1f240d285a10e6e2c548fc80b7177606942c6831b237615e439c87330dfe10ccb378de922f245628fcd1f9177606942bc91bb0dfe02dc2c6831b0e6e355c219966f0d9a549c242809b02de042c39c87330e021be4192831329ee487c37051f9a3f202dc5dd81a50b1a0c6c8dd86ff06d240b28fcc1a50b421cdc58a4de9a6024ec4b438de92cb1478628b81b30be546ee0d28599016e1cdcb225159ac9a5bcca9350958d9a1212129c25701be094a841c55d1609142e285831a976f) (ReplayFast.packedGroup 6 0x35a40a184810072024c8f480f724b6371c162811c890308646cc81f3104a0d042498d8519c212041ce8dc68927012411181f3193e17fc302803d282e079c9a382b90486338424994350276352c6d68d30890309349a443419bf217fc30280e701b603846d28cf719c2496c9a393451b8e3614121934883e707cc10cc2191ea90b4e1cb8de483e7366438286870e160bd46f287c705ea379441785ff0c0207cc0a181471ad237eca5794571bee008c1698e030ef2106ca3542d3a9624d8467b41f385ea379441780330bfe1814405888928fe380c6d8959d03e606e46c2803d282e087c0f382d32546371c1a08cf701b20354a294341809618043018dad1a960d0457686291bee120427983f883e707cc0fa8cf70c52033c2408df6a8ff202c17a8de502a6012c022882f044e51fc6c281b903e633dc0648093002a33841fd94cb0fd151fe11385ff0c0a00f404283fb1bf21fa407080e728a733849a38da49113016c10294fb1b49202e0a9804b00fa202c10182051b0a495c6d2480b81a601f402285ff0c021fa46d88e0328d61de46fd840b1bf11c2e6cc8045101600cc38287131a620c5c09d80f9025e13341cb8da5040a56bc700870b11120e6467b81831ad11c2e38287130e16180437e807d01a60eeca3f87e891130e646b480e302f61fa46a58df91112514aad7c4cd0c02180c26884d51bf65ad46fb559d808a08243f454fb902a53ecab3c3a31ad153ee0d694050361532e0708df8a8ff37e4a29c3ff1bed510e04980d3019150663228e029b630fec6d884032813549c6fb53e18e261bf49c082e726a94ec642d831ca6971d7c5f4841b0ed637ea9a2c09327b9496e04980ba9bc7050c08e47c79c021f1c3db827099d7378c0bd817d19d5495638286fd0efa1dfc0ad91f8a3b711842bb4efb8d1e19fc9e98461002a02ea6f1cd27031e33ba6eac03b0c0a180c04d8105005d373e117923a9b97056ca3c94529b872b745af836315e52dee5bd8c272d1e301a6d8c409081e37ea6cbcb2716be157c5a54d93a812341216ac2d527f134963948d249a03089c38286fd249a557a674caab15e60d945af42718dfa09c48da8ce904e21bf48da867f0d0e340436f4d61a5fe586c9c64d3f81e2348e00a919e99eb106c5f4c22519512dce2ff8605269527a667084431bf109c64f48271044e1a1c34885ff0cfe180419683250cca34fca0b807d082a106ca168ce917a64c0c5b98b7b1afe373c6ea8dcb008e1b7c9d883a31b2e35841018be908d211b40678cf499d31a1c33f925a96e727a41928c07282e1a442ff8bd32606348a138c9e929962dcc1388325199e36c46f1427193d2532c3488271064a333c6f1930316f509c64f486910cfe0c9414d8ccf282e09c25b9c9e916e6333e343867f24a92dce4f494cb0d221c4c2ff8de31df6505c6c98b7328320d6c5e98b7b199e301a5bdcb7b1b852f4e348867f23b52dee1b3836517a52dcea6589e9282e364c6f186910cfe33a413b824d17422dcc9818b7a9df70c944f44db1a82e4d146034d3f8bfe18041138d3e99bb33746e384411b9d34fe20c86649a4b1a74b6e4ced9a4a33b40c18d3e9af3106c6544d0b80fa01ec65449e993d2342caaf4d23a886309a685c7050e2655ec1cd830e93d3348c4f44d018e0a1c4c1c9957b061d27a66d895670e261bf44f482e928fe0e4ca7d8d0f27c12e9e106820f1af127a677d82431b62342ca6587050d221c4c4f4837d071248a4188830f021647a404d957b174e3d5410d8d00aaf7180430281d09df7559c6918efb155551fe30087050e261814a3f4efb8dfa3b8456e4d23aace532c6918efb16bd348e15c87050e261804302838906220c3c7e48d232ae7086c0ff4efb8e0a1c4c30086051df60dfca3fc30f03a20eaa77dd47f1df62b12689cd831b6a0b0c6894efb95e61a4433f9567053609cc2ff823316a636c41af86870cfe1a7477d854f0db60eac9f0957311ce3e02ab9d651143151fe15c837d1b63559c38986fd05ca0eb49ab829b1b6251fc5b94db18e260eb49ab869126061bf4ab382e528fe1bf4ab3871305ca301c5e983651afe35846d8820d1b9e178c07281a8aacf17fc302955f043a0a6c0f3555f8d0e19fc36f554786ea0eb292bc5ff0c0a00f410e925703cd549e300860309d60fd2a7dc6870cfe1b6aa65c643296f1a1c33f86d8a6af180430281d126ad51fe7e48d08a887333c5d083611afd333e66781d51741507e07191cca8270b0c8f948e78216239a9f0d3572763086c7aa464b8c02180c32553818bfe1814130934b843a079a989d56710d53836152872b045e07546958bf9058d37d61078e0c9b5b042ca214d019a0237d413f8daca5fb32245a3529796ba2d4c3228b58a5071f34ab94c898636322293bc31b168d49d63a29186a4d715fc96e5233805a07f41f952238cfa53ea8fcc6610cc6021289dd1431e1611b489d4abd895a2af28bcc755095a45e28f0c6cd009e012483951c5882612128ddc6532b3946a601e947ea33b0db468c51798096013c280515983de23ea8abc75d05621c5a8a6c385265e45ac8d041a7870e069a89ec0bd01821abca345135809e52da65fc5810b1a32fa897c2ad2d8d44a61c292faa1e31574b4e50cba1e63cfc25f90fea0e710a424350718e8e5972829c37922cd40b62d587c29f5705f477a4f4f8f96))) (q (q (ReplayFast.packedGroup 6 0xe7c1d18dee98532ea43e88c28987712ec5924c299ad6036ca218cee822f00e43028603022d2ea65d480e10fa235ac06f8da707462ea407080df26ae369a5d4cce501ce33643e88cd707464d5a4fcc15728b51f46a1494430fa106e60dc805b106607d24aac0e303610a3e38286fd051d1ff64aa87fc93d34dd43f4495591561272444c2271a2d2026025880890531cac4fc4803808e01146cd47d181ca33e208fc5d1023d1f060a881b6851b0814125827d051900ee6848954800f001c343867f00761b622d5c5ab036d18a61b287a08b8b128426445858d221c4c33f86fd288209d41d182e68ae71a1c33f83a10dbd0a3e3bf81f18d0e19fc5f486de80230044709846d1c1507460f881d1099e134469941d19c0e135469b412f82a24c5a049c04b02160a3a01dc5ff0c065272008c47108e63812003c5730022352c003947b1a29004601d8cf70ae6004404985e902fa35a2049c5c5007715cc008803b1a62024c70085e9025d024e0e88dfd0092001c68a8dd51a9614bc33f868f08ba1c442a580e913d22bea01dcdf90092001c68a857303a237f400885c30076040c31491e91c02021c0498ce113d2038405687fd115651dc6fb84132a4d04be0978d688ae707442b985f5002115ce0e8867f0d1e11746fe80071a2a1bf408487ab143107460038d151a1e15cc6a5801103a235a42f38e01032634c22b9c1d11ad2001ca8b8d1483e7012c02784fc83af31fc6618c8f0aa232ea08bc049259d00460038d1503a235a40ab8117002207cc29e8d4b036e03bc07581d719ee063c698434181de06da0f9c0071a2a07446b480110d1e04220e8c0071a2a343c698812f800e34540bd81831a960d0467b4011800e3454343867f0dfa00446fd815b100657e43d686d90dbe106c1128efb0add00466fc840b0a0620a409787b503e6001c68a87050d0e19fc30086050dfa1f0436f85dd002207445a38d990efe508c1cc8d85285a35a4101814b01ca019445588d7093a1f4421d87990b0a15cc6fe480383e61a3c33f85711bfa11744014829825e1a1c33f86d90e0a1a1c3e0875f0cfe20a46fd876b1b720e5c36f4829800e345420d9432825f04bc138880b8f9a0c6c58e4809820647a2401c58518751ffe2ff8601284d16de731919e825f1ffc2b785b7000e345438286870d1e1c4433f86fd100652dc325812f168e198c33086df27a6372c27e877f009646e2097c7ff000e345409794049007001c68a868f0cfe470cb2b91e1044a4f4c4018b471952482ca024803807619fc41d91b924a916de3ff81170d0e1a3c30086030b6e15bc8e1965728da526c243829b28c51ffe0f9867f0dfa37f43d594c68c53040ca2b41f383e637f42b8867f0dfa1eb498283770c511f1e077919f0046408a0f9c1f329a91c2e33f93f08c532a7c2ff8b390c0a2b440f581d51b0907ce33f854f27e1045e34787111c02045c6fe854503e6352c29785c7166d1716700819719ed07ce3478711022e15140038d1503e633844d18dbe83e7001c68a8341014e1a3c33f811708ca33dc6fe8e010d0e37e424489e90b8a11c461441179c02001c68a811703e651ec31441f38e261bf438287111bfe045c70080071a2a07cc2e78d688c53172c6fd43418092375208bc1171c02001c68a87050e22343c69884fb2b5e2caa08bc0071a2a1c1438887130dfa51ec6ff81171ad207cea0e8571271615ba08bc0071a2a51ec6a5817b022d075e0ab803b0096040c6c680eb036d04be347867f204615c42b78023260a118495a919e822f343c698400b8a1e142c28840078016001a008c0450f8d002e0f98db9022e083c1068da527c23612003cdf903e636e40a280071a6203e40088ce1025e047400580e726ae3692097c1f31b7217fc30282b905860b046c28dc704d607aa008c0071a6203e40218df903e636e40a28117006617fc30280e10016047415c82c31b0a4f84a0681eb1b4a50ac12191ce801703e40218df903e636e40a280330c02180c3ff8803101248941fd83ff1bee0fd4266812e800f37e40f98db9028a045c01987130c021bf4025862906822184401870b000e33dc02087e9104a002c6c282e90586517408e8d4b01ee00440eb81db051e33841248da515ae0c7c9a59418851f181430180391751002e6fc870b006618a40f98db9028a001c67b80410fd2327c1a088030096045c34385ff0cfe1814301803d27c20a3c15c811d01ee002c07d802f1a96025467080ab0486305c36e428f83e6045c9f08da5008236e40a280330bfe181417681eb1b32090c14740079bf21c2c1a088030c52012c0f98db9028a00cc2ff8605101636940038d85007a36b46a580fb023a0ae416082ed281a07ac6e38d991c06090c135959d19c2327c24940078682200c4058da51bf21c2c314804b03e636e40a280330586517408e8d4b000e00446d687e900722094670824903ad202e0f98db9022e4f846c2945d29ee352a385c0d301b6038467b943b19c10d066fc88290e16039c1a08da50f8f55ec6cc470b806637e431481f31b72051491280451b32001c0f98db90bfe1c2c1768d850586254a385c2b923e518a61fd840b07fe50246fd44938116037c05544818bfe181460b837528190b4e22180b083e7557cab381f319ee0624169421981f6378a0f9c1f3104a08646cc83411bb601242498d850746) (ReplayFast.packedGroup 6 0x6636491ba802f263447b87cb131a1e6403386af007e187c0398071003201d403b8d370ac61d441968d4b136e272c4f08a6f258224748c48d3b13ee0abc47d801703fe14543a94d4b931a34dc039807100ea01dc4a8879900ce1abc2c18944802f01cc00b83892b4534de69b898c9a7b1c942ca96fa931b1f244c64d3b87064be269bc79900ce1ab44af4d338ab21c9435191d711fd160e1e285630b051ef60b787bc8b074b042c191649a631d34329877a88cb1ad401c803f085a15a42324d218b22479a68ac04324c10a9e153916494e317dc5384d118496412a248d2350cf2124267cc6a324e133de0cb818f1f0d33c676781931d21335e2f287be989f3f1c9958f7e976705941a3c3470a6529ee0a48f32944b0f748ec4a118d4a373a4eac5f70fce20dc69549d18e52491a4d7d2ff06c227424acc75d016e0aac5bc46dd8ac657da31cc3c522c9137e39a95c2890716642d08a2488fb53f431b802d03fd0ecea5f846d1a21027604e86ad013a137c35483b31f6e01147c68483013a1aa48a38f8b08fa390c22089af142209243058f910dae3efa241c6af013911f604e86af0082518c75243b39f5e027e20883b2813b120c0208ea5013a01ec03e80451f1a137c69e8d3b08fa48cc0ff8639013e0342241c0411d4a0274076807b008a3e3426f868d038e07fc31b86dc813b010475280451f1a137c69e8d3b013a120c6e8409d8196009c012809d013e18e4ac983f2904f036ca5c4107a68202dc0834821842e0e6c02e47a3a4ee2c72318c25d25410b5e16b8ae929d22bcc3188aef0e5e1d8e3e58af08c631d8c16bc63105ae2bc2318c6f90c622bcc8ff8ae1016e2b1c57187a30ab256443f2892725825a3454a47a3ad8a2b9a318c959152a0a6c3708719016e2b1c3188aef0e5e2bc4571873115d6208457287a3104e2b844ac8a9505361abc5198aed07ba12843a3877524924cbc55749598c622bbc3d1882715c21c6405b8ac70e5e2bc4571873115d62084572824303aa0d9c1be89590ca619849cc8aed07ee0f7482e49598dc2256c4ac829f054207b452a8aaf0f060e5cb1948278e3202dc563872f15e22b8c3988aeb10422b944ad89590dfe1b34a9a8a95104e2b9c2d2916f2cde4bd4b6089d50ee64f22413c36723ce156456f92c12cae24943218c829043256c4ac851510422b842d492f49043145434e895b12b24bd42d18ae7125a56541af836711a2209c54a47a38c622bbc4ad89590af2167c9d68ae48c630b5c3e48af085af0b5c39a8aeb0bee1cbc57780b7158e2b8c318831b0f462bcc3c58a4f152a1a8441086cd0d922b841658aed04561914b0488db11b2464caed8d8915be2ecc57348218d561b7c39a8aeb05ae293c54a86a1016e2b1c0ea86ab0f620d7c57186fd0df60a2c5e4830d05962b7c11589db26451e8e571872f15de18c418d82d70d561ec439a8aeb0dfa1bec37c91b32d8a1b2c2bc8ae71e2a2b7cb288bc9061918c6397863115dd0b5e3978aef05ae1d8e57486318f9a15eea748af285af1cbc5778ae30e6a2bac2b3856b15ce2b7c16b85791e290b5e571873515d615ac56f83c50ace2b9c251878d0f4e1e8c2a7872f15de02dc56387190dfe1be42bd8a7b189e18c416b84f709f64f947e490f71ea61d8c15e8820989f2b8c5758adf0c8a2bb436791cb15e62b842ca8f1494f715ec3d1872f15de2b8c39a8aeb0e32140c53d82d70c8a313c5764a7b8e5e2bbc574852127461f34579457b8e5e2bbc571873515d61c64321863127462bcc2bd850319ae0b5e2a782d68af7190c31886ff0df215ec27b48af8d3e4142318c54f0e5e2bbc571873515d61c6437c8ae50942141c9238adf0ad62ba43e691b315e515ee32187a70a9e1cd457585f70e5e2bbc05b8ac715c61c641ec863115ca12842838743248e2b7c2b5856915d2148457393510f1a15ec45d9101115e241415e84c48c631cd4397921f082a1e8c5778ae312b6256437f86f919e213ec9d18af319ee199431886df0f9a0c6c2f9815114f533de39793a315e6190c577822719ae1be42a7873515d61c042b3856b15ce2b7c25184212346236c4658531061e0e342cc8af299e3190c2a7873515d61cbc38c850319e201fca8182d78ace15ac57382d715bd33c63978735082a1e8c57786650d9e18c457986df054225648d3851719af1f345744cc38aee5b5c2b84cbb997644b42369126997711cc238912298ff19fc37e87ab034530a61ba8126975336a406c8cfa866730a45d480d318fe335c65d8cc3000e0f0438886910e2619fc08b80e9022a55841cc839f066633861ab817299af034c00383c10d1e1c4433f845d267603a440693050a96286470880db19f532ee6148ba901a61a3c3888cbb2676203498285772dbe15d265dcc7f18522ea438286870e2617fc30286fd19764d1c1748cd70ad617ac2f3877f0f7e09c41d08d0917c60e6c66c4be397c61f245f24cd98e0a1a1c3df8271000e0f046f587b71a42386a66bcc2901a606dc61486870cfe02040af828f0db132ee5d480d3287632ea63fcc291752034c38986fd18fe335c011919f283a4e845d48c2918fe335c0698023017a1a1c2ff8605268e594266bc1570e2617fc30286fd022e049c65d934707420b9263fcc29175231fc08b8cc3874632eea188cf101b6369a63fd42318522ea406986910046)) (q (ReplayFast.packedGroup 6 0x41944c048b392ce108401880370aae1cb47a988b3112a1134353894290af3b7401a8033140e2834940919920ca153c1af836d13b228044f582a510ad3e267c48f55006200d44b98d8512cd3e2676e895c9eab159cb56485789461cb4ac688570591361e6c391649ea7128cac64bf985922fe412b4f339162214cac686f505913c3601880372ad13bfe19d878284a357841284e7f806a00dc4d2c7230c25124e06f8205134a124a404d137088239fa00bc0171011340600b8d009df3005c8fc4ef7802e44d2770c01727ad3b5600b93368dc7005c3714e63802e47ba72ec0172aed396600b94e09caf005cada4e45802e4aaa720c017278538f600b92f49c5b005c93f4e27802e4eda70dc017279512c600b84b086ab005c1aa4db3802e36ca14ac0170529338e00b8ce294ab005c52a4e13802e4932706c01722a1382e00b924a9c0f005c8a94e03802e480a700c01723e110be00b842e9bff005c8a44dfd802e469a017c017005d021600b80849bf71b146df48f79bf623dc8578441214923de22388f69bf7397472c843f1cad37e62208e409bef1c243bf4deb8496091c7164de582ca0e14937879d1b7d378e25984ad07f13756a2487ac8a1b1a342864dcf8e9e5aa26e5c5a920012dde2148b76950b02dc5424a7da0ca29f2656c78d1959119615284649b8f1d1c78649c5870227120ddc381037524b6392892c970b15445c24dbf8e8e54226dcc551261132ee39296fa94ef56845af48298d4220a252fc6cd14ed1a5634a8a5e8143028465d4db18e1a041a413c041104d26be11789ae9b5b0d8470646298d4a18a26d3c15128b53696302915690e31b1443849fd8d8627f26cdc71f258d157e2af90829b331ca4b7844db8d7e136a6c6c69f2d49361634f9580945b0d845164d698d3e5532004c13b00111d5607d943e895f1d5481643eb895e0faa6a5c0b72561351605b920e9a7702dc77042e5816e0b92175c0b705d50b9e05b82e68e7702dc39d409d808602722d8c5b122f134de05b8ffe9a0f05640ad878299bf0a6c1b59524909f1ca44274b778d9a574a542c2ab2a7929f61bb9328861b1ab41864a77885256ca539c6ad2c5d29be392961294bf1a1493e4a5b8f1a3e22525c78b2cf927ee39589fa94770e1cb204a2d8e56351250dc683287111ce3c69596823b1aa4a86400f802e106c1128b76801303e408e4005888200243fc80ad000a003c2394a0593a60eee31b83ba93a702dca2c47bd86ce2b723d9d30b2b0d120e18b830f021e54c2130c0172bb23e02031c049009e018c24582610b7610ccb3f426180c609848b8897684c325fc24182610aa6154450242618042120c03783cf00c645c413047af8e5e1eca130c06b00d2012402581b7134650944b0826113561ebc7f784411c891ebe024804b02f614a60be8ea28907478403143d18cfa1a0c2434063934225fc3e6899112fe1f2c2c680630906013c010806f0f5e28b43618019150a1d141e889d3018e4cbc499889f1a0e286c216934287a325fc3e584830f5e018c53e8a2d004201bc35683d1143612342948a4a8f5f007400d872f2d561ebc341836d0f7914a62ae83c522550986024804b20523bf40c18fac80c725fc3e5897f04c2018c51685890bfe120c516804d0096256415583250a520c4c3a88a8880c71ac40314a27809e012c5134261945e098422f8a89003e01b432c93bb12e9098651792811512007c036865912ea1b8413081e4944f12b45134a2f8f9a25fa294c75f00d6013c024806f0b7e296c29485092271289e3a784fc93bf38f42218fa8936b013c02584ad29a515f60c481851d49120e0358069036e16f42be848300d601a400f806d00de28bc52f8a2719be28ec5398a4f272e4a0453b89b503ce277c53781d520f528ee2ac8a3a94ef01ac034804f003e0124036806f149e4e5c94089b503ce277c53781d520ee11b476a4a2f8092012c69b91430bc655722beca7714da28bc2be8cdf1a6f176c2eb903499bf013c024913a998b23fc9cf91a29977005c11e92a89953595c8e186ad08521b343018601000e526c1e0848728da4f4ca1d4a83802e595c8e182250d9a10a45018485235e03b420a91a70dfa1c443828ca90a36283c27d42e9816e0ba2515c00719be11046f349f78d5a31f24f4c6571455278612584928673005c19c49d5806227a218ec14505860c72166c717059a3ffc30d946b0d9233124e5c0170e0e1dec62f8227253d26de00b81b32495267602e92ed062126568888ef308da445a083c15b020d263600b95d916f105e6013817893071adc1378275038607a24bac6a90cb253fa4b4d1171cea110488549638e4a15648eb953e92bf11dc916955a92971ab44a2c6c909bf195436c4473806e1104202928488cb1c9c1b1963a80ef11cc85440758d2e1182039c72b25c1005ea748017133901c665d8ef91dfe11ac77b403f8d561b7a01cc6a113a9005e01c8016807b1b342d28e26807300e44c689448073252c01e822b09be1e2c01c803f1306257c4b485f70d421194a36897512c6565c46895e70a9e2a0a01ec94b04561b1426f878b00e601c401c803d007e01d403b86a7130625a4b1c85f7078a25448b281d511b639443f3843d20dd252e039807100ea01dc4a5498d8536263200bc017132926361bc957091ef110c85040678e5e4c1a00bc01712d1) (q (ReplayFast.packedGroup 6 0x1ed42bf833d0a5a0e240f084690b7a447c2eb911883c30d342bf89350f9a1f2c49f8cab055e1e5c29a8cd10eb218045448c6f03c2324c39d8ccd170a1c5c6d995b7188524fe2bf89350f9a0d343e587470f761ec63628bca869b1aac19e87ab016e1ec4b5687cd10de293c1b687a8867b0d3419e857f0ce524f673b824d20d919ce03389350a6a21bc9de963906da19cc48ad3bd0d56245219ec33d116f1f34591434d8f9a0d3419e87cb19250d3619e852d116e0d343a685c30f961b2432986410ada31e44a596a1065a382c28d8752869b15fc49a85350b8614b43a395c90f761b143e5834c917f2ec46948bb8916f1f2c19e857f126a14d4647434d8ada2f1c329965717610cf62e1852d0ae222dc1a687cd067a058c99388be867b22dc35587ad016e4ef42bf89350f9a14d4437833d0f5259dc5aa48b78afe24d43e685350b8622dc296856f0ae21ab4437837706f219cc48a87a9954e2b649c68aee8ce72bb456b938d15490d362e1852d0ae219cc296857f069a0db43d448b78b8614b490347a9916e1ea449a87cd15de14d457689158e9a194c519839d23f522de2e1856d126a14d457687cd0f9627dc6114673869a1f342e1852d0ce61f2c45b8915184627dc2b64915916e0d343e688bfa77a2bba45bc7cd0ce60d3445b93bd0a9e3c048cc85c30a5a15bc5a7857f0f9a4ebc114932525ba23444718aaf1bf617dc1b893bd117e2fac5b886a108e62f641f78b76917f4ef455385f70d424bfc23986432cae2c4a45bc5c325bd19ce1a6854f0ce6170c29693bd0ae119ce2bf89350a6a2bb496e88d111c619cc36287bb0f961bac66891992c723c049d78cc917fe2e145cb82290d424bfc61e84730c86595c63446738afe2f1429ac6bd1bd10d362bf854f0a6a22b4251893510de22dc1af88bf0ce61b1435e86c3069a1ba415182a50f961f3448a8bc7277a58e45ff49158f9a128c2a785c30a5a24542b68bcb0ca624f4b2b8bda922b1f3448a493da59a56148ba49158d564ef43d680b7174922fe2a784a30afe24d443788b706be170c29687bb0dde1d1439f834d234208bc45f8571277a59dc5b348bf8ae24ef45e248b7868e0d243778f06916717dc16282bd2a9e184a42cc09f1936571427b485786da459a41bca0326ce573a368c6ab0db119c63c886c90d561a620fdc1fb0cae5792258ce0b0dbd10d63ad86d10c8248040fe862b096210d494e462b8eb61b443208ed487171e349734251871630e2001c00304a20d7c338836b06d2264c4a1894f25821c9c491862b12cd19c64ab8251106e0dd44c98979129e20fc42a86930ce226043e58856906f09441af837d1326250c42c86a5066a02dc018803504ae20e441b8a8d1106462449286710f42499c37488b3149a1f2c51b48b38e9630e43be837f0cb20d144fa4859845e08ac4e04857ad76266a41fc727116509461af837706da09444b3895700ce00c401a894f0e5a18ac41c895d12861a9c117825684a3019c3979237129e25e44b98967006200d401b803309461cb4264862b116e20e446788592b7e0b2415289ef04a226a2338c035006e1a744d2462d812a05ba315c03500663cca308c6bd07ba166c45f45c58af217c21e6c7310cb21b841e68e0b0a3e3bfa02cc6591869000e00180591301112e3c484a324f229a202cc98b0cb24f144c540578a2a1d3c69a40538d5216a48e58a410cb626dc9d38e0a8007215c308869f00062a1c3918e7f11c622d402980571489014e34f8857150e39fc47188b5112e1c8c2e18031006e29142b1844b1e1a014a001c6110006261a029c05300aa0164b678511118e222c24d4057806e00cc2e24003a9d220fc391869f1cfe238c44b88b5122a239442c88db11b210ec01b80330006015c2e2c5630b89015e26687230c0e24fc52686bd00ae147c28e95c50c5607bc31686430dc518ae3a8832d006e001c47d89f11166277405b82ab03961c3c189937705ee32c202bc32d2636015a001c915065a170c0018a4d14621af428a92d300af1e0c4ee8643116618b48ac89f08007014c02a805900ae00c401b8563089a3c34b6786710a0614443c188c70c86000c31549158dda1d14a748a4d0ac6563241fc857006200d45238d8526461ca453388db11c6455446c88b5128220fc4e48a8a907f0cb43c186430ea21dfc42b89cf122a0f6449e883f14b1250601b80330a06145426384a114b118464c388571316252450b80cd0d5a273c4ec894129d22a2c3a28579006e001c99783871266184451484292386595c3668fb10c862a3a308c69314ce1e3401a803708d2108c2e0863d25a626e44f2829b0e561b84321861092832504a878a8a928325044f58a590a2a38f24f5c9cf13b2299c30384a90b2224f4196924907ba5bbc51449d993922a2c4f98a59128224f449988ed13b216945148d890c860cb470d49d9926222c44998693006a00dc0199211148e1bfc24f87070e52131c94986109393169ca874949930e00dc019869d0e4639fc46d88e322aa22d44ae896713b225242818515098e127c2508a532422169c2bc89c892931a743918e7f11c622d44f588db22aa261c2f68579140227cc2d389c9129224f44cd49c9939229743a2932e940327644b949eb93b215944b949d98ab23d4a459c03500660d8c96d485793163d544b98f551f12215c03388b3129e) (ReplayFast.packedGroup 6 0x410402383ff01c2081c4ea4235841a08d48558e5f1faa42c402383ff01c2275211ac20d046a38ec7428e810586039c02383ff0a4908d6106824901be0a4c42388452442327c19182590586022c78b4219a0ae434c86c8e671fb241fc846804707fe09242494175837e181c033963913d64e6421d89c9277a1cbc3af879902ea1d3c3bf9341096e086482b90cf218e0e4c1ca908d201e082c07182351cce0924149838f288908d6a3190d91dc6178c41389390fb108669de89c92c721cbc0ba874f0efe4d0425b851b037e181c03389eb27321984331875f0ce608641ca83a120da427410682c3064621844248235049239dc98c801b292508664f5872f02ea1d3c3bf93bd139258e49a084b70ce6146c0df860700ce4e6433086630ebe086481589e31ffa408410683930646401c4308849046a09247279463206a209c7674235934e0a4c0698084843306fc30380672c7227ac9cc86432d5a15a404789c9277a0db43af8799046a41b41c9904b041e038c10c8d610526213446b87d90bc641ea10cc32310ba376c10c81731fa508d604789c90ebe4ef448a835f2c720834161832310ba21946ed882511ae517411a8349247e24dc3cc87d30a6a2b5a339d639277a4d040df860700ce4e644e4875f0f323c9c7a6820d072a3c84190886511ae1f642f18f5a896f12dc0a281491e9a0e5479044b7a18e3cdc1ca8143201d129e0a2814d1ebd05d697989eb0cc224541fb81bf0c0e019cb1c93990cc6190cb5685691dba023c4e4875f277a153c00187910ee24d048c68523027205540af93f7133a033c25b84a702ea2b446b08a9e82eb5ab42b493bd06da05cca87808f02ea56a44144175811e27249de96ad0a9e58e433987e502e912de0ff82ff005a00a425b937282eb05d48078f9902f63f620bac35f02ca3c5c0ba92dd17b920a67e8862f9eee060c75d44c5971e35845f844a7813a41b482b90751ffa41dc820839307fa081ca0f904a894b40847d3817b1fd106fe9e381bf29d22d4a0dfcb1f00ce2a8c04789c92d5a58e448a8b4d15aa17e43a282a5271a21ac91f8cad126e2ce429a85670b1a2d0a047c9eb0cb24ef41b68aeb277a0db4b1c8ac7277a0db42bd89eb0cb2019cb1c9399139e4ef41b6891515da1d7cb56854f00060d7c3c892f3152a1af43a2878b0e52190c2fc875f25fe1a840ea88db11c6239446c88b5107a18bc49d81ef098a1bd425284a713f620a45579265028a08ac0df83210fce095c42d808f0fb51316281832d0ea2207c26282a305760c3c1898d7b26ed27ae397870e93cb0e4c61c49cfa77a0db457149c9a77a0db41bf8c391392273c57949dd870e2d8a4ecc3871745273e1c38aae93930dfc61c838507022b124e0c751133926e65418ca92c4126de36693e28397343c0e549a9a0b242e41618f388397072c8a38472934b32b44674987836a06cc4c38ef90a3a1b8a4c3c1b503663be49864981816e0c9c3be4979841e205a239c2ab064e0ba21f5cbef08e62b741f58a7c8663079c198968a92e70db42b787a488e70db48cc847292bb3d04161906288e70db49de847319be0fac1b691b50536548c69b86e088e70fac5f784731681253e2518421078a4c8cb5c853311c61724459c897089111ce5f7847309462c9a239c473129d14ce1e29245264511ce459885907d64c9c0b1895d0ade22cc5f78859264e4ebc0b1895d16a61a842fb92fd0452153c2c0853311a21a4c97f864311ba11ccb2b8b1692bb2fbc42b8b5303aa35a458348b397de2aaa42cc36d0f490fae1b687a517de2c9c1f58bef06da5a6a1f5d32706da259c38088dd17de1cbc37c8569160e0f1434f85671696181c4ae82b90a7a506c459885907d62c5ca97858b176d22ce5ae850b16961cb459a85210b0e12843a18e1d220222cc7af43eb8a8214f44b38bef0df226842b4860710b20fac05093ae92cf0db48da495dac722fbc56e49578ace4e5a4a7cbef164d252e1b6921a92931da48e6494387a21b7a4a0c2a514e124fe20c83b707a52426111821f04dd22fe07d9412908703e4a1f47b181ce1272399c4ad0b5e18aa2bfc5ff0e621c5a26bc1d70afe4a3a1a6c2ab05c90cf61c1932c83af1f2c0eb41e18e621df20ebc1e1069a0cf449a857f03ae24fc26b8bb12b92210a26bc33d069a07840eb893f0afe1ec45d5838900320f6432984692cae22fc5d687470952154c48488cf117a445c2ee84d683af1ec40f0834d067a15fc49a85350b8614b436287bb0e8e1ccc57693c711f63c041c48ccb03ae2e648a3906b1776075460047338afe1ed400c865314ae1ccc4a08c1518aa31e478083892cae4f1c2a89147224241ac04f8ca30c16442a4a0c5c30a5a34a46078c4b071215445c4473380320f64196875312821544399494198f2304c275838927b524fe1a6857f126a14d45ab47b183c20d3419e857f126a14d43d895c9127e2f1c421c0190ca6295c5dc8bb5274a4f1c1968551016e3b145e1875305da138c63047b18f6207841a6857f126a14d44218c6b0d92194c52b81ef1762591c8f2828b29165a846328c2b1b72312a3d8c93510de15fc3d881e1069a15fc4a086532cae2eb49e38bc31b722ed24a0c34d0afe24d429a8bc6927f15fc49a886f0f631b143dd86ef25d107862bf89350f9a0d343e581e118461ec43dd86ef10de4bac5e541e18b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc62f181b08d731ae413a4beb97d63dc475a819b1fc52fae5f88beb1d3d2fc60ca818f1f412ede7ce8ee5031e3f725c3c39301b926b64d68b8702fa05ec74d4a87898210fc57b49c984ce552a4d5c9c9135605f40bd8e9293573af40c78f78909b4034802820f150d14a65db884d0a5226aa5f5c1911ddd2f767fb817b1f790b3e167928c97b73e140cd8ecc97733fbc0bd8fb4954b2a945dc8ea680eb1a1403a4bd9aa2a2f1a03bc0771db52f1e33f868f08b92f1613682c50582410a5a6c04316992f0e20b94e29773061c787408381062ee25dec07d00f2149a5dcc07f0a4d2ede4268f74970b2e140c3817b1fa92a1e78f8e4d201a40cc7e79029205e05140238a86908f08944234bb195a62d241b18ae8975b2d6c577836315b12e967c2901f03223f3a4f5d3ff13d509de33f869104ed09a6931917705da0c4a12ec25d04d21a625b5c67f0d2209d22d9c5b3017919f633e961096cf2d9c5b543f788260fda5d1c22f28412e66701848684db411484382c31e55097e136825e8c1b1cac306962511b52e5e204840322452e3e681817f1a251ac635890b2971300cc01b80311c712d360238b4c96d72dac788813f1e31291e0198035006238d206ec0dd148d2e1e75881831ed910c60c58e8e87eb1224245843107e92dde01b80e516ed291e6278a471d52066c7b14b859eca06047c84b8182f606140c38fe896cf050c5b34b77880a205a090c20d058604825b8c82503b52db602682170109115e2e78456951f084c5474a7b93de29ea5b5c145028604ec7bd4a4d880a0f2a423c049108d03765238a4d0312061474740d581ba035407080db1c55035672580d51d91037606e80e501ae38c24c0c75113012da60c181871dbd2d9e0a4813d1e252d9675e8f79033a401a5b1d26d01e904860a2812096c3013c2088084816309240584b4d80823a72552c18b03063efa547c40f286d2a2e398918095131c34381815102be13ea543c40529592a0e3c987950b7529c633f868f08c1299e05b82d10e2d297652e908b0416415252ec20d041e412252cc2c1058a413a52bc1551ded294e1578e5689af128c26b49fb854a0d844d791dd13f529367b58fc703063aba523ca47032a05fc0c88e90948f313c0be817b1d31273e52289cf02f606047524a45948a273c6784a459d523d8c0ce8fd09463110c2208efc901328c440491249463110c21f8e78800b101400247d98aa21f62514c2cf1779285e35f9390941b0db48c249b38a2a26ca503c0b70c021d6c9c74a03870e0e145574a01801a2d1a4fac0b72be927c61d7948093df051c0a5814d1e3127ae3478687090d2796202958b092910be0e08633009a106430e914704b610bca3849e3a6d24ee24eac15f0a45273e0be8cf693933aac7e081831ec9269e32189d0933b0754b15932292a741ac86282c31e9524f62b3928091cb159c92c48d98e521cb456a485f8b2223fa42dd35301e9213609689ab02f6060c75c48499cce110486c484781da0212422c1911f0d20f65748165166d149610c85251942164c65a483b8c3a4e62414c04b009a0172413c38b11a120760b2950a8fb316040b295cd25c51f4e026821b01091cbe27083128ce74c8c593460fa1e20f146c345258b32325a262d3d5098a091c1268e5e898b344472a43499e9a43b4836893d069112de2cc85a11619124e2c885951615019e1b0806688af178c2f0914088a31ca4307438f866a4e0c171810725850d261628a92854f2a8c1b08ad4851f0e14ad44259833e3da2120c2491cd508d66f58ed3049238ba10cc58d0b0e160464e41bf8e9e57743bd417582ea43f42e7901082eb17342f19014811f082c8e7400d801a4bca033c2a51ac24e34321886d10d61e0c349885306320a9a006c9eb037e58e43218915001a023c10c8067046a58e40ba8ac8846b2b2c56b841f0d4208bc3c7957911b6468c566406793d6190c0339639037e05d400685f7011e2da45b5869f16da468c46d83e916c108664f58643037e27240478d61001a05d448a8067043221b454b86930f1e1a7c8d18b8116ca2e1c20f82332afd08664e4808f054a4ef41af8067270e0d120bbc58d18a10036196800d2411027e49b8534801b06fc30380672c724e6433186ab277a05d436695ff107611a4b569341011e27243af89150a9e000c36f82a107420e4c04f9009001a3fec78d901b1c92051410682c301c20c8c43089532449027e3b886072732190c3af8177013e086483390c3058625440aa899c8433178c3cc87d901ca050c46b8179903a06c204fcf2f1e4a38dc7a385e30882377c7a1809f1e8905de5648d61152d05d60df860713921d7c9de89152d5a153c001836d2c721aac0338791087605d4234883b23c2470cb2b96ef073a0e841c98e0b273204e40bb80071b6a360c6b2957b051e379c3e893ff10060834202885e82ef1b349568bc928da5274013802d048105d619680672c72272404781bf1dba5ab42b489eb0c8605d42bc950f18b216342c084c482eb05e40ba4015802a51e40bb4179ad5a15a476e93bd02f227942de4179ad5a15a476e86ab0dbe1b2c2de4175837e181c033963913d64e6433096ad0ad210ec4e4875f277a24542a7800306da1aac3c88175293a4f9422b84512806009c015802d02f2090409495730d3212dc36a8219046a41dc83d8e551fa6) (ReplayFast.packedGroup 6 0x17868a285e12075233621188cd2ca5174e2e985db20713026767819b1f0d2fee357920497cb1b34b7b4bd79592154c5684bb99646154459e4bb58172018a5d2c6c914912e1e5c387cf0f9a2d7a5c3cb5b0f962d72524c2612a59279e0038447087e33924dac6870cfe07c436c498d9f7a56647fb491b832a066c7ba484d9ece3ab40c18fc28adb15b45d247858f0a06140c18ef28f0b3e940c48ea28adb15b40c2817b1fcd15b67ba817f1f491206108820f21c1098620d86e082431c8438f8be480c71ab40904003801a018c4bf85190006146c343867f0961094670885e31add018e00187130dfa15b41288481109a1e1403182608f0b1a1c34887130cfe14f43c2835c909b1d3c4da898d12f912062b683692682000c12882710e9e1bf437b877d090219fc28d85190ae253546dd8d8f1a3e1f2c1618cb313ce38847058801948216f23c2c3930dbd15b600186870cfe146c28c856d0dbd1bde3bc8cce8b63012c02489a301b914a61c28e8c80070034001851b0a3214a470585b100c6146428d80030a52382c02489b5074214f40258b868a5353542b880030a36146437b84e70742382c02489a30a511bde00194d50ae2146c28c83a11c16012c0248c648cbf128c8e8456d87420e4c70583478096012400d801d02de0372167c6830d161b7a0f0c6bd0e8a49a2090c4670dbd000e3a7875f06be140c00681e10f2648ac32f86cb2366200448d948b236215e426e84e709c60dfc1ca83912b8a30bc2b680190006041c95783470dc254d4321866326e60b3c37b852928c6213409085e316391bde2b68c2f0a52518c4268c3f0bc62ee21a3c347190e29245da8c4b1902304c0d28c8a868f15b4617835f18121bdc05b8717054655bc1a38feb186e0f1465b46f7aa6a0df232fc1e10d9659420f0c6e103c21dcc67b41e18dee2f5c0f085190e9e1e141ba865f016e0cd43be86430dee0d7c665800d16921d3c05b83350efa190c00685770a06157c5828b511a8227448b884a3167d1e1637b878517af2c743e58d108f0b07849e3800d06fa1bdc1af8bfb0f0a1f2ca68967b15a62aec6768ae88f0b1abc36d86cd0d76592c51985770f0a2b0c5a48af117ae2c525fdc00d06fa078437b835f0c8619645fd8ccb8f9630fe57e8d2516852fee0068b49001a196432195350d9a35025ebc23307061e2c61f8535125e45a448c8bd70e6e2fea61fcc3f0e6e332a3c2c579234a1e126a0cb0516a2132c58a4d11801a2c92681d16b067928465088d432475078668186ad019a00340f04d038dc200341be8d030dee146c6888d138f9625fa681c00d0a36340c1ba89991a25340e006837d0d5a03340f0c1e10dbd33c65938c0195562b74583858316a5197e06687310d5233c4a28865e8def2c9c1af800d0dee0da41b58b5f1b2e2aac56e9267124a1a4c37086430cb24bfc5a946f7801a365c3a780cd020e0d7c68186f7016e0cd41ba8d410ef907863a7810712b207846004d438d3a2a8a6a0c6590c862c9c5558b5324ce2494349952b039e11ca37bcd03001a0d7c37b837c9a6b009491346f78d5e00346cb851b164e268457986f7160e344e3708d118d5e196477c80b92a6a119c34688c5918a09ca37bca3316b217e439287890d461e8448e8d110db61b3456286f7162d344632186591a4a2d4a681c00d16bd33de3a78e8b09c245fa60dc6c30d4e08bc9c692fb247e1bac8e44c099812306a678c9750e62187c167929a99db0e0c2324ceb8d3a1192215c463085655d2632d55d18ca3ef40c18f0a99a3065c7614c31968e0c6c6184a45844209ac16749cf88723962317c62f1d8e3e0c0c78fca8c5f18bc75981831edd18be0be817b1d3910c64e78a450c5e061c218434782ca0d1a666c97d0ae131ae6358d751a8206646b34cc9895a45ea2c5c58b161e165c59b458b8b02162c5864cb999722d2c2cc8b36997316042c68b40800b038400244838e2a120a1d9c3ff076532d6a728ec085a703841694a7b828629ea058c0df0161135e2a884d6939f058c4e74cb18f1a4bc2654c5972c79000e3af8002863b083418e447d844a11f2410c329104106ee2cb81ba987b03bc61e4095822202524f5c9eb09112e5e2068b968ce3180433845398d9a14e2651c7071b6132763c58cb88923160424843b381c20eca64dc78d2b61325e7d28fe70326447a649c34f075531ae6358181031a3522635cdf302fe354a634ce231ae206046a84c65830e062c7514c6198c205ca5d7cbaf2075197e398865f0ef912263478687091131863cb92d6989f106c3b8852690d3313c8a18e89088244ca249c86909262c342cd8b2898b3180c300868f0d0e5ada628ce610886111c8644c4f989e39f421f8e84989f110c223912c978b4f7c946830e945303d45e242e385c628a417348e180662382621c025038e37ba090c1211eb12f766218bdd0302061c7ba4c439f9e3e140c9903a987b350c8114c3982b646fa615cb09162a15645864b6986fa0eb2552caa51da127d63e190130e124c420f0c32708e627d41db81e0868f128c1a341e1a85e4db40f04b6596d22d9260ac42112c52da65b495571f212e165c29564978b502c042426d978a09b25bbc007102e2ddc1fe8e048243435c090907886a30ad40174095812a0d440b74c0f88361df2600c5712a912f165e28f29057e3c8a5ffcceb19d9)) (q (ReplayFast.packedGroup 6 0x31e411845d59c4a175470f4d1d8976130468e4d59800e17fcafd8b1c9aab26144b583c512c129ae38286fd14d533766aa82031ab109de13b800707821a3c33f84610bfe33746bf8aff1592075454b4ba79b3a2e9c1058d7a991f001c20284071c1d3206a1e8d6c98f3001c1e08d92989732046258c8f09b631e2746c0e913d53a2e2308e849b3b2e9c6d04cfd81d210c2008c0110b4233f26c5cd9d0406362a742c00d0ae93a0e085862c9d0350545a34e7f803a39fa6adc141239d34b6192834c9a4f34b46ad813f1a4d34b609e81491a5939fe03581249ce70aac8e08e7300b939f63658e4c9cf30b3cb3f4e778d9a3ec436f4e618daa5b52541ca831cc139ce3ad950705d130963e78c2497a71a1c5e9829b281a581a735c6a9216539862dd92130b7d21364268e611d7e063c7bd4e6182fa05ec74a4c6f8f9631ba18bc3170621396e02e93db03fd396672b876b2181395e3b4876721753956a9a86e10d9251aa729d59f0f55393e0a8810c9c9b1b847d986de9c9751d4a7a4e498dbe38e637086c90cc938be0259487026638ba711d42f1c4538de107820b209938d6300879508664cd25f5c9e10bba2faa5e5d46d085246545f249cb83fe1d74189410d826e00a40869160837f1d3c27c8a3709f6013c0df89ca977f2f2c5df8b46930746644c14c43988607fa3d8c8ab0f6138c637086df082a1b241f945118ed61442717cce50e750a1636282849a871d3c62f84fc979f594436489cd1a850926835909b049239d24e6c68513992f3636692230dbd2f2e5e78bcd17952f3e3e687cf179d38ae7399099049241a25e6c7cb1799350e37086af00c64fac1394a8b838e56f231bc6372ae509fe020827e94f71e5caeb427f84fe0a4251cc68f1a8528de37c86ff09f5282689f8f59097e44aa3f7cb47063628dc51c87ee89d313a450449ef94f627bc545900a9c4f11c42358ed8951705140a48f1c94b3146c28c80848ca3194454542bf94b23c9415f8f2e934b1d044d24e23a7ca13f20e2c1c506b5310e0e08c428fdf102c3f74c6d88161442318cf3d0586417a22ac0f10c6211520e4c75700ba0c440e48c6c9c3b055ca374e1b83aa1a8412b4c078e5a12849894a258e922892602c07d017926964d291d493f727ec6b04c03980a1f2c3e68c02980b301c3e78c049c0b382c1d24e03901a2ef42f94def8bf21b041c542998456108c3c682990dda1bc48af96528533108c3c68299230e234437591969bd71a948cb44638d5a118a6f4c71b180a1c9c66949fb86fe27ea6f3c7470b2249a26efc2ab05d136d614092d898b71f2462d44998f1e0a9439684989b67190c6924db18f92314a4f4c0851c1627a26b4c3dd2491319e6928c66915322a432641cb865a4df46b481ca8a7351b48ca85389b2f00343d149db8d420754b2b91c30c860a2c4ed92fe9b0f19644ba8cf10f050c5eaa083169a6f1b34983930506f23444b308d371825360e8f58d889aeb12849b24d719986151a6b4c37515090266060919f08aa114c356809908b92e965d286de9a070e0c681891892bb257485f4d23885a513a131c0f104c6348a345c23d056a0732341c6830d161b626b3c0b705ce3596384877c9aa31bfc383877c9853008c6144d438f2a1a0c345842d2aa121167e281931ef9129642284a49a8330747e3819f1ec50a36044828c9a6f070c69b4d118536581a538c007078229c267bce270a95087e10f805c99e3087c0f24c3f8e262dcc175491b92363bcc7d2818f1fcd246e48d8eb903223a8a4f0c9e1187e3e8c0c78ef0987f06440ca8ea088af115c67847f78fee332c0c88ea48eab42c47f890fd1d0a3d6c3aa90d888af115c61f4cf188ae40e42e69030973b2e745d087cf173d2e763e687cb173933b606f820f0495339632e865b0109333e85690f91d063fb47ab875521a92f6e5ed901d17b63f340ca8eca97ef2fdc7fa49e19d6e3f940cd8f728fef0654665424b84961fdc4f04bf7a16a3a1c7af910121ba1d563aa932113c121165fb884499973bd47f4818f1f4d325e7fb8fbd0322325a65bd11d1f7606447fa43b9a5160ee4a274cb38ca655ca650c75117c132563a8877f0e020c4a645d0eb049639d2643c2ab05cd319684b8eeb04fa4212631cc6302fe3eaa631cfe903123aea5fbcbf717023ddc0c68f6a987f17742e59034983b064c0cc8f7e97ef05fc0bd8fa697b72f6c7f2817d1de12f6e0bf81891d6d2f4611c960a97833bd47d3818320411d863b090ca82ef05dc650859d18c51e163c28bdb2b952efe5e087c9177d2e463c1877f0e624e4a5bacb491dce2a825b7c7511d150d9e5b78b9106ce2dd25b7cbf717a20d945b74b9197220d8460e47618ec212ec25e8f3a922717dc93d45099e924422282c5051661091e591850916310906123905f0482424a484ccf116bd21164228fd084eb0e0c8d0423785361abc4898275121208dc0f44c3795e22b6c1b08aa88f7b2d7c3de8aaa97c302dc9c74247848e396c1269046848f092c1238e52951f05345474bab8e4a1c8c3938be093bb0cb43c1432b86560ca404249d986ca0d9c563494192820e144ec836713b925061c283871755204e2fb878f054a553c8b245e18f1e2502193c2ab064e4b943a896308b9f204c63d85090a0a32522e3c5c70bc2172c2e790368ba708dc01745c78b8e174a609c7952429) (ReplayFast.packedGroup 6 0x170c0498011000e3864203804119ce384422080e1093a229c452887d193e0004a478d1f0116545c6a74041800e004470c80930d221c4c61e92ef1a3e3e046a784bf00820d7c1ad8b1b02ca2b8a020c01101d233ec0208e19012630f468f8147000e4cec1218407006e37644e4826b1b522ea40478d8e8127004400383c1178e024a08bc03b25760742049c11703e2024c01d85ff0c023a040a5855d02fa05e2049c1f10126045c01d92bb03a235dc70b803b000e10fc2ec8c3083e300440498007078207c45e38117007618042ff8011257607447128e811c22001c13387ff078a12342208b111d1a339a133c03b000e17fc118cb03078a2d3a0f8c09302f2045c01d8011257607440be8e2483a300ec6bc417d8bfe1804a07417980762c8a0a5c7ff00762c0a049c011022e00ec30085ff01264fcc74040938126004408b803b1aee17543d140938022001c1e08bc70022045c9f9809303a257c2049c117007600449f98c31191e18042ff86031ade386470887d10296024ca4d8415243e13345f4946b1b3e35b43f740938022001c08b803b168e0c6c6b78e19029638242208ce70e0a1c440bc8c750a1e13f44618093110a353ca46817d08d24d6467d4179822e00ec5a3831b002235bc70c814b1c121f443008c8507ba126c455817883a300443854117a96e045c0d8c03b0d0e19fc67a86de82b310fc24e4117802217d208ad70b16b502ee01d8d0a814b1d9c5914011a96e557c008803b17d2482caaf803b19ea00449fe803b0f450046008867f0d0e005e01d955f19ea1b62008c67f0dfa004400b85730f59005e00880172abe19fc37e87ad00760ddc095808117d252da00bc0110ace15ac00b867f0dfa1eb41b68172802f19fc37e87ad2abe4e041bb839d072602ec5c782308023005c6878010802f005c38287132abe0e6c1d183108023004434380170e0a179c3df8271007615cc2c2955f187e2dcc1cd83a319b234245f1401180221c4400b81510e0a179c0d8949328c6008c244813709ee192ca5b4011814a005c348871300224bbc2b28ce10736557a008c0170bce00440d887c6814b15cc00b40118e221c1427d86870f7e09c438986010c06045408b848907f20744008803b1b62315200bc26702b202940f880171f92557c5b98d2c802f17cc13380a502b207c45b580171e0236f20f8c5f314e200ec34887132abe15d42d3853d04e20d6c0f88b73187e09dc05d8bad1a1225043e482f514562c120f8c71328820c9417341b18d0e54d20acc1b1014a1a1c38985ff0cfe1814aaf934702b20b9436c803b03e2020409541598362557c07881590d0e54d42db41b1814a170c13387131902323c01d85ff0c021814aaf934705d652dc0f88225082a200c2308d09046202ec3e8843b03fe06c2230c03b03e2020411282f901e217fc30293470d0e19fc6fe8bd31006518caff843b03621f446b580db19dd06c62308cdd03622064445849d1b15099eaaf93570c021c143898605072e0c5a052c5f304ce29c4052853d0ae9029601d82670abe557c53885f3002e26d403e80810aea04942d2802301962ffa00bc68f0d22005c05280ed2d66033a2afca710be615d429e955f0d0e54d42af42678076176caaf826701e216dc04089b48bb71a1c33f85db2d4e1b7a2edc6910e26557c9c08267073a0ba46ce455fa7021c4c1ce82e91b411186003803700ca22ac24e88171ad500ee01d800707822f1c2af804914d627ac034801b0d1e11842d9897f12ca258424689e71c2100ee01d8a6b0bd6157c0358069036d118628a84608abf157c01d87050dfa35ecaaf800f0ef9157e38286fd0efe00ec38286fd0ef6198468044618cfe5aac00383c1178e00ec34385e924a2316423042d58bd653d2128cd1d000d02ee00385ff15aa2b341e28ac8807702ec16a85ff0c0a35fc389803b05ca4d1c348960b16e500ee128806b003a049c16a93551afe094405d803a84a30b5438286fd1afe1df4535841b01761bdc5d3935516ee09440ad8e0a84a3001c1e08bc71a12157c12885db1a0a2a1c6b54ba78e260b9c172815b24ad2dde16a87050dfa35fc3be80bb0cfe1eb4535800707821a3c5bb93d326f205549ab4b778dee1bf405d867f299d1bde16a87050dfa35fc3be8a6b0836147c705455f800e17fc5ef8bf317a90b5633f86870db602eca798a6a817702ec5358bd905a9118634787110a8a28642498e2085ab02ec16a867f2d56557c6ac89c904a2157c4f38af685ab29acaaf851d1aa902ee53580030e0a1bf4230815b05aa51ec09280230dee02ec5bb8a6b000e0f0434787110cfe17942a68e8a8007145400146f788c229ac9a082df05aa2e9c0ad8d0f1a4e0ccca3d87050c02180c37e96b528221bdc5bbcc0f0a451bde30086032d6a001c01b87050d0e1a3c38885c30bca335c62c854d16ee124c6b944618dee1c1437e877d14d61bdc20d8e0f1b26557c00383c10d1e19fcb5384611c3e003400383c10d1e19fcb5391da9c3f29ac6aac0070bfe147c6aa8e0a9c1f1a1c33f93e10dbd364e6c9955f0dee1c4c174800d000e0f04347867f1b42099c8ed4da18d221c4c6cec37d07260d726c9d55f044a29ac20d800707821a3c388851f0bca3bec2a68e848def1bdc5354d7f94d635ee3bc94b6900755ec4014d6d840e08146d04c798f962b6a118c71305d2))) (q (q (ReplayFast.packedGroup 6 0x15e496589b315b62c5415291d52ade235491f827515850716578956f0a6503f62af8093079a07142f984a30aca153c2bc80fd0f922bbc2258ac1046617542d48b13084629a48c38a6f11a21bac3cd966a8bab112c2ea40fd8af2128c39285650a9e266c4cf8af30c3e16a458b81732b52108c53488d10fca210444f89270c522aaca9a829b158a1aec3648bcf046606ec65480c70702558c4af8b5926b203941ed80fd05123adc1028d5a8c3f2bcc5ae8565166a141c0b281731a9a11520e2c1c5164d0f362af80930a9e17cc2bc861f094618fc35683cd18fa192c96585a9140619fc8c386ef0e8a2b5c5768363176519fe5708ab3162233ac565464b819a192a31fc61f019a0f345a9869d0c7e192e2b284548c7f4b2c2d48dc3125a2c5a30fc5650a9e2c9c57180cd079a2c7c55a869d070619fc96984548abf1e5c04985f30abe2d7c30f8b5b0e7e237459284a316be15942a7838708aa461c608461f964a128c5af85f30f2e15942a786ad18fa115446e8b570b520e1c3a291871629161655592c115b9157e049855f0be61e5c2b2854f0c7e11542d4864b2b2a1f9449391831e0216143e48ad925822a9a22ac0010d5a170430f8429255a1b348e18be5275211549f280748c972c4c3e48b168c7f024c2b28389065a23eca9d8cb30f05161655586a50b09187e00086ad0b822f2c36684552385161658b87bd1259157e59381c50a9e1d448c18f01065a2b3454d87830efe4b043218731124a320c58f44658eba23aa1dcc3871bf5024e2af85750772153c04985750b0a1bf430f83c10be615e42d28a0308ca2ccc5ad8b25162a366c96a95c888cb1f24199878b16062bbc5988b1315821a8c20f95c904661194063893315b2298463b957f016e07bc5a7863f16a9187ea48861f166a168c3ae93b28c3f2d7c593872515e62c1c1e0861f16ba366c45889230c524b24555835f1b860a6c43345858aea0ee437e87050aea17cc29e85a50b0a2ccc5ad864b164916162ba85f30b4a153c2f985790f922c0c2c28b128e0b1bf404994910aea2c9c38283b916691c165ae85f3007a14f432546fd8c3e024a243c0010d9a1a1434b84868def1a1434686d88d234e4c37042ef80020ea417783ac8d1f009c01684371bfd121e73b84868d0f042c94393b3026d187e19687511721163e1b48d4a8127024c2afc5f30b4e15d229dd5830b1d024e2ba83b90aea024c2f940bfa6a602fa0e2c7c91645024e04987950a9e15e429e853b0b4a157c5828b33162a2c9425087470c3e2d6c28381c515e227f449888b1117a366c51283c52ca9187e3618b250c3e2d442fb872906de2bc493d931b15b5157e3e4868706662c0c5918b130e4a161457789fd125e1f8c964862906be2a9c14d855f0dc1161620f86a30f164bdc7808ad9154e23742c292c08d0f187cb3d836f26361d441968bab0ea61e0c3bf8a030c860b5c33f868715f22bd457f8ac90e8e128436189128d0f1a1c34785352b922cba347c933125e1a4c3f191a31ac64b22343cb1115960d8c692467f959a119455a4093966a17cc5838b5f0f2a153c2bc853d0a7616940498b5d0e862c9c2838b17083e1a8c3c484a10c962bcc33f8b53109e27441529297140e2b7233fd3a916b22b142fc86bf144a08cc8ae88ba8c97141c0e2c38924524a945ed40938c3e2d4c5838b5f164e024c98d832d1b8636cc3c14093964e024c0e28c008c0b166457d46038f922c0a14cc6c3070e0a62300c3ab07520c941be45ffad5e1b82294cb3d15de14a455345db8d4a1a8c54b45d5967a2cc45778ac102ca37ea2e7c9d9152a0d8c5494585924a24748cb91550dd64cba05fc0e9017e0304218802300f204da2b9c92b1841157e000829b2cc20eb41d482ef0c361cea2a8ce571cb2440a1c7c4a11ad1071666f829b06d608e40e283ac86df23ec19683890f063034659409380020dbc1b4838f26ba024a299c3851b7d12762448b350b262d02244c5990b3e2ca2241cd0f025604a4a0d8079004612d4b6c80cb0861118654581fe830321140c081871ed107c625281f11a822e047b5444b95de0e0c56043b98b4617ca199c73f0e8e2cc2198c5a118a50c6e0c68d4085d70bac18d8199031a0684754431b85d6318c7e881951d9d0bae175831b19a23f1a18dc18103163aba175cc6320410b961928c86853b273c2a642918b42167c58542778e0237da08ac405022909c6206849c84d7573c1dc426982c61fda133ccf7123d094639588128497170c2e740a58aa202920f8c1811839074614e8bb483631c1c241417d86d62f42090c71b024105e6073829082971d4413441178aae327205dc72508950296394894e81270cc40f5408f882a2812020c7471bc900ee0728bf080231ca42994007841a22fa000c011000e000463f8092800f52dc0008117000d005e06f824a800f005c0088e190126001c01b80411c4a00eca0e8d0f05720ccc69c8043151e36ec1d1955e8077004470c80071a3e12fc712803b014901060088001012602ec02096371a3d0106008804119ce001c04780111c32001c25f8af68003005c0004115888203843fe948e802f004400383c1178d0006343867f002e004438580110002024c01d87050d0e1a3c08a8a191f024e6c08492ef04e209444f387c91865000600094b6811f110470840018022001c1e081b1178e) (ReplayFast.packedGroup 6 0x12b42d1894d0a8a38b49e0439198461f3461343578b3e16845c1431786662cd43a18b5c830302dc3a7833525861df428d8ef881fb08ec2e940f58b9e30da05ac4d309a2434a000c0bf000208dc031c5130a2e382a000c2370f32074405f8357139a145c28985e50eba153c07a85652ca21b2400082af071203f4a9d9229062e47b4936810b016a00ba000c75d2ca21a2408386e10f3205cc03196510d122f3c9b380b905d610c4270800080c705cc3ae87990c02120c3e484c50f3218040b986e126ce0344031802726da0a4c19282f50722173c0c0852889071d743cc8483098b10c427082f50fde2da2241c6e10f324d9c0688063004e4db4149832505ea0e442e78181098a2aaa149c3ad1bbe0df207ac2cf0f3215d4256854d24da03d4780885b01f903d63cc8575059e12b42a6871709062734370875d123e03d43578a291c623a0c28040f58f3215d416784ad0a9a1c5c3ca86e106fa4d4c14983a901ea00021abc2cf0a2617948e19095253a15d450f86cd0e66329c72682e980f6443a11ed5a915e506a60aa93e90a4e425420d868281ab179411b40bf846e17940e88799177a020c29c87950aca26d417481a9055e0e2478088dd0ee202fc2a0853f221e0354195835714fe028206ac0d51cb62d9ca8993db00ba00b411e96b5038240f44538b4d148e2a941098b9712910ba60aa9317026e149c014802308361a0c6ff41a9923e40f44da8083177a1e642e182e91c06443c4db948303520a6c149839306fa0e747394293996a0b942e741a9969a03545c486e1118a2d94a4b8b672a26083c0d482b906fa090c8e78293204a212c40d895483532d3406a8b8928aa06a481242e98f2a1e6421880cf01921b3421996d9004a54d429991c50e2a1aa419581e705d20df42e781811fc23e7c0bd90148a73020c5de85e50aea14e43cd843102e6547c1c48f010ee2396ca7c89628f372ef40aa81370a4e1e6c01182610536467a29cd367019e58fc9bf93a90a7126d63ca815b020e13b43988c4f0d0615324d9d4f70759258e0b0879a918b1b84a4b83ac8f3754642938467083648723b8c6e1292e22ea252c2611cf907460e88653046e147428f86e287eb1b341fa431b8e020c3a0f8c4a5063607c2308c4a10c21074611b851d0a3e382c37187790ee20eac1d680cd0f360e242bf81d1055611cc139d5e30625074628f8ef90cc65afc4e685e5019a1e641be86af04e602e446281d084e71dc43bc87990aea247c4af855f062614fc1768cfd04e5257e72e9177016609ca4acc3651a49253e3548c351482196c705491da23a443425f8f4c8f531cfcaa9437b86c2306a1b8c1650e4a0a941b187a112c6247433c9600859707540084237a9d2024c2b3837106f62b9c5a089590ace15acb1c800d046e2b4459e8a9f06c21cfc68182ca86f7024c1b8856b0a9e08dc006963906f605944a78599070a257c25192dd11aa48fc8e387a906be1cfc38f91992aa60a9c1528f151591257e2cc816515ee2b3454d8421256e57524a7cb07164e2b7455582a506c25a121bdc00d15e62b7c5718aef0e7e589c165423786f61aac006930705360de439a83ad2cc208dc14b8dd5004a301472a4371812615ac2b3854f125a0fac4ac894f15f62c6c54f800d167a1cfc1b88ad124622ce431c88db22aa4cbc16549598af217ca4a7c92d129e256454b800d16061cfc1b88ac90b3248c457f86a105964cbc14c893315ea1a4cb57920892b3166449688ff11a21f943498935001a256208ec735023925661b8923105964cbc39f8ad9154e18e45a7494f95ee2a6c21085990d4e0034591873f0f1648c458f85f705961b144a0d32f0456457a08ec75b023924b61b995230d6e08e499e94471baa01ec10e97029257031c2ce95d10ed63b8a48fd56d0d1d244e14d954691d7083c5ca832091bb390491443318b3e0cc245fc45516810d5e1cb839d06ad22ee64983ac8003000471748a780023982452c0011795219e0008a82909f0004ae04845800229ea274c00109d1205e0008e1c8133000404c48138002299a401c00119411ffe0008be484bb000412e47fd8002304a3fbc00117f51fbe0008be08fa30004a6447c7800231823dfc0012911097e000825e8f6700044f1442f800210ba229c00108a51e6e0008c3884b7000412d42cd80020b323bdc0010f651cc60008ca28e2f00044ac41078002041a389c00122791c460008bc88e1700045bc47058002373a37ec0012c511bee0008fb08ddf00048d5469980024ab233fc0011a89192e00094688c7f0004a3941138002044a30fc001237d13d600084f48bab00049b8457f80024dda2afc00126e514ce0008dd0879b00048de427580021a620e2c0010e2d03f6157838906561d741d5830f062204cc5b640938126159407e8b3f29d209d42f98565168211542b28b4115ce0e142bc8b1b0e4a153c0e285c125962b441b182a5137624bc29a86ad18fa2cea0e2c32d0ea21dfc37d81c484eb17cc2b28b4104ea17041e684558f922cf21e6c7970aca153c965874f15a20abc780832d153e1e0c62f92c10c8615fc4928c83167109d62f98797038903f6a7480fc838b15942d4845481fb024c2b2854f0abe03f45af8b2515e20f340e285f316be2d6c39f854f0af22b0c19e892f23ea45a48a741c595e209d40e28b32879b1b1456142758be6)) (q (ReplayFast.packedGroup 6 0x1b8a308c0eb2c6d174e42287d0864f1d2419345b1819a16ec28685be88e711cc96180cd020d158e3518c1488ff11fc94544b7896e2d042cb8b1689fb51d4001918c893f0b649ef4477858252a442144678e221e9ca51445da6de5302215c53d020a4cca214c40513e102d605a8f94867706d40d9808483e7158c964405780ae1b8419d851500ae1d3c3c386ff03e608dc3b8433b8a2a015c3c183a300ae1b8219cc3390266350a131c6a317561e8202bc057130e015c28a847680af005402b86430a2a289c39085792d060cec025874f009e13f438a849f0b52194c13185f50a9e10a44ff8a1514161d148c3837f138510a628a82630bea153c00a968300ae190c51387210af20cec025874f009e13f424f865308520dfc215921711a21f9434989350a6a290c8d18a788857298c5328a35193214d2214c51504c6289c2d84263802a145451387210096013c6a185e72d5a098a19dca2314a229b46628a8084c701240258a190732268c48d41e58d5a10a436691c30c9609749ee401f8e96539a00ac33b003e098c00a86590c8627dc3568edd019a079404985030a2a2294186856503a2312c5af8b33162a18445ab433b803e098c00a86610cb21ab476e950f0676024c2f3842a86771b2c1318751002a196466b830c803f013402582630ea2005432c8edd065a007c189830d0a2a0abc2b28d5d23c201340258751002a196432189f71dba0c4c151845c84c70cec131833b23c20134010804b0ea2005432c864313ee3b7428a9497285e0c4c1f382a3055e357422ec99912e226244c2896b12ca1c8c2e9433b802a3b740f286630676024c28a949700f203343a8861f0ee603c405c86590f7e0eb45b78293228e29141894093812617d219dcedd19c6295404941e583ca261a038c071138e12fc89c41e583ca594400a86590042098c2f5949d2a91098e196801e83cb1d4400a86610cc6079470982630a2a525c1cd882884c71d449ce81e5802a1dcc3ba8987003f012c0268c94802b007c4c386e10d06005423186ad08ba01bc01081e529fe0f4a0f2c06b00da01bc131401f8dc21a0c00a84630d5a11742fa851f0a3a007c0368021285e098c4ba401f8dc200542fa851f0a3a0a5434184630d5a11740788a55043a53fc1e9802727b9005600a87830dc20a6c19d879a802b159435686d90dc2147c28e85e50bd60a6c15086e3053e1ddc0248021003e39fc69f846707a625d40f28d670f020e4c00a82ea8eef147428f86e10d5a1b6411187771a7e119c37183350042007c67894bc8f371b8435686d90f363b743c18093044601bc010801f1a7e0cd42338d8707a51e6e1d192528ee31e0c1d185f48a1f12f42874005897e0012397c7ef05561cba0d7c1650b2e108c0d74749941e1efa2f7c2370bdd1d0e3c48dea8e6702dc52986008e43012c68d47118a7a1f1c3a5874f0b7518061b493028a1b1a64356842d18fa26e43ff850d0b5e4652255c98124c64c6c330937a89231d243004477846e17d2144c555092106ae2cb84230d8e031c9878233070205944e281bb10da21bc8b980e31082227c40884ab051232a423b81ab040a0ffc09e8d148a5308bc29446dda4be15acb288735061a552437086c9293a1064013866500f6467a320c381070e2bca2e7cae30b9e2c7a26fc6ab0f22497c8b3856b2ca21cd4388830c877358e4a74800d09be1b7436483b90eb619021dcc6ab07711b765808b2116b22bb456b8b552b8e128c1c281650e420a943d444df89be53a40068aef15e62b8c56f87410cef589c24144dfac7253a4006816509be2c9c56685990e8a0a94302d14d0905137e2fc852d0946137c5838b031592181435e87450e3e49ea26fc4a30f1a571c46781e116ba2b749a7961683c30e142cc81e0877306d40d986c909be27a2165c00d29d20c5c9938f0107124ebc1f588572462058c50682290906153c2b386c50cee0b2c59c962715fd0b2e78083eb10ae48c49938163275e08a41c48a0d0a9e159c24186c50cee17dc1658af9153a326c59442cb87124ebc1f584830d8a28342b3854f04524c9c0b1885723063c0400682cb07722bea165c4a10bee1a7c52d8b3d15a22a7c28382ca8cef2c6457b8b1f16fa2c6c48685f7104d19a64ab8a7c8ccf159cafc460187ba17e43c784a908462414474890f113636d433445d38bf21d246ba8d888b9f2b346b08a9a8a731bec5204529854a0d843ec4483a9d22b141c78abb0f961f342418ac2898b1464001851b1c09120e0068ac0871f14a455c838f0b4e203a1c7cac50cce14e40b184c515660e3c2418ab7155e0e14ae4892f22d224cc2948ab90f2a199c5489387197a0d943e48aad0cee2b04401898114964f1c49f83e7156113162418ac50a522ae4333894d2b12131405f4539955e0e142948ab90f2a199c29c8ab30b4a1b3455a89b92a6a2ac436e8a908a732abc1c28483156e199cae4892f22d2242c548838f85361abc9e08483156e2abc1c295c90b3e0cb45198ab5071e2afa294d4e9158a280ca748ac509062adc55781650cce25346e39071054a242c5568a91064a1314489448389065a0c5624483955e120c55c81650cce4e242cc83850a5233e48e38ab10f9248fc3568ac1126e31f429a8abe8a532abc3338363155a4b4c9e04483ad062b14333894d09060004262c9872781120eb418ac50cce) (q (ReplayFast.packedGroup 6 0x2734167854d101a51ecb078292892f12b42d185170a26037422bc2cf0a89028e25685a30c3e145c28980dd0a2a4a54b1c856711ca57e49408a4f2a52151437c870128024e641f986970146086c28081cd021600ba0f0c5170a260374b41851516aa2bbc5ae85f90d7a1d1422b8b0303c2168c24b92952c72159c68c88e516262b649408a4f06be058c20f82a5169e2a9c34f8ba2892f078430f86430a2a5a0c5ae874508ae2c0c28b851301ba0d4c5ad8497083a107c8db8b130bd6372c029835f1a4a2d3a24bc5152d062d743a2845716062d6c351970b03c217e457783530e2e2eb4964892508cf59ac24141e18a2a5a0c5ae874508ae2c0c577835303c22cf222bc5152d062d7428b851301ba0d4c4f991c308962cf458984a3230e153c2ac8b5b149e1b721fad68316bd0dbea748b0686a70d4cb418b2686a71454591965b0a2a145c289835315364c1c1bc8295149e1cd42f58e5507590d4eb1c84830a2a2c8c28b8513159a0dbc1a98ae286df1cfc24385a104922c221a9c3890f922c941b68a0d0bd61962124c0dd25290206196838916de02041578177025e13143a989211e02536c47d93c7228e2eec3cd94e902a21d4400687c12566482c15080eb0dc60e940d18cb3262a09242338687136e48ca124c0eb059e24849e88b910a8a13cc1248a031211092673a9117132a09247798497221505de1ae835907422732040cb6f11f60cb43a88389074e0eac10b808102ee277400182a11dee00640864177865a0e241d5808102630a843ba408191f60cb41c483ab042e0e9c5b78751001a1e5c0408155026604c43c1809329d20dbc3a986d50dae0d4ca7b93150ba6219c1fa86ef0a82115caf88177175d121e1b08d02822320dcb7780010366204203ac69903ca121c03a401b8036044232cc01b0cb1035600d80d48c3f006c30f433980360ce22f7c01b0bdd024e00d80928677006c19d473380361cca000c01b0001131600d84c48303006c0c040fd803603f2413c01b12bd204600d894e80c7006c03148098036247a0e8c01b03a112c600d84b0846f006c11b48038036237205fc01b017d0a7600d829c8d1f006c34747ff80362e623ecc01b14b11f1e00d8ce484cf006c133432b80360caa3d4c01b14511e6e00d898680a7006c029478780362222050c01b01411e0600d94a4801f006c007477580363be23a5c01b1dc11b8e00d86e28e43006ca6b46d98036398a317c01b1cb911d600d8a1a86ef006c722435580364c6213cc01b04f10d4600d8e3c868f006c68b42e380360d5214ac01b05290a3600d8ce284db006c52a42358036383206ec01b1c15021600d8e0680df006c700406d803637fa017c01b005d01ae00d808480d3066c7bb404f820e0b9a026c1871d85012e3e68d9680931a7c36c4021845637ba00ec7752155006e06e837f009e26640358069003a006c024804b00da01bca74800d1342264439f804d00420ddc1bc836d12a2251c4ad816f271a10c491f84830af224dc9974021809a013c4cc834700420124025806f2332459c4b5898507a625841e289ad2cbe268a026c04f13320d1c06e806b00d2013400d8021009201b4037839507360e648cc916712d639fc4c283d3017a25841e282e3130625444eb894704da08d40ea8e5120b60a3481f4347809e2664a7489a112fe00343e6899081bb0d4406e834686a301a4037806b00da0374027899929d20034414832512a226844ad83a3073e466424189850706546c72a894681bb0124025835101ba268c027899907d6003442c89910ace28ba1a8c04f133201ac03481b7141a0b2c2f385eb0e41013ea7489a11a26013c02483510916259402584750862007400d816f29d226841a8848307121d2a23ac04f00920d44245896529d226842d087810c5e2624034804f0092122c4b2804d003a006c010804b00de015c00a8b6f065a25c405e896102de32544148e7f079e0f742f5839b072a20243aa4351a9d22684027847506a201ac034878712ee1e6c4b885a3036d1e6ea7489a11a261e1c4bb83510af253a44d080490bd2329c4b2878107ba1af400a8961083e1e6c4508479018e25323cdc8ef1b12190c4ee4787a9d226841a88579003a006c024804b0a5a1e1c4b291e112c2156c3cd897124321f943e5893512fe14d42f3837f02e2246a3cdc06b00d216a40db4787a9d226843c389710f0253a44d080571a251e1e234852d29d213342e0462f809e0134364950488eb1e1c4c44351a9d22684689857929d2268402483511346329c2d1853d12ca25c43a3879b131211d4997894c88eb0f74a7489a10d8601a4027801b004224cc44f862f1322005405e8961083e11d4404903d0be918bea7487c913410d461a8879b13110d463178049009603741bf94e913420d444b880570f010d46024835107ba329c4b2462f809e0124025862e8f3753a44d0804f0f0f00643c0c7c913210d46266857929d2268402789770b8247844b096e10fca1f2449a89910a6a00644c4411182220d440b747778b42165c66047759dbe11b485845058a161412396c72d2b551dc63628c208e9711a40688a3a8e23274c0e2449184661242243d3e5090d1b662518421251119661c488f51c160ea229ccca70d9a14e206ac5e701a9192e0cc81931f350fbe07580f30d9a01ec03e8e4d07de250a30fc5170a26) (ReplayFast.packedGroup 6 0x4a9c22b81d3011610340708d8088cb181c29681eb12110b6e2c982da87630fac5794013964e004c583411999224b02009c4a315ba1cac2fb878d08420f142ab869f1b1a33148d189d1115e236c471840b0b92232c45a8f351b32115c0458119076229d400988c70b26002a1d8cadd2346238c45a8d990232363446d88cb1e6a022c1e28557094633144e884210e5622bc2e4840b0a0615e434f85f70f1a14b44cf8013127223e43cc87d4845b232caac401381c200c444587fb093602ac237846b0fce0ec4116801288af128c2ab83c51b32051c2614435894608bc1528a2d069621b443786930fca4594260853687cb108411586a723bd0e3e0068b2283d70fac00681eb10ae1e8c45b83eb001a07ac42b87a3071e1f3459e438f87d6120c00687a3264e058c1c384d683d7115c49689730cd2216421a80d5007e08dc99d923106da548c33481eb07d62fbc8da86ff071e0f941c384b707120d221f2c6ab001a1e4494a86cd239618ac14f86fb07ca199222bc2cb12e510d69a0941d046d0fd62a98557163908963559295239608949409665014650021f7c4c50a32146c3bc86e286ef05b41bb43e98df24f3a123c7a30a0a091a1ebc729247a130a024cdb90b9601221a9c5f7078a22cc33d421f842a087a19bd57300b90bbe3ae87ee857b0c94b0c805d0eba0bda156c0c70d82167c1ee8d8908f2190c33c92bf0dc109264a286c90961078600c874d0ca602dc698877d09c6530c8c683371ded05c63cd86e10bea0a8414f826c807f09240f0803f0f2e145c28985152d0603740b88b170b52014c36691c3059e54cc242873b12120ab4274417183c20924b418b5f0f120d4c28a85170a26037401f82bd13e659445a08a77071e1b8c4e686c9084605c45a986650442337c555863d124a1ccc2c241718cba0cec35689f32d061d741c49229000227b486d8170857b145c28986e306a60924b4183d71682128c0f08575160e107c5af95b90a2a2d7438f85170a26037401f85030c860bbc4e88b5312f619745ac833b0bf217c42bc84e509ba34cc32f80bb0cfe0af456e43d784925a0c58381e116be145c28980dd007e0d4c28a861f0b460f5ca3d83e907de197419d80010be10fbe3218b5f16a61994a358d250442163c66f87bc87d312b430f85170a260374b41824903c200fc3ac86c912f6195c33f806b280e2422177c6ed0e822744149cb5912f62d4a124c2490f92145c28980dd04921cfc1a9871f007e1454281829305de187c2d184ad0c861dbc18c83d71176529c22b43d7895a168c167854c85df0a4c28b851301ba092439f83530e3e1e2c0f0803f0a062cfc25185990cee2c14b28838f0dc61b24997864316ae24cc498876f11da45f418c893b054607bc232429384921cfc0f0891122aa0a4c59f8599265e120a149c91122aa245c34985170a260374124873f03c20d4c30f89f30c862c148d18b5100a625ec58a8cff071e16841c387ba849314540f08b5b06a6145c289824913e62cf4251855901ba59448e1838f0d922c4c1c3927516a9092628a8b03049214540f08b5b0f6a0d4c28b851301ba25ec5aa838f0e8a589c59e86e3059e19748db833b0001092628a8b0306a607845ad87250a061cec5a783c504922cf42cc91d284931bf401f41e1807e216401f923106da145c28985150bd6037435586e328fa2e92051c5a9086900fe05185170a2600fc32b86e2807f145c28980dd01461b24b28897b2d060d4c28a806b280e1b8401f864303c2092458387c91609092628a83530a2e144c06e80a312f61b24b28806b280e00fc370864303c212c434d833b071e5a0c1498af116be2d44554878f04661b141c185f72346358446d8adb0fce0fa438b842104922c32149c2ef05261f2457942ef8f922aaa149c3651a4a5b2a0f0caef169e2c0c553895916b5028e28b85130dc60e3c0f085170a260374b418353099a0bbc1af829307de0eac0da833b0fa608841eb85170a2603741d582cf0bd21454a5396830c82028c0f08ae716762d043a0875d2c320174187934115a213ac38089531a064254afc85a118550fbe177835f071e028c1a981e10a2e144c06e9683099a0e541eb8ae716762d043a08249096e340c56887c92c722cfa124c5170a2603742d491c30492599a1ebc64107ae2bcc4cd82330356544458b91c3160d0f5e39f86c50b32589c937932f05ae2b7c49791c324be47d4570959515e10a4e177835f0c860e3c05181e12d060d4c28985150a06133418c946b00a61c7c25b829315e62d044cd81ab162d0bbe28b851301ba0bbc1d283a9044e0cea177c0a30a2e144c06e85150b861d7417785a91b96470c0298a410d9a09245248bcd07de529c1cc8a1907ae1a0435787130436032439780f51cda021c87d811521e50bbe28a85132d06145c06e837f071e028c25b82ef075a529c0da833b0bd24ce43d287d3044231941a694eb01e90bbe32180a306a6078438f96830a261454281831928d60c948cc829315e60fd45a08dc3046629ba149c73f265e237c3b740a38a2e144c06e87950c3e168c4f984ad01461aa4029865d0f8e0cec4e682cf0a9a0a4c17784970eba27b4280c62d16c5125e256926d0f52239c3ae850110120fca177d6610c360bba149d35316c5028e05184ad13e6168c30f85170a26037428a940128d601ec11084970bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc66a82070245017e7e48cd50bfa17e402f882d03ea048e6ca830b020d017e02a82b91b5e01449d8405599aa0bf408340518bfa17e402f80511abe050c0a4813d1a1a36bc69782f91f923654411805480c302443ed40558bfa17dc02a405180be17f42fc85f700a2374c0a38141029a34346978daf05f236540fa882f104a3f2402ac2b905b20762028c05500a2017c2fe85fb0bf20184697813b027e34346d782fb1b2a07d441788250246351c07f83718fba0246048808b06a733cc19fd36719b5048e2fe85f7024623c419f42fb80c234bc09f8daf0276343466a82fb020d0cfe15c81d983b635f2030c05500a2017c2fe85fb0bf20cfc679806101ee042c0818d471a1a02440a287dd1b5e20bc17c81f51b290186030805f027233542fe85fb0bf24ee40ec9191099a13846e487ef07c6223441981f506a50cfe030805f027233542fd85f901d652ac9dc81d9232213342708dc90fde0f8c4468833067e0d4e6ca82f91b5e3f240a28d0c867f17f42fc81f4863313e457c42c599960a36146819703263a62146ceaf033a3daa11cd70121c50786b1687b500cf365c5a59283168e033404082c51656019c65c85a1051a2c3a033cb4b15d20e146cb8239063207840b1897d067e1b2432980671a222a820f0cb1d04720d4c36486531a222a8403395f70a9e2af4a6840678d9228fc5a1801903c2138c0338ad286a708e419fcb450a6a24bc8b4848325f21c5c569431996962ba41c2883d02e62cdc5a58d9704722c74a6a85712b4a3fdc3f285bd126a34a429a8b44858b365c5a58081099a167c16294d5107a05cc2dd85711fed0b163a3859f099a2ba41c280cd04722c7439284a1065a4f1c5a185f7058a2d1435e853524920f7493d8b0f15a614344c084ab15fa190c164c35f1a490b165748d970ca626042418ad317621262146d1710a1a15da141c5a10b3a2cd213dc1d10be108e66cb8b4883ef2d4c0098b4083a709b411b828c810b1b6406a808482cf059c05dcae503a62ccc3e48b3101764f1c59640bb95ca074c59987c916621f2c595879b03a202ec329817081772b940e98b330c0e1f2459887cb1656005457c81f71616107c351879b03a203344b6896f165e1af405d94df07f22c641ea9693078a40a489283db0472123c23680930be205c477e851d0a3e1dcc3bc8c4f0c7e4d9c06e90cd020e2d9c4bc88f684731e3c1a9822d8466120a05dc5f703a62ccc3e48b310f962cac0fb8b0b002a2be43da8b2909262c6435e87450d4634f405d833f24d107de00a8af916661e6c0e886cd2a6a17c454e85790b4a0d9458c8d331651074e0e986cd0d560034b1c8b31159e1f341528b2b09be29048e58af905160a6c3218a9d270e120c4d783610d4e0e0c59696812502193c4368567165e37bc59441d39616074c24141df870a0dea0e9c46929d20034b1c8b3516620c5c567829113fa121c68182a512662a741af914d0d2659dc8cc8165165e2c645968b290b72486c57c41698702108c2cb816503be1bc437286eb0de65be20b3d4e9166902ae63887cf18e5004e0558b270026181c296816702d200540068b5f1b8615c434e8cbb162e58fc539416982ce02ac5798add054a2c9c00985f716ba05a455581d3149e153c0fb41d395e62b740e98b5e83ef59dcb1f8b59134a2c5a0e9c69d009105a611783610a5a276c58b84232b5210d20b3c0130c0e0a0c29684b68157004c29687970156059c11c8699096d059e05585790a5a004c303937f096d02ae0558b5f0d3a14b45938a7715ba004c0b3868d04722aac60f811882cf2d7c3cb8699162e4eac65d40ab8a5a07aa054c0151c725942052d341283a024a046c22b090501262ac837080272c9c0468af3160e155c1e284210946012456e872b0472004c46888cf0fca1a4c4588927264613241628c5701522d7a009cb070026029447f40a986e61adcaaa40a58c86181c2968cb9096e12749808057252d023658380a5115a224400980a90c162b740e98609006a0a9402482430e56108459384a30aae4c7c6cc84570986112407082c5081e267c3f48c9f286a02ac046950a8153029446d8673160d029658388cb2b8e2c9a024c01315ba1cac2fb878d08ca2c9c2518049144228745bf8c0b0d4207541528361045e02a41168d2b04a6095c1088169014a02b408d87f9059228b4418885510a2059c3499189103e184c9c683c30fbe1fc413d81f6845b0d8415281d50d42128c321872b10722a3444188530bc2249430982c9058e1cf426083190eca4b0462291fb188d05a61178361054a075435084a30e561fb43fc8169045a095c41c88530bc20b1c3b288e083ef189c0fb422d814a02b20b4c22f06c20a940ea86a10e5628b45fc8169015902a62518649081e10243238c4507ae31042ac8915188d02961b0808b084e10d2024c465164e004c56e80490b860294116899f015108b610882131b5a2bca054c63911c622d439584570d3e10842ab83c5112e112425181d50022103c6c280a90062236c03288ab045a126a052c465164e155c1e2869f0842004c56e872b137a26fc0528b7b17421e842268562814b004c052800d173d0296321864517361b2436840498e56012434f81d507ea02946448a0087eb075434f8583014a331a024c3f517162e4c02485cd1b71113649289230d2622544589323089a) (ReplayFast.packedGroup 6 0x177c0328d0d012201146978033035a014403088c9030633cc02f850f1bae140c02888c9046e002a032cdcd0bbe102c0228d2f02f6060c0c38d4719e6377421594f71bae368c9b38cdb0062110c3d8806080bf00dc6e280451a5e1334269944d1b9100de0228d2f0bf617dc01b805f1ba6101c04783c91a1a10ec6e6844119b603a461e8cf30306357a02fcdcd00be343401b85fb0bee101452683c9098210ec2208dd719b602bc0328d5e815f03bc16a4091830e3772032c0451a5e03a402d405f9b9a17dc2fd803700be0f2421d815b008a34bc2208cdb187a13b46af805582f6351a01bc05f00aa357c439803700c30114697804300a205ec0c181851a8e33cc6e094f71b46038c032820f040a36bc1798d9480b7060c6794055806e016c0308dd3097e34340ab84ed00aa351a030c05f10fa1fe44398879006e0114697804300a217f42fd8dcd00c2034c07980eb01de01946d18cf319b6048c107820b015e02246ca8daf1afa090c3ed849f01f23432030cdcd02be017c43c8885006e17ec2fc80611b920f84234846d267233ca030c87311020114697804300a217e42098ef7040201940738da316da08746ca81b91af9017e2028dcc80b721cc40380451a5e016c9af8d0c80b721e401b80451a5e010c2fe85fb204603dc08287db0122351a02ac879008a34bc02185fd0bf603fc0304047846e0782022c0471b2a017c0a982f51b82016c6e28045040208241028de11b460d1c07980ed1abe0624679404580aa374c022840b1b9901162fe85f9008e36540fa85f700be035c41a88f310663434019805b1b8a054c02280551ba601443f580d30f0e37843b3864c81af017c0238d950bfa17e42fb81031f92405c15c8d7d04064d6a02dc05b1a1e343202dc0551ba6101c02f82f51b82011c6ca80510bfa17e425f805b110221cc419880703ea07e410282811b4633cc076910f26d6351a02fc0471b2a01546e985fd0bf236bc10381f5105e21dc6878d0d00be3714047c40700b5017e6d780471b2a081c2fe85f903ea20bc02a8dd3106a23cc02f8de11a1e34346438825011e35f420c861d078e00b41e9408f8bfa17dc16181da80bf17e42fb876d0426103c326404785f236bc02a8dd300a217e42fb80471bc21db4109840f0c9a23cc432832080b717ec2fb84bf0795011e17c8daf06160c0c66a85fd0bee016c09d830b0606335437f80d701e2023c6d1805b05f236bc02a8dd300a2011c2008dcd01ce017c6e283b726da0d346be8fc9006a343416193ec81af023c6d1805b05f236bc02a8dd300a217ec2fc84cd09e23724023840107c622344428863235a0ae47e48d0d006652846e6408f81ae04d46e680fb09e2372404780db01c20d4a07dc0d700b60be46d7830b060633542fe85f705de03ec0e240d780b60be46d7830b060633542fe85f701ae04ee0e287ef01f7274c7e48d7d1a1a0b0c0ed882510ba0c7206bc30b0606335437f810f01ae023c078cdc9082a0eea06bc30b19aa373407287b31abd023e02a8dd30802011c02d82f91b5e014466a85fd0bee017c6e2842f069a35f47e480351a1a1fa41618b7080bf01546e98401008e01442fd85f90bee00dca25806510c2223c43983e30796141c25f831f1a1a0ae47e4405b84360be46d7830b060601546e98cd500b604fc106820f021e35f46d181c1085e18cc6e280f101f6023c06b8dc91c2a079c0a7865b00bd03ee08786ff00aa374c0288cd50bf6133427784f51bba37246e683df10fe172425f8dd70f463434811823681e30be46d7813f0dfe0c2c02a877e81af096c23a83bc80bf17ec2fb884700d6373467980f301e211b46af8cdb0bbe11044f2405599aa055402a805f01ae365417c8daf190e04fc109820d041e1bfc08784e11bc235f46d1841b05da070421785270c2e19448c740d780be335410382030412035c6d78d7d1bc21d7427084eb05e21c1420d82cc81af081c1048daf292e378202fc0551a1a00cc0aa80510bfa17e402f8d95008a07d4416813b1abe04f407d8cf301ae1f841fd85271b9a10141ff840d1b8a37244158de081f704f42fe85f900be36540fa882f008a015468680330bf651946a380fb0fba050e045833e827b17f42fc805f1b2a07d441a888f0bf604f209dc5fd0bf2017c6ca81f5106a223c2fd813b027b133427384eb1bba3724a5d8dcc827717f42fc805f1b2a07d4417804500aa343401985fb025e351c07d837080bf0154686815500a20be41818305061636bc6e081431abe017c09d841713aa149c2e185e90ebe377419087b710ca235c3eb413b9b8a04bc66a813b0dfe1eca09dcd47027617ac2f48dd70a8e3774260852f163504ee0288cd50bf217dc29089d50ebe157c1fd83211bc222a4430405f8286357c17c8daf06160c0c02a8d0d0066014466a85fb0bf2133427084eb038a3724023813b1b8a0ff41f18887110a21dc3f0805f01a6130409e413b89c2335420b813b1bc2157c10d8619294e1e0418695c4827700cc0aa813b02922234069886300d60c7410a8d7c829313ac6e4804700a204ec20194b4828705541828dc1028605fc98b8d468287139c0c68ddc827f33541038213041a36546f08d7d06060c2c388413da9ea17ac6eb413b8bf617e426684eb1b92100c1f14123840a08246d1800f1bc1017e2fd85f7149a373202ac05f00aa)) (q (ReplayFast.packedGroup 6 0x266196875105420a6c00c839300ca02ac0588089053e003c04081d301ba07fc36480c50c76104c06680991aa2003407a93c723fa07840b3858701ca330c6b88bdd12ba09ac5eb40e5801a16ec2d8914b0aee152a06ec02d004a07f40e38d352d6a0324218886707a216fa062c0cd0daa1b5c32995730a66071c69a8867086102c63a880cd025604a40838d07005232cc64a40ab85420a6c00c839300ca0204066829f001a003c07a81d3011205542bf8ef721a21a0ca55967f0b7e05d40f04089801e0a8414d829f00320e4c0e98081001a019407a8d9103c101969e38751019a02dc0c0832680331d449e381cb065a003c1d38081053600341be400f87360e8c079829f001e02c400c8751258a0544098878307de393a007c00f053e0e841d1839b01c64c941578151025e4a1c18780dd2c8655f2007c3a1001e46d41cd808901e60e8c3e083e8801f022400794e9177d003e14d806501120e841d1839b05160314a7480f718062e7407682a504560d841c09681217221b491f8a8d108224a495e80ab001e03943e58de90d4a18a412a854f0ac2029cae78c4481cb03b41c08c03173a0d841529681247e24dc669858d0d8a03c461085af195502ae05587cd18dd0316a74839b07420224032829b053e03cc1d180f718062e74076838101f203942dd875d178a58dc06240f98b1a160465f87cf198103de5a383670da60e0485c800f8ed21dac877800f21d103c66018b9d01ca03b61c887cb184903961c0836121d9038e9ec8e5a81c31f64b5840dbac72507206bc7cd0f4500663a9801902be3bda058c2770e021c24007877c81334a8404c4091801e17b2030c06121d9023e8ce81ea8113023c3cd809100ca06cc1d083a3073604ac04484830c8202c48b380c5159a2b6456e8ac90e7e589c3d2856715a1031615f89a8811f06cc1d1839b0f2612bc3ab808f042e208405787b28163120c04481b300ca04ac3cd809107420e8c1cd829b29d203d432089a927de2b62047c757011d02be37c831a81230e84981868507360abc1ac93d903660e8c14f8249012255f41874091a50e1d6ca9c408980ca0e8c1cd821d01120a6c5e2408f895e490408681c8811301941d1839b0eba1d6caf1805d277200a414d950080cb0e841d1839b1a5a2a1417296350579018687490e71e724394871814704720ebc1ef405f80be3e7c7f0819121d9017e32582591fb5016e0ad951880ab17a4b5b405181d652ac81140458e9e000c3bf404380064b2a01dc41b0fa500de0e38636806b03bc6d3403384421874a78400b808600d40198d5f0016374c6e68037008a34bc375866f0dca1bc40c281871bba53dc6d1803b1bae17942f187a3163a01443af84c3103622b443d91550f761f5a028c0331abe01444aa403b808600d40198d5f008a34bca7b8da30016374c01b8dc5030e377447e805519b6373402885d9088600ec68681052a86255405b800b1ba6056c6e680331abe039466a88151032327c44580b104e235f46f082d110260f34627403b8066357c66d8dcd0886176407280371b8a011469780510076205440c8c9f1bb6222c16980b1001209c41218d7d057220ec6f04055806a010c04d9362808700cc6af804500b634ba01ac0331abe011402a8d2e806700dc6e2800b1ba6105c6e680451a5e010c02885fd0bf6057c0198d4701fe00d466d803101c2022c3ee87db0fea017c67980eb00d608043f483ff011e517a02fc045031e34ba01ac0371b8a002c6e980af1bae105c0198d4700be2f0cae2929908be152c61785e90069017e01b8dc50016374c0578dd7082e00cc6a3815f08b200d42f489d50a5633243d794d4806b011469781931bb900ce01b8dc50016374c20b80451a5e00cc26689d50bd617a46ee84d51b924f94a48928b0d6653149b3956a806700dc6e2800b1ba6105c0228d2f0066529c2f594f501d6003467994a3033a3772019cdcd1bae00d42eb8032806b01146978ddd033a4f346794033806e37140058dd302be105c6e685fb0bf217a44ea834109c6336c6e480e108860ffc1d983e319e62214a7688a32909002e0228d2f00c2357c00580f901fe0244686400b80c2357c0198dcd0816011469780430bfa17ec01a805f1a1a01946a380d719e6036c0ce8ddd0bba002c46188c70fb6222c0628089092a336c21d92ee81af37340308d5f006a01949e68d46811f10eca488dc880cb017c68680330816011469781911b82019408f8dd680cb102c01b8dc5008a34bc02180510bfa17ec1cc8daf0bba144446187db010e022c047405f808a34bc02f8dd72a2e351c0c9818f1bba33cc07589f880bf00cc20580371b8a011469780510ba2545c6a3818f19e6017c4618c6d0a22019202fc0451a5e010c2fe85fb02861f6a019c0451a5e00cc0188d0d19b64d9c679818f012100d60308d5f1b9a00dc6e280451a5e133426884d300be37746e48cf308224a2c23f914b031e066c2348d471b8252cc6eb80d7006600d468640d78ba2036c20580451a5e010c0288cd52a2e343425e845d19b64bbca6d83990876097c12e95451c6e368a02fc0451a5e134402f8ddc806b01846af803119b603bc01a8d7d02ae00dc6e280451a5e134c6e48b61235208743704091aa2e351a047d49919b5002e028800b0a1e179c6eb40658ece36bc80c8de080c3373420580451a5e) (ReplayFast.packedGroup 6 0x53a456e809f03c2016456d96ad01b2137c9408ad9159e2b2456695ed15a901660168ad129d22b743cc87c915b2005402c805700321e6c5648ad5159e024c3918d2106be2312016d4e915ba00b43e4800980122b6c039922f0ace1bfcafc4073a9d22b74405802d95b200b40068ada805b00240169171159e53a456e859f15b201cc01e8ca7002a1694a4880e910d22b22039d4e9008a2b72016cad929d22b740068adb008a003456d879b03a1002604a8adb005a53a456e880b012a2b6c0398ac90d562b2ca748add0ace57e437c87190e6a2b3456a83c5015e10dc1da8009263a168ca0d85a11ea244cc25e803f226100261e2869f0bee53a456e873f1596107c361878b159e166c25085070e722b5c4a283f1299a190c8d188db11c6455445c87e7103e22d4ae484d9068604040de82a9098e201400440af80e62b2404a8adb0ace57e439a8ad50d3e17dc56687a506be1aac56594e915ba46dc72993fb159e15e425085070e722b5c3648671108a08a48948ac680e7025456d809f03c23b7456c8569085a1ad4afc969700e6394a04fc09515b600b4a7487cd15b90256a748add00f71f240028ad880e701ec0398ada80f714f43af842d29d22b743e681e1149e118ca7c86dc80e71bfc3e48add2d22013e3e781e0808b1f2c0f04035836606d400787c70dc100ce441885325fe1da4039402d801a2b62003c07d00f603cc7244005810200342418005000e010c1be401f819e1b342994007800a0cb400c86af1466001c00f879b072a27040a88751021a06dc02280ef08c202ba00fc043000a001c00c86af1466090c040832d278e1d44066875f0756007c0168057002a2904019810704da57141fb89cd059e1b8406980f7104e15fc2af8b67062612d40ff8501004a034442688eb135500ce016800d012500b60218005000e006400f832d07561abc5198081278e00340168c5f006620246b88d3503d207fc64a88e7021603f4b07403380322734196802d000a010ca748019000e007c0198fc913de0eac182878318be09dcb58837f0d5e02049e38751001a1d7c3fe8867026613cc09a8775006a07a4b0780b901660b3c5c883bf005d00d6069871904860d7c0e681cf00ce0b5c01a8c7915b900d611982a5123221b4435884110a60b1c47592bd01f62c5a019c7830cc21abc5198c9503fe409c520803510cd00b600280070032007c3578a3301020cb43a894e9001a0984001852302aa00cc2d888670aee537c0164033800a000c02180070032007c130852302aa13f43578a3301020cb49e38751019a20240168033062607fc5458a390fee0cb40218005000e006400f80810d5e28cc00182610a4605543a893c7101200b4019831303fe34d427e80cf086100ce8bb80b1012a583a016d027047618bc189401f80320cb41d586af010253a4006801f005a015c00a8a410aea17042f8402d82e61abc06694d50ae200b440085c700cd00b6001857f0b762f72003c0190cc61b82002c32d015600641d6879b01024f1c021800d25660014078827722ee0bfc13c94f504de03ac07a800703463ba2003c54f00320cb41d680ab0f36001413b94f50086020400693c7256645dc078827904de03d418082cf0c861c049d2871505461d44905837f29d227542bb85710d5a4ad471188090af2173c07c88d904660d14508923f16be027c5ab40058ea20cb400c83ad019a010c40b879b2566482c04093c729d2003400387830ea6317c00285770ae2470c356842d005a330c2d88033192a272c01ad2331a8500ce05583ad0aee470c99c8571085a1ab41828da7006a273495a960b006603d402780670bba42ec12086311525013e840909104fa3b92016c783256655b469a949d03fe4ad43e08c94800b010c1968019075a1e6c00681a30ea61e0c3a880cd102e02ac959837f01024f1c4e682cf009e01e40a88c95029607fc62194eb14ba00b407a949d21fe43ec79f8e6d000a43ca027c6432566482c0db835527a2582c9c980f50ec2173a003c751065a00641d680cd102e1e6c05592b3241602049e394e9001a53d43c080eb139a1b84b0586530ee615fc9cc80f5062607fc69a8067176e175c02790611e7e42f40038fde809f275438585708087033419a80430ea2013a021c0190dc2010c3298335016e03343a882ab01fe1d24139404f8556013c96140ff8ea211ca07cd4e9001a03fc033808101f103fe07f801501022b7a07fd4e9003200349e3832d01022bcc5788aeb05ae1c3c32187cb00ce1e6c1d682c915c503ee3e58b1481f31d8c57940f789660efa00fc6e10033007c00c40f18e023592002c147000903963ca8538816b04b405a40e1880a056206ec8d30fa1036602b822480df01bc1bb40c5929607aa058c715053902ae1d2800f074d026606c827e8113234c3bd4065846e17d201bd49f24e50066066829f05420cb43a8801901c21f6437f87010f061dd43308339065e04cc23e803709f611ec453401985420a6c00c839300ca0cb43a88081019a0a7c006800f015603d40e9808906261c0438a82b305621c3c36a86d70cc214cc3e881e102ea16fc07287fe81130cb43a882a1053600641c9806501560224040800d001e0a7c0e9837f278e0a2c0f780c50e1e03740ff86c90c7602644d9956d02e641f4a4186ef1c6a488c2bc848302ce0b5c484823322c5))) (q (q (ReplayFast.packedGroup 6 0x164152878f164e1aac5f3879103c215bc285802d166a1284396881f113a22b44d884c3162e0f0436684330c461ac40e18274805b2bcc555822f0d4e17e43c7843b095a1d746d2870b1cd654dc15983c1004e05bc8b68b17091a1afc8c54013a9d20dbc009802d0ad64a045a9402d80262d4c00983b123c601d403d9065001a1e8c5938aab0a5200b203dc00d0f4601d4551938b191a14a45fe40759682566c5a94013802653a41d84013a9d20dbcb1c80130d5601645a082a5243615a4216835f06f2394c5558163045e0d2c4368693151a459470d83c1014e348a004c009011e00348b38b4723321e4403a807a811f036c00480c5001a4e2c56c835f06f253a45778b3d16ba05945538aef045e0a9459e8b23069621bc3f2808f168e2ee4935408f95de2a9c59186b524be15ac39a8b4f011e107421a40db80120314006938b15b21ad490d92370ad210b41af83790dfe1cd48bd8163011f0b5c5538b4f045e0a941a5886d0d262a348b293851c35002600680db00122bbc04782cb0b4607aa004c0db001a002429681eb15dd00260048a4f01b6039c0068aef01e214f499e400981b6039c0068b470f3203845818b2315de01ec353855d06da46645a783c501e216bc598824709420f5c0ea9639001103c60068b031646036c577836d23322d3c1e28b4729d22d7403d858d06da1b648cc84330d561b3424182e32bd60e1c88640e7801a07ac60c40e1801a2a9a06dc0e101b600345538b3d149e159c5a38d3700f50386b1c800d29d22d7459180e115b2039c4ce8b4e81cf003456c836129d22d7406d8b3d01c21a9c11787352502159c5a383850b1a5754436923f151a24dc29a862116a903860068b0281b7003406d80e1160608bc006906515b20a948cc835f103a2c8a070c0db233200341bc8aa681b70e3c06d800d29d22c0c5a78aa716ba0de435b81172ce62c4a06dc38f001a53a45818b4f16ba036c2fb83c508421a7c11784a30f1e18e40ea825111b65ae43dc87e681b758e456c407b801a2c4c591807b15de03149188b03169e120c8788899257101ee00680db162653a45ae86c31646263c4c5963915b20a940708b03243648dc2b4835f06f21bfc39a917b154e2d3c0b1822f0bee0754350834b145a2e8c436811b084a1a4c546807b08a2459469582530ff2102410887ec81c3003458994e916ba1b0c3c58b2301c22a9c1bc9199169e08b439b40e1801a2c4ca748b5d0b1258e40ef8ad881b700340f58b1329d22cf45918b5d2b7e1f9422581d681b3070410a95e312f6079a060d61d1bbd018611f802e806f598c40593f90d561eb43d280610446466401b875f0f6a459c11b80d50ace018ca4b8bbd011e0e5c14d920901820b5c24181ed09260e0c1a440619016466401b875f0d561e9411b86e1044e2e9201bc80b0f6a00961cc81b5073e003c0ae832506520cac07880e1139a098437082cf006a4c0c3c38dfd212a00949cc803700c203d468c80db096e0d22030c399073e423c87690e921ce43948718e6901ce21d201bc0c1006e459c07a8060804b0384007832902ba0b3c0da86e11bfa42543c3832b04c217b41cf89cd260600d40788325073253ac06c848326724fd49fc8025005234d40309495058a10ec8b38565026e370c25b84cd1476444c48e9461221903c61cf800f139a03c2070c0e1073e003c4e681110b5a03c2088c15d001e06d44e680e1073e044408f85ab01e1047ea7485c08223003c4e680e1073e169c078c48326061902070c0d5023e05742f48399036a003c07080f102221b8488a87871876441a08fc39f0f49044637082cf044e1e1c6fe80cd160a110c21f8e7126ce3bb473c94dc81c30384078c00f01aa0e6484d815d036a0e7c4e686e1059e00d41138787019a03c464589692c162a5a078c00f059e03340608e7b01e103861cf839901aa057408885e9036a003c2e1879d211e43a407386e1044e1e1c6fe90e321ca12ec21495a701c10446873879d222d04363ba86e0820f0a54a994105851a067c0d081991d1d040e3ae934d0621040675c819d1ee903fe205817881f738cc5188f0281f30d5c5c640f3829a05147ae40f181de16cc0668025267607a4b3040d9873e19f4a9a40d38bba0782067c22104f10336aa4872081732be42ce8c2c81671e6c03240b1989a319c61640af8f36015c0b8949700c902b6adc8b5e802b00342f581d10a9e140c00a8057164a2ccc58284a100325afc37089a716a1027e05f85f0812b1f24553409383ca573a040cb8703c101ee12980ad04ad01ce11783650b020594373828906961f9437489270c510166566802da9d22b74016807b15b500b6a748add005a2b4402c8acb0b2a128c21180810a621f9449a8073158e003456c873f13f902060498073158e53a456e802d15a20164565859508461e2c2a785592d2a2b6c00a928115b22b5439f8483067a414c499863d152501cea748add00e62b6c3e4808080e700b40f54059812601cc04a8059159e027c057802d15a200fc1dc8236815f027c039802d0ae9027e03980d529d215ac0888ada80b301cc04a8ac7013e2b64006805915b5027e0168ad129d22b742c887c915b615ac5648acd10be1c7446a8ad5247e46641af91c6812b00b402c81eb15b502060408ad880b353a456e87cb00b20782049c09f03c101ce366802d15a2) (ReplayFast.packedGroup 6 0x1aec4e686e1014e01dc00e80c5071254ec19b40c580fa470c05a8565096e27342b596510d76021c36480a7003a3e44855817302ce2e1426985eb2169007625b931712023f54914801d15c2059c11e8b1500822c32043c07d238601e40d9808702aa08da03ec0bb0dc2031403e86550cae0cec11b803f177a149c0aa808796ca49745c2407d80fa001e003857480fb02d405d80c500fe0b3c2b38087003a01f42a694ed046e00fc5de925c810f1b8420a80a71bc60fcc01f8a1f004e1d742f78089006a1cea03fc0d7162501f605a86e1017612b403b879500fa1aa401a8237177a007a03bc025292e08da00ec077003901f605a80c5017601fc06d80d7096a12b438387150dc2170c07480d10cca01f40658283010e42c408a8e5e81a3086c04185ef27720c4a062c0bb059e1b845e69095252a290420a85750d021aa439d80c528d603443478a1f29350346068802b02261d74a4d40d1a79a0342062c0bb252a2904354873b0d021b841679095082a2f3494e86570c6a031419d806d046e525c06840db84622c8a068c09b117605ba062c6e1059e4a7405d9095082a195c19d823703522e12036c029004601b203fc0bb059e1b8406280db01a2425452094910d52038420a946b0cca422403f876b01ce428a070c0bb0dc20b3c84a8415253a195c19d8237200606a40c38f8e80db044c03640d1818a036c0709491016a1b8416789cd01ae42842388ed701a21054013809b2a420fcc33888c10ae9039e01f93e681c302d406b80e1214211ac84f40e1816a035c03b86e108320f3c01380d080ef389c03b40db818a02d416786e1214e524420c83cf212a009c06b80d10039035e58b87c9000e2c52062c0bb059e031485380d7292203a484a801d1625031605d80c5166202d416786e101b62c4c5e690950d9a4a5494e84150aea393425682e90a99036e2d08b5c81af02d405d8b5d0f162c0c59189cd059e1b846d590b1214e397c34894910c3a1854222843d212a583c82586df16262a9c12686bb048a093c03d88d116b623fc2b38b3c818b02ec05a82cf0dc2031485386912922193c84a90ab16aa0f7458940c58b3e2d7205dc01506a102d606a880e814f0c54370408f844e1292004c00916b501ee3c4841f23ee07ca009c01316bd01d600786de80d309a416280691d75019e05a8f951f32133c7c9404b8326065c75140479dc6063c7cc40399fae3e5c86f403785ee0b92019c4e105dd00b68a285dd228500460258570801b001c241800900261cfcb1c8059018a003490d9697246e0d7c2bc8d0305ad003600380c52c720164241800900261cfc3da8791001a57e43d2809305ae0d7c25b8d02801b002400980070ad6202a003c48300220024009873f0f6a58e402c8007152e003456f8383054a4e3443587cd2a3a019c57f811d25022bdc58085670bf232b457d400d802600240f588590ace202a003c01300120de4983829b006e1c041d6800703d605f49069494800f00341bc91990d560a6c0098009006e0eb400396612cee578c98387010df2293c008831302a206dc2b383b915f50046025802d0066159c42c82d7001202dc02c80130e7e1e941af8039002600b402580330ace216400886ab0af223949fd843902de0a44085803f146d00ce0088009005a02dc02c873500261cfc3da81eb05ae011c3d2854f090612dc19e8487126624bc34991f5006631dc58f91d51671011e0048013005a07ac16b8011016e016439f87b506be12dc01ccd030905004602586ab001200b405b80590dfe004c39f922f148207ac00782d7090600441af87a70b8a340a008c02d016e012c36695350d56472c32187350dfe48bc0f5801305ae290424183830b9e0024007829f0b861be439f800d0f4a153c02380110a0600fca0082a701761224948403396222c2454c9323039e5982016c02d246200b4019893d009500ce0048013101600b400480130e7e4664832930725020d7c02c85c30f1600d49d48047090600fc05d8033054a340c1c1859112322c6c6038b3a80671e2c5718ae7152a2bb41f2885e805b0024009873f005a259c03a93072c7201648da835f090600cc5758b3900f62c42019c6c50e7e1a7c01c8b0d15322b84210803280731a7c362878b083e00e454f8a9500f7165468140398bee08ac3f9803911060a2c2ff40758cce012a019c22f054a17dc3c580330fe500b6b1c80130012003401680d6809700240258012805b4c1c35587ad0f560d7c1b680118ace1aac02c843b00222c7c54d8ae31636472c1dc864313f500462b3854f0b86016421d802d15d62a5457381d509460ee40088503008d00b600985670d56170c004805908761cfc0168b390772120c0238d03007e164405d402d80261a7c1e291cb0c86120c1c1860c802758e4a74801307d600240068059164e00b40fb8b5300ea0784285807b155659dc69b929709962c5a03dc55d078a1a7c57982a5045e0d8431c81d50c1e236c1eb8b17231212841a595ef02cd01d6009869f0bee0faca748af32c7201643c78567149e57e455586ff045e18e491788db162e464c241402d87d653a457980092c720164152878f164e2f9c009843b0e6a4a0408e930716b22aac2fc87410d4e08bc01685671682120c21084a32d3100b600494e9002610ec1f5811d16b21d042fc92810a9e1cd49838af32c72)) (q (ReplayFast.packedGroup 6 0x5d48ad81e1005b32e4016406181d601e41ca87c300060344030813700db043c0a9815b00d901861ca87c300060344030811b0e960044036c525005a0782030c3950f86000c89792c303c22784162808f0495017e0ba8011017e054c37f870d0e0e17543d980b5022e10b4036868f001e018406480ef0186017c5f581588193558405540c381fa1ae2030c0bf0e1a1c1c37f87b30e2a003c07593670d5a558403082e70cfa03d402f40bf8db20e543a540618e1a14ca011c0eb0192009c01182af00c102f63e48f4e817700442e340b980320202001c0b50152000c725408f870a03b202dc05b011d02d6054933e815b212486740a9807e003c0af81b504c2043429340898b3e02e203dc15d0239016e4ef8447087e38fa02ac4ad194e03948b6875d01361aa40888088809f00d497b404b8016059a020c0411d72066477940418342065c7f34037931a012c080400ba9d200dc0098005099a002c083829b2ce22c5c24186c700822d04249804f16b202f402c81e3252e136a027d67700150106241803729d2002c14d80412ce22c5c0028b5d099a013c02c8375064a321c489933900aa24ac16780d50211013e2418107070200dca74800b05361334002831700260a9497c886b164e1284ad685e10525010601b94e9000a2d740278012806f1d1c00584cd020e001414d967100821f24589859b070a27f4499892f1082227c476916909064be415680c700b22d54530837505560c9401b875b249d0106002800b053659c43a38107001204ac4fe893311da010402c81e3022612e4b3b812c808353a4002800b053605c40f096710256041c3a3859b13fa24cc476889f10820e1435782430572120c1568d03025a05240a181fb128a02a463b8128807702ac01283a880530dd405a400ba9d2025c02094e9164e00145ae8507099a0c5c250801315561a94083822f02de120c1c08a6f1682002c1558029064a02fca6f964f162e1b1c01d95bb085a0f9c03280bb285e105ca6c854b00b64ea4293870703ba2fd201dc013160e02b4227807a8053120c0028b5d164e004c55586a5036606d4007802500520e5401d8ddf01b20174b0c81b1250e1d6cb3796c316b22c5c58385f90d8201ea01dc5b705be00ec7154029800a0b946968125007600a42a887c7182d002e08380590236002c24c4041a9d2010404bc1e1008700140b84041800a53a40208747020e1e3c021807f0d86025c09a8129045e1a9c20f80c3126619d4abf85f7025a4ea408940c393fa041a04bc6c30f1e1f242ed8aa716060d941178097124a07cc5914097883e19d4abf85f716aa4ea45a740438f1e120c9c383830d8a010c3e48aa716260d9435295c9126624bc420889f11da57cc2118b3d0f2a56ec1f3809708a61b241568b548087120c1c1812b0012166cae48931125e22f48fa9169035e04ec3ca95bb07ce037404b84530a0e2894364812c80831d1c0838041026a08bc021813b0b221b34002800901960a2c24183830d8a0cf4499893101ba210445e8de7050a224c09480c307b241ca065c6cd0dbe594434d86a90252044c21085f70196234416d40cb8842119a021c041026a120c08383830e8e167c3b884871262016445e80dd007a010c1ec88930011010624181070d8a032c3e4800500822cf2065c7c902ae1c942d286c5020e0e0c06581312e162a9c2b9862882af169459181318f3609ea093c0c503c1041e0028aef02621f242bd40cb8aca1ab436680ca819f02b459340cd827e15b205ec3630e4e0a9424840758d1a1a1403a40918b6a4ce2047cfb51bf23eb202ac055036a463202ad6370f3600eeb1b85eb00b602f422d87310bd202442a2803b093a21a45838603025100ee0ab800f2c6e1b8401d87310bd617a4048854504c21b3c241810723661f1427f84a50d96023c110839502ce4e0c09380f50056008c02a80c918ca164c2ce8b0c817b58dc02d800f0bd617a40ab80910dc20334067933b017a5982083c6cb020d058686f91051fee3a2467690b680e7155403940bda67603bc0ab8c29017901360ce804c80fb106c0b0806a801b003403e4081801a0202056c00d015905d60068ccc82e300345c3416f801a33a2076c00d01d9029600680a481eb003407a415d801a355a0adc00d1ae105660068b74824300340904153801a330a0a7c00d11f1052e0068a7682930034b3a4147801a53520a2c00d2add050e0068d62827f003450c413d801a264a09dc00d167d04d60068aa8826700345994131801a2bc2096c00d16ad04ae0068b14825300345824123801a265a08fc00d195d04760068c72823700341be4117801a15da089c00d16a10446006873a8217042c088910b097a3d0a088c4bf09763d2a085c509223503c611a8c0d04ce0d7421b843901d30adc01740e785220a0c58b40e1829a050474a40dd801a2c92033c0670631036e107820b20ad025e4e6809705b9035e99c85f481a300340d140cb8866169406540218d4e0082065c5490a8a12d406e4061981a01841ae40c58f961f3c00282e081772ef42fa40b5864a02aa048c5f1059e024434140a798a23994866401d81aa0072043d3312a661b349ac407d8eee31742cc8c72803b02d405d807d2386159424184b7003a00fc2f790b5004a4ce48468edf0ed601de0638b12803b021c03e91c3016a1594b28856b0d92) (q (ReplayFast.packedGroup 6 0x362e182b90646219446b87d70f6a168419887170019007e0018007003e02fc066401f800e4ce400380030152013200ec01f0712007c00e8d0f000e002c1ca82e4803f000ca778029000e010c00581070096059438b813b16821f243cd8b3c803b008c281801d000653bc003802501ee040c025401d805200440038003072a00747cf818f1dd64d9c737808b001e06d42e186e121fa00d400f9361022a1ab4013939521e900760038399001e000c0118029003a011c3cd80b5041e1dac0a6809d13162f3458980311d4a3edc06380fe806305340c78f05081637d200ec0070732003c00181b5036600a49b3801d1cce423400b82cf040212046fe909526710076003800f0006008c018876b003a0014004879d216d00c6014820f002e4d9c00380231c861dac107814d08ee014471d40238052001c00180a9001e42d40118cb71f760e641ca818f21ba4404784936719da3a1a011c00700460e6400180070152003c85a90dd041e343c7af802900460e5402091008047000c00380a9005253bc88e81951e12008c005810700961c5c147402b80f6057401b4029800e000c05481b3036a003c01594ef01de00cc034936701ee002c15c83250206017401884930052204402880c080633f547bb8ff5013a391c7ec81410062037c54793ed01a63fe2026c0c9029d00ce01580330016010e00382af02ed00ce687802b000e003c19282e50556377c07180d9061e1d74076402b8056001c01983950e12002c03a835a806700ac3848007072a0e641738d0f2706003c00181b5036602a44e686e106b646a427c804a8057001c1ca8399002200ac05b85d5190d00ae1c4800a80231e4c3cb80070006041c01280a9000a004401580331a920e0424140338f2e041c3ca819902ca37b46db876b167900ae001800700221e5c08387950f2637cc6a98385047900463cb804b1512003c00587930e1a1c0c3448681004a02a40da839509ee0d348d486da800f00443448c6b00c659443ca813f000e31a2008c0030bde004417584310056010c005402b82aa02dc019802a808700441c482ea80570c243df4011802203440014011802200ac07b800a8057004400580030be60e240aa90d12b1e00ac342804d04925ad2008d2f70095000e008800301de02ea008c011001603d40218033009502ee05d81e08023466c00180ef0022051c65c903b1fee05fc1c4911e80871e4c3cb80ef01fa354c021883c81fb1e4c0778cb881ef1e5c91483890d0a1a340f8884f00d103d607780030022051c5ee40ef9006032a076c04b025e05da026c68d0d2e121495240498092013474c818b1efd01a6082806881d303a45e0403b803200ea075c97b169d038e1ba80e281d315f460440e386d6002a03ec6af00320dd40f1807d052e2e9403240dd869e012a006c59918b60032069c3fb0fa5030e01a8110809301340c681a11d21002e00280cb29d2034c45f810700b2034c1b1872729d20014152800b009205942418641234221ac91f8853125220fc0618b270f9206ac58180c91625034ea7480cb000a041c02c82a5028a04ec00480130b321cfc30240cb809657f40658005009602042d180d1807e17ba066c005019a012a065c0050096032c066c5a310121d742d1800f007e06d40d993b300aa1b846fe841503f60fca065c04b2bfa025a064c0192385030e3518c4881730ad407440b59f223f540c78ede81571654466404d833e0132052c3870ee1027e00c86e0812710dc07b409180322312047c5950531021e2c2801280fb02ac03183ac80db16942f7404982ca01241b182a50cda19ac1a592432a7d017e0a58b268033003c043805f010e018ca7784830032003c025831725ee016403e80a500ca027c0998013001203743c5859f070e1dc409084a11e9a37c4498806d120e0e7415d90c680fb021c06a8579001e012c03194ef05360a7c1508065011e53dc03e94f90f0a021c025801900c653bc18b8483053e0a2c036839d1cb60174a9d81ef2b76329c03f80cf018e0e1c143408f8f2e03c42e08093019a295c34a9228810f018ca7780b880fb519c2f8407996622cf48f38b0280db0a7c031806d01c65194992406d853e0a8403e86f72605018e00c8063071a0202031c00f00ca018c030c3890095017e01f806480830b04b0140399ce6087c6ef40378b3a047a016c1e5010e2f32001c0d1000600b40a881b701d600dc02f8041223e3c2c0ca8ff6806f00b40a8920b25660d546878003001e0e6401b803900c21e8c2e685cb199d01861cc803918be056c01b950f197100e601b802d02a206dc07580b509d605d48ad848b0b1500de016839924164acc0a883551a1e000c068800f0eaa00dc05a817502c100de0698bf6805b00b4008817500f100b60168399000603440078037007203ac30881b729ea078409c80610b963fcc0c98fb880c3441485b8fbd1ec24514107876b08ed00b600180d100be00b496887a32472246c64b85810122161c594402d8006017c068802d192e456c65c400381a20e5403081b702a2000c036801100f302fc025406d805a27d4025402d809607843a58219192d000e03081b702a2000c1ca80d102ea06fc3d193b522b600b2030c003072a034403093b5011d018603c800301a2018409b880f00d9018607580d100c21c1c0a9803680c301841b5804a811f) (ReplayFast.packedGroup 6 0xc00094e900260014004873f001604ac0068007001e058c00f81ad034e120a007c003001a009c00d8010801b0014a7480808017001400194e9002a0202001c001000600140044003a9d21d7c04080010276000c095842329d2004c39f878b001604d40069653126624bc8fa800f090618f4089803f006a0192007c001027604ac21194e90026166409985c1001e4efa006c00129d2280c00940038ebe53a4040800d02c6000c000813b29d2004c00581350b5203540998019003a1a1424186c5014a24cc00b8113275204b401080250251005e000800b026a17dc350838b002d0076000800d02c6000c2d4813329d2004c00e80a50905007600080110f2e1a64094813b001a058c00185a9026612a4a7480130b3224bc8fa813f242d0066000800b011a04d2006c01d001a006401f85a900ca000c9e68bcc803b120c000813329d2004c09d8599014a24bc8fa93bf0842005e064812880230004a748013001604d400281070096032c0b98009045e051409d80030e7e004409585a9010100461c29653015624bc37a8a12801b0004a74880b0025002e000813d02463c0400581070096032c09d800d002248ac0f081e30256120c0d28112801b000478080cb0276041c002800b012e59cc03e812b035a06ec2414001801a0004022400f82c6000a000c00f001a007402587b500520d7c1b480590e4e00043cd80a9002e1a943e48b3d005603242e0802280030004241402b801e003400e848900f1000600687b50002003c025802906d2016400c801d09121b141c3802b075602bc19980170f761f244978b3d0fc65bf4960402b801e0182014c00f001a012c3da838900750076006801d0089009651e8a5e803b00140038579002a0074007800d0f922c4c014809f0c8600945984029802a2c4c00c80070af22c0c20f8483001a1b0c00783330d4a1e24997822b128224ccabf85f701d62d52012c019001e0034199965109061b249978d8316a90076006801d000a025200ec00f1e02012a00bc00f009600347808094801f003400280bd003a041c002800f0a5a00343da803f002e12dc0b98165070a000c06a848301ae21c40128559161208cc0b2842302d21e7c8b94025801a3ae43e48076803b003c00c800d0b321f2c0f0803f004a16a45e68065279a0072012c00d0f96078402b87c91626120c007800d0f96078402b8f010f922a9c35296fd011d008e7808aa7162617b42a7808f0905003e00680c503c2008c02b8454801b00340088126801b00140408029004a2d6400c897b16a659dc555800f001a016408c86430dc1003600c92f70dc206cc0da800c801f00945ac96770052003c5a08107009605bc05184b72c0a120a014c02516b21b240078b410032156cb288b06804b003c02f8025155600a45a980050c4a4a5c08c80590d4a2d7438d800f16820064241822b00562c5c06489cd160e37bc49286290c02041a015c025155600a45a980050c4a4a5c08c805916ba1c6c0078b410f12108c29d863d166a24943148733020d00a60128aab0bf2003c5a080190d5200a4043892514822c5c2118743090500a60028029009e0202014c02515561a940028b5d0e36003c5a08107009608bc314892519622c5c029807303c10096780800b03c60014780800b0c4a003c5a08b53252e34ec7808107039e54ac46d80812ce60094b6d8482801f001400780270101003e0078023012d003e0028081000a012c59a801501ce005458b800716ba2c9c25085070052003c00f801a8053006404f96510c861b2450b8b58804f035400340178b52005a012c579000e12da011c5a3000d007e06a85f5007e012c00c82651175006e11a9228801f003c00385e7019603c41ca8084801f03340b68007003200d434885a3002a1b840d981b5001a0c5404985a70bd202cc2a18795022202e40e2873d02c606b400780cf0906069c03f400f836a001c00c86e1036605b401a86910b4600540068315012605ac01792ef02fa169c2f480b30a86460c9cc868b0fa60fec3ca81110172071418385e72a2e0094007812f29da2d345c48a5d00362bdc02d8969033603ea00dc5e90bce03cc0d6810b1e5a282404c8df50ed6240a003c01f2306001c001801f0e2e04bca8b8325003600e200fc0070f36002c00f80c30df9007e00c86e1000e000c09781b50f36002c78094d92b760054a7694e9004a545c05481b30032190c3e39399001a1a445238315012601bc050868b0fa60e2498183fb0bda0d7c2a78023003e009c3b584a7223a3c2485a80db0131009e0568066803f00ac00f87c904c602c4492859d0d2631ec5f68ca50c7203e2011c0032a2e53b4073807f00e22c8a00dc00b0006001c19283952a2e321a003c0d100060054936801b000e006c21885ef01ba024200fc08915f1006e00194650bdd0056653801f0b4a00549e685ee802b005402a803d0b4a006c9f3815f0be1006e00f853f002a329c04d803d0f2a039402a86a90106044400c86e1149218d41f6801b0389007e2d28002802b007c00a879b2c9d007e3cd806c802f05cc0014011a3365a0c025400f9e62029c57b400d8cae19540354007809203a2001c029003a064c0cb8011000e000c054800f0f3600cc00f80691d263a841cc839501c23a5474b820f0ed6005c714802d001a002c05f84ff096d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33156 : (runProg 6 (evenMask 217) (s33156,get4 s33156 0) p33156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h91 h96 h104 h106 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33156 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7425,(R u1 Z4 1)⟩,⟨Z970,(R Z4473 u106 106),Z970,Z970⟩,⟨(R u4 Z1827 4),Z5410,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6618,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3639,(R Z7591 u104 104),(R u68 Z172 68)⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨Z2021,(R Z5766 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2739 117),Z6866,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3830,Z7760,(R u1 Z401 1)⟩,⟨(R u91 Z1379 91),(R (R Z4844 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u121 Z2934 121),Z7017,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4025 u14 14) u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1567 15),(R Z5138 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2405 15),Z6364,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3102,Z7194,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3486,Z7458,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4511,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z5575,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z6690,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3686,(R Z7661 u104 104),(R u65 Z218 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4761 u14 14) u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u57 Z2086 57),Z5801,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),Z6912,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3875,Z7792,(R Z466 u14 14)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z4863 u14 14) u78 78) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2289 u106 106),Z6158,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2950 57),Z7079,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4048 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1646 96),Z5192,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2421 15),Z6450,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3183,(R Z7259 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,Z7498,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u87 87),(R Z4570 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨Z2665,Z6760,Z2665,Z2665⟩⟩,⟨⟨(R Z280 u78 78),Z3722,Z7695,(R Z280 u78 78)⟩,⟨Z1300,(R (R (R Z4781 u14 14) u78 78) u87 87),Z1300,Z1300⟩,⟨Z2154,Z5837,Z2154,Z2154⟩,⟨(R u53 Z2819 53),Z6936,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3966,(R Z7834 u104 104),(R u4 Z555 4)⟩,⟨Z1450,(R (R Z4882 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2330,Z6236,Z2330,Z2330⟩,⟨(R u57 Z3001 57),Z7134,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4197 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5297 u87 87),Z1712,Z1712⟩,⟨(R Z2453 u79 79),Z6533,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R Z3259 u128 128),Z7295,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,Z7527,(R u4 Z156 4)⟩,⟨Z1113,Z4626,Z1113,Z1113⟩,⟨(R Z1973 u104 104),Z5736,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2709 120),Z6831,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3780,Z7730,(R u4 Z347 4)⟩,⟨Z1334,(R (R Z4815 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2219,Z5998,Z2219,Z2219⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z6987,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4004 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,(R Z5057 u87 87),Z1505,Z1505⟩,⟨Z2362,Z6310,Z2362,Z2362⟩,⟨(R u64 Z3057 64),Z7167,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z905,Z4290,Z905,Z905⟩,⟨Z1788,(R Z5376 u106 106),Z1788,Z1788⟩,⟨(R u64 Z2473 64),Z6561,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3323,Z7359,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z7435,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z4482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5530,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2573,Z6638,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z176 1),Z3645,Z7635,(R u1 Z176 1)⟩,⟨Z1155,Z4724,Z1155,Z1155⟩,⟨(R Z2027 u104 104),(R Z5773 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2743 117),Z6878,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,Z7771,(R u65 Z422 65)⟩,⟨(R u91 Z1386 91),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨(R u121 Z2938 121),Z7028,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4032 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5154 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2409,Z6372,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7200,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7464,(R u65 Z31 65)⟩,⟨Z1023,Z4545,Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z5656,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,Z6714,Z2623,Z2623⟩⟩,⟨⟨Z244,Z3692,(R Z7667 u104 104),Z244⟩,⟨(R Z1256 u27 27),(R (R Z4766 u14 14) u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6917,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3879,(R Z7803 u104 104),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4868 u14 14) u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,Z6176,Z2293,Z2293⟩,⟨(R u57 Z2954 57),Z7107,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4133,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5232 u87 87),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2432,Z6478,Z2432,Z2432⟩,⟨Z3204,(R Z7266 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3548,Z7508,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z4583 u106 106),Z1088,Z1088⟩,⟨Z1945,(R Z5714 u106 106),Z1945,Z1945⟩,⟨Z2680,Z6784,Z2680,Z2680⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3732,(R Z7706 u104 104),(R (R Z328 u79 79) u87 87)⟩,⟨Z1313,(R (R Z4787 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2161,Z5854,Z2161,Z2161⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6940 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z3981 u14 14) u78 78) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R (R Z4887 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨(R u57 Z3013 57),Z7140,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4217 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5306 u87 87),Z1735,Z1735⟩,⟨Z2459,Z6541,Z2459,Z2459⟩,⟨(R u64 Z3265 64),Z7299,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3591,Z7534,(R u68 Z160 68)⟩,⟨Z1118,Z4642,Z1118,Z1118⟩,⟨Z1977,Z5744,Z1977,Z1977⟩,⟨(R u53 Z2723 53),Z6839,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3786,Z7736,(R u68 Z361 68)⟩,⟨Z1338,(R (R Z4819 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨(R u57 Z2918 57),Z6997,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z619,(R (R (R Z4010 u14 14) u78 78) u106 106),Z619,Z619⟩,⟨(R u96 Z1527 96),Z5076,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2382,Z6318,Z2382,Z2382⟩,⟨(R u64 Z3070 64),Z7178,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z914,Z4310,Z914,Z914⟩,⟨Z1799,Z5383,Z1799,Z1799⟩,⟨Z2487,Z6581,Z2487,Z2487⟩,⟨Z3351,Z7367,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R Z7447 u104 104),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4491,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R Z5548 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2584,(R Z6658 u104 104),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z186 1),Z3671,(R Z7646 u104 104),(R u1 Z186 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z4751 u14 14) u78 78) u87 87),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2035,(R Z5782 u106 106),Z2035,Z2035⟩,⟨(R u117 Z2748 117),Z6902,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3858,Z7778,(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R (R Z4853 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2267,Z6132,Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z7038,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4040 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1633 96),Z5176,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2413,Z6392,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7235,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,(R Z7474 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4553 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1909 117),(R Z5665 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R Z6725 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z254 u14 14),Z3710,(R Z7675 u104 104),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),Z6924,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3883,Z7809,(R u91 Z522 91)⟩,⟨(R u96 Z1431 96),(R (R Z4873 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2316,Z6202,Z2316,Z2316⟩,⟨(R u121 Z2974 121),Z7120,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4150 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1680,(R Z5266 u87 87),Z1680,Z1680⟩,⟨Z2439,Z6494,Z2439,Z2439⟩,⟨(R Z3208 u128 128),Z7273,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3563,Z7514,(R u4 Z145 4)⟩,⟨Z1097,(R Z4588 u106 106),Z1097,Z1097⟩,⟨Z1955,Z5718,Z1955,Z1955⟩,⟨Z2694,Z6798,Z2694,Z2694⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3738,Z7713,(R (R Z333 u79 79) u87 87)⟩,⟨Z1322,(R (R Z4791 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2196,Z5866,Z2196,Z2196⟩,⟨(R u117 Z2844 117),Z6944,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3986 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,(R (R Z4892 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2349,Z6280,Z2349,Z2349⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7149,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z873,(R Z4246 u87 87),Z873,Z873⟩,⟨Z1761,Z5333,Z1761,Z1761⟩,⟨Z2465,(R Z6548 u104 104),Z2465,Z2465⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7304,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,Z7541,(R u68 Z164 68)⟩,⟨Z1124,Z4652,Z1124,Z1124⟩,⟨Z1986,Z5751,Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z6848,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,Z7743,(R u68 Z372 68)⟩,⟨(R u91 Z1370 91),(R (R Z4824 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u57 Z2926 57),Z7004,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4016 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1533,Z5085,Z1533,Z1533⟩,⟨(R (R Z2397 u78 78) u106 106),Z6336,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3086,(R Z7182 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z930,(R Z4381 u106 106),Z930,Z930⟩,⟨Z1813,Z5396,Z1813,Z1813⟩,⟨(R (R Z2504 u104 104) u128 128),Z6589,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3357,(R Z7385 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7454,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4506,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2600,Z6674,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z208 65),Z3680,Z7655,(R u65 Z208 65)⟩,⟨(R u96 Z1222 96),(R (R Z4757 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2054 u56 56),Z5793,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2752 117),Z6908,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z450,Z3866,(R Z7784 u104 104),Z450⟩,⟨Z1394,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1394,Z1394⟩,⟨Z2276,Z6144,Z2276,Z2276⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4044 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1638 96),Z5185,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2417 15),Z6418,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3158,Z7245,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,Z7480,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4563 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z5686,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2658,Z6740,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3716,Z7688,Z270⟩,⟨Z1288,(R (R (R Z4776 u14 14) u78 78) u87 87),Z1288,Z1288⟩,⟨Z2140,Z5829,Z2140,Z2140⟩,⟨(R u117 Z2789 117),Z6928,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,Z3890,Z7824,Z546⟩,⟨(R u96 Z1438 96),(R (R Z4877 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2321,Z6218,Z2321,Z2321⟩,⟨(R u121 Z2981 121),Z7128,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4181,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5283 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u79 79),Z6502,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3228,Z7283,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3570,Z7522,(R u4 Z151 4)⟩,⟨Z1102,Z4613,Z1102,Z1102⟩,⟨Z1969,Z5725,Z1969,Z1969⟩,⟨(R u120 Z2703 120),(R Z6823 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R Z7720 u104 104),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z4796 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2212,Z5982,Z2212,Z2212⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6975,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3994 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1496,(R (R Z4897 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2354,Z6298,Z2354,Z2354⟩,⟨(R u121 Z3039 121),(R Z7159 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,Z4265,Z887,Z887⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨Z2469,Z6554,Z2469,Z2469⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7350,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R Z7553 u104 104),(R u68 Z168 68)⟩,⟨Z1128,Z4676,Z1128,Z1128⟩,⟨Z2003,(R Z5759 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2735 53),Z6856,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3805,(R Z7754 u104 104),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R (R Z4840 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2237,(R Z6078 u104 104),Z2237,Z2237⟩,⟨(R u121 Z2930 121),(R Z7010 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4021 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1541 96),Z5112,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3098,Z7190,Z3098,Z3098⟩⟩,⟨⟨(R Z943 u27 27),Z4400,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1817,Z5402,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6606 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7395,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7426,(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z4474 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z5415,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3641,Z7593,(R u68 Z173 68)⟩,⟨Z1151,Z4702,Z1151,Z1151⟩,⟨Z2022,(R Z5767 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2740 117),(R Z6869 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,Z7761,(R u65 Z415 65)⟩,⟨(R u91 Z1381 91),(R (R Z4846 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨(R u121 Z2935 121),(R Z7023 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4026 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1568,Z5139,Z1568,Z1568⟩,⟨Z2406,Z6366,Z2406,Z2406⟩,⟨(R Z3103 u128 128),Z7195,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7459,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4512,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z5584,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2611,Z6692,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3689,Z7662,(R u65 Z219 65)⟩,⟨Z1235,(R (R Z4762 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5805,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2761 53),Z6913,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3876,(R Z7797 u104 104),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z4865 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z6162,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2951 57),Z7083,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4122 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1649 96),(R Z5194 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z6453,Z2428,Z2428⟩,⟨Z3201,Z7260,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3542,Z7501,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z4572 u106 106),Z1076,Z1076⟩,⟨Z1939,Z5705,Z1939,Z1939⟩,⟨Z2666,Z6761,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3725,(R Z7699 u104 104),Z281⟩,⟨Z1302,(R (R (R Z4782 u14 14) u78 78) u87 87),Z1302,Z1302⟩,⟨Z2157,Z5845,Z2157,Z2157⟩,⟨(R u53 Z2820 53),Z6937,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3977 u14 14) u78 78),(R Z7837 u104 104),(R u4 Z557 4)⟩,⟨Z1458,(R (R Z4883 u14 14) u78 78),Z1458,Z1458⟩,⟨Z2334,Z6238,Z2334,Z2334⟩,⟨(R u57 Z3002 57),Z7137,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4198 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5301 u87 87),Z1720,Z1720⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨(R Z3260 u128 128),Z7296,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,Z7528,(R u4 Z157 4)⟩,⟨Z1114,Z4628,Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z5737,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2710 120),(R Z6833 u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3782,Z7733,(R u4 Z351 4)⟩,⟨Z1335,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨Z2220,Z6000,Z2220,Z2220⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z6989,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4006 u14 14) u78 78),Z599,Z599⟩,⟨Z1507,(R Z5059 u87 87),Z1507,Z1507⟩,⟨Z2365,Z6312,Z2365,Z2365⟩,⟨(R u64 Z3058 64),Z7173,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨Z1789,(R Z5379 u106 106),Z1789,Z1789⟩,⟨(R u64 Z2474 64),Z6562,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3331,(R Z7364 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,Z7439,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4484,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5531,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6642,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3647,Z7639,(R u1 Z180 1)⟩,⟨Z1182,Z4729,Z1182,Z1182⟩,⟨(R Z2028 u104 104),(R Z5777 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2744 117),Z6896,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,Z7772,(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R (R Z4850 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2254,Z6126,Z2254,Z2254⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4037 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1583 96),(R Z5156 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2410 15),(R Z6378 u104 104),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7212,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7465,(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z4546,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z5661,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩⟩,⟨⟨(R Z249 u14 14),Z3696,Z7670,(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4767 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),Z5814,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6920,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3880,(R Z7804 u104 104),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4869 u14 14) u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2294 u106 106),Z6180,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2955 57),Z7108,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4134,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5233 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2433,Z6481,Z2433,Z2433⟩,⟨(R Z3205 u128 128),Z7267,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,Z7509,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z4584 u106 106),Z1090,Z1090⟩,⟨Z1946,(R Z5715 u106 106),Z1946,Z1946⟩,⟨Z2681,(R Z6787 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z329 u79 79),Z3733,Z7707,(R Z329 u79 79)⟩,⟨Z1314,(R (R Z4788 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2162,Z5855,Z2162,Z2162⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6941,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R (R Z4888 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2346,Z6262,Z2346,Z2346⟩,⟨(R u121 Z3026 121),Z7141,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4230 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R Z5310 u87 87),Z1736,Z1736⟩,⟨(R u64 Z2460 64),Z6542,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3267 64),Z7300,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3593,Z7535,(R u68 Z161 68)⟩,⟨Z1119,Z4644,Z1119,Z1119⟩,⟨Z1982,Z5745,Z1982,Z1982⟩,⟨(R u53 Z2724 53),Z6843,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,Z7737,(R u68 Z365 68)⟩,⟨Z1339,(R (R Z4820 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6998,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z644,(R (R (R Z4012 u14 14) u78 78) u106 106),Z644,Z644⟩,⟨(R u96 Z1528 96),Z5077,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2388,(R Z6326 u104 104),Z2388,Z2388⟩,⟨(R u64 Z3071 64),Z7179,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z915,Z4373,Z915,Z915⟩,⟨Z1802,Z5387,Z1802,Z1802⟩,⟨Z2493,Z6582,Z2493,Z2493⟩,⟨Z3352,Z7373,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7448,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4494,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z5549 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,(R Z6662 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3674,Z7647,(R u65 Z202 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4752 u14 14) u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2051 u56 56),(R Z5786 u106 106),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u117 Z2749 117),Z6905,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,Z7779,(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R (R Z4856 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2273,Z6134,Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z7042,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4041 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1634 96),Z5177,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2414 15),Z6394,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7241,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R Z7475 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4558 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),(R Z5670 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,Z6727,Z2646,Z2646⟩⟩,⟨⟨Z257,Z3712,Z7678,Z257⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),Z6925,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3884,Z7812,(R u91 Z529 91)⟩,⟨(R u96 Z1432 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2318,Z6206,Z2318,Z2318⟩,⟨(R u121 Z2976 121),Z7123,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4163,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),(R (R Z5274 u87 87) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6496,Z2441,Z2441⟩,⟨Z3209,Z7275,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3566,Z7517,(R u4 Z148 4)⟩,⟨Z1098,Z4589,Z1098,Z1098⟩,⟨Z1957,Z5722,Z1957,Z1957⟩,⟨(R u120 Z2697 120),Z6801,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z334,Z3739,Z7715,Z334⟩,⟨Z1325,(R (R Z4792 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2198,Z5872,Z2198,Z2198⟩,⟨(R u117 Z2846 117),Z6949,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3987 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R (R Z4893 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2350,Z6284,Z2350,Z2350⟩,⟨(R u121 Z3036 121),Z7150,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z879,(R Z4248 u87 87),Z879,Z879⟩,⟨(R Z1762 u106 106),Z5339,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2466 64),Z6549,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7317,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3613,Z7542,(R u68 Z165 68)⟩,⟨Z1125,Z4668,Z1125,Z1125⟩,⟨Z1995,Z5752,Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z6851,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,Z7744,(R u68 Z377 68)⟩,⟨(R u91 Z1372 91),(R (R Z4825 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2233,Z6061,Z2233,Z2233⟩,⟨(R u57 Z2927 57),Z7005,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4017 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1535,Z5087,Z1535,Z1535⟩,⟨(R Z2398 u78 78),Z6338,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3092,Z7183,Z3092,Z3092⟩⟩,⟨⟨(R Z938 u27 27),(R Z4382 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,Z5397,Z1814,Z1814⟩,⟨(R (R Z2505 u104 104) u128 128),Z6592,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3359,Z7388,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3473,(R Z7455 u104 104),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4508,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5564,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2601,Z6678,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3682,Z7656,(R u65 Z212 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2055 u56 56),Z5794,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2753,Z6909,Z2753,Z2753⟩⟩,⟨⟨Z456,Z3868,Z7787,Z456⟩,⟨Z1410,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1410,Z1410⟩,⟨Z2278,(R Z6148 u104 104),Z2278,Z2278⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4045 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1640 96),Z5186,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨(R u64 Z3173 64),Z7248,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,Z7483,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4564 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨Z2660,Z6745,Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3718,Z7692,(R Z275 u78 78)⟩,⟨Z1291,(R (R (R Z4777 u14 14) u78 78) u87 87),Z1291,Z1291⟩,⟨Z2147,Z5830,Z2147,Z2147⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z3891,Z7827,(R u4 Z548 4)⟩,⟨(R u96 Z1439 96),(R (R Z4878 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2322,Z6222,Z2322,Z2322⟩,⟨(R Z2998 u106 106),Z7129,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u1 Z819 1),Z4182,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5289 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u79 79),Z6518,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3237,Z7284,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,Z7523,(R u4 Z153 4)⟩,⟨Z1103,Z4616,Z1103,Z1103⟩,⟨Z1970,Z5729,Z1970,Z1970⟩,⟨(R u120 Z2704 120),Z6824,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3775,Z7723,(R u4 Z341 4)⟩,⟨Z1329,(R (R Z4797 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2215,Z5989,Z2215,Z2215⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6976 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3996 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R (R Z4901 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2356,Z6306,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7160 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z888,Z4266,Z888,Z888⟩,⟨Z1771,Z5371,Z1771,Z1771⟩,⟨(R u64 Z2470 64),Z6556,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3317,Z7353,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R Z7554 u104 104),(R u68 Z169 68)⟩,⟨Z1134,Z4686,Z1134,Z1134⟩,⟨Z2014,(R Z5760 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2736 53),Z6858,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3806,(R Z7755 u104 104),(R u1 Z392 1)⟩,⟨(R u91 Z1376 91),(R (R Z4841 u14 14) u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨(R u121 Z2931 121),Z7011,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4022 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1544,Z5114,Z1544,Z1544⟩,⟨Z2402,Z6358,Z2402,Z2402⟩,⟨(R Z3099 u128 128),Z7191,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u91 Z952 91),Z4414,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6610,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z7402,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7430,(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4476 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5416,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6630 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3642,Z7594,(R u68 Z174 68)⟩,⟨Z1153,Z4704,Z1153,Z1153⟩,⟨(R Z2024 u104 104),(R Z5769 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2741 117),(R Z6871 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,Z7763,(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R (R Z4847 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,Z6110,Z2243,Z2243⟩,⟨(R u121 Z2936 121),(R Z7024 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4028 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1569 15),Z5145,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2407,Z6370,Z2407,Z2407⟩,⟨(R Z3104 u128 128),Z7198,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7461,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4524,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z5585,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3690,Z7663,Z225⟩,⟨(R u57 Z1242 57),(R (R Z4763 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z5806,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2762 53),Z6914,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3877,Z7799,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2291 u106 106),Z6170,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2952 57),Z7086,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4126,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5205 u87 87),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2429,Z6462,Z2429,Z2429⟩,⟨Z3202,Z7261,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,Z7502,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z4577 u106 106),Z1082,Z1082⟩,⟨Z1940,Z5706,Z1940,Z1940⟩,⟨Z2668,Z6775,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z296 15),Z3726,Z7701,(R u15 Z296 15)⟩,⟨Z1305,(R (R (R Z4783 u14 14) u78 78) u87 87),Z1305,Z1305⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨(R u53 Z2821 53),Z6938,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3978 u14 14) u78 78),Z7843,(R u4 Z560 4)⟩,⟨Z1469,(R (R Z4884 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2342,Z6250,Z2342,Z2342⟩,⟨(R u57 Z3010 57),Z7138,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4206 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5304 u87 87),Z1729,Z1729⟩,⟨Z2456,Z6537,Z2456,Z2456⟩,⟨(R Z3261 u128 128),Z7297,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3587,Z7531,(R u4 Z158 4)⟩,⟨Z1115,Z4632,Z1115,Z1115⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨Z2716,Z6835,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z352 4),Z3783,Z7734,(R u4 Z352 4)⟩,⟨Z1336,(R (R Z4817 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2221,(R Z6006 u104 104),Z2221,Z2221⟩,⟨(R u57 Z2916 57),(R Z6995 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4008 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1509,(R (R Z5063 u87 87) u106 106),Z1509,Z1509⟩,⟨Z2376,Z6314,Z2376,Z2376⟩,⟨Z3061,Z7176,Z3061,Z3061⟩⟩,⟨⟨Z911,Z4305,Z911,Z911⟩,⟨Z1796,(R Z5380 u106 106),Z1796,Z1796⟩,⟨Z2481,Z6570,Z2481,Z2481⟩,⟨Z3337,Z7365,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,Z7440,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4489,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5539,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z6644,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z181 1),Z3649,Z7640,(R u1 Z181 1)⟩,⟨(R Z1203 u32 32),Z4730,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2032,(R Z5778 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2745 117),Z6898,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3841,Z7773,(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R (R Z4851 u14 14) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2258,Z6129,Z2258,Z2258⟩,⟨(R u121 Z2940 121),Z7032,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4038 u14 14) u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5164,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u15 Z2411 15),(R Z6380 u104 104),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7224,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R Z7468 u104 104),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z4548,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1905 117),Z5662,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2635,Z6717,Z2635,Z2635⟩⟩,⟨⟨(R Z250 u14 14),Z3707,(R Z7673 u104 104),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5815,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6921,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z493,Z3881,(R Z7805 u104 104),Z493⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z4870 u14 14) u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨(R u57 Z2956 57),Z7114,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5256 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2435,Z6486,Z2435,Z2435⟩,⟨(R Z3206 u128 128),Z7268,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3551,Z7512,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z4585 u106 106),Z1093,Z1093⟩,⟨Z1949,(R Z5716 u106 106),Z1949,Z1949⟩,⟨Z2690,Z6789,Z2690,Z2690⟩⟩,⟨⟨(R Z330 u87 87),Z3735,Z7708,(R Z330 u87 87)⟩,⟨Z1316,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1316,Z1316⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6942,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,(R (R Z4889 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2347,Z6276,Z2347,Z2347⟩,⟨(R u121 Z3027 121),Z7142,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,(R Z4232 u87 87),Z859,Z859⟩,⟨Z1750,(R Z5311 u87 87),Z1750,Z1750⟩,⟨(R u64 Z2462 64),(R Z6545 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3270 64),Z7302,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,Z7536,(R u68 Z162 68)⟩,⟨Z1121,Z4648,Z1121,Z1121⟩,⟨Z1984,Z5746,Z1984,Z1984⟩,⟨(R u53 Z2725 53),Z6844,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,Z7738,(R u68 Z366 68)⟩,⟨Z1340,(R (R Z4821 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2225,Z6038,Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z7001,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,(R (R Z4013 u14 14) u78 78),Z645,Z645⟩,⟨(R u96 Z1530 96),(R Z5078 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2395 u106 106),Z6330,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3072,Z7180,Z3072,Z3072⟩⟩,⟨⟨Z916,Z4374,Z916,Z916⟩,⟨Z1803,Z5389,Z1803,Z1803⟩,⟨(R (R Z2501 u104 104) u128 128),Z6584,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3353,(R Z7383 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z7450,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4496,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5557,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,(R Z6664 u104 104),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z206 65),Z3675,Z7648,(R u65 Z206 65)⟩,⟨(R u96 Z1219 96),(R (R Z4754 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2052,(R Z5787 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2750 117),Z6906,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z436,Z3861,(R Z7782 u104 104),Z436⟩,⟨(R u91 Z1392 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2274,Z6138,Z2274,Z2274⟩,⟨(R u121 Z2944 121),Z7048,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4042 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1635 96),Z5181,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2415,Z6409,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7243,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,(R Z7476 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4560 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z5680,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2647,Z6734,Z2647,Z2647⟩⟩,⟨⟨Z258,Z3713,Z7679,Z258⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2787 117),(R Z6926 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3885,Z7813,(R u91 Z535 91)⟩,⟨(R u96 Z1433 96),(R (R Z4875 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2319,(R Z6212 u104 104),Z2319,Z2319⟩,⟨(R u121 Z2977 121),Z7124,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4164,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z6498,Z2444,Z2444⟩,⟨Z3211,(R Z7279 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3568,Z7518,(R u4 Z149 4)⟩,⟨Z1100,Z4598,Z1100,Z1100⟩,⟨Z1959,Z5723,Z1959,Z1959⟩,⟨(R u120 Z2698 120),Z6803,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3741,(R Z7718 u104 104),(R u4 Z335 4)⟩,⟨Z1326,(R (R Z4793 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2207,Z5914,Z2207,Z2207⟩,⟨(R u120 Z2892 120),Z6956,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3988 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R (R Z4895 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2351,Z6294,Z2351,Z2351⟩,⟨(R u121 Z3037 121),Z7155,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z882,(R Z4250 u87 87),Z882,Z882⟩,⟨(R Z1763 u106 106),Z5356,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2467,Z6550,Z2467,Z2467⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z7340,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3620,Z7543,(R u68 Z166 68)⟩,⟨Z1126,Z4671,Z1126,Z1126⟩,⟨Z1998,(R Z5754 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2731 53),Z6852,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3801,Z7745,(R Z384 u104 104)⟩,⟨(R u91 Z1373 91),(R (R Z4838 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,Z6062,Z2235,Z2235⟩,⟨(R u57 Z2928 57),Z7006,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4018 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),Z5108,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6340,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3093,Z7184,Z3093,Z3093⟩⟩,⟨⟨(R Z941 u27 27),Z4397,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,Z5398,Z1815,Z1815⟩,⟨(R (R Z2506 u104 104) u128 128),Z6594,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3372,Z7389,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,Z7456,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z4509,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2602,Z6679,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3683,Z7657,(R u65 Z213 65)⟩,⟨(R u120 Z1224 120),(R (R Z4759 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2056 u56 56),Z5795,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3873,Z7788,(R Z461 u14 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z4861 u14 14) u78 78) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2285,Z6150,Z2285,Z2285⟩,⟨(R u57 Z2948 57),Z7077,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4046 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1643 96),Z5190,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2419 15),(R Z6426 u104 104),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3174 64),(R Z7251 u104 104),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,Z7486,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4566 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨Z2661,Z6756,Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3719,Z7693,(R Z276 u78 78)⟩,⟨Z1294,(R (R (R Z4778 u14 14) u78 78) u87 87),Z1294,Z1294⟩,⟨Z2149,Z5831,Z2149,Z2149⟩,⟨(R u53 Z2817 53),Z6934,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3892,Z7828,(R u4 Z551 4)⟩,⟨Z1447,(R (R Z4880 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2325,Z6224,Z2325,Z2325⟩,⟨Z2999,Z7132,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z828 1),Z4185,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R Z5290 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u79 79),Z6520,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3256,Z7287,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,Z7524,(R u4 Z154 4)⟩,⟨Z1105,Z4617,Z1105,Z1105⟩,⟨(R Z1971 u104 104),Z5730,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2705 120),Z6825,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3776,Z7724,(R u4 Z345 4)⟩,⟨Z1330,(R (R Z4798 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2216,Z5990,Z2216,Z2216⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6977,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4001 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,(R (R Z4902 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2359,Z6308,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7163,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z899,(R Z4273 u106 106),Z899,Z899⟩,⟨Z1782,(R Z5373 u106 106),Z1782,Z1782⟩,⟨(R u64 Z2471 64),Z6557,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3319,(R Z7356 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,Z7561,(R u68 Z170 68)⟩,⟨Z1135,Z4688,Z1135,Z1135⟩,⟨Z2016,(R Z5761 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2737 117),Z6860,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3808,(R Z7756 u104 104),(R u1 Z395 1)⟩,⟨(R u91 Z1377 91),(R (R Z4842 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨(R u121 Z2932 121),Z7012,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4023 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1551 u78 78),(R Z5128 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2403,Z6361,Z2403,Z2403⟩,⟨(R Z3100 u128 128),Z7192,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4418,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),Z5407,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6614,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,Z7408,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z7431,(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z4481,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5417,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3644,Z7633,Z175⟩,⟨Z1154,Z4721,Z1154,Z1154⟩,⟨(R Z2026 u104 104),(R Z5772 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2742 117),Z6875,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R Z7770 u104 104),(R u65 Z421 65)⟩,⟨(R u91 Z1385 91),(R (R Z4848 u14 14) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2245,Z6112,Z2245,Z2245⟩,⟨(R u121 Z2937 121),Z7027,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4029 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1573 15),(R Z5152 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2408 15),Z6371,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3105,Z7199,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7462 u104 104),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4528,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z5586,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2622,Z6701,Z2622,Z2622⟩⟩,⟨⟨Z228,Z3691,Z7664,Z228⟩,⟨(R u57 Z1244 57),(R (R Z4765 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2093 57),Z5808,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2763 53),Z6915,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3878,Z7800,(R Z490 u106 106)⟩,⟨(R u91 Z1424 91),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2292 u106 106),Z6174,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2953 57),Z7092,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4128,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5207 u87 87),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2430,(R Z6470 u104 104),Z2430,Z2430⟩,⟨Z3203,Z7262,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,Z7507,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z4581 u106 106),Z1087,Z1087⟩,⟨Z1942,Z5707,Z1942,Z1942⟩,⟨Z2669,Z6776,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z301 15),Z3729,Z7702,(R u15 Z301 15)⟩,⟨Z1310,(R (R Z4785 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2160,Z5852,Z2160,Z2160⟩,⟨(R u53 Z2822 53),Z6939,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3980 u14 14) u78 78),Z7849,(R u4 Z561 4)⟩,⟨Z1470,(R (R Z4886 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2344,Z6253,Z2344,Z2344⟩,⟨(R u57 Z3011 57),(R Z7139 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4214 u87 87) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5305 u87 87),Z1734,Z1734⟩,⟨(R u64 Z2457 64),Z6538,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3263,Z7298,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3589,(R Z7533 u104 104),(R u68 Z159 68)⟩,⟨Z1116,Z4641,Z1116,Z1116⟩,⟨(R Z1976 u104 104),Z5742,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2722 53),Z6836,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R Z7735 u104 104),(R u4 Z353 4)⟩,⟨Z1337,(R (R Z4818 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2222,Z6014,Z2222,Z2222⟩,⟨(R u57 Z2917 57),Z6996,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z618,(R (R (R Z4009 u14 14) u78 78) u106 106),Z618,Z618⟩,⟨Z1518,(R Z5070 u87 87),Z1518,Z1518⟩,⟨Z2377,Z6316,Z2377,Z2377⟩,⟨(R u64 Z3069 64),Z7177,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z913,Z4308,Z913,Z913⟩,⟨Z1797,(R Z5381 u106 106),Z1797,Z1797⟩,⟨Z2484,(R Z6578 u104 104),Z2484,Z2484⟩,⟨Z3341,Z7366,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z7441,(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z4490,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5540,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R Z6654 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z182 1),Z3651,Z7643,(R u1 Z182 1)⟩,⟨(R Z1205 u56 56),Z4732,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2034,(R Z5781 u106 106),Z2034,Z2034⟩,⟨(R u117 Z2747 117),Z6901,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,Z7777,(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R (R Z4852 u14 14) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2264,Z6130,Z2264,Z2264⟩,⟨(R u121 Z2941 121),Z7034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4039 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u91 Z1592 91),Z5171,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2412,Z6386,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7230,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7470,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4552,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2639,Z6721,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3708,(R Z7674 u104 104),Z251⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4770 u14 14) u78 78) u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z5816,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6923,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z517 u27 27),Z3882,Z7808,(R Z517 u27 27)⟩,⟨(R u91 Z1430 91),(R (R Z4871 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2299,Z6193,Z2299,Z2299⟩,⟨(R u121 Z2973 121),Z7119,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4143,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u1 Z1663 1),(R Z5265 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6493,Z2438,Z2438⟩,⟨(R Z3207 u128 128),Z7269,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3560,Z7513,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z4586 u106 106),Z1095,Z1095⟩,⟨Z1950,Z5717,Z1950,Z1950⟩,⟨(R u120 Z2693 120),Z6790,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3737,Z7709,(R (R Z332 u79 79) u87 87)⟩,⟨Z1319,(R (R Z4790 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2194,Z5862,Z2194,Z2194⟩,⟨(R u117 Z2843 117),Z6943,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3985 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R (R Z4891 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2348,Z6278,Z2348,Z2348⟩,⟨(R u121 Z3028 121),Z7148,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,(R Z4245 u87 87),Z864,Z864⟩,⟨(R Z1760 u106 106),(R Z5312 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2464 64),(R Z6546 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 Z3276 64),Z7303,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,(R Z7540 u104 104),(R u68 Z163 68)⟩,⟨Z1123,Z4650,Z1123,Z1123⟩,⟨Z1985,Z5750,Z1985,Z1985⟩,⟨(R u53 Z2726 53),Z6845,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3791,Z7739,(R u68 Z371 68)⟩,⟨(R u91 Z1368 91),(R (R Z4823 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2228,Z6042,Z2228,Z2228⟩,⟨(R u57 Z2922 57),(R Z7003 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4015 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1531,Z5081,Z1531,Z1531⟩,⟨(R (R Z2396 u78 78) u106 106),Z6334,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3076,Z7181,Z3076,Z3076⟩⟩,⟨⟨Z917,Z4377,Z917,Z917⟩,⟨Z1808,Z5390,Z1808,Z1808⟩,⟨(R Z2502 u104 104),Z6588,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3355,(R Z7384 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7453,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4505,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5558,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2599,(R Z6666 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z207 65),Z3677,Z7649,(R u65 Z207 65)⟩,⟨(R u120 Z1221 120),(R (R Z4756 u14 14) u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2053 u56 56),Z5789,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2751 117),Z6907,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,Z3862,(R Z7783 u104 104),Z440⟩,⟨(R u91 Z1393 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2275,Z6140,Z2275,Z2275⟩,⟨(R u121 Z2945 121),Z7065,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4043 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1637 96),Z5184,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2416 15),Z6410,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7244,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7479,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4561 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5685,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2649,Z6739,Z2649,Z2649⟩⟩,⟨⟨Z264,Z3715,Z7682,Z264⟩,⟨(R u121 Z1280 121),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5826,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2788 117),Z6927,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3886,(R Z7819 u104 104),(R Z541 u79 79)⟩,⟨Z1436,(R (R Z4876 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2320,Z6214,Z2320,Z2320⟩,⟨(R u121 Z2979 121),Z7125,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4166,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5282 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2448,Z6500,Z2448,Z2448⟩,⟨(R u64 Z3221 64),(R Z7280 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3569,Z7519,(R u4 Z150 4)⟩,⟨Z1101,Z4600,Z1101,Z1101⟩,⟨Z1968,Z5724,Z1968,Z1968⟩,⟨(R u120 Z2699 120),Z6821,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3756,(R Z7719 u104 104),(R u4 Z339 4)⟩,⟨Z1327,(R (R Z4794 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2210,Z5970,Z2210,Z2210⟩,⟨(R u120 Z2898 120),Z6974,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3993 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,(R (R Z4896 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2353,Z6296,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7158 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z885,Z4258,Z885,Z885⟩,⟨(R Z1764 u106 106),Z5361,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2468 64),Z6553,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7349,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3629,Z7549,(R u68 Z167 68)⟩,⟨Z1127,Z4672,Z1127,Z1127⟩,⟨Z2001,(R Z5758 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2732 53),Z6853,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3803,Z7746,Z387⟩,⟨(R u91 Z1374 91),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2236,Z6070,Z2236,Z2236⟩,⟨(R u57 Z2929 57),Z7009,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4020 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1539 96),Z5109,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6342,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3094,Z7185,Z3094,Z3094⟩⟩,⟨⟨(R Z942 u27 27),Z4398,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1816,Z5401,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7392,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3477,Z7457,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z4510,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5571,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z6682,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3684,Z7660,(R u65 Z214 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4760 u14 14) u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨(R u53 Z2759 53),(R Z6911 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3874,Z7791,(R Z462 u14 14)⟩,⟨(R Z1418 u27 27),(R (R (R Z4862 u14 14) u78 78) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2287,Z6154,Z2287,Z2287⟩,⟨(R u57 Z2949 57),Z7078,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4047 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1644 96),Z5191,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2420 15),Z6434,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3178,Z7254,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3538,Z7493,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4568 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z5700,Z1935,Z1935⟩,⟨Z2662,(R Z6758 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z279 u78 78),Z3721,Z7694,(R Z279 u78 78)⟩,⟨Z1299,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1299,Z1299⟩,⟨Z2151,Z5836,Z2151,Z2151⟩,⟨(R u53 Z2818 53),Z6935,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3934 u106 106),(R Z7833 u104 104),(R u4 Z554 4)⟩,⟨Z1448,(R (R Z4881 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2328,Z6234,Z2328,Z2328⟩,⟨(R u57 Z3000 57),Z7133,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z833,Z4187,Z833,Z833⟩,⟨Z1706,(R Z5296 u87 87),Z1706,Z1706⟩,⟨(R Z2452 u79 79),Z6526,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3258 u128 128),Z7290,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z7526,(R u4 Z155 4)⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R Z1972 u104 104),Z5731,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2707,Z6826,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z346 4),Z3778,Z7727,(R u4 Z346 4)⟩,⟨Z1331,(R (R Z4814 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6979,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4002 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R (R Z4903 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2360,Z6309,Z2360,Z2360⟩,⟨Z3052,Z7164,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4288,Z901,Z901⟩,⟨Z1787,(R Z5375 u106 106),Z1787,Z1787⟩,⟨Z2472,Z6560,Z2472,Z2472⟩,⟨Z3321,Z7358,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,Z7585,(R u68 Z171 68)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨Z2020,(R Z5763 u106 106),Z2020,Z2020⟩,⟨(R u117 Z2738 117),Z6865,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3823,Z7759,(R u1 Z398 1)⟩,⟨(R u91 Z1378 91),(R (R Z4843 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z6092,Z2240,Z2240⟩,⟨(R u121 Z2933 121),Z7013,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4024 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨Z2404,Z6362,Z2404,Z2404⟩,⟨(R Z3101 u128 128),Z7193,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z966 u87 87),Z4472,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1825 4),Z5409,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6615,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,Z7414,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33156 ok33156)
