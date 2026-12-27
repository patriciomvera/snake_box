import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s23425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 8855247897879028072492) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1044959919931719728) (lf 5436416071) (lf 5436416071)) (lf 1958115)) (node (node (lf 13624254603) (lf 1106004) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 131955086458956) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074416656582) (lf 7231916387398939181068) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16175145137)) (node (node (lf 1466515) (lf 1026943869403299936) (lf 1466515) (lf 1466515)) (node (lf 33538930286629) (lf 8265105228598277226574) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 7231970434992514236436) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14093884496544902398014)) (node (node (lf 1946329101) (lf 981897974504865820) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 1022431474152505358) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622460577) (lf 7231979464182001549372) (lf 123709622460577) (lf 123709622460577)) (lf 3309873))) (node (node (node (lf 1335435) (lf 117653515763717) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 112161863598126) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1022435875822960708) (lf 14564335817) (lf 14564335817)) (lf 7315693645)) (node (node (lf 918828891447050372) (lf 17046757502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155307) (lf 16912449620) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 6124994650483552600078) (lf 114912858316945) (lf 114912858316945)) (lf 2007219)) (node (node (lf 10671562903) (lf 1144052852877934716) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 1035945568885194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603021) (lf 7010501420816051503126) (lf 6107603021) (lf 6107603021)) (lf 3383707)) (node (node (lf 10805829775) (lf 1026938369496236060) (lf 10805829775) (lf 10805829775)) (node (lf 105015911243935) (lf 1022435872601735188) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307497435301) (lf 972886377472131142) (lf 130307497435301) (lf 130307497435301)) (lf 3293509))) (node (node (node (lf 319495) (lf 981871589245796382) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 8855446057362144362542) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 127558583386206) (lf 14698504331) (lf 14698504331)) (lf 7584211047)) (node (node (lf 7600842271574581174406) (lf 1008919575289135182) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 7674593210272011567118) (lf 6107619411) (lf 6107619411)) (lf 2007221)) (node (node (lf 5973155865) (lf 1080959575597105180) (lf 5973155865) (lf 5973155865)) (node (lf 104465551376534) (lf 9298140915524447191126) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332690034775) (lf 972859989193064470) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 10625756950164750401552) (lf 7600842271570151194654) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1613893) (lf 1022413883174158368) (lf 1613893) (lf 1613893)) (lf 1071984270166999206) (lf 3490139))) (node (node (node (lf 1187973) (lf 1144008872278605868) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 8559955859918876213260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114718415)) (node (node (lf 14026940559) (lf 1026938371710943318) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328720) (lf 8265105227498765598796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 6936651393026784149524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1024123)) (node (node (lf 14698373279) (lf 14630469660) (lf 14698373279) (lf 14698373279)) (node (lf 12685107379) (lf 1022413881831981068) (lf 12685107379) (lf 12685107379)) (node (lf 69825364418639) (lf 936836689732173856) (lf 69825364418639) (lf 69825364418639)) (lf 3227941)) (node (node (lf 1351717) (lf 9298086841542593069086) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 936838889090973732) (lf 56630687948871) (lf 56630687948871)) (lf 16175145129) (lf 3375473)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 11745435815) (lf 113261241024556) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 1022431476971077688) (lf 5973286981) (lf 5973286981)) (lf 1859787)) (node (node (lf 1400971) (lf 14630838362) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 117661569302606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416623758) (lf 846753702068322316) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974965)) (node (node (lf 83417800140907063963435012) (lf 1135030260460388448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 9298122896727891165262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 7674728321559367811092) (lf 14564384969) (lf 14564384969)) (lf 140204511707326)) (node (node (lf 18144022421519) (lf 1080977167783411740) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916332548268) (lf 1044959917650018318) (lf 103916332548268) (lf 103916332548268)) (node (lf 827491) (lf 7969885255928744820796) (lf 827491) (lf 827491)) (lf 3277113))) (node (node (node (lf 1597603) (lf 139647037456412) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 119858445107246) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022435875957178438) (lf 5302231115) (lf 5302231115)) (lf 16175177957)) (node (node (lf 81604190059559036492267526) (lf 981896877879017548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 126458199326806) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595473) (lf 7010438366023221690382) (lf 132505178595473) (lf 132505178595473)) (lf 1859795)) (node (node (lf 14429642899) (lf 10603446300) (lf 14429642899) (lf 14429642899)) (node (lf 12416606375) (lf 1008926169741606996) (lf 12416606375) (lf 12416606375)) (node (lf 6107537437) (lf 828744801116946454) (lf 6107537437) (lf 6107537437)) (lf 3260681)) (node (node (lf 105014166282383) (lf 1144031961552699420) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 1022413882503069718) (lf 17114325167) (lf 17114325167)) (lf 9003056068993060733092) (lf 3260743))) (node (node (node (lf 1368199) (lf 1035914784640122910) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 113261777895476) (lf 3959808043) (lf 3959808043)) (node (lf 5436448837) (lf 6493893502061884063756) (lf 5436448837) (lf 5436448837)) (lf 8523735143)) (node (node (lf 2214731791) (lf 1135020364721520718) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 139653412798566) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 828740403070435342) (lf 14698569923) (lf 14698569923)) (lf 8523800679)) (node (node (lf 14563877015) (lf 1026919677798285340) (lf 14563877015) (lf 14563877015)) (node (lf 171527639466008) (lf 9298185951520720978006) (lf 171527639466008) (lf 171527639466008)) (node (lf 53332690001999) (lf 7969786161343779700768) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 1008894837821472912) (lf 10603888670) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 1022425977802244128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731273498665) (lf 3490145))) (node (node (node (lf 1253521) (lf 12080685108) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 126456320278586) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 675616916227932172) (lf 44535523106831) (lf 44535523106831)) (lf 1974385)) (node (node (lf 11879587985) (lf 1135024762768031830) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 9298140910026889052236) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 6493974571253223391252) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 119857371824266) (lf 16107044892) (lf 119857371824266) (lf 119857371824266)) (node (lf 9224227824150620029098) (lf 1022435872064864268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105784551419033653416149022) (lf 7231916400593078714404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559)) (node (node (lf 99517145063587) (lf 1144001175227105310) (lf 99517145063587) (lf 99517145063587)) (node (lf 118211393167559) (lf 1044959919126413348) (lf 118211393167559) (lf 118211393167559)) (lf 892971) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 125355869110316) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 1022431477239513148) (lf 7047159881) (lf 7047159881)) (lf 1663147)) (node (node (lf 42334217805837) (lf 15301927012) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 138552290541646) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 8560172032700990390284) (lf 62127843434573) (lf 62127843434573)) (lf 974931)) (node (node (lf 83572884127876) (lf 1035953267681312868) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916265447589) (lf 9371927887421373104206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905540248) (lf 936830092662407188) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114734817)) (node (node (lf 52229017165839) (lf 123151745450012) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 1022408384810631188) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 936853182406590526) (lf 1859779) (lf 1859779)) (lf 3440955))) (node (node (node (lf 303109) (lf 10604306462) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 138550143057966) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1130522267685158992) (lf 13893214411) (lf 13893214411)) (lf 16980484325)) (node (node (lf 113811198713999) (lf 1144026464598868044) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 123159932829786) (lf 105015105904807) (lf 105015105904807)) (node (lf 8855446076609906966728) (lf 6493974567954688507918) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389566565)) (node (node (lf 2214797335) (lf 1008893184392282140) (lf 2214797335) (lf 2214797335)) (node (lf 12416508055) (lf 1135030259721961556) (lf 12416508055) (lf 12416508055)) (node (lf 6510256157) (lf 846759199626461206) (lf 6510256157) (lf 6510256157)) (lf 3244301)) (node (node (lf 105014031999119) (lf 1026943867054456860) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 3211601))) (node (node (node (lf 598033) (lf 1134993976576671774) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 123157382692916) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 639588119208902668) (lf 114912724082829) (lf 114912724082829)) (lf 7449731119)) (node (node (lf 3288473613) (lf 117656670355540) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 8265069198701746569292) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973385237) (lf 7674728318260832927758) (lf 5973385237) (lf 5973385237)) (lf 2007257)) (node (node (lf 12416458905) (lf 12482723868) (lf 12416458905) (lf 12416458905)) (node (lf 1515673) (lf 9371954915616207143002) (lf 1515673) (lf 1515673)) (node (lf 53332689936415) (lf 7674692299359418548256) (lf 53332689936415) (lf 53332689936415)) (lf 3408159)) (node (node (lf 123156108083344) (lf 138549069316126) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 124805307940896) (lf 125907840344261) (lf 125907840344261)) (lf 16175145191) (lf 3424613))) (node (node (node (lf 1646745) (lf 12483338298) (lf 1646745) (lf 1646745)) (node (lf 103915728511141) (lf 8043744288718243676218) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364581849158054887438) (lf 7231844329804901122060) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 1008926172358901850) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 9298167931624653324364) (lf 12550840499) (lf 12550840499)) (node (lf 118761685926038) (lf 7674566191972782178324) (lf 118761685926038) (lf 118761685926038)) (lf 8389566525)) (node (node (lf 981886983952547978) (lf 112155823800348) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 68723570860085) (lf 1022399588314824718) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 846767995719483430) (lf 6510338081) (lf 6510338081)) (lf 3375405)) (node (node (lf 99517413531813) (lf 9371909846634584522782) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1022431475763118118) (lf 127008023044291) (lf 127008023044291)) (lf 811051) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 229383) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 9298194935630231552044) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1130517868430622782) (lf 15638012103) (lf 15638012103)) (lf 8389533805)) (node (node (lf 112711552835723) (lf 16912449543) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 15033172052) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 6936642382528994508814) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 1135033558995271782) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9371981930616901648462) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510305365) (lf 7010483406417541988374) (lf 6510305365) (lf 6510305365)) (lf 139654890127584)) (node (node (lf 52231030431767) (lf 138546787287068) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216607263) (lf 1022424877485293588) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280644) (lf 8560181070686570725444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 1351813) (lf 86870344761374) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 9371873826633658515502) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1130531063778312272) (lf 13893198019) (lf 13893198019)) (lf 16980484269)) (node (node (lf 113811198828687) (lf 963883579015348302) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 125359358771296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609906933904) (lf 7674566188674247294990) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7852564533)) (node (node (lf 3825410069) (lf 94563637493788) (lf 3825410069) (lf 3825410069)) (node (lf 104465954128038) (lf 1135039055815114836) (lf 104465954128038) (lf 104465954128038)) (node (lf 8389304397) (lf 855766398881218582) (lf 8389304397) (lf 8389304397)) (lf 3244303)) (node (node (lf 10625473221738958618640) (lf 1144037459110920220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 124804636852246) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3473751))) (node (node (node (lf 1187975) (lf 11543814188) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 1026919677798547508) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 6936642381429482881036) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175194287)) (node (node (lf 5436219409) (lf 139647037456468) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 963882476215369804) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721031) (lf 972855591146553358) (lf 52232775721031) (lf 52232775721031)) (lf 1908921)) (node (node (lf 12550660243) (lf 13690830876) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751533025091626) (lf 1022399588180606988) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 52232909938719) (lf 855771896439357472) (lf 52232909938719) (lf 52232909938719)) (lf 3244321)) (node (node (lf 12013838499) (lf 9371864810638310735902) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1022418281489170468) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175145189) (lf 3211625))) (node (node (node (lf 1006739467) (lf 13691297868) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 13690896460) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 6493992581253686394892) (lf 114912858267791) (lf 114912858267791)) (lf 16175177961)) (node (node (lf 14161191059) (lf 1135026961791287386) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 9372081008709192351820) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 6789140490831622602772) (lf 1777753) (lf 1777753)) (lf 1139548161054703804)) (node (node (lf 33537319477261) (lf 1035940071326973980) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 1022413881966198798) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510223393) (lf 7674728336952530599984) (lf 6510223393) (lf 6510223393)) (lf 3408175)) (node (node (lf 8412526037914533249156) (lf 9298167906335885885470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1022431476434206768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941731) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 10847144904496058220550) (lf 9297969755648862617644) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022420481854636088) (lf 5973286983) (lf 5973286983)) (lf 2056431)) (node (node (lf 1171595) (lf 14362386518) (lf 1171595) (lf 1171595)) (node (lf 6936768500368374268044) (lf 138552156323916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936862535504150670) (lf 7674638245168773726220) (lf 936862535504150670) (lf 936862535504150670)) (lf 132506789224625)) (node (node (lf 1728659) (lf 1035951068523839584) (lf 1728659) (lf 1728659)) (node (lf 33538930286613) (lf 8412679181188222074958) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210304249880) (lf 7969840197942238478356) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 14093884496544365527102)) (node (node (lf 4093878293) (lf 1008919572671741980) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021045) (lf 1130517865209397262) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272225) (lf 855787289602146364) (lf 15101272225) (lf 15101272225)) (lf 3424565))) (node (node (node (lf 1597579) (lf 117656670355484) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 113261375242286) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 124807723860036) (lf 15638077641) (lf 15638077641)) (lf 7315693613)) (node (node (lf 918828891648401540) (lf 927853682350473292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 17046683732) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573321) (lf 6493929531958414721038) (lf 123709085573321) (lf 123709085573321)) (lf 2056419)) (node (node (lf 14429659287) (lf 774706000279355420) (lf 14429659287) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 1080981565829988436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389353557) (lf 6936768487716607623190) (lf 8389353557) (lf 8389353557)) (lf 3178761)) (node (node (lf 12819112095) (lf 1035945568885194780) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 124804502634516) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 972891875030270032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342661))) (node (node (node (lf 581639) (lf 1008893186875850782) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9298194936729743179822) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 5460875833932270125068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523751535)) (node (node (lf 7600842271574514024582) (lf 1026933973664432206) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 138553766936676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 747675609777618958) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 10268893333) (lf 12080021532) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9371927891819419615318) (lf 1515577) (lf 1515577)) (node (lf 53332690034767) (lf 1044917583902130198) (lf 53332690034767) (lf 53332690034767)) (lf 3293461)) (node (node (lf 123705863954585) (lf 98966650126366) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042054213) (lf 1022418281220735008) (lf 55531042054213) (lf 55531042054213)) (lf 1071983720075411622) (lf 3539291))) (node (node (node (lf 1253509) (lf 11678031918) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 12482936890) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027648652) (lf 5903633720499123699724) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114718383)) (node (node (lf 10805715085) (lf 1035945570965700694) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 8486466156383682871372) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 7010438369321756573716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507)) (node (node (lf 14698373267) (lf 15033171996) (lf 14698373267) (lf 14698373267)) (node (lf 12685107371) (lf 1022424876948422668) (lf 12685107371) (lf 12685107371)) (node (lf 52232641437727) (lf 972865486751203360) (lf 52232641437727) (lf 52232641437727)) (lf 3260709)) (node (node (lf 55528894341157) (lf 9371873817837565493278) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1022431475628900388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8855486620552901755048) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 127005338443943) (lf 11543412780) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 1022435875017654328) (lf 7047028805) (lf 7047028805)) (lf 1859755)) (node (node (lf 1663115) (lf 15033475168) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 119860592590926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 855760901323079692) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 958547)) (node (node (lf 83418980732527781374738436) (lf 1144037459580928096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025196665124454420) (lf 9371909873022863589454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 7674737328758622568468) (lf 14564384921) (lf 14564384921)) (lf 2089213)) (node (node (lf 34636831121431) (lf 1144027563506122780) (lf 34636831121431) (lf 34636831121431)) (node (lf 138551150198964) (lf 1022399588717477908) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 891816086621175868) (lf 843875) (lf 843875)) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 810734803271188510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 123156980039726) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 124807858077766) (lf 6107553867) (lf 6107553867)) (lf 16980517101)) (node (node (lf 81605370651179753903570950) (lf 1008918475643289676) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 131955757547606) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 7969669057857863204878) (lf 123709085556937) (lf 123709085556937)) (lf 1859763)) (node (node (lf 14429708439) (lf 927828389891653660) (lf 14429708439) (lf 14429708439)) (node (lf 12416606359) (lf 1026940568519524436) (lf 12416606359) (lf 12416606359)) (node (lf 8389353501) (lf 7010609507207108591638) (lf 8389353501) (lf 8389353501)) (lf 3293449)) (node (node (lf 10671546511) (lf 1008926169741606940) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 1022420479572934678) (lf 17114325151) (lf 17114325151)) (lf 9003074083391570215076) (lf 3293511))) (node (node (node (lf 1630343) (lf 1080950780913909790) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 12080283700) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 6936615359831718608908) (lf 44535388872717) (lf 44535388872717)) (lf 7449927759)) (node (node (lf 3288473615) (lf 1135020364855738446) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 138554572243056) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 846754801579950094) (lf 14698569875) (lf 14698569875)) (lf 8523800663)) (node (node (lf 10805780629) (lf 1035926877187244060) (lf 10805780629) (lf 10805780629)) (node (lf 1405154423310975000) (lf 9371972927815693402198) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701911) (lf 792721501656055840) (lf 69825498701911) (lf 69825498701911)) (lf 3227927)) (node (node (lf 123156108132504) (lf 117658348077086) (lf 123156108132504) (lf 123156108132504)) (node (lf 97926681115941660810297348) (lf 1022431475360464928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282128667113555558440) (lf 3514795))) (node (node (node (lf 1384593) (lf 918833288956182580) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 138550948364346) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784527) (lf 6493974566855176880140) (lf 52232238784527) (lf 52232238784527)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 1144031962022789206) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 8412724216084984234060) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 6789122476433113088020) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 119859250970770) (lf 16912449564) (lf 119859250970770) (lf 119859250970770)) (node (lf 1548349) (lf 124803965763596) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 7010609514903689986084) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 99517413499043) (lf 8043744273325080887326) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 1022424878693253158) (lf 127007486189767) (lf 127007486189767)) (lf 909411) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 98959536390151) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 138550008840236) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1044959920737026108) (lf 13490512069) (lf 13490512069)) (lf 9224444023323630321834)) (node (node (lf 80999653353768227677749252) (lf 15436128358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 139651802185806) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 936825694615896076) (lf 62128917192783) (lf 62128917192783)) (lf 974899)) (node (node (lf 810731505810817156) (lf 1135032459483644004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 8412724217184495861838) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002698) (lf 6493974572352735019030) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 2072817)) (node (node (lf 52231030448159) (lf 125351037141020) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576082975) (lf 1022413882368851988) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 972881979425620030) (lf 1859747) (lf 1859747)) (lf 3506491))) (node (node (node (lf 565253) (lf 918821194328277022) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 139649654702126) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 124808529166416) (lf 13758980291) (lf 13758980291)) (lf 15906676941)) (node (node (lf 96217938911371) (lf 113258623828046) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 131956025983066) (lf 105015105872015) (lf 105015105872015)) (node (lf 8265082710607389065360) (lf 6789122473134578204686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8389566549)) (node (node (lf 3825410071) (lf 1134993975837704220) (lf 3825410071) (lf 3825410071)) (node (lf 12819259559) (lf 1135032458745249876) (lf 12819259559) (lf 12819259559)) (node (lf 8389402701) (lf 7231979443291280621590) (lf 8389402701) (lf 8389402701)) (lf 3293453)) (node (node (lf 855771900802154638) (lf 1035951066443415580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3244369))) (node (node (node (lf 598041) (lf 1144001175697211422) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (lf 16175194343)) (node (node (lf 5435957261) (lf 117656804573268) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 8412643151291691417676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 882783598598979598) (lf 48933972254741) (lf 48933972254741)) (lf 2007225)) (node (node (lf 14563942553) (lf 102260219002908) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 7969840204539308245024) (lf 69825498701855) (lf 69825498701855)) (lf 3490079)) (node (node (lf 2617548835) (lf 139648580960286) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 137999447474208) (lf 918844288368394372) (lf 918844288368394372)) (lf 132506789404873) (lf 3457381))) (node (node (node (lf 1646761) (lf 12483354682) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 8265105217603160948794) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 7674566187574735667212) (lf 114912858300615) (lf 114912858300615)) (lf 16175194345)) (node (node (lf 10134659219) (lf 1026940570734198874) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 9371954907919625748556) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 7969714097152671875092) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050675347516)) (node (node (lf 18143888187405) (lf 963882476215304220) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 1022405085873045518) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018385) (lf 7010609521500759752752) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 125906229502117) (lf 8265123216608507674654) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1022435873809694758) (lf 127008023109831) (lf 127008023109831)) (lf 614443) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1105948) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 9298239971626505338924) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1022425980218163268) (lf 14027399365) (lf 14027399365)) (lf 7584194637)) (node (node (lf 112711552868493) (lf 16912539772) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 15301640276) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 7010429358823966933006) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056437)) (node (node (lf 10256524826167014998022) (lf 1144040758115811430) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6936804533563976614036) (lf 981902372551442516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510305357) (lf 7969714098252183502870) (lf 6510305357) (lf 6510305357)) (lf 3162371)) (node (node (lf 52231030431759) (lf 139646433132572) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 1022425976996937748) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 936856480941473860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205))) (node (node (node (lf 1613957) (lf 86870478979102) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 8043744282121173909550) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 124809066037336) (lf 14698537163) (lf 14698537163)) (lf 15906480301)) (node (node (lf 6420178585566483398790) (lf 981897977390645326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 126458870415456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609772716176) (lf 7969714093854136991758) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852433461)) (node (node (lf 5972893717) (lf 11677319196) (lf 5972893717) (lf 5972893717)) (node (lf 104465954128022) (lf 1144046255204073556) (lf 104465954128022) (lf 104465954128022)) (node (lf 5704884253) (lf 8560172038198548529174) (lf 5704884253) (lf 5704884253)) (lf 3260687)) (node (node (lf 87046200935750735069642768) (lf 1135032458745249820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 1044959918186889238) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 3211609))) (node (node (node (lf 1253511) (lf 918828890909671468) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 1135006070466052148) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 7010429357724455305228) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114718439)) (node (node (lf 9731956877) (lf 981902375437156438) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 981896874993287244) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1044913185855619086) (lf 52232775720983) (lf 52232775720983)) (lf 1777849)) (node (node (lf 14698143891) (lf 13825064988) (lf 14698143891) (lf 14698143891)) (node (lf 11585104750433446281258) (lf 1022405085738827788) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364451407) (lf 7674728328156437577760) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 11476983971) (lf 7896134291938117009438) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 1022420480512458788) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241481) (lf 3359083))) (node (node (node (lf 9597722763) (lf 13825515598) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 117661435084876) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 7674584201973245181964) (lf 131405666967695) (lf 131405666967695)) (lf 16175177937)) (node (node (lf 1237139) (lf 1144034161046044762) (lf 1237139) (lf 1237139)) (node (lf 1466515) (lf 963883575726997582) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 8560027921910960783380) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 2214830093) (lf 1080976068271767580) (lf 2214830093) (lf 2214830093)) (node (lf 68723570810925) (lf 1022424877082640398) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 972874282844225584) (lf 53332287299617) (lf 53332287299617)) (lf 3457327)) (node (node (lf 8412526040113556504708) (lf 9371954882630858309662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1130517867491098672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056429) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 102266124582956) (lf 11342766243) (lf 11342766243)) (node (lf 7047028807) (lf 1022424879901212728) (lf 7047028807) (lf 7047028807)) (lf 1958091)) (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 828739303558807564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16174948529)) (node (node (lf 1220629) (lf 1035951068658057312) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 8486466157483194499150) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 846758100114833428) (lf 123709622509769) (lf 123709622509769)) (lf 115457101795695841518534718)) (node (node (lf 4093878285) (lf 1026933971449659420) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 1022435872199081998) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206689) (lf 8560145037491505184828) (lf 15101206689) (lf 15101206689)) (lf 3178809))) (node (node (node (lf 1335443) (lf 117656804573212) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 11677630510) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1044959921273897028) (lf 15638143177) (lf 15638143177)) (lf 8389501005)) (node (node (lf 1171471) (lf 963882479369502796) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 119861129461846) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353743) (lf 6789077437138304417806) (lf 132506252353743) (lf 132506252353743)) (lf 2056403)) (node (node (lf 10671546515) (lf 810734797835190300) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 1135024762163740756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107602973) (lf 792716004097916950) (lf 6107602973) (lf 6107602973)) (lf 3211529)) (node (node (lf 88521357582479) (lf 1080981565829988380) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 1044959918052671508) (lf 140200551866527) (lf 140200551866527)) (lf 9003074085041039229092) (lf 3162439))) (node (node (node (lf 1171591) (lf 1008893187010068510) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 102266661453876) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 5534662810227242549260) (lf 1679437) (lf 1679437)) (lf 7584211023)) (node (node (lf 1187857) (lf 1035941172919189582) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 792711606051405838) (lf 14430134467) (lf 14430134467)) (lf 16980549813)) (node (node (lf 10805780631) (lf 98961684070428) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 9371954913417183887446) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701915) (lf 7674584212968361459744) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 123705863954577) (lf 102265185058846) (lf 123705863954577) (lf 123705863954577)) (node (lf 55531042086981) (lf 1022420480244023328) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3277151))) (node (node (node (lf 1384581) (lf 11678048302) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 117660227125306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 6936651388628737638412) (lf 1695823) (lf 1695823)) (lf 16040714415)) (node (node (lf 11879456909) (lf 1080981567239487574) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 9298122895628379537484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038389123694614) (lf 7969669061156398088212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007707)) (node (node (lf 14698373259) (lf 15301640220) (lf 14698373259) (lf 14698373259)) (node (lf 12819325107) (lf 1022425976460066828) (lf 12819325107) (lf 12819325107)) (node (lf 69825364418591) (lf 1044923081460269088) (lf 69825364418591) (lf 69825364418591)) (lf 3309861)) (node (node (lf 88253503491431971867082756) (lf 963857187447930910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1130517866685792292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909421) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 117659287601196) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 1044959920468590648) (lf 5973352521) (lf 5973352521)) (lf 2056395)) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 123159127523406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 7305793435686459179020) (lf 1712209) (lf 1712209)) (lf 958515)) (node (node (lf 83418980840616371656237060) (lf 1144037459715145824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973740197) (lf 8265123242996786741326) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 891794096388620308) (lf 15101272265) (lf 15101272265)) (lf 2089201)) (node (node (lf 52229017165847) (lf 117653516222492) (lf 52229017165847) (lf 52229017165847)) (node (lf 138551150198956) (lf 1022405086275698708) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 7969930291925018607676) (lf 1876195) (lf 1876195)) (lf 3359035))) (node (node (node (lf 106501) (lf 837756401035460638) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 126455514972206) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 1044959921408114758) (lf 6107521091) (lf 6107521091)) (lf 16175177933)) (node (node (lf 81605370723245044590043142) (lf 1026932874152804428) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458762415) (lf 138552827412566) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353741) (lf 675618015739559950) (lf 132506252353741) (lf 132506252353741)) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 86867055984668) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819308711) (lf 1135026961187029076) (lf 12819308711) (lf 12819308711)) (node (lf 6510256205) (lf 7305757412386998288406) (lf 6510256205) (lf 6510256205)) (lf 3326217)) (node (node (lf 12819095703) (lf 1135026961187029020) (lf 12819095703) (lf 12819095703)) (node (lf 140200551768223) (lf 1130507970141470742) (lf 140200551768223) (lf 140200551768223)) (lf 1892455) (lf 3342663))) (node (node (node (lf 204817) (lf 1080950781048127518) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 117659824472116) (lf 11611234467) (lf 11611234467)) (node (lf 5436448781) (lf 7010402336126691033100) (lf 5436448781) (lf 5436448781)) (lf 8523735119)) (node (node (lf 5435957263) (lf 1144027563976278094) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 139654083887216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 855762000834707470) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986798679)) (node (node (lf 12416393365) (lf 1080962874132037660) (lf 12416393365) (lf 12416393365)) (node (lf 1515701) (lf 9298194958719975735382) (lf 1515701) (lf 1515701)) (node (lf 53332690001951) (lf 7674674284960909033504) (lf 53332690001951) (lf 53332690001951)) (lf 3277079)) (node (node (lf 123156108132496) (lf 119857371365406) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681115943860034904068) (lf 1130517866417356832) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 132506789404901) (lf 3375461))) (node (node (node (lf 1646737) (lf 963869285229969460) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 6936696424625011425292) (lf 52232104501263) (lf 52232104501263)) (lf 13577312605488510992464)) (node (node (lf 14027202705) (lf 1144031962157006934) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 8486511192379956658252) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 6936696429023057936404) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 119859250970762) (lf 17046683676) (lf 119859250970762) (lf 119859250970762)) (node (lf 33539064504365) (lf 1044959917515800588) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338137) (lf 7674728330355460833316) (lf 6510338137) (lf 6510338137)) (lf 3260711)) (node (node (lf 125905692565667) (lf 8265105202209998159902) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393151171) (lf 1022425978204897318) (lf 118211393151171) (lf 118211393151171)) (lf 909387) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 229381) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 139649520484396) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 1022424880303865918) (lf 14027399367) (lf 14027399367)) (lf 1941613)) (node (node (lf 81000833945388945089052676) (lf 16107217008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 14362001492) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 5534689832924518449166) (lf 62128917192781) (lf 62128917192781)) (lf 811059)) (node (node (lf 98966046916740) (lf 1144039658604183652) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973625493) (lf 9371954909019137376334) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569931) (lf 6789122477532624715798) (lf 14698569931) (lf 14698569931)) (lf 2072801)) (node (node (lf 34636696838159) (lf 126450682986524) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 1022418280415428628) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 7674737355146901635140) (lf 1876069) (lf 1876069)) (lf 3522875))) (node (node (node (lf 1155205) (lf 927828393583034398) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 138002668699728) (lf 14698520779) (lf 14698520779)) (lf 15906676909)) (node (node (lf 113810124955787) (lf 113258758045774) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 138553095848026) (lf 131404458746023) (lf 131404458746023)) (node (lf 8855378520966094717072) (lf 6936696425724523053070) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566517)) (node (node (lf 5972893719) (lf 1144001175226662940) (lf 5972893719) (lf 5972893719)) (node (lf 12819259543) (lf 1144039658134208596) (lf 12819259543) (lf 12819259543)) (node (lf 6510190621) (lf 7674701301061115166742) (lf 6510190621) (lf 6510190621)) (lf 3162383)) (node (node (lf 1318945) (lf 1080987063388209180) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1130517865746268182) (lf 13624713411) (lf 13624713411)) (lf 108203214782563297027211302) (lf 3342673))) (node (node (node (lf 598057) (lf 1144001175831429150) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (lf 17114734831)) (node (node (lf 3288604689) (lf 119855693643860) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526737) (lf 9298086866831360507980) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704818709) (lf 891790797853736974) (lf 5704818709) (lf 5704818709)) (lf 16443449529)) (node (node (lf 14564139161) (lf 1026922976333217820) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1022395190134030348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 846764697184600096) (lf 52232909938767) (lf 52232909938767)) (lf 3178785)) (node (node (lf 11208532131) (lf 918821191039942686) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1044959918857977888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 3424615))) (node (node (node (lf 7379454317793767374980) (lf 918836587491065914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 8265123232001670463546) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 720652912501719052) (lf 114912858300559) (lf 114912858300559)) (lf 16175194321)) (node (node (lf 1220755) (lf 1035947769988956250) (lf 1220755) (lf 1220755)) (node (lf 12148170899) (lf 9298185946023162839116) (lf 12148170899) (lf 12148170899)) (node (lf 118761685827734) (lf 720657310548230164) (lf 118761685827734) (lf 118761685827734)) (lf 16980549821)) (node (node (lf 33537319477269) (lf 981896874993221660) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1022407284896333838) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 846773493277622320) (lf 6510288977) (lf 6510288977)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 9298140884738121613342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 1022424879364341808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 109412288176133264657432618) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 113258623778844) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 98967723868206) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1022431477776384068) (lf 14564270277) (lf 14564270277)) (lf 7584194605)) (node (node (lf 774698310208405636) (lf 17046741118) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 15435874388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 666610816484802574) (lf 123709085573325) (lf 123709085573325)) (lf 2007267)) (node (node (lf 84023517438318590189256710) (lf 1144046255673950320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 1008923970718318676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402715) (lf 720658410059857942) (lf 8389402715) (lf 8389402715)) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 981902372551442460) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325087) (lf 936830092997951508) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 8560226106682844512324) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973))) (node (node (node (lf 122887) (lf 963857190602063902) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 9298122879135705120814) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 138003205570648) (lf 13893197963) (lf 13893197963)) (lf 9298240007367613317292)) (node (node (lf 7600770206283894702214) (lf 981897977524863054) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 131956428636256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 720654012013346830) (lf 1728595) (lf 1728595)) (lf 2072821)) (node (node (lf 3825475609) (lf 927837185984806940) (lf 3825475609) (lf 3825475609)) (node (lf 101167016493206) (lf 1144052852273938516) (lf 101167016493206) (lf 101167016493206)) (node (lf 8389304349) (lf 891795195900248086) (lf 8389304349) (lf 8389304349)) (lf 3178773)) (node (node (lf 10625756950164884652056) (lf 94568603549726) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14161633475) (lf 1022407286104293408) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 3277145))) (node (node (node (lf 1384583) (lf 963864887183458348) (lf 1384583) (lf 1384583)) (node (lf 6862972516324592599178) (lf 9298239976024551850036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 7674512144379207122956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 10805715087) (lf 981902375571374166) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 1008918473160163404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 15638143161)) (node (node (lf 12550660235) (lf 688156) (lf 12550660235) (lf 12550660235)) (node (lf 11585104751532957909034) (lf 1022407284762116108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909873183) (lf 891800693458386976) (lf 52232909873183) (lf 52232909873183)) (lf 3178789)) (node (node (lf 12013854883) (lf 8043708244528061857822) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1022424878559035428) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3457387))) (node (node (node (lf 1155211) (lf 13825531982) (lf 1155211) (lf 1155211)) (node (lf 130304812884133) (lf 119860458373196) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 738667311011233804) (lf 113813078204559) (lf 113813078204559)) (lf 16175177905)) (node (node (lf 12013723795) (lf 1144034161180262490) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1080977167783460942) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 6936768486617095995412) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14093884496544902529118)) (node (node (lf 4093911069) (lf 1135019264605519900) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810909) (lf 1022425976594284558) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738332016672) (lf 855785090578890808) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244337)) (node (node (lf 8412526040113757855876) (lf 9371972897029367824414) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1022435874480783408) (lf 1646665) (lf 1646665)) (lf 1941707) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 127004935774371) (lf 112161729380396) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416069) (lf 936849884207251512) (lf 5436416069) (lf 5436416069)) (lf 1958059)) (node (node (lf 13624270987) (lf 14630821978) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 13825114190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656526) (lf 7010609501709550452748) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8892402629997261095088)) (node (node (lf 46732801187861) (lf 1080987064797626464) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 8855401038958056620110) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 855765299369590804) (lf 15101272279) (lf 15101272279)) (lf 17114718399)) (node (node (lf 1302559) (lf 1035941170838618140) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 124804099981326) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709555343520) (lf 7969876248729490063420) (lf 123709555343520) (lf 123709555343520)) (lf 3227961))) (node (node (node (lf 1597587) (lf 139646903238684) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 117659421818926) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1022431477910601798) (lf 1663051) (lf 1663051)) (lf 8389500973)) (node (node (lf 43433863667727) (lf 963882479503720524) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 123159664394326) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 6936651389728249266190) (lf 123709085573265) (lf 123709085573265)) (lf 2056371)) (node (node (lf 118208171532435) (lf 837756396002066460) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819308723) (lf 1144031961552699476) (lf 12819308723) (lf 12819308723)) (node (lf 8389353549) (lf 7010591492808599076886) (lf 8389353549) (lf 8389353549)) (lf 3227913)) (node (node (lf 105014166282391) (lf 1135024762163740700) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819226783) (lf 1022405086409916438) (lf 12819226783) (lf 12819226783)) (lf 8707908163813707907236) (lf 3211591))) (node (node (node (lf 1237127) (lf 1026907585385365534) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 5903597691702104670220) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991)) (node (node (lf 1140973581) (lf 1080977169192976462) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688749) (lf 138553901154406) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 7010591488410552565774) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 12416393367) (lf 1008905279020367900) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423310975000) (lf 8486529212276024311894) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690034719) (lf 6936768493214165762080) (lf 53332690034719) (lf 53332690034719)) (lf 3162391)) (node (node (lf 88521290481808) (lf 113260301500446) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 1022424878290599968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 1646725) (lf 1008901983103090734) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 123157785346106) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784583) (lf 7010438364923710062604) (lf 52232238784583) (lf 52232238784583)) (lf 9372026984762097385646)) (node (node (lf 14026940557) (lf 1135024762163740677) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8265123241897275113548) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 675621314274443284) (lf 119311441748167) (lf 119311441748167)) (lf 1007675)) (node (node (lf 102265185779850) (lf 15435874332) (lf 102265185779850) (lf 102265185779850)) (node (lf 12819325099) (lf 1022431474018287628) (lf 12819325099) (lf 12819325099)) (node (lf 69825364353055) (lf 6936768495413189017636) (lf 69825364353055) (lf 69825364353055)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 1134993975838146590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1022435873675477028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893027) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 1022424880169648188) (lf 7047094345) (lf 7047094345)) (lf 2056363)) (node (node (lf 42333143965709) (lf 15301910628) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 882782499087351820) (lf 53331750412365) (lf 53331750412365)) (lf 974947)) (node (node (lf 810731505810817156) (lf 1035953267547095140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 9298140911126400680014) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272217) (lf 8560181044298291658772) (lf 15101272217) (lf 15101272217)) (lf 2089185)) (node (node (lf 34636831121423) (lf 119852807913500) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150149804) (lf 1022407285298987028) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 972880879913992252) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 172037) (lf 10604290078) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 131953073193006) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 1022435876628267088) (lf 6107521035) (lf 6107521035)) (lf 16175177901)) (node (node (lf 113810124972175) (lf 1144026464464650316) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 139652339056726) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 8559964868217642598414) (lf 123709085556881) (lf 123709085556881)) (lf 1126034062429536434)) (node (node (lf 1677910037) (lf 981871586225405980) (lf 1677910037) (lf 1677910037)) (node (lf 12819308695) (lf 1080987063388209236) (lf 12819308695) (lf 12819308695)) (node (lf 8389402709) (lf 7969840199041750106134) (lf 8389402709) (lf 8389402709)) (lf 3195149)) (node (node (lf 12819095695) (lf 1144034160575987740) (lf 12819095695) (lf 12819095695)) (node (lf 1144019321196232862) (lf 1022424877619511318) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 57731273252903) (lf 3457359))) (node (node (node (lf 335889) (lf 1134993976442454046) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 119858847760436) (lf 12550774955) (lf 12550774955)) (node (lf 5167947789) (lf 7674485122781442850828) (lf 5167947789) (lf 5167947789)) (lf 8523735087)) (node (node (lf 2214731789) (lf 1144027564110495822) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 139654889193596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385285) (lf 7305793436785970806798) (lf 5973385285) (lf 5973385285)) (lf 2007273)) (node (node (lf 14563877013) (lf 1135006070465789980) (lf 14563877013) (lf 14563877013)) (node (lf 1515689) (lf 9298167939321234718810) (lf 1515689) (lf 1515689)) (node (lf 69825498701903) (lf 828750298675085344) (lf 69825498701903) (lf 69825498701903)) (lf 3326231)) (node (node (lf 1008894837821472912) (lf 123155906297886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 1022435873407041568) (lf 125907840311491) (lf 125907840311491)) (lf 15638257893) (lf 3391845))) (node (node (node (lf 1384601) (lf 1144013270325116980) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 1008908577555513402) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 7010483400919983849484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 1008926172224684122) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 8855446073854818779212) (lf 1482931) (lf 1482931)) (node (lf 118761685926086) (lf 7010483405318030360596) (lf 118761685926086) (lf 118761685926086)) (lf 2056379)) (node (node (lf 119859250872458) (lf 927853678659469340) (lf 119859250872458) (lf 119859250872458)) (node (lf 33539064504349) (lf 1022398488803180558) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 936838888755429412) (lf 6510338129) (lf 6510338129)) (lf 3309863)) (node (node (lf 125906229436579) (lf 9298122870339612098590) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 936839988602601510) (lf 127007486173379) (lf 127007486173379)) (lf 909355) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 1089564) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 981879282807242796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 936853182742134846) (lf 14564270279) (lf 14564270279)) (lf 7584194661)) (node (node (lf 81000834017453136398098436) (lf 16912523388) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 14630469716) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553310987325458780586000) (lf 5903624714399380570126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 679987)) (node (node (lf 98966248267908) (lf 1144039658738401380) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702591025301) (lf 8486529207877977800782) (lf 134702591025301) (lf 134702591025301)) (node (lf 137453652033738) (lf 6936696430122569564182) (lf 137453652033738) (lf 137453652033738)) (lf 1974497)) (node (node (lf 52228882882575) (lf 131948912214044) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705567) (lf 1022420479438716948) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 891820484667686980) (lf 57731139018789) (lf 57731139018789)) (lf 3350935))) (node (node (node (lf 1220741) (lf 927828393717252126) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1044959922079203408) (lf 13758980235) (lf 13758980235)) (lf 16980484301)) (node (node (lf 113811198697611) (lf 963883578881130574) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 139652607492186) (lf 131404458745999) (lf 131404458745999)) (node (lf 8855446076609906966672) (lf 7010483402019495477262) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7852564565)) (node (node (lf 2214797333) (lf 11543085084) (lf 2214797333) (lf 2214797333)) (node (lf 12819161239) (lf 1144040757645852756) (lf 12819161239) (lf 12819161239)) (node (lf 8389402653) (lf 7969849206241004863510) (lf 8389402653) (lf 8389402653)) (lf 3211535)) (node (node (lf 53328528793629) (lf 1135030259721961500) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 1022435872735952918) (lf 14161584323) (lf 14161584323)) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 810742494416699399) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1008905279020630068) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (lf 16175194319)) (node (node (lf 5436088337) (lf 139646903238740) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 9371873843126332932172) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 936826794127523854) (lf 1761367) (lf 1761367)) (lf 1908953)) (node (node (lf 7969822190145161576596) (lf 1144016568389681180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751533025091634) (lf 1022398488668962828) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451415) (lf 7969849211738563002400) (lf 69825364451415) (lf 69825364451415)) (lf 3211553)) (node (node (lf 11476967587) (lf 9298077834343338311710) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1022408385884373028) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257833) (lf 3457383))) (node (node (node (lf 1138699) (lf 963872583764852794) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 113263388508236) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 8560009903114404757516) (lf 131405666967751) (lf 131405666967751)) (lf 16175194289)) (node (node (lf 12013707411) (lf 1080983766262743130) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 9298194953222417596492) (lf 1532083) (lf 1532083)) (node (lf 118211594469526) (lf 8560009907512451268628) (lf 118211594469526) (lf 118211594469526)) (lf 16980484285)) (node (node (lf 2214830101) (lf 1008918473160097820) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860061) (lf 1022408384407977998) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510288929) (lf 855780692532379696) (lf 6510288929) (lf 6510288929)) (lf 3522861)) (node (node (lf 8412490009117514285188) (lf 9371927861033094037534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1022425978875985968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958125) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 113258757996572) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 102266258800686) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1130517868833275972) (lf 15638012101) (lf 15638012101)) (lf 8389501029)) (node (node (lf 918813498284261508) (lf 17046683655) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 16107044948) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595533) (lf 5903633721598635327502) (lf 132505178595533) (lf 132505178595533)) (lf 2007251)) (node (node (lf 10256777027746147745798) (lf 1144052852743716988) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 1026938369496236116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510305309) (lf 8560009908611962896406) (lf 6510305309) (lf 6510305309)) (lf 3514795)) (node (node (lf 10805829783) (lf 1008923970718318620) (lf 10805829783) (lf 10805829783)) (node (lf 17114325179) (lf 1022431474555158548) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 936857580453101638) (lf 128108474179749) (lf 128108474179749)) (lf 3260741))) (node (node (node (lf 188423) (lf 963857190736281630) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 9371927869829187059758) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1044959922616074328) (lf 14698504387) (lf 14698504387)) (lf 1957999)) (node (node (lf 7600842263877932630150) (lf 1008919575154917454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 138553498501216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 8560009904213916385294) (lf 5839167571) (lf 5839167571)) (lf 2007269)) (node (node (lf 5972959257) (lf 95663149137948) (lf 5972959257) (lf 5972959257)) (node (lf 104465954029718) (lf 8265123247394833252438) (lf 104465954029718) (lf 104465954029718)) (node (lf 8389238813) (lf 936831192174034966) (lf 8389238813) (lf 8389238813)) (lf 3195157)) (node (node (lf 10625756950164884652048) (lf 95668115193886) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1022408385615937568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071984270166999238) (lf 3391835))) (node (node (node (lf 1646727) (lf 1080958476085460999) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 666609716973174796) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16040911023)) (node (node (lf 11879456911) (lf 1008923973335646294) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328744) (lf 1135019264605585484) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 6789077440436839301140) (lf 52232641372183) (lf 52232641372183)) (lf 134155989614776)) (node (node (lf 14698143883) (lf 14362001436) (lf 14698143883) (lf 14698143883)) (node (lf 12819341499) (lf 1022408384273760268) (lf 12819341499) (lf 12819341499)) (node (lf 69825364451359) (lf 7969930276531855818784) (lf 69825364451359) (lf 69825364451359)) (lf 3195173)) (node (node (lf 8338730055520019054755) (lf 8265069173412979130398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1022425978070679588) (lf 47834058006599) (lf 47834058006599)) (lf 16175145161) (lf 3285391))) (node (node (node (lf 11476770955) (lf 1089620) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 6936768482219049484300) (lf 131405532684431) (lf 131405532684431)) (lf 16175145169)) (node (node (lf 14161207443) (lf 1026943869269082208) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8043744299713359953998) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 8560117993903508357140) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 14093884496544902529086)) (node (node (lf 33537050976269) (lf 963883575726948380) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 936826794463068174) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272273) (lf 936849883871707192) (lf 15101272273) (lf 15101272273)) (lf 3260721)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 124806381682736) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p23425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c10a8d8493c327842b0856713dd27864f0856516113b4e31181e304c93b4617b839d1c91201632b858f0ba2201274fce9f1d9f012c27a4ecd8b26182c0fc82869d8f1b243658b4c9d8b0d44762412382463b1a75fc64f0c92290a744c023087a3a2274fc4f509e20eec1fb4ae982a6074256fc50d1d3d25f675f897d15be14945744ecb8cae3b2621884869d8f142c27a4ec5869e01d2761c17702f6317a00ec05d003a07e2677cc6f030233ba686cd11193a11a46864ec18032006c0b44ebf9d7e14ec2948b2c9d7f266429089ac9d7b274455f81b712d53abe1a8812106751e563ca87991d5d1c8637087209d77187c3588249072a193c37fc6e10dfd3ae6358861f0de71b843794eb78b1e36123bac7e90ee93a961f08c2a9c13195c25284889b5f09246d74d858ba23a926c0c2670c251bfe3798e090dfd1e363c68d848f5f1fa43d7478d8b2e3602390c7210f193ad623088789d67139c3574eb18342379a757c8111c853ab601a803905ae092c14347738fa21fcc3b94eab8d8200dc01c82ef069a0c8274ece9d00ad3aa602b8e9d012d3a9e030806505b93a9632985c08b47163435f85d90b451f4e3f487d29cf70e5460c45b18c9216c2393c7f10e4e015a24cc4991cf6015a4e2c9bf072a2712751c32506790a9615282169d4313ac0d947478fea1d1a74fc50f00e939fe0a88e7e8f771eec39fc7f70e7d3a7639787249d371d640e04add8a3a2b72573cb290a722b9a56ec5270a462b7274cc0f102393a4e3758e931d2f3a5c2a085430a8a2c2a74bce97162a15545a24e978aae156c5804e938dda1bac7498b511d2b2c342b08b3e9d271bb43758e8f1d232d0c2a48b109d1f152c2a78afe9d1b2b045588557154d2bc67468e8f15e214845984e8f8a32146c56f4e8d969e2ba42968b2c9d171e1c3be4e8987f2122a743cacf072a28c2742c04700920d0273bc6b90fdb1fcc3f686988e6b1fd439a4b0f961e39dc5a04b0f8aae1584587472f8fee1cba741c12b06793a060a98e7f81d201d273ec04700920cf273dc7270fe21eca73cc04505851d863f88760922f245448b807482db038403a415582aa01d20b5c16d003e05aa73bc55b161139d63138a109ce7091c1ba83589ce3196415f47c386b21f0c2894e6f89860eec1fa4e6d86820ce407d814702591f0e3ca87990f8539ae07481ce8f6f1fcc3db4e6981da01d2733c7990f291f5e3f487d6900b0fcc2df46ff900a1e3437186ff0d260d52732cdcb0ff1398e2fd85f707561c22730c0ed097601cc1724e118b16384272fc6c90c921bf272ec2150579396e06f80bc9cb30f842d84e578862116272ac41f00e9394e3ad87298e52015a3c3c7f10f0d1e2e3e3878a8fbb190c37e45f58fba17d23fdc4c900551c7638e87fa9ca30bdc70b47218e421fe43794e4f8172121a723ce470f6d393612784e28e071b8c3814e0d80da01c40e447c98c9a1c0a38fc71f0f9136b63778dac89c71bbc17b8e0c874b13ec27142e18dde0e9438442df85c201ac16f4e4b8dde0e7c3844e4982560d02723c7f31015391621e84390055390e37186c90c921bfa2dac58b0b6939062c7865d07e6170a710c4311c4138fe11a822f0b4938f62c78593042d1f6e39087db0be91f0638f87c09c771ff43df4e398116058c21f802a9c6f10dc219802a9c6b009c0b44e3381160ef4081802a9c630e1431c82849c5f0a941714e2d8b8e16ca715c7d5101538a62c885930055389e36585610df938963fd87fd0fc5388e6d487e09c4318ec6f84e1f8c86387637186fe9c37163436186310b4938662c686351be1385e095833a9c2b382440247d58fe61f52709c245058e0a72708c3e10b69383e07282e29c1b0e741b44e0b898604ac27b46fd8dc61bf2704c8070ff11dee3f4877a9c0f0d2402b87890e531f7c3944e0585f61abc07f833a9c070ecc1fb4325807208bc0ea81f886370c6c350832481f303a40e8409d806a09d404e40f781f203dc3574e0185e20da26ffc2ef067537f601b86c1022d37ee01b814d00e937e62c785bd0c2537de0ea81f69beb012c1dc843107e90d9e024824b049a085a158c231045e0a1212ec2b106ce076c12e4df38826105422c4df18dde093c3094def8cba37b621886128003002c00084d5078d37ae024823300e9043e07a814d021d37a6125863b086a184a6f3c151038d3796025841900e9378e13d8dda9bc303d418a810e9bbf376c04f863b050937761af81669bb700d404e475f8fee1d7a6ecc151039d1e963fa87a48f1f12ac03a47518f1e1ff43a84dd78726029c0ce4dd5884601d26e9c0f3022936ee3768dba9ba301a428844e1897e13ec2704dcf8cca122a6e6c15b02be00aa6e5c8070f1912de0d58340896312c403684b69b931b8c1ca864f04921c0c6da83588b3b162435c86230b39371e09584f09b8b0bc41914dc38b1a168a6e0c6e3072e0dcc12383589b7f0bdc3574dbd8dda130c6ddc43b0a2d36e635a862706f61bca6dbc6ef05ee0da26d8c6e31b6d36ae3718db10e421fe46d5878f0e3a20246dbc7010e061a242f286f29b570d5c3468daa9b6b20246d9c7fd0f1d36c6371878d100a0d5c34987009b5f0ba41aa4dad85ee09541b4459d83c616726d5c3590bd21bca6d4c8071009369e1d381ca839b163c32f82150b85072e0e5806903993696034806f05c9) (q (ReplayFast.packedGroup 6 0x341004f9982a20742764c6611d913e5e03681d09f2b17dc302845e9f2718ec78b4f9188221fda3a2c7970e893e3e039806b09713e362e383c89f1703cc0884f8981c62ba27c3c4050e4d3e1617783389f07197c10a85c09f0317f4308828488af18e436286f888a3114422b86129eff04ec07884dd023d3df6459855b11a93dee080807d06c205ba7bcc1010d5d3dde17786ae8ecb07640fc405580a6014402a81e50eca1d0c3998f758212001c0494f7381ea04427b8c07d013d3dbe04481689edb18d4309826d0b493ce60848f3902390bee17d802a9ed701ec06d80bc9ed31aac19e468f8d1e1a547b3ce1d1ecb36d41aa4f63846e07e27b0ce451e6d3d7e11c81f69ebb03a46ec4e55807639522bdc40d0af6035c24c4f5b815e02c41d74f59898613c2349c69306a93d5e2068c369eab074c1014bf398522fcc2d78c3e976b30d426d8bb49ea7189c35986f29ea33b5427845b18d92390c71585b09e9f1ab427847fd88261ff27a6c1d303c93d2e13981f69e931aa42784f4786e6250a7a2cf4506da0dbc49b4f45940a0de44a84f439b863b343fe4dd786fa24da3a8c3930492375c3a883589b7f1bbc6df4f41829e045a79fc65d1e7b084c2e14f3b82123ce639f87489e6f19743094f358c9e1b92799c2f706753cc603482e29483193c5204f2f8206133401181689daf3b5c1b44f2d842a0d02795c0fb02593ca61a68f1e9e4f19741f985be8d73078c35c859a9e4b17cc1ae4f2187323c82791c3710fd13c8632787029e3f0bbc7394f1d85f2085a78dc2ef069a0c7278cc24b05113c5e12586129e2b198c1d187089e270d843574f119c8a184a774c65d1dd13c3e3638dc29e1b01ec0154f0b83e61692729ce5303710e9625f83a49d1718441444a5d81c6117250dc5c50b492806500837d06f2286a500ca5d06fe2802169ce8b05a53c2603484ba9e0f0bc418f4f0586be05aa781c57f1e0635066a0818919b13c0e2c2857f1ac53c0613e86129dff18d42d54efd8c660f5a77dc3830df13be612383589def19943094ef5849e0da2779c2f10d5d3bc61278e009ddf01fc6ed4eed83d60a12775c4350a2d3ba61f984809dcf0edc1e94ee59b6a1c02771c5c507ba16fa70ace150de53b8632f85be9dbf07640fa4edd87660fd276dc3c70f2e015a766c63307a2370a72cc6311cb13b2e04180ba9d5309042f14e998e561dbc1004e89829a044a73fc25506d1030e04180c285a31cac3c082d08b3318842cc4e738d820c7a736c11f0e8e1c8a72cc6c31b8538b60418e5a9c27020c05e4de181f6059a6efc49d08621202060c0e1018107f611b81fc9bbb08fc2f14daf8986145a2ccc3c50b31201e124835c8907181424147fd87660fe23fbc02d1d511f0e37387c2810b011404247f58b1a3b323f9c0191d111fc67428e6c8fdf00d46ef47eb8d9a39622d9c58b0b651fa63738dae8fcf00fc74c45b18b1616c2152c04905491f7e11e8e7e8fa31b9c73947cf8c8e384a3e5c14d1bc11f2603e8ddc86b31b9c1ac45998b121662084c02f0211079e01881e683cb00c40f243c980660f221e3c033078d0f2e01983ca812700b40494095805a025204bc02d012d047e01f811e823b00fc08e411b807e046a054c03d015102ae01e80aa815b00f405642038082080a100c04104010436017810c879b00cc1e6410b805e042a1f2c04307c90f9e02183e687c7010c1f147018dc61c023d4c7fd0f9d1cb6403872c8f3f1f7c3cf476d8fbe1db23b1c7df0ec51dfe3ef877e8e771f7c39d479d8fbe1ea23ccc7f10f391dae3f8876a8e971fc43a547778f321dda3a9c7cb0ea517d63f485f48f8f1fa43f347838fe61e0a3d1c7f30fa11e5e3cb87a28f6b1e5c3da47ad8f2e1eb23c0c7c70f011dbe3e3876e8ecb1f1c3b2479b8fee1e6a007c7f5001d1d9e3fa87668d331fbc34c472d8fd61a6202bc72d00ad1cae39580568e4b1c9402b47238e46015a3dfc6410b1638b234bc55f072e0d5c34b86e306b217cc34985ef0dca20243fe87bf0a251c1637187c886ab1b9c1aa435d8dce0d721abc6e706ad0d6e373835a8dcb1b8c38245138dca144a2cdc5890b350ee602583b89cb7011472d4ead893e3b2a737c04b1cdd0276072809c9c7f163471f4e038096380a718c24f1c61389e3268e269c031bbc7004df7845e37da12ec08904b9043e01b810e9c7b01f46f142178092085a1fcc04b07f10fee02583fa87ef012c1fb43f580960fd2384c6eb0e1107de01c81f68a2f1bb428b40a1806a028204fc035013d077e2c981de877f16441df4115806e0452088c037022102fe02280be8187011406145c38b1e170a6e9c0371ba504b6023812c8183011406040bb808a02ea05ec0450179028e01a80a2822700dc0894117806e045a2d2c58d0b4916a62c685a88b83163c2e045bf8b1e16fa0fac03903e907f601c81fc83f300e40fc41fb807207ea1eac03b07a90f4e01d83d287b300ec1ec43d780760f5a1edc03b07b50da637783689b731b846dc45a78b1a169a2d5c58d0b551be637486f888e70114239401d807200722d1c6290b451c6e3178eac810f012471e400f8e36003a042c0bb010a021c3094ed987f216441dd86ae9daf182c12d82590d5e3b5626284c7005536161de8443003e13322d9c6490b6511ce07084751b090ee623983b907ed361604380bc93df) (ReplayFast.packedGroup 6 0x376a56ec03501c601d223ac47508f6184a3d3c4210afe12ea1e3c3ff07620f8c1e3879b0f4d115e1c3845692fb25f45788ae70a5e14cc56d497d95ba2bc24bac97d20fa41fc29e853912e941fe83e898f0a7e2b6a83ec52b0a46149c4b8447f88fa11fc30942af85460abc30942038ede080a83dc06d00d60f5c01481f889fb042c3dd84fca0f308941a25077829e04426e8c06d1ba141d610b8021017537560768dd4862f0c5c087504789ba2eea158c2b1054a0cea04bc0cf012d400e55c85c71575300e1a6810e862b04540888315029e1b7a5ecc0831c51240e4dc89b11366240c2d84b95a08e400a145c60b05150c061808bd918060c1c5ca507381922e02145c28b20b60a22838c66b179541be1a69030a0db3e2c5d3506b971a04ec5e75069825e03c408d50678d5606a40d28340a0a341446128407186d41961838f4ca0c704fc09b8ba0a0c31ca43a0810aa0bf036c03d80baa0bb00e401a828aa0b3182c355858d0b261a741448285132e416282dc58d0b263d8a7cbc0711f2d415e82b831ea0b30c7c0fc505786763e2e0a18f8a875b0eb43845055828a3da2180d055172e0c045c7505586060c145ed48ff8c721a7447f86f8a0a700cc0188bdca0a3103c2058c1ca09f16342c883d8a09b033c06b8b669eeb1cfc7ba504b803e0442824c2ab05c5411e00c8059013d411618a9030a087010401e8b76a08301ec05f42cf8cd60b3a754c6831d5140fe5cd84dd171540f623384d915f540ee0d1819f067540e60a58116a06f03d408a503592b225741e2896491ff1c5447f5033883639f2818c58d0b26402a817d01f12c540b62cb8bc6a0570c947b4502982620472813c79f0e994096021803f1761407680e90238a62408628f8a96a03b257428c8960a00b02bc2434b379ffa2cdc5e74ffd8af215dc6174ff98b1a164c11d81f89f7f2f1c2698bce9cfb16342c883d68feb018403580e701da1fd2167c297059d23fe38988fe96771aac73e4b378aea2f2a4cbc0372009241e355858f0b260cec19e83a7042d23fe47f8907102e14c443f49078c721c2c47f8387120d25362c6858f129a265a3cbc0570f2e0f324a6c9950b8e264a4a5c58d0b1e25344a585c712912cd62c6858f166a2cec2e38b36920f3ff42c6858f1f7e2284562896d1592241c5664fbf9ffa16342c78ff912ce25a44b285c70c2e192480e8bd50dae2f3c2ba856d1f7d407632485710af23efa7fcc6090d52407428f85171565241e2e38ff9120e1b64800827b20453efe7df8e5ea03b3ff480e85c50db24084483827b20424004811c5310a3e2a5c08b8a4b187640340db89c8a04316342c7805f00ba178a80ec58f1ff214c480e85c7153940762c68a9a8f2b0e543ca87e89ff32f540bb9007174a016c08b48ff870a0e1c1b5858d0b1e18e47fc871311fe258c4468ab91576299c55e85c71ffa241c13a901d200e2f5280eca5112c618242c6858f203a178c211841f08b2407e53f853b153140762c78abb0c02182c11a901d07220e5415d8a2aa03b0ba47219009901236cc1ab4907a03a401c36c89069ffb40247fe48ff8b1a163c0338065006a178c47f49078d3a241c36f9001022e40560bb817b16ad3ff634e8ffd202940765ea8b5b2002060408b8b8ca02b40540e890010dbd406e0d2833aa03316342c89017883a0f5a80acffd15d1241e4838b5b02ee3d045ab490782f606047a08b8c920726cc2e389b491ff18242c6858f0076240c47f890708c2171c4558b6d089e3092804d00902a201840e8501381ce12ca808c2170679403e2b089dea01b057c0ad8e289d4b159c58049058c021824354858f008e0114025890509ee122c46f8ea51181402e11c81f89d2b1bec74b8e9498772f0c5de830517192ee66158c3b09ba2ee2804cffd1f31401e0bb817b174a2db4802c0f5200701f471450018b1a163c7ffc07100de178a7fec06b01d2038c3fa4ffb80d607427fcc70b15813a962b08ea49fef03b425c4f0b8d861be253ac6c71e1529ce2ab854514e529c6538854b14e93fd631a8dc29fe70ecc1eb4ff18876121a276c4ed0d5d3fbe0ea81f49fdb03946ed4feb85fa09641b44fe98c760a2a7f3c6d30d5d29760758a5c9fcb038c22f4fe3997a34740ca8d589fc303747654fdf8c2209643fd85169fbb03a45744fdb9c2a1bf23f5c58b0fd53f6633087089faf20043e3866c9fab130c27747e383d61f8a74dc7271d353f4e31a82889fa3084c0154def8b1e37ba7e7ce1d0bde0d527e6c5cf0dbd3f2e1f08e270ac220343d7846e9f931bac7bb4fc787561c2272bc49d1cad371629e8a248fc70bc46e2831d029a04423d4c7a90fc5176e319845908c2370c07385dd0bb601d27e2c34d1bfd3f0e35a83710de53f060a785109e1718d47854fbf9c4619b27dec0f71f593eee1fc83f51bea3cda07ec0ff01fa1aba7dcc07b01b6376c04f8f6b01763ede21886651f253ed606e8fb38342071a7d8cfab0e453ebe2e185e288c7118c2fe845a8f1704241a287438f161d0a3a2c3ff0762042c3a283c69f5b052c0884ded87ae0f4c3198dec9f571d1c3b3811b0402061c14780ba9f5317fc308845e812f05cc04b4fa78d8e16aa244c7ad0e9d120e24184889f4b196c38442cf8e561e041674fa381da12ea7d0c0e709713e7e039806f0a213e7622884ba9e6301bc7984f9b8236))) (q (ReplayFast.packedGroup 6 0xe9c70b517189861aba8b7c64b0fb545b6332843b0c2545ae03e816ea2d30f5c23151678346071a8b2cf7902dd458e8888dcc8f531ea433651618d9a1fb28acc5c514e9443e179910e9acb196c2e04d1f883a0f4a65fcd65197e065c68f510f849a443a7d3c43122b1345e01c803505050ea633183a90e1116967d38d170b49353e20e85869a5312ac1eb4d17883e0f4a664cf7902e132ee11e82dc996b346c0cb8cba996732d468b81971aa9329e6598d310322329a659c18d0312332a652cca51a9e34540cb8cb2994b332469481911949457e66e8cf5032e325a8aecc75188e065c6314ef187023bc28adc42b0a25456624e84869c97198472551579e6244e28aac07f013d454e1c28e4ca2a31ea4337514f8e5a1f328a6c4311c9d452e07280a2a29317dc3028458a28f191c337514583de00aa6d6c39b1b5938d60118e348f6b015c3da8496876716942d48413076618cc1e94cef80da01c40e34c5b99de05dc0bd8c5aa28717140f085a4a283012c1f8802aa27f039c598513d80da3a7a89dc149025944e607481c68f1f1e3c28b5137811601f422f51359ef205a2899c047008a06ca898c0ed05c944be1de84cc8ff71bbc3578f7902ca1fea896c2bb1cb60b0a71fce3f042d44ae6db86070e1144a6231845f007638da893c06f0466044419051258586037c17245b58fae16d2891c2f70986059426487f1041e00aa727c6651c9d3ab6218862d1d5a2b9c22f512180fa0282776c24d1dd9447e10a910106820ce4013911d828e04b288dc0af09054466079812ca22f094c10781dea22b110401551138426077a888c4c9087e145a887c1eb03bd4436316910b886a3bac3c7c6a90c2512be257878ea213091476951078cb2092c16b862f05760c9414251058a0e371e2618dc6a207093c6db47c3849618bc30946918abe1c0c38085ef0bda1a443e15101839a3e0c85fc41907e906763278567014e06743724fe989863baa7b1c63b1fd23d8c1445087804200940b4477786f609141638db91da61ddc4014e159c2a387282ccfc31cca3c8a7efc2e9217d3e760738f9c8bb71afc2ed4f618b1e3d8276bc6ef1dad13fe09d84fe9f970ffc843425b84b63f7a7b6c5f920b11e2e09c878a9db316347b6457b827e15ea539c04b1db115ce20685728797100c1e54a7194e629c27a1c64d1f951a3e3198f428bd717ac3475081819a42021f2c40b07c9419610d9064972b00d45ca4f4786da3d1a6ebc37b1bad09ce0728272a1cb08ec87246c587061b12186c23906193d3610d8f4c8feb17e43fa428b8bf20a2a7c2c34d1f091fae32587ea9e9708dc7a545b38d9216ca3f3c12f0fcd0a9611882a48f9700dc3e54f6b81b63daa573c07b15cd3fce2098ff2a083036c82050ff87563f6276ec4131db90ee620a83b89c07104c7014df7807237da87ec66501720b0a664c189031a3322867c39f1b6d0bd617a90ce89fb04ec27e50fb85ae3c620aac23d02a909ce11b827305c90c5e0a68316a1670f4c85983d6a1f3039c05150f78c6e1be218bc3171ee93dae03d8f6b21eb199405d50f38cca3b2a878c07300da0b8a877c03f026a1c9a787c1f51e1e07da0f3c2210b2e074c0f350ed8d7e16927e8c0491fa143ae32b868721d317f424350e78a0e13d2872c59f03f115ce2b9846b092d438e3178686a1c3039459850df81be3b2a86ec6070c22122a86dc0eb03a143663978094a1af19a425a50af829e42bc08849ad8bee181c142498f8a3a26ac4c7852f135943560758ae89bab08fc6ea50d38116022430950d181d612ea83cc0e720f1433e179802aa19b058c0154ef38dde3bca042c2af01be0212160c41507ed0ae616086070571432e2e78f829e1718c478546c59c021b142ff86f8a17b42f422c50c9828a04b4863c4cb0a2d1d4e77e845e88b7116c22f86331fe506763a9819ca18b037470947538ea6203a861c14b1ee54306011802702cd42fe1b78356969f038c598c07d1bb5147659885190a3e14744cc4b2993562ca429e8b4e9b4318647e14cd999b2368c2348da0a17b18ec6ed8462a177194c2df4b31966226dc2918990966314ac2928b308a031ca43de85009beb120c3fe90a11bea197424350b987a642841da8480a16f0fd484183f89ef3040c7bc409580f2025285ac58503a13fee0378ffa812b031c04a50b38c661692136c26d0c2542c6228809ea15f006c009814f084201d23ddc41700e913fe08587bb09fd41e622a809e851b0c1483c4283850617fc146502789ae047a7bfc11f091312241f343cb89a60ec47bf9027079542b60d08fb8a157007c6ed50a988b225f2853c41f07ad429620c83f89feb07d47fa81f8a147038c04f50a18766104c1e9509f883a144284ec24100e9426e2fe848aa133067c7955097818e02aa84ac0fd0259424e19a86aea12301ec06d809e90ab0c9c357485390aa214c03a508f80fa1fba83bc0f520ed3e1e0218f86a11b004c00d8074a117004400c80749bfb37f40884f7581ee04423a1c72f1ee904363a1810ca113113c04a4dfd9bfa03da843c04307623b6a186c30d03f142162538adea10719742e043138626043a03fc07f0102184a840c46b032202aa7f7c22f1fdd418601183d292ab00bc830494992aa25241b889ba87cb0ec42d783e4a0ff06bc765507d82923caa578c92b125e156c49a4ae781b6) (q (ReplayFast.packedGroup 6 0x4996502809112a1498e34f9256a13717dc84d5261893a120a92fc4c324ad1b9621d86e4a4bb1984218848aa4b7017c02d8510a3eb393c92291f48b7f17442df52598d7a36fa92bc047009613da92ac2ed1e51494e24e8462a4a318ec72b524f85f21aba3f1ce290dda1b0435784c90fc600aa0cec3990339220643f888100e91eee02587baa49b18e437c4ef986e63be2925c375048e0e54924c64f0d11491e25185868f830ce40d6833c8dcb198424545ed8aae13042f687c106ba20242f786e4a2b713048ad45b39c8638ac2d95245882a0fe28dec6cb0aca1b92708c6cd1c21465636086ed0c1211048ca45f1897e1b2c2f84f65887a02d424547218b1246f237fc72106b51a2637f86890d1a3d92344ce1d0d121bfa921c6190de50c261748f2306e21ad41845241847607da91fc07f013938463258e1094371bdc50d866ea47b1aec083830aa47701f401551718dda45c291cc083036548de32e9183042a0e9c05c917722ea0ae40908dd4a46b2adc2a18a929d233a5c74843178d820c5a893c22f224d361e21a84cc9a07340c26a8d86a46714f44b4523188320fda87dc62f21f512b631684ad245f10d422c522d8a5e2b3a915c549131546be06f82a7235d43160d090c49623154458852298a7a205a913c53d12512676291853d133948869108a78a44b14dc4c75223a3ee2a82910c53f12b93c862a98f20a43f0e5c1ac521d87e647947748f3f02523912349c7030e0217bc349447d8c2211f4161518da31a13923c6c78d1ad5486e25291768b6b04640ff85b509c948663218702a42f171c3f552158b8e3672878d0f101da12d23e8c7d11ea5484e8ff8aa112ba14ac54b51ffa3fe14f42918960a4231984240520f81063782906c4812417105c1fc52098106059a664d0d31991481e2b38704a13b108c84e5205887647d2889c54b0d961f727cdc25322251dae21084828e971d2c3b58f9a815301e4054520384ea43828d4c41d0076011406f81549def095477b516d81e22552348c3970d210f2620583c89bd31bb46f451138dda45b22b9c0cd0ae53ec631691a88b331adc2cc4ec385f2444a35cc6230d71290e2c18fdc861b07641864a3d80823ec251bca3d14860f8451b4ae59d8633d40c08c74934f10541fa4973934e14f429c8972934f269c29d8ae48bcf179c7e14b41968214944d352018a3214c44b051ff956a14944b551f380e247ca8fec52f150547de8fb853d23f714e44ac51f98a6214b44ac51f7950614ec4b546318c6245128fac0b91b9d47ce03484b4a3e31914249866c9e7303c479c51ef84920d528f6ca990a8a2a5a545ca8b0a8a2a328f5c2d721c547a67f4895e8f8336cc71d87c09e4b124c3384f178c8619b2788c6ed0b1e197c6f44ad38cae3c423e0cf250a2517d6373864f049217d2184c3090f211e4e249849515a51a5e3748f168d231a5c6da86908bdb399c40887930f8213042ab86e50bda144a8f3c659057947961f984f6a3c7092c15e46c78c6638dc363802a9fa7093c7e940a7814e159c66646c7879e11622d2c6c70b493c5e3328f1686131e0c18451e18bee3e54230841b09710efe1f683be9dc710d48eb90f68f7300940b341bf885219b4771846e837b06f402681be8b6b16d43dc51dfa1a605ba8eec36b06b1476e6fb833c8ee71dcc76951d980fa428a8ebc69f0a2d3d9e6e5835a9dcb0e5432782491ecd37061cb8dc10aca3b928eac4c31b7d474e8698166a0130e5c8048e1ca3a31c243028daea39f095c16151cd8ca210a43ed51cb8c0e0a228e4c62f050d445688891150a2d44b6107912ca38f18bc144516f8b1645ba8e2c55713d9470e6d68feb042d470655f853d12c546fe31a81f89ea70dd47a951bd8c2e17d28ddc39320b10bee17c82faa373184421f844120ba00aa37ac4c30dda1bd47894e6592ee0f144d847d19cca1f422d2d1450b49446618786ae85db050c88c42eb81720ae2007c2ed05d6003c3ae81e4967f159459f5107874e441a8dbc657093e1a1a2f8c6e30be146d64058e26a01f193c70e4ea59d4a15948074ea59d4a27b27e7c6430c32385234cc6ed0cb237a22f8c5eb0d321fb4733880b1f9d17ae2f885eaa36346c48da85670abe2c328dacb510aba2c528d9c1b3010602fa8d8c9fb13e6156c4ef47c38cb21f0a8d7c23105b946b60b281631c5146ae37586631bd13ab624f8eaca353127c218845ca34f0e148814f3b81e204bc79d4317863a0c5c1915165a1a645928d2c3ab1c2d39fe0a981ce87470e8c73f51a38cb616fa78bc63911fe3c5a8d0c41d07b5451601d80390b5516968a285a4875b198c1d6519f825606ca71cd12d041e38e28cec1d5050d466e21a845ea33307ac1434d2988be34a42304b53874e415a51fca3f042a2d4a8cbc65d0b7d465617a86aea3271acc37084bf22c146468889100a31f17148c44f598a0e3d628c6c11903fe0d028c5cf8b1f894626360834d0dbd0f262cb83c8a30f1a7c36f486f820e21ba8c2c4090a01453624e914c8d431a8436f51838092012c2e151818c220a1a3b6c76d0e9926964bd8fe9134945fe3fe8480a2fb075419e517b83aa085a79dcf3b0235169e31985a6a2570e7c89550cf849e433a8bcc1ed07ad45862c59160822b03dc08a511785f2445a8bbc43b1c9d454635b861b22a2166278dc6c11e3545d61d38f2ca2e7) (ReplayFast.packedGroup 6 0x74c3a5d06f17b90a6e60a828f05360a545bd8bf501be1c8e0d58eca880b1d245d7812f01e2047c1a1cc23047f135c2c7859109b6137c610920b1835050e0a18b7b043f037c0d8c2ab20fd050e0cb8c228237010401f8beb06622eba089c1ff022603a41a186ab24e1044e1a190548007000c09e8141178e290c6104003868607fc0018f6880a701040a1400380a61c8c01b821f0082011c0798e2900ee046c0018bc70226050e5ee905303a63a62089c58d0b263d2c5b1802d1d3a406a001c11b03fe1aac1a183390e46050c0748113034e1614001411b83fe1aac1a183390e46050c06281b1178e069c2c28c1d06861aac2c685930d3a046c17f800301a603345b18b7b1e96425c18e4053843e16342c783fd047e4a245d7805300a20ff4612905123fe101407686850afe306c25c846508f2308c5bd8197015a1d2c39c472386861d9c39141b18192033c5bd8b6303620aac03d80c501754a262c6858f07fa1e1411f8c248f0b0ff48ff84050edb2c6460d47678d561a7493c831f20b51c8e5cc8139043e2f740e9830504021d9c3c283448237087c82d8bdd03a608043b3878502362f1c391876d173249f609c83448edb374c82d8bdd02362f1c391821f03a608043b38785175e04cc1a24723860a044c0a58b988237307406b813d17ba074c829821f008216342c782010ece1c8c1fe823f20a1044e17f905b17ba0c145cc81d301d2071c6e98113030e2ebc077813324fa1db408d4003983a087c02083470f0a1e243b382010006074c3948bdd20a2100401c82371bca306a943c58503954a1603d8feca5070d0c0ff81191ed1425e03d809c847f08fc34085e2a03749e480d8c0f04be05e4049508180f2163c2c89081212e3074232846d0582306a940ca73183549f610f8200a4ef032406a8b789cf3223c35c88589c4b19bc712924282b3056402486010c160e8473c8158a4eb01bc0e35273806e164c2c8808301ea00aa918d273184d3d5e9188bc888233d5c208840f185d3d5e7ab8c3ea4e730dc2d78bf0a4632efc2d78bd4a3ff102c2088c20a387306c2cb8bdea2a3165c5f384d3171d42ae5b18b6909a62d5a816c23d22613efe7df8b8c82bb28545ea415982b2057471447e58fca2ff2754c58d0b1e108c754450d83523762145c50d0e260a2a80dc58d0b2649da483cf9903a205140e5806f120d40065b1844d1839218638d88609c0f2d6c5e082611779369e0cf8340981b08d410b4c018d3a2f5e33f86de96a711541ea4b198b1e164427583f8959b2f5c2cb8bea958b1aac2c7859306760a947b44a15a05a2ef244fc6410c8a2c62225cb591766112c5d7431587360e22145c28b069a2b34145831511fe143218aca5520620c542c68ac5142a078c36c8be88fcb2e4c2698bf4834f069c0e747a380da01ac2f1428b851616342c9850d11fe49042c787152002171456686090bf22b145648ac10c2e190444f8b530f461f94336848d092a11645424b53954623fc50a858d158a17e434e86090d561ae42cc8a55150a0c8422c84610222039c855489f8b1a227c1454b358b1a227e2c890a68a1b18243548aa30a2e47fa1e1c58f0b2248c2145cacd0a1a1a7436f871505160c562c6858f158a171c564428b862a2b3444f8b8905162f540a983c318022cd451982c714292cd6300860b1b4e0afa1e1c6ab05be03a473582e5074e082419c428b807a30341458be9044a00c4064813d0b1a0f0c562489f981a0a2c5f4822500620c542c68b3518022d4c5ea813d01aa2b1444f83c39546381c1fe83c31cfa30925a9c15301ba1aac0e781a920352cd693f82de8a1b18242fc869d0dbe1c64286857f1cfa11645678a850a722a8a282c5c722a10c5647f927485ab145c4ba428b8d56163416a8325067a03ec01c8b3b1c5201f401c8b3b1c52164c2c682d503f60c940fc905b05161aac19c835f01061f048e183ae85ab00e459d86ab0b1a164c34e8315166a0c7c93e823703ee23fc939814325020b5403a8b530d3a0bb438c85050dbd4a06355858f0b26085c19c87c1075d49ce30586ab0bf2163c2c99272a4ff1aac15582a7067149f6355869d166a0c7c2c68f8b1ed201246fb822f1ed949ee354858309dd49e62c6859304e249de11b81f6a46b180430583a7120e069415f4b3586320c5401c86ab0b1a164c34e86df24ea23fc38a81f71bee08dc19c8b35067941c65ea907117812cd6037805d00e618243548e7d0a2204ac09483af1c52145c59a91c3016e48d48d852758d3a1b7c30486a90bf21c642bf850d0a2e49d259acc411746308c26a8b34862b1aac2c68315070237dc1af8338a4eb39f422c8974862b1a7478380f5062949ce1588f68a4e3071c19c81a7067949be2c18ae8a44b18242c685f90b22106c900c45f07b12f6607d8bd8a38718043058209057932ee21084b890df21bc4134b2d81d232ea0b6c42102d9263e912851d131e14c459645b18b8e16c2271c4e3073a469c810c1612425138e0b084e31daf1c54768c6d512ba39468108a988dab48044b185251561138e271839d02563f141c744e3a4d60bdc1ce8e851ca204ac2718ed71da21a7c36a84f2a28300a410983f69da305640ae926b1da20e74728823306c609648a091c2a1d317dc874526d8c6a173c876526b82c221fe443887f0a4a205a934c2fb0d5d499e2ef85e100e9)))) (q (q (ReplayFast.packedGroup 6 0x1634069801d02120bfc182902b17b90076078803f183a014c6028139005e163c2c8873d0e821d1c39483fd0802306c81383f8800b014c6028139003a1e240028bdd060a0d1a003c5930b2200d491d40058006307404b802f00aa014c6028139000a2dec01e87250e5e00743a08047020a1804305858d0bf2164c2c880390ece2fd405682ff021203bc003802b00fa2d8c049825f248237dc612868717d60af43358297128102b602981050ece2fd401e8c05027200bc2c68593064a3fe40fd8beb184a097c1674005808e00145ee803917b1001600e8741015a2fd40018c1d012e01540238053180a04e40178305021200140068bd90e4a00d43af8b6304c20792056c053035649fc86f409780a6301406280d9019a034c06b8bf516f62d8c5e3811300f606945f582a7017500760018c1d0ec6007406c80cd015a2fd45bd8beb00ef08c41538086803b00bc0018c1d00aa014c60281390e5201045f5800500a630142c6801d064a2f74182881280ab0ff420684010eda308200ec2ff0f15000e0018bc701d61614483400380a6301409c81050006035406780c917ea2d8c5bd8767006a480c0228bd90602308c5d7823f031a3ce2001c053180a00242c6859300060bfc182830317ba303c01c801d03f60c9413d825f17d62d8c02a809300ee38a407d9283175d015639887330f020a52004c58d0b1e08641168229184a2fd434184230bc5000e0298c050272046c0dc8097182a061c0e0858f0b260804398877d051a00241528beb00060a3c86f8b7b0322308a004c053020a1aac34e832117ba301409c8bf50536002489f8b62801300bc13080930e86215c00480550e490a6e47f89450a5e253a146c053020a16342c9876717ea0a340fd832504be1fd45f582cd051e0a5c7658b7a851b014c0828c05027200bc355858d0b261a7418f83450f161e240778005000e03c439487c9175e1e145b18c250126097c920420180a60804602411b80a630143ac875b0efe046c5ee829505fe0a3214ac053180a04143b38bf5045204e4017858d0b1e164c2c88ff903f60c940fc8c2504be2fac0398f87059a306c14b83f708f22dea146c053180a041408d8bdd0ece2fd4114875904031e1c93e411b8eb21e1c09c828c812f064c611405384022f1c0bb895d0b1a25942c789670db2014c61289630b8e14bc4b4871312d5014e2b5805317ea08045e380d502ee04dc08d8097005e1b642bf8c25045647fc74d414381ce03845b18b7b028601e40494201812e03ac0544053812e03b40298177178e02a60a890b480a7025c7548c25020a1aac2c685930d3a014c5b18f4b24062f746078323060e1a144a54053812e0804397829b00a62dec03c80a90125014e14d8295012e3aa461282010e7e011439d808317ba089c15d8bc7026e1d0c084825f01de03c47148baf1d4e1e148d7828f00a62faa15dc151034244e214dc295012e03b4100873f0d52013406780c702122f1c5bd80ef01e205440d08083175e39ac05e812d0b0211e42774295812e03b414a80cf018e2f1c7588b7a852b080439782950126001c36d82ff20622f7404b8ea9184a089c08d8c2123fe04ec2688954852b025c054c25f047a03b434282e4812f025c5fa80a917d600bc02082010ebe02b410e82bb178e04dc60e8405052a3054168829716f60a3c14d81af018611942bd86db18410b4660e829b080a0b4214ac21d00820a5414d82d085771d2404b8bf501522fac16e8c15052a180430582bb0c1217e422c893b0e9706047b88b628e93025c5fa80a917d60b7460a82950c02182c15d86ab01ba369c5bd8c1d0c0218246118487033611ac4e042dd85ba086c071818116c50b760a8809717ea08043af80a917d602b439782dd16c6038c5fa8beb183a1804304860b038e06a45bd82bd1846121c14b846b12791ce6071821a85bb050c049807916f6068c06e8de6828716342c9825f04c23d7c5ee409782862f1c0748097043705448b3409782862f1c04b8b7b05ba2d8c03c82010ebe02a45f580ad0e5e180430582c3165a097c0c080928287025c5bd82dd16c601e4100875f01522fac0568041080a3074397802f026e406c0b98bdd012a086c39387590e721d240c7814318291d26055848f0375050e0a1832f175d0b7690185930b1a3d2c5ee80a917d608043af8c0f0447419412f90e0812f08043af80a917d602b439f80450e762f741118bc7026e025c01a807b1c5203bc84b8c0f060e05d4084409781522fac100875f015a1cec2028223178e04dc3978b6305ba097c800809685bb2f7410d80df047a0b7414780528e77011411e82010b1a164c01c903103ee3d2c18882ff04be2d8c607817f0e8604bc5ec8bae844702a4111434382a244e2111c15120ce44e2056cc1d0b1a164c06c80cd01a62fd45bd8b63212e3d2c9428c0f17ba097c83240a9880a30741198087015203640668bf5054e2dea054c0a906622ebc078812f023600bc1a18e6c815308cc043828f065a30541988baf0b1a164c3b4874d0e76088c5fa82a716f6065405480ad16c611942348f4b18362f741e182271849088e111874a84031d24100876986620cb45d78c1520d20664611440387fa1aac351858f0d3a30842018f492501101660e840d20a21b74610429b8cd61b64612420197d61da4202832f0db23094110829b0402) (q (ReplayFast.packedGroup 6 0x113404a40e981ae41ca055cc3f208e30b200ec0030156007406e81e51f650076001801d0156430c07481e503a2413c5b786010b1a16142c18b81170a2e1c7d384d11fe62df493d903c81e726745a040e98b1a1644036828c81b72cd400140ab803a000c2c6859116e6429c8198bd5052a2ef41138031008a00ec5e5840f01b640645e780e9178241c416680d9059e1d848778ba701e638a403d8e0706622efc0558f4c859f03643d99019179e15d424d8445089a42445ad40e981b62f2c022803b0b26164407480d316b601ec01580f3158a036c02285910b2600ec5e580e901a62d6c03d802b01e62e9c80c8bcf00ee037c354858f047a37ec2098bc91eae13cc26e8aa881d30a5403b80db177e01045ea8bcb081e2ef4113803101d21cac3b78bbf17aa089c2c68ff31eae3d52074d019179e04d483640db97aa2f2c2078b8d01b62d6c06980e9059e04e409d8bc323522f3a167c295177a01dc5df81d317aa089c018803b00ee2efc06f80450b2616440418bd900562e9c0778a3c81d32f2c06d8b5b01a62e345ea840f052a2ef411380450076180430585f920e21a1c703828710be2f645d38181025e16342c887f7088a0f6206dcb8d01b604ec16740db808a00ec5e580e901b22f0406d82ab17b2049e03b86ab0681036e03b80450b22164c01d807b0056036c35590410176049c83f8340824f1804304858f024e45fa074cbd5052a2ef411380311796103c07487290f7a40645c6840f179e15d4268850281d3163402180e8859f40645e742cd8d3a13e436f4295852a1a7480c86de852b40cc2c68593047240c482281f706222f1480c8bcf171a2f5430086090b1a17e42c9904f09a2060c22f894d1e96438a146c3d50c1217e40758fe4847f05140e4401d8006163c00e84651c0639f420d800883f711942a791b0814b2d942368b6a803b0074001823f014a1634074cff31791029600190330b1a164400190a7014a1804304858d0bf2163c146814b03f612146168987130a171c4c480e90d0d0a3605286010c1207ec2428c2d052a038c2c6858f03ca261c4c285c7051a262214ac0a503f62e6c0178c2d0c1218042428295019a00f42c68591059a0f5420e8c290276103c2c6858f130e26142e385c91f2e15ac24c42cd96ca00bc14a840f0c1218040528485019a00f42c6858f088a025480c8987130a1cc461485c902761c9a14ac58d1fe6309a11fc01d014a000c01d86010c1216342fc858f0d3a0f7411f8295166a40cc2428c372032261c4c2881f0b8e262436f87170d0e3e5c3ef42bb81d6071a14dc12f22d9069e0a281a6851f16342c7828e852b40cc5e5428f8d063772074c0e9051b1c5c0e8423f803a18241ee8601014a123424280030b1a17e42c78591130a261c11f845f07aa25bc20f841d089a2db45b485c70aea262438b8982847f123430483dd0c02029424286a9028608fc279814d12fd08fe80c8002840319a42f141fb8b1a3fca0f2c0711cf907062c6859108362d4a00ec0a500061804304858f003a070403e9079090e380c00481c102861aa42c780030c021824052807d20f2121c70184f7169e23fc0f2858f0006380c80c814c83cb180430480a5090e1aa428b8aff0a562c220e0c003244a39f20ddc58121a906e67478e94801300246198469185505365dc814d09b2136c5d8414d9852137c5db4105828a426200ec0ad014a000c300860917a22e340828487179611ac2c78e03171a04145e58bd10c121aa428b81810ade2d6c00e8d4f1cf9050e0238142803b1aa400e88c109ee050e07d8006820b16342c8841b07aa1154082411b971a04160c08b5a815b000c07a8e7d00e2044200ec60116023a54586855905163f1c4ef400988d611b461340038012000c83b8b988013000c5cc80f51842000c5cc8f8b175e02b40888f49000a306c26e814d180a00247d68bc7080604d401f801d0ad601540828b7b1042032428040ad9842000c5cc8f8b175e04d400e856b0c1217e460e845902362f1c05680d701ea01540828b9516f606ec5b1900121b21d5a08dc00321862e62089c6a9008e012c2794109808a3c32082c003173205f40bd8c0f16c60c4c59d8996815b000c5cc818900aa2dea055c2ff1ba501e68258dda803b182435485171846000c5cc860101ea015400e8b63132e01f4023804b1d82495c0b78baf09160b8411f8e9711b900760018b9900aa023400e86090bf211845bd8c230c02307424390010ade11ac568401d80062e6402a8b7b018e308c00e80eb01da2f1c5fa81910ae205ec84087370e6a1cbc3aa8143037604f4602401d80062e6400e814f084218242fc808d08c201545bd80c700f2308c30084b308ca122c58c8baf032e02ac39a8755015a07445e340ad8ae205ec09881ba803b308c0018b990d52308400e856d21863e2c5e384f102f6267a04bc14b21b5024e0378f7280ab0114939401d89ae136460d80058b1e16449224003800a000c00e8177178d007602a801d16c6038c00280030c1217e42c284590e95015600e8b6301c6241a029c087246a072a00ec0050302000a002c053180a0414114822517ea1d9c5ee4003800630740298c05027200145d780f100aa2d8c0498109003a03645628bf48127014c602858d0b260bfc182830317ba303c13d81fa80ab00145d780f1000630740298c050272) (ReplayFast.packedGroup 6 0x163434e807701ea2e3426a8051166626640c18bc504f6057436e83211876296a03bc01d0b1e001c027805f0092012c48c8b731eae032c1478bc080a3000c5e78f49099e001459284dd1791013e01a85930b220422006c08701a2036c0e08f49000a00345fb8ba901a22ff426e80c716f2015406880c716f200745e080c500060f043f2898d011e0f1c0d084651c25003656280a5010e031c00e80c5001a01dc7cc8b72801b2b140e0811d01b63d2400280a5003a0134028804f018a000c08581d3179e2efc7ab8bc9076213741f38f7f0f56003410141d39bb208f4342902d05c623fc1d6871882172b140528087018e007406286ab174e042c5b841c1814a021c06880c701a600740628bcb17022fe456280770d56042e286834081b7021c06d80d3003a2f2c0688a4317f1036e05280c515d2021c06880c7003a2dcc5e081bd003a047403b8f5717aa2f240228ba70842031400183c10d5216342c78bd109ee137c5a388e3142a055411b8767029e05b2052c08701a2031c069801d00060f0430485f90b1e029408580db0b0200145d38b7317822f245e8811d00ee137c2278f5708c22b8a06dc0d3003a036a085c0db0d5216045b981bd09ed036e2c18bca814b1aa4278808701a2031c00180a501b607040e9814d0215074e001858f170a2ff408e8077029a2fcc2278ae28383000c1e0811f8c1217e423040db814a021c06880c701a60074300860917962e045fc807720ce120406d410b889e133c56c40db818a384a052c56b010e031c06980030b1e164400290a517662e046178c371866136c02a8b9f09a60a52043c01d16b602945b2808701b62d9c066810b16a9036e2c080da821702945b280870ad600745ad858300060f045b58b590d52163c2c88b6909e2136c8528b6d00aa42ac14a40db9e920012043c0db014a2d9400e8b5b0d52021c278810b16aa032c5218b60821700740d08b5a810f180430486ab0d46163c2c8869d000a0fec53984871c9e01cc043906681b702945b2801d16b6031435480db01d339fc27840db8d561a8c2c7869d1c1a29ca052cb5900060ec40748b5701e22dac26f80a502162d540cb846d01b5042e26f80030762013402880c51c2611941f187ad0e9e047a052c4df00060ec41ee801d16b6061c06d80a503422d52074cb5903a603a45b380cd00aa2d52074c05516aa032c5b08b6b023a2db45aa83dd0c021824354858d0b1e11b427b848b16062c142e38685160d007602880cf01920074074904d16aa047403b8b6d16be06f45b285af021607045ac41d389be2daa0e0c003037a2d941d8805516ae2dac0c684df09121f9a085c0cf01d20074826811d16da03245aa807716be06f45b285af021601145ec410b800616342c78039121e165c5ae40e9803a035c08580e9212e011403b8c1117e207042c9858d1e962f8c4cb8223173d070606b810b0b2600742c68f4b17c603a403b8bf103a6011401a807b1c5203bc3ae81c102862eca0e0c04d009e03147d5410b8b2600742c68f4b0192000c08e810b17122dd42cb81e50382079c0248143170a2df40018b710796265c5b741e78192042c0e081e516fa000c00e811d1712164c2c68f4b16ea165c028804f16ee16bc14685cb0fb21a143af902d04be079a146c69d0dbd0706064810b03ca2df4001801d023a2e242c9858d1e962dd42cb8035018a163c21082c1051a2ddc2d7891103810b0621082c10006032408581e516fa0ec400e811d1712164c2c68f4b16ea165c01a8051018a163c023814900ea08c45bb85af162e0b3c3d083c9088a404c25a87110f562e1c145856107cd0b3e0e9804f04050b0608581e50c021824245428d8092070206dc04d00a2036a0f2c01d018a001420a804b028600d435484f103830554562410b821606f623c81bc821717e400e92030d3a1be40018045132e1aa43048517028600d403d8e2901de01dc08e85930b1a3d2c026858f09ee070423281e502162e2c5d18b8f17222e6c2cb85af09be2d1a085c04d00a2000c2c684d502ee042c39e87410f4a1e7c1468b2b1666149c1e6428d80060f048e183e5159907965dd8be918822e946099007185a063426f83071e7107060a1801d0d5601ec03b8e5b035e0d020dec58f0b220b0208ec423051d036e08e874d0f3a0f8a00ec0d5051a49dc02281c101ae2fe400e81bd01b507060bb8997172506f60c68bfe81b70074022803500f638a40778bff0ae206f43aa87472052135c26f800517ed00760a18ba88007000c80c801c815b07941989024803b000c819801c813b16342c78c010bc50076001858d0b2217e400e86092401007600e80030d5616342c9869d038202b406b80d501d230bc5fc807b1e9602745f18c1102fa01545cf832309a20c1c4a240ad803a000c0e08ffd0b1a036c20880ad1cfa3fcc02f82cf05a230fc5d282dd028602aa16ec4d109fa03bc00342d1859e16340018ff31cfa413c222801d038201b43548ffd02862cc427988ff029a16342c7898d01e6268c4d0899f0b8e1c5c4d242cf800602b473e806d00be16347f980db0382007401d9007059a418c35484111ffa16342c78143166213cc81288ff059e0a5429e8b49169a239c2e48500859f0b340bb903e859b05dc5d042958b1a163c5908b1f163a171c38b8b22851b03540678b6083cb010c0208bec812b))) (q (ReplayFast.packedGroup 6 0x19c147806300ca0184440428f8a76205a0e9c1d308c1090e2c48e76844712546b641e78d7e3bfa0e9c431097106f6031806100ca019c44040ef870a079a00bc3a901de01d40e988d70446074c0de80ef00ea090c00b88d50aae23420e0c5890fb61dc4769401781720e9c00b9177240a0fe47c18215038243f2121c1bd044603bc14a80748447074c077807504863df40778075002e06f41d382cf0256088c705828f07ed0b3e12181d301de01d4459856111a1090e0e980ef00ea0ea446b41d3837a0e9c0778075002e0ea40e9812b059e088c168828f07ee382c12188cd1216150c47d4243848623bc2a788ba85a3141c11142cf81de01d40de81d3052b49ac845908d1b7a05ba147cf83042a1b7419f42438a8a156c45f4223825613c474f86ad22e9074e0de80ef00ea00d401d83a903a6088c14a8243059e3ec414782d1119a23ec2a484ad12150b4601a803b1f62152c2b088bb095a22fa167c8af0a96155c2b088ab1152486c451424381de01d40de81d304460a541d3801707520b4445788ad0aae158445488a3240a02e41fc8f83042a171487e82b91d56090c1258255058a21ac42d82cf10e90b460778075037a074c1118295002e0ea4168910107ea0a3c2f182dd05c20c7c2b088c50b8e231a18fc91d0b8e246a170c03700760b84466891b07c2343c26a8d9885c300d401d8561117610d440e84610c6e14f446442dd922e158446142d1837a0e9c0778075002e02e421891f5042a0b4214ac3a7002e0ea445288e1052a3e0c10a91010b8a43f405c8eab0486092c12a82b910da217443b82c5059f1ae41b68772852b005c14a843123e90a5601a803b051e236c21a882308c218dc29e88e88447074c0778075052a088c452429581de01d40e981bd074e005c14a856105ba3e0c10a91010b9a43f405c82ce85bb005c01c803b0d7e16ac2fe863323ea228a14ac3a9115e088e31986bf2289074e0de83a701de01d400b81d304460a5405c843b23ea3e0c10a85cd05a343f4167c2b904960b9214ac203052a14e44744295802e0fd48808445006e0ea414a88cd12360f8416784b5123a12446858eab10dd0b3e01d85a2852b158443d428f851e155c2aa88cc851f0b3c475422385a2080c1d48223123e148c47d42238406155c29c88f883a706f41d380ef00ea005c1d481d307f2088c14a828f0cca02e486e82bf058a0b442a5855711de23cc47a8e090c92141447b42d18a42236a147c295075203bc03a81bd03a6088c14788db059f156c45b4295875203bc03a81bd03a6088c371801707f2481414788b711c2238c21483c50c420a5438d885d059e45bc3e6859d1d5621b2167c24702c221da14ac8e311c222dc222803b096a178c472849124290a3e1d480ef00ea06f40e98223088a00d401d8561118a230c1e2828f118e12d42f185c71b3a1134648428f8ac2152c38b88be8447005c1fc8035007623ac48d8915078a148447d9205119a0f84646822310c202444134223919a111401d84b5123a12446ca41d3874e005c7c1865f039a0854880847d017243f472781c18572092c34182e4837b03bc03a83a9211642340de822310a61b8c1678665087620e46de812d107a152c36584bf10860a3c41982d1108e0f1414a81d303810a56423883d002e00ec1fc88490902129442585e30529074e2c481d31f0608542e285990f9a1cb417382e906820e6c41642d1840614e442742cf906a20e4167884f02ce158441e84c30a2e182437a8dac859f158441e8fe90a7220ca111c1bd01de01d41d4888104460b447f482cf1146159c45742d185a2159c2b188ea85a323342b288b6859f0b3c2b3853b10390b3e1d4853b104d0b0636082ef22e1088e0de8dbd01de01d411181e4852b171c6cc84df1a750a3e01a803b24a5088e2b2888284071b0c31841e7849618e482e41e5875222720e9c6bb03833aac41541bd81de01d41d48887113a157c41740ef875203bc45041b18092011c35683408217012402286110c0a0b0a077c0ef021621f42b08884824f049c41f8561106d049e2b285671171042e0258049008e13dc35684c306820e9c084c1090abe159c45e4109906e156c42040ef8096012402280470cca373c21d90dd05860e9c07781091082151487388448213012c023855f0aa6439c47840ef81de15942af88dc81df20fc2ab884081b3038406c40db846a10642dd85e280e701cc1f5821681b3105423c84b4818b01bc03590b4814b28cc047c397143d021e7a086c11ee9013637486ef071500360068d9b08d2365a006c46d08d63652003c007001a031403b88ff1661001e00e8007174e003400183c10c1217e42c28bb3019a2dc422c9090800f001c0268585018a241c00340778c121aa4028c517009f263c28e8b28809b00340628003078218242fc84591ee1001e006801d00060f042c6858f0b2601dc5e5804d000e013c024804b16e6032c5e08f4b023a05747ab8910809b007403b8bcb001a16342c980f5009a2dcc0658bc11e96021a026c003003a003403b8bcb01ea2e3426a86a901de03147b8844500a2013430481bd17922f4428b84f70e8a137c2958b1a810f000c5c684d507821634901811d178a05740c1899280ef0074062807680a300740628051179601de06680d916e62f040d8812680a300340628b3111fe007400183c10d56) (q (ReplayFast.packedGroup 6 0x70c0e2807482db1fac7158e26802300440b6469380222f620acc01102b11a0e00892668ce300443f1466f80224652328c0110f75191e00892688c63004491b462980224872311c01115a5188600886c685f7004417d4615802237322f6c011222917a600891228bb700448b144af802212ba2e6c0110ff5172e0088fd085eb004417a45bf802243320aac01102a916de008908484b7004412d45af802237522d3c0112019165600885da8af700447b0452780223d4228ec0111da9144e0088e328a1b0044762450580222b7a281c0111d0114060088e4489fb004471b44c1802237aa259c0111bc900ae008802a80eb004403a44ad8dde1bb40b54347895a113c1a344ad99061124640449b85120944127816689330d7c1c544898992130c1fd44858cc6196c10b447d80221084734400f8062003a202c6c1080911c68a8800288df1b2c2f6446d8ad63a42234c6c1224d0b7604482dc88cf1a9404341bd892206f2223c6ef1ded023e1cc808e813b108c04e41fb8df607ea215c593249d0f360c983cc817b038405e43bf898a0efa213c6c11e0d107e3608ef2863b1b0418e43238d820c8a208c1a11fc1003e174800e880b0bbc82b44038c0a4782200ce7d1bd9029e1cc80a687fb17f48dc43e58d9637021f1c6ed0f1d0f2e376910c879300cc7e5437b86f6274c2a88a9286f7154c2a789c6852b0a541bf837d13fd0d5638e8db305d23f0c2f4835481ff0d0419c80ff22390c7e00881650c0a10ec71c4109808a012c241810882e31af437c410982e204241bd88b0821305c4084831f0792248218fc0590036006435e863721ee0c7c8cd43c9921a14bc46c437b921a14d4414431fa40638f40b38e311bb505c643e883102e2153c02d80590792073c1b6417182122304422856702e20f2c1b641718ace0f8c0228047195a012c66a805b00be497c46f851109ba3362084c31f02120dec42288f11182241421583cb06da0f3438288091c7605c21f1c04b008e06241eccd3d08d234fa0b8c8f1003600642898171097a130446f92631b7d0f3602280470317063c0c58cac8797016c02c81ce87930114023857919ae062469f437b9112147c40d436d809601146b08cbd08d23572190c5751ac10c7e48688fd0a3e20a2183ceeb086a3fa476e8e6f082a105c6f984630b0e18ec5a742e1893a377c2418f6b1f290b76008825921990b46008804b07ea391401a42cf8d820c82162c46503f646c42a189f6854b004484e42959bae250a05ec47901790a4e07d81ad0f910a4619f8f1d0675080e3698f78810f053c04341c1802246b48b841bf8c8a1f1c3d78491037d06f6214864508dd019e04187f280cb187412282c704c901861b6824705d23d9c3fc40278046009c0b7403b8c76094404c82868073205472940378c521764876403587ea42dc1fc85b7090d005619d82a50679004e635818119d1004675582d1112e004443c801510b2004c4318869006a1714167831f0eee223a01ac1bd112a0a54008886905a2191c44b88790d6a186400a885906f60b1c71240158026018403281bd05c60b44162820280230b8443d8295063e0b74248861b00c2019c0de82e1088a12d44348037007200ec37086b500221bcc00a844f1ada0c1c6844015806e00d401c8c5d060e31ea008c4910c361944214806100ce06f41708445096a07040088013017e21a400a806510021fe43d787c70ce219b42e2829308e22dfc1ee91cd23460a4410b8cc08527124430d803700720a641498297239a2fbc60b8b9d17c20cb41828c06878f0b1c88442e185c207021a2c61923750c7e0de889485c306f444a82dd1fb221a400988630c320e4482c839f10e1080e1c58d168383070444e400d801a33446698467199d078e3608fc883831b8c00980610072019414a864f037a0c7c171889503c60e544388eab1c62216412282c70381078e14a81bd063e225432786e305c2216412282c71d560706101888f0026018403282e3007221a40f181c11ace0de440b41c186d61bdc0e042e1852a06f418f871511162254009806100ca0b8c01c82e11a2e38c4434836b10e20d143f486cb0d92399c44188931022486479085450a9e20bc443887b0256130c8f24347889a35e21a2c2e91dc90706101825f002600d401c803b1d4e21a4447862303c6070463c8d69084e111c75a41bd837a1c4c44b431f837a225a170c01300c201941c382e31a2d0b3e01c803b0b4d0b160098061006a00e4032863b049e0b8c14342958026218a0f3c39503cd0a3e365854b1fb5088e32985be83cf092492441e586ea1a220ded229037903be1ca8f2280c7372c6d48553072e1a4a009ceab0025005e321866e802706f40f2806300c200e401d806500ce21a435d801310b203bc44782030b461afc2d485ab0b9e225c44a861511260dec32186c9002e3f6a077c85903c603bc44b82cf037a018401c803b00ce21e41e287150e26222c25d8223112903be42c859503ca018c030806500ce0dec75c88010ff21f4c6d48e790b8a005c7c18e5f1125004e0f280350026004400a803904961c6c44a81e7111e0a3c43c863b1ec60a1c1b582c505c2225c077829502dd0b8630b8643006a00ec75c88010f8e19c4246846283cf00e401d81e6853700fc14d42dd912e0b461478879059f21fc14ac637006a00ec21a8460851f) (ReplayFast.packedGroup 6 0x1c22416c6eb1e2500ee357880100760bd2415c18118e515ee13e826b03aa15ea414ce0103f1209e0bd8c5c90470dbc1be8a6a9043026404d90bc903f1c2c0f18dbf0715207640a8086902f3de41af91de84f33f1413f838a84d309a413c86128f271e4c589879309222baa40ac5f90c160a22409d0bd013d20462fe8e8a8eb717dc8e545038eb6140c0c1818518a51d6e0be817702f63162281cc6d030233b2069c50301a51d6633487590eb6124c4b7480184d63c023fdd0d31ef20eac0b347f78c76117a3fac17702f631823f9c2ef059d1fae0c08c768fcf190c44f427f873e3cca136c27f04d91f962fe91808fc7186430b8ac28fbf0ea41d582908fb71f6c67847978c323f5c3cb47db9a9a0c146a247978d6a490a3b3d05b046e09c476f86ae8ebf08dc89282de8d3709c416f41339fea1d9434d40d381a633740998cea831f1d7c0c781911b2100be1fc9210805b00bc018802d18a91d7e2b88cd68e6326fc16389bc8e4f10840e946a78926125453b45ad875606ca01fc03f0b591a96241843907f1165e2cb8cf08a830abc16f4503826e140a06bc0d70a820644692400b80661c9c398844f2112002c76d469b8b261aba2cbcce90cd633da086c225060a0432205c0310b2e102c3cb45fb860a3cea2d6c041007a32822a3c76715d512ce024823100e904be0978cff044e33e2097c225045a33ea06bc5411945034e09c8137025e3452067c4b31962031c63540c98192033c06980cd188d033e63980c71971032606780d70192313a2a0c189031a3312281c13d0262337a260ccb11a26065c6a544b3819e032462441d383a612ea1f8c22902190d2e32f9182827704dc09d410d827204341a543e989222a32130c2611421034606580d1188d0b160c881891a850afe0c8818919cd0a660c48c68827704ec0978d1a827f04c409f8ce4847f164c2fc86ab1e1e0b3a119ca0f058e28aa0e7c5711a2106a631a81a78d7e370a0d2c63921460a1a039c073034a2f342b78bd2834b15c42bc8c3480e701cc2b781a500e615ac0d481a70aea30f20d4c6ed0c1a17ec37490a8834f054c84f41a58ad6072c09586a509e215ac52180e98dd6180c2fd86e90e321b5c34340738dda1834301856b186a01cc2a58545034a03a4095817f047e121a0d2cc350dda1bac30686030dde1d7c0dc8a711c9e121c51d81a91cf503a661a80730a9e1bb4352860d0c0615ac27b84f101d2121c54540e9882e054c353856b01ba073c0d480dd1c2e13047244073986a15ac0398c1901d206940d182be834b1bb437582c481d330d437686eb0c1a180c2b58487035203742a081a70d4a03a2039c6eb0d4e183430185fb0d360e4414c8481090e03741f88e4f034a0cec1a081510466130432884b300e6104c1f48c311872075460f8dc3176a2f942cb8b4a87e330d430686030532121c06e848107221bb437586a70a820fa411f833b06820544260423f81ba15ac11f4299986a1bb4375856b05320afc162c54716210afe37686eb05890a6661a856b1d261a9c1c88e850dda1bac352860f0c06385c0958e4902a213dc2788233082e1944281914101ba2fec15f821717060a642d683f1147d0b1616289e28fb317e4304845c8f9b3d144a147bd938629440db89428f77374457447b3889a112464647ab89aa113c0c089708f4b01ac14847a192c61e7e4ae852f12d505660ac84468f3b1b042c78f76854b054407582a48f33092c3c7c58d0c6a184a0f2c24703c91e2e3609118892f189c9254407846e09c417240018892101c06984970f661ec43cc872f000242223c4c1d703e91e1e4e589d30aae27323c2c08301120afa27fc185012903c626e80f109fd1e060a985108eff1b0477d477d88820bea3bbcfdf1b6a46f23b9cd5b089e31ca3b8cd6f060a35fa3b7cf6500551d7e2a0875f13f62d142ac8b508edb1db43b78771060a11346884771889a35fa3b7c44d1add1db662f8c85060a31f23b4c04700920cfa3b3c5c715d91d8e274833a846b36d490c41fb809208d403a417f8ad607ea0bcc17f02f233d23b0c4a7094601d23afc75f167e27ca3afc55f23891d76578855f0ace26023adc495091e26223acc9b512ee12444c14757991234140b98d548a8315042a9854d0a8e2d0a2a0c75713ee15044f847578a9615144f547558aa21534585474f9d4a154c2a7854b13b506e674b81b883f707ec2a2855313b911b6845908d02dd06e60dc846d16a11d367c28df70e911d2e17981f686b309241ca83588e930bbc1a682ce8e8f2cc422e45f18d760ba42f8474580e23c22120c23b04820b3a3a1d1f5074e1844280820f21f91d061748242824b08540924311862207d239fc3b707ad1cf611e8239050501fe03f90b086ab0dc41aa40118986004218fc2550736042c18f473b8b1a1afc35747378d922aa239ac63521d91cce177831c8e5b053c84f41258cba170c1f780b9074e0b0c12b825305f600ac09291748e570e5479a471b9fe60b82314c22f22f50fce2549004824719748c18e4107e63c9c10982350022147421e8ee90916108c070812300e900467938e41046a084c1f9865d230618a427791e502520524280801109150fc62a185470a8a15ac74b89e3119e28e41d3812b039a085432f8f2d07e20bec05991ce8e230b1c8a346dd8bb229d2363c07d02cd1ae67c582ce8d47))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4492f864680771b4401d44a18c121804243403b8076467c074835f0942165c7bd807d22421fac079c0f302dd165e36b803b09cf165c42044a18076467c074835f09fa3de48b5803b233e03a41af829087db1bbc78941ad98c6060466e403ba33e06b442384210cd21b4436b84a100ba01ac25d84310b5a0fb427384770bee1bac385849904da07c401d86ab059d17de1af87190dd21bdc42181d31cfa45922d6c42100d612ec218884f0bee122a250c8470dae1b448cf81ad0cd2128442b8477214216b41af87190dd21bdc8b288ff047e0e2242bc847233e06b436b8f2709ee1ab426381ad06be0e9c19e821710a700840b744a18a161084250865100ea13dc0248816909f1084035805d09ee1ab419e822f040a0ed428e807d03a5212e6238181192d211e33484211f42013c385884115ca1b548f68aa28a87211c2a1898b0a8a26022a1c5430a9e26ba424c96d12b6153c4b148479372260c2ad89aa908b258c8fc895c908744fc47f86e91ef201f4598838502dd210636a895c8a0318440ef85008ff71fec4eb853b13cd1ea63d4859a825f05dc09745fb9afe34446b785fb1a7d1db64a3876d12ed005e70f8e23002d20fe2c8858f0c121804906483da122494457347cd8f9a323c2248c928f9b11342278d9a8ee71f343b946a792da25842ab895e87d31a9c1f448338d8e140a415d0e10a05209e413882b19e1165e00982810cd6165c413c177104d165e00982810cd620ac2cb482f92b212544b147f581c23b2a3f5c38d071609ec16744c183da16aa140c7f50fd633da06bc281197d034606b84c0819f034406748219ba232ea40ecae5103a06440c68177192920768ae818122bd1fee29f853d13a91f4621084628f9b11342248c708e970dcc1bb8a128e8f01f41b0816681e723fc7bc40d581e62632068c0d501a11c2631d82888cc718ec126828687d30fa453f466184ea452a137c421097509766788c730f56356a051c30f1dbd00a6014814f0cc62072014c74b01461fec41080a30cc220742bf874b0ff61c2433484210e8e12ec21880290e161b6c36b87811f3e430483e86eb0916001490590b704ba37e47ce863307220e34281826f0f9a1f446598ebd12ba14bc4b148298a5e25723e8c927125a24cc3e88922903b1d2c05187fb103a2086041816b103f059c0818dba903b19847f8816a902f1ab419e47fb9c96028a13fc27f02d51d4e297851915691d2e87f80a28e8f1c3c6e84663884215fc28842c588c625d2140c2c5050232ba051c70f01450cfe8888e34814741dc6e880291662374405186630e1600a419f429188c6406420e8f79086e05bc8cd91111df9028e05186691ba232ec7cf925b00521c242fb86050522052403a841d0e8d114e0d6907c814700a46e8870b08a6028c331833f84da0cfa331c1a31cfd114e014870b0da21b5c38485f705220524288841d1b861d3422942918e121b6c3318f9f1f4a0a4227ed019063510de2318023086e1d4a229cdd115d2028c1c7833e8027004c0bd817718ad0ede6ba8d47031a348a18dc5f90c121162137ce730e960c6a136c35f0719026e49b82c7127500a61db87fb01361c3c92d8f9f0da21b6c36b826f0dd619a401486611fb209b42298f6d000a412492e4453886218ec7108f790c2620cc36383cf849a176a136c6610dd610c476c8f9f01363b24824826c80530edc3fd870f1f3e1b4436d826f0cd20f3c0148707102e09b692d8f9f0c761bac7b68f7904da3e046f883ab0d8d09b631d826d08a63bb427e4029876e0f3c33487fb01361c3c65d8f9f04de1c2430386050cc6383c4d68821083a0f5c01491111052009a40cc2f51ce5114e0fc876504da00a40128d870d5d0f3e1db87fb0e1e496c36886db0dae0264375858d03521cd41e7845303da3b6401587071c09205e1d48e0e8a6714cc53f91fd14f114ce2998abf0a722a62299c52d0a662a823fdc3b70e1e37447b843b78e1e0eda3d0c53912d50ede6e886691f3e0edc1d482e2876f09bc1db86eb10390ede137870b1ba22ba419fc5030f4100e640c803884df1c3c137833f203218246e88f9f076e053c08890af003e204a1dbc26f0db60cfc13d86ab059e23fc354869d105d0cfe387826f11fe1b6c7cf858f2032182435585f90b260edc22e84210a22052419f43b78c02182430585f907c625f2137c70f04dd0cfe1d490108503063466d427da10e05ac1c081f884df19a46e886d70da209f413d826f05023dc419f86050cc232ec40f8821076b10741db90b2867f1bac3848613086a205a13ec6d1067e3c541d6827d0cc61bac31d91ab199109f619f83ad0cc61c2436886eb1ef23c540438f9f0dae0ed40d4827d0ff609dc8e947fb8e161b6c3f2849902d6145c35682ce867f1bac6e886d70cd20cfc31d87fb0cc23f64218907f1002497439a8ff30e4d1fee19f86691ba21b4465d8f950e120d7c31d86eb0ff50cfe7cf86eb010e1c2c36886d7067e1c1c1da883c84fb09f440088350a2a332241ec1a909321d2413e8801106a145440b433f9ba219a47cf82e30dd61b4436d86d70e123e942fb8607050e20f420e91a10a2207b471f8149067d20f60d488350d5a0ce441cc1d509091c9e3938462906f09dc6c0481f8da2207a41ac78b02650ed620e91a107a61cd41da8800906737c48b2482f871620b6416860106be) (q (ReplayFast.packedGroup 6 0x25144a989950f2a24fa01fcdb50e5500ee01087b8805b00ec016803f0a12142c14880570cc219a447f82df0b1a163c6ee8fdd24f2135c36d804324fe1282021c003078216342c7859107ee010c3c9875902ba3dcc80a404380060f048288033186e30245b38bcb184e08b409e844f003a010a02bc00307820c6a01fc03f0e1600ec0768421005a1aa4334925702aa000c1e092790d5617e428581d304ea01e4167838e807f19a401d84211fee00b40768003078249e430086090c161aac2fc83e711fe0aac81682df0966074c23a8ae7059e0c54161402d85221c2c05182910d7a029437481dd007619a4016866503ae0e4c01f804501be0a8c15380b9016e101c37b8085017e11fc27b86ad098e140201fc6650fd6120c24386ad009610f4323402d80760a440528dbd0cd20b7c1c2816b0a12142c01d81dd05221ba40528fdd0d7a021c05186610cd21a6c16f838504ee1b5c36d8e1b005a037c259826708fe04ac02b402d9b7a1fac0b5848309d6034c1ee80c923423c9c0168dbd08ca135c0c3854507220ccc01f80b30502209c572840f0b2e151c3b9812f0e521f142948568816719a4481882f0bf615c412e40a585221c2c14886e9010e1af4284803b1fba077405186610dae0294138873507b602cc261925f0a2e44443be9170816702cc1f4882681671d642a18c931b361eac68840a5852200ec37480a30dae1bdc35e8509014a0e0c0598237061e1e2c8b884c71dce214c78740b38522029437480870e910296148803b0dd2028c36b86bd0a1202940fe87671dce3962052c29103ba00ec7ee86e9010e028c33083890dea1b6c36b85091c360f6c059835f01d238b405240e9904e2b940bf80e8814b1d64052854304ba063c3b640b3852200ec7ee86e901460e2437a866905be1bdc35e83a1233e0abc0598443098a0fb2051c5090522077401d86370dae028c13a82710e6a08fa051c2910dae18dc28486e903ba00ec33484771c3608dc1398407014610dc02c843303de147439d443383ba19a401d82910dae1ba4284863708ee386c1398f9508660e2412a8fef07361d7a23bc23f1fda48fc0119017229110ce34d82df0e6a09d411fc23f08bd0f9e3348718876318348b240e9876203a42498ad684fb0b041c5423f886645a20eec03b0cd210847d18ff7086208fc374863703ba11ec41b854083bb19a401d84211fee3e8c218827d047e18dc15586e901da0f9c2d7847d046e386c0ee846104ea48fc23b849487cf01740258dcf05c50a8615082ad0c250aae6d286971e6108fe334803b08423fdc11f8669007610847d18ff708621c641f382df1e2a0e3213ec669007610847fb84e905561af40958dbd04f9125616f85411b9d0aae15586690076108411f8ff6855713ac334803b08423e8c7fb843105560b7c38c83e78dd61c1c41b42ab8556373a1d8c49501d1015e40b84f68087010c39280570f361eb41d88f8d07cd15167508482823f000c1e08fa1023e12c20e7c2fb0675029649880a51256249424987db0ee2073a07fc6ad01fd13f63188f8289cf329c6594231846238ba248c5530ea90fce32b83f2827f18743884137826e04fa21cc5071fa90c4611c8310845f08bc41c43bf808a1a4a1c9c439077d0d5e3618a1a846b0e6c2f440e9962a124457940a5925e24d42a28930809b0e5c11a403b8db641dc052804d00761b44074807d072644841ab82918522013a1abc07d01e623fc2618356872713f47f4913486af1abc7bc8746814b0294148c4c32222497c28b808b0c121bb413fc6d10c8d09f61f6816a82ff05fc8d840a58076072c02686d709cd023e052808f072629b2026c6690da2142401d804d01ce3e846de88431e0a08fe7ec8718817f011c2748646809b1b5c284803b0cd2013405f85f90b1a1aac80c811f059e074c258806b1b7a09f411f40bf809a19a436886d70a1200ec05f8383052205ac6de84b0817f19a401d804d0e3202fc2fb827e852312b437b8383218205ac26184350f1642cc23040bf89d2078a026c669009a12c46de85ad1081013602686690da200ec1488f7906ae02fc0418dbd02d10d5e14886d106ae0e2c24c83ed06c21d8a1abc2910076072c36886f706ae36f4218816b07da0e1422384e910822074398801286af1bdc14886690da21b5c284803b09723e3c02c85f702d6421c1f683850a2607d41da8460846b08d41ab403b8db600ea2fbcdbd1fd212c223ac14f1e820e1c03c4291a032047a13cc23b03bd077680b8ff3098a13da0ebc41d217106964ae852d12c502fe0708cba807700ec04181ab035e06947ec83ad1f4a1e9405f41a5807606ac02286690da21c6428486d70dd21bdc0d2850920ee020c0d581a10cd2075c0798ae709cd03ce374838501e5075e3748083008a038465d84bb108611e439384f71cfa0ed428e81d708e906960ad84c31b7a36bc88885a70bda1abc27b83f70c0a07742e0403b80762ba402c86690da2068c13c815b02be130c6d781611fd244448e885a70bda1844337871922e207640d2838884f300ec0d1819f05221c2c13c429180762ba436b81bb01d201ac33486d11f12067c38c86f70bee1aac356836122ca13dc14886072142069c41a828705de0e223f5c48309423aca2fbc1a31c2d16b681785978a3e14d42988ada807741dc01d8daf0c124444261815f0dda) (ReplayFast.packedGroup 6 0xfc3f4412f8c862902079c385249902ce1f48abc80530dac1b9924d141d004e00980290e1a2af2009c963025e1c4c83b8f9f1ba2496c09786bd0dd202cc00987bb05ca23fc31c80f30292114c0d580fb0a2211f48d382fd083a45940b781b90c0a01f422e850881e737440098f9f05ca04bc35e924d025e37440098f9f05ca0b8c35e80b30f760e1431c88ff0dd203cc8b282ad247104be02780b392c602cc3899077051605846e8925b01661bb400987bb0db619dc2ed812f0a0620ac2748268825f0e2c1c682f303d60b3a059c0130e321b4492d8dd11f3e0b8c17285db249a101c88b4013802604bc4b180130e260a2c00990771ba2496c3dd8281016610d431686ed20ee44442ed818f049a0a9c09e901708b102ce00987bb24b6374483b828101662a9c560856115190a060b08f710bb6140c1c6838b0c5e09348cc401392c61c6400983b50f76374414045099ee22b92140c6bd20ee2b94598828124990ed60098e8c850301f40798b308027004c145815f02c21c6435e90771ba2496c3dd86d715ca3dc427490f70c6e145c2ed836b076a20847cd8ac114ce3724515417982f21d5a009c28b02c21c6435e8dd124b61eec36b85db002643dc31b836b05010ed621a90bd083a0ed2140caa71582299c3658561151a3e6c51584eb04df403c6da8358802741dc7b8826f00260a04413866b165e14ec57742fd9f3e0bf2145c28b120a169a0bcc17918ea05d462f42fd9ba21444328876a84b3096417e81de8a03009c1d881ab0106073a1dac43509920ed41eb8e3d0b42117a27bc58b0fda45843648b44841b083484144eb94ce2b041ca8a2a8763120c20b883f004e42dc90585bd090e17f41d8426184c235ca274c6ed0bfa181421a915489c71da40e743c98ada0f22267c137027633ca247c3e9151e123c54044c780060f043ec41f5847207d2262c07100d212e2260caad14ca0dc452642618f1a35ac1308c868967106c77344198966106487544b38cae121c87585d10d4901ee03d905f041e00aa24ac5d1181911fe24090f309050a5e6ba8ccb052e35c223dc6851e610106020803d198511de3ad90e288eb17fc3038686828f1b4c0a39094889f1a1438c4449857e3272221c9f90a5627ca14ccc750532314221ecccd1a7206246ac44198832120a05fc6b5017d10ce3a78b4513f6158c58a440f8c6a1302205c1eb0e650f9e68184cf09a234021edc6b505d21bfa1e4cd7b0aee352a18acfef0f1243f2161c2c306290e8636786ae8727039c7b8430f8d823dda13cc2791f5d0b0e2b685711aad0af635986b10d6a29620f4c1e90639084610882bc85470a8c161830f15622a640b886370a4229fa187c2c305460e4c0b0837f1e16258c0b88637061e0e821c9c2c305463c2c1bf81710e2618dc1c942d99f160b621d0d0372242140a1c9caa714ce2b0455e8ab9153229fc50784bf0d961adc1e2839314a20e8470f8391072a3e141878a2b041e176a1d0c80d0fa6463c2cc43938b121b9c174914f0b390dfe35e924c86eb14c455143338666146c2968a96866729f428c8a7886433d147a389fe862b35642bb8d92861f495416cc2ef069a476c78d42c3854605c431b8845055f14c4155c53514f10a9e0f68036854709dc55f8963052b14f454c4275852a25ac509837914a5099e133874b140a0dfc535426792a224dc1ba896a845b09d413341dd845a07720f1c1e30aee15e46c64291849a00aa13ec6a123123a8a13bc79f0a6e14c4550426784ce0c846b142758ada15c42b78d5e84cf15dc2bc8da284bb07ac18b422d8ada15c46a941fd94221d0450141e39aa615d46a841dd9aaa15dc6c741d7957e299c1b88a50832b32f40ca8d1c827b19d409e40a18006102c1e48bde81032b9c05090f90102121a0c7cb3115c905fe7e3812b0cb61f7a0aec003089e11245b3413d8cf6184a069c42508421a1a05fc2470dfd029632b848a80f310743e8405780ae18246d7813c80af142c284807901a6015c35e80a502ba475405f415da4be05fa05fc0bf01a5015e02b80790a161424052815d111a05fa0aec0d3014a1c340c785090a1601e402b80a5071a0dac16b827102fe219c01b890910e6243475d890081a7015c01680d30e262af2069c0571532015c558805701a50556022804b090502960ae805780ae1c4c02b80a500f2142c284804f0986107c92f817f071d015e05281550d7a475402b4155814a013c0aa8718831f130c20f838e814b029438580a50716013c26181e2814b029438980a500f2142c284836b01460e3416b827102fe00dc44d887310ca3aec448417f85b20b6c03a40a5805a2a7c016853112d101e603c870d014a05760168abc814b01e438580790e1a029403c802d02aa1d4c54f415589861b4441640a580f21c2c03c802d0e1a2a7c13e8079005a1c3428c8ab280f301e438980a501d32a64550853712b9029603c8713238214cc9168079014a04f40aa855301660574297813d0986107c3768087014a072c5298ebd01d225aa0aec5530a5e0dac5358a911d7a0e343a886991461055629789d0827b01e4097c713009d03a60838cf481a7148c55f40a589c60292064c6b514ad02fe1608388816f18940f340b38dae18b48db40a580f21c4c1c582c1009d028e5608aa30a6225b203cc02d153e25a42988abc80af00b436a8a9e8087))) (q (ReplayFast.packedGroup 6 0x29141bb8a52812307142b5897c807f1c4c01f843b014a1bb40b085a7155a293453d8a6509821ad431282e903ce1bfc51382470f86283201fc713087602941f981610b4e3dc42a5838b007e099c6448091140e291c5418a5f0c4e0ba405f409184ce49940488a1313fe189435a82e902920a3a01fc54b0d9610ec37687c3016e291c52f803f144102de1408a4514a628741bb80b68503152c365853f14d600fc5184081838a0ccc10281c50502058413783890ad6152c10e8665240a45dc04084150e8a434408b8178850310ec10281c5041a1a5c0b0821d04df14d453d421d8d96152c108c531034e298a106c1c5041715ac38c420789b2137c697420586ea07120fec6170f510296022804b0149079631d86ed079e37ba0d9c1b3159d073e1638a24838b08bc38a81ae838740dc28141bf86be316a0d9c37d14a906c68c58748835f408400741a9a22e083c13884b70571069e512803f149502d61638a26801f003c38a822e801f079453581a921fe003a013c2530421003e0d4800f045e02d409281b10b0a009a05ac22f0352003c8a68280815f4294241400f845e06a40f2800f093a09bc117800f0b0a08bc0d4800f03ca3a1c251849d094e1294057857f159e36ec75f8ec71c3a0e4c34f86ad096620246d98ef9016a171436c87c103fe07ec60685b31ffe103c50c40b5a3121b7c1c5810f0a05003e11781a903ca02d40d38717038607140aa80af0b06003c13784310b2a06bc2ee8e54834f1c5c057800f034e161a0d7c6bf02aa1b7c3478ecd223614320d3c6bf0dae1b6c0aa83b1035e140205ac1a9045e079405a87171d0e07140aa80af0dce2b3c6dd91110bb6068c75f8ec71c3a057c0cf81a1097a1ab40e7880b10123f147f890e909060d041a786d91b660e2c30387fd03aa0b8c77c87ef0512069c0fe40b5835208bc0f28155016a0d3c6dd85db0d5a08143e040b5815e161c0aa85052236444490540af815e02d424e826e815f02bc32e918303661a8c1f585d5232d02be2c380b50cba460c2c781b30a0a02bc24390e90c1a1b448b240b58cba460c05a84a3040e1a8c0df42078cba460c10341bf816a129c251820b0cba460c28681b300ea04840ab81bf08f23cfc2ed41bf88761bb432e918309160fbc0ad815f206e0bec0df420b8cba460c2db82078bb6175c1039082816b197421d848107d60fbc7f880af016a460c28682fb0366141403a81211b760cf42dd91868367175c1064027874e02e489980270365005e10585d70b81003e5188ab5159e09243738ebf1d8e0e5470e880d10122b2c556889915862b1c3e987d70e4236cc3f1846f0b8e1efc217842d1df21a3400b821d001e166a137cab50a522a0a0f2c1a921fe07940d4826f045d0a068bb897484df085490984a502aa195c1e585db049a3ab210ac53d0a7e29e20f2c1e5054d009e01380fb0e8507960d481e5045d06fe32e91830b1e0d340df80871f16462419e85bb04261dba0f2c1e50a5606c48a6853f14f904961a5812483630e9c6dd86ad099613240d884fd0e8507960f2853d04de2a7a0dfcf290e9220041c641a983521c5c11741a9845e1c3c0d48aad05ca06a60d48acf035207920decd8b1b12136c69641a9842a2b2c11781bf042a29ac3f381a9161e1b2c37e88091c760a020d4ca910ac2389c40687af0fae2b1c1f0816d242e38440de85c503fe06a41b7874b158629d452941a9851606a46c5838b14ea443c48985da85170e3417e8d8a83531ff418381a915e9085615381bf042a1f9c1bb861903ce1b2c14585611fb637141d386b30d160a5454e835987c203220dfc1bf155a0b9629e8a94837f06fc56781e58a7a2a8a0dfc22f03ca29ac3658acb1522190c2b086fd101238ec14086ed0b1e2b2c548889b0ac2389c40688091b6606fc172836b0e960dbc52992231dd6176c356825c837f2a441ca8a310cbe07340df82fd860e2a0a172c5eb05fa2a0c30d82e485fb0d6477c8a311e22284a172c429037e17d432f8a3085032a441408ab483cb0794153c53d14c5085629e8a9e83cb0b941bb86cb042a14ac1b98ab30c32190c70a81e50d661ac450b82fd165508561bb8391072a085471388090e3a0a9c35986b1144a432c54d4215842a288a1b9c37706e60e1c2b08daa870f14f457e4373a32209ba10ac2151f090bf60f9926c85cb0ddc1458e2710121c7414a82a78a7a490c54f42958d661ad4525428b8a7a2a1a140c55522b509be1bb861903ce371201fc36f007d08be009896281931b347c285b51f89004e009870b01921c3400940c98192058402741d7a31a3842064c01301920eac1778f851f8a0d347e38f8b045e0b3a064c01303ae0eac7d28abf019214f459740c9819214f453740c98192186437987ff14a22a9c1748a9923262aea085c39504dd004e4b180131562149454c4029888210fc085802a8027058453380130daa2a62009cac100261c4c1404013954e00a414080130d7a407c21a90f705160e241d382ef23123f147578e851f161d243a6859f0b290a2e37488ff1e223edc22b8a8d236a1b9c54c8a51157612fc17486bb09ed06fe30d81be825f0d341c3840480532a9c1408a2b0d9604bc2758e1d101236cc35e802906b10a0614a8abe84d3194c2e990e3082a42ea0dcceb91cea1bca064c6b3019105be35f8fcc829317bc37f403f872a) (q (ReplayFast.packedGroup 6 0x1400e80510006160c7c484c70b1e1644003920b001218042fc926f1fba3fec06e868700a612840ae897912f61d6491840518db6001200ec6d7000b000c34e801301d6001405486de800b000c00982a5018a0272001c0050142000c1e0831b0afe0074019c5f902e201da00ec01d0c121aa4019871300a100ce0028007003a004c2108dd100060f042fc811f03a600cc47f913e80671aa46dd804e803b0b3400240138012000c1e0831b0235001e2838056800b004c002828d0126002400183c10c1217e47b982a700de265c04e845d000d004e0098005051a024c00486ab003a39cc7fc8301128d0076002809306d60a342e2800900060f0435585f90b1e0074246809d1802108c035824103a644fc4d989b5128e23fc3208797136d0076004800307820c6c04b4013800a0a3406a809d04760024009828d013a08ec08e8009000615dc5d08c0b17ce2ff426a830507e1004e5c68013178604345de400b8d021c62003cb37012d00166018009000600cc06a86d9000e2f3c5c6801317aa1024002814306620efc5ad8bbf16e6410c11080c7001500160018bcf081200247a48ba7000a03c45e440078012000c1e086090bf2001c230811a800f024c01980d50286039c2fc801d02e21b64004913f20de3d2400280550c161aac2c685f906460a1400381f7047a113c34282e3043202ac1d184711291007636c80ad227e23fc00e40ad80060f0430485f908c20286004811a803b0074004858d0b1e164c073814305fa3dc47a48445000a02b40fb8219044e02844ca85c91325089e004858d08e214bc4dd42198aee30fa055c98d129a02aa0fbc58d132226c44cf84710155046e001858d2069035659b80930012258a04bc0030b1a39944c840938d52000c1e08587001218242fc87150a2e024c30486a90a2e050c7a48005029a0352049c46112e901561408002800f001c00183c118262e5c5ed8bab07ce089c14d4033a0c641aa009c00307823efa004c0930026002401986ab0b1a164c36d8a43012e0c7402a881503ed025e0098033007e072a049c0090066015c3dd801280ab004c00480331f11004e08d9077001300cc1838009012e0024019869d0026015436f401380120c1c01980030782182435485f9052a086422e8f8b09e2004c2c78591214a3e2c0a6826e80ab072c1a6803e80130c1c019821900aa0c44146800901260272004c0030782182435485f9166e117425083c309de004c176814d13da2c04570800908962dcc0c68b868623300c183421984320c1e355811b060e40ec14a4307823600cc00183c10c121aa42fc858f0b220c1c036805901ba03ac52e84a107ee13bc0e580130b4e165a183c0331f310a5601981ca823700cc30486a90a2e046c14a88ff009d00ce0198003078218242fc84610d52145c38a8974806700cc166c6090d52145c00183c10e2a15fc1834033806608661538996806701f400183c10c1200cc0718585102500ce14a88ff0c121aa428b8143000e13c42b58003006604d42c380e7072600140d784ab204a053476082cd230a0864257850d02ad0b361668bce860f0c6c4ba42fd84f60c42172c05f00b212ea155c0fb0d8d0a9e00d805b022107de7fd81f6852b000c1e09121227e0c6a147c75b0506204470c81f88237405408d413b8276212a145c677106d0a061ff8409185109fe2c786ed08763cda139c0f50d8d08466f983f6840b110c28f853713e904de1278eee807f00fc09b86ed0986371c6d7911124ae1824220827e83b71c4c38b804e82ff076c8ce413782fe1c5c0d3407f81ce01fa09ac137026905fe102803f1b5e110430482112222130c376817f0e32497c35e8646843b18242744211840a00fc0b0903704220874118c71507150876281819f1eb10846102803f1fd20e4c8ec820d8a0e161a102c205034d082e27a804b0a4d081638a921283cf118c8a4883d1f4d04ee0bb817b188504d609d84cf026a33720f2c2730462077a0ebca5106de299a0acc8ff02b102ce24780b2834f1b54728417f807e43fc1d5812b075a05fc8d9870f034d05fe1d58fa521fe04ac036806b1d3e1b6c0bf41a787563e9487f812b1ff605fc36d913d1f31056612786390eb6204430941499b1e137469840bf8d5a12f41f086cd0f6e1f540eb403f838a02dc01f870b017d00fe0e2803f010314c4525403f838a408c0e28531017e1af404081c5007e15245518a630d960ba41b781a7029243dc3898389153e389c788849310122a746d98f430be60d6a0a4c2ab038904fe2988a788103071428f81c502c2020201fc03f038a14c454340bf84ee06ba01fd0ff007d02de2988a9481233d141908a44810314c454b403f807e020410281c50e26024429b851f1569024624f917702c2087454a853d0e262ab2040c09101022a9428f81c4812302dc0e28205010200fc1058637086202440ac838902e10246048851f156502460489113101a1f1c3ba86370d7a14c45058379144a282c1e38065027e450c54d40b7838a081401f820d08621a5c2a586cb22a60842048c51f149d020601f81c5010215ac04887188103020401f8431040a083477181610d2e22141b581e514ca289c39b810a810300fc040820d01233b8c0b0838881030714102854b0d9600fc218820d02c21a5c108403f81021c4c0e28205010200fc04840a59046) (ReplayFast.packedGroup 6 0x250a153c2850d8d04fe4ac813f054d0b4e8eb924c854f1c5453f42a5811e27144e94173825645d2096c1ab01f60bdc0548173001204b403487228547462c79440558e36015212dc6370641094607b8e888033006417a420580320ec20e4c01905c5070600c8250835f00641514189803244a20bbc019103105d600c876082e700640e0416980320b720aac0190d05007600c801c824f0064310411d80320bea089c0190b49042600c83fc813f006430a4075803217b202fc0190bb5002600c800880bb0064257405b80320a9202cc0190b7d012e00c8adc8093006412d40478032144a022c0190a1900b600c850480570064015401b80ea006601680190df6044a00cc01b0032042438a802d808e206c024803f0095006602d805900be0744022817500be0b9431b805d00321af40239133062a213401686f880bf0f6c02ec0471062011400c881b00b6016402e803f0ad61b140074045823a011400c8585226501760e8913280970fbc428404582ea016402f84b9008e206c025804500ba43fc372820480bb05d438c40198032006e40d8049007d00660ba805d05ca011c00d801902ce3b044e7835f1dc60fa202ec11d0ad6049c0ba881b00b6016402e805f007e1b040aa846d06be027c25a90f707b606ba04fc01910360164025804524c2027c1f641558ad605d440d805900be05840078fe9098636ec25a412780b601648b3411d9062011e08e8047030e016c02c81c902ed0476023812702aa012c0c3805900320b4c04f82a70b0a05ca023c127009601140c3801b0032011c3728168808f006440d80590096061c093818905a6011c08e84f506da229c29d88d286db012c00c8187024e01640c482d310361594458853b11b10626093804b008e047427a8175079206242b2854d1219062646f855311d9049e0c3805b00b2006c00c8167024e071c0bbc81b054e012c023811d09ea011406380d502ee13440c441278096011c08e84f5073e049a0c4c8d31aba137468e411d830e0164025801903120db41d082d302390e8602d805f24be144208ec3a103120db47f4811d024f061c093411d8e2a206c1e6811d119614f445a411d80b6061c15380590096011468681c702390f3627c8045008e3c0a1d0c36d24be1c3c92d436d830e3b020c4c0191036016404f8187008a011c1e782a71039049e09388cf0ac623b20bac3eb103614dc29e87171531047640d801b0032061c0b3804b008a011c1d0836d079a06240ba811c82e7206c00d8019030e059c0228047053203540bc817306be3f8a1f8c18d196d0fbe40d853d10750fb6153850287d71c4c44d43e990a214bc41d43db8afe0c521cfc39f07b50f360228047087a0f341b643db85ee3a121ecc6332335044e38588a080930124023834d02250f3e02d8059038d0f2e3228f2480a301446bd85711a910bd636082f50375093631d824d03a50f26022804b02aa49741724371814a0dc44b543c58c9e46f21e1c76506650dc60528371014a250a1e0cc670302338a1dfc96d12c21a444a843b594ce1a4456042e38dd218ac17143b180120c8a001cf190006438a1d5c75d15e226bc2ae898a8747001c6e8437186e225421d0c3d919590e5601f8942870f0b0401f419d95f22bdc4eb8ad5146a1b240ce407793c601dc4fe400d801a34342698cd886fb25ac1b9c37112850dbe04b895706b70e544b64357800e1b7a18ac0471d9d0bae0438e72846f0c547f7823705d5018e2a9839706e2018c1aa87f9101236c20d8cf8503aa06c20c2c1e106ad05f60c2817d22b90a4608b8ae484a30944148414d829a1e1a1a4cff10906197490542d3a4c243d46ef420792c206f6291895c829b06f40a68ab6837b157c2ac8aae8127024c1ad4149837a081c0a4422984520b4c1a4435b955e158c549434b81c2384a03fd09b0b55000e001807e8517000c14541478006051a199c00307410976001825c827b000c09e430f80060c3a198c0031fcd0c8e00192588643000c8e942a180060a8218ec00307d90c6e0018800862f000c41a42038006080a188c00321590c1e0018446860b000c23342c180060b02043c003010d021600180848603000c8b842fd80060c5a171c0030c4504560018114859b000c86942b7800637a2152c0030b990a6e0018fb6852b000c3e1428d8006107a142c0031ef10a060018f7484df000c42a423d800637f211ac00309d903f600180fc844f000c7dc422180063ef210cc0031f75082e0018f9283ef000c22840f7800603da0f3c0031c09074e00186128377000c35741298252082a0aec65923d505362b28aa4828703ec7ea812c823f000c84a411d86be332a08dc0690259044e177833c821b009400a40f18ad606ba06ac44922bd031e0638cb50322063465540c79a82358a062c6050882172c2e040b5816a2832057c929072e254202bd0e900ad02b600190928157000c8ea40a9800636fa050c5670aca25fa04ec2b7075d025e1ca8950812715942b38a8880f70e5c5314077878a003202bc27f015d015624e81e680a70dc41ed405189f20f22019c04500f5009e32f8026802f197c00b401d85e219c2009c0490af500262658234800306040004005872e1dda001c00500061b6c59d40058006044c0258047001205344124003800600140194003802616140014005800600740dd8004803b)))) (q (q (ReplayFast.packedGroup 6 0x421c0c4407b807e03ac6778463067e0f5a012c03f00d601ec01281c701d633bc0258091007e421c0e5823106c212b4677871506620e3c02387f71dcd024601f802500d6071c0758cef009600fc0e587150589009603d803f039601ac118835f06c240e42569139038e03ac06e8cef009606d438786d30e2a0cc402d80ab067e0e3c0048515020a1fc43fb817f04263b9c87483fb004a08545678a37033a27843d98d9e804b1c5401f802501220b740c082a081230e6404987cd150901ee01f84ad00d6071c07580dd19de012c0e5913900f60cbc1968327012205ac01d90c11eb2080c36d870f0e2a0cc40b382d1014a10dc24181491dce29ec55782bf0f99024601f913900d633bc02581c70db236b4075807b064e0cb41979039007e12b40e5871719de1b6c38a8331001a0cfc13a8091216e052405a8c7f030233f2048cf5921ce421c4ba804708b501ee01f807b1b6e12b410180491edd01ee369803f03961c3c860803b19de40e436c84ad00d60a1409f8167012207d436d8715086e0f4c2d483e703ca2a8c03d87fa827f0a0c881849b007646fa08fca0107ce085459c40d982d64314041881e80ef440c00680e3049e476484787390346430c0e58cef084e161419f8077027e3c2c90940778c7601648bc922e801b0a0c7e9881102b2093c8e390cf001a01dc0b1816502c21bbc38c86db0da2141c2878517023e00743568ea280ef39347e9824f0e12003413c91a100ee05642bf87cd14f229f42918a8280ef093c0ac91c7219e003438c85070299003611a824f1fa60a0c1868369051e068c006834d027d0036147824f1fa60a0c11a830d06d2068c3e5870919de0cfc1ea86ef06620364408875b0436037424381b5219e056402c8daf1cde07542e191e3001a0b5403b82bf155d0b5654982bf93c2009410a80a0801b1f3453c819d001a08544b7428f849e036486791c702b20a362c38718846b093c8e380d9051e0a342c390cf04690a3e1418feb1de20a3c77a428d83460a32147c28f04761a82146c28d2186109a146c2831fa62044146813f80d604fa146c3251b5e0d94082833c850f47dc91040778ac2158c03b4279a19e093c8e3823582b21c6206cd0cf049e471c0ac80d90b0a1c6206cc0d9049e1c240ac8811046a461c16a423581b2433c12791c70e1205643ad8fd305061cf4186836907221c6411a832d06a217040ba87cb0a060bd211ac30d0e32093c1b4832f1eb225d206cc283049e3f4c14686ad06d20e743778fd3050608ec211824f238e178c38486cf051a0a1436c80d903d6109c02c8f2f024647cc08840d98dde3f4c141823b0846093c8e385e30e12433c14386cf051a1ab41b48391097a1b640ac875b064a0a3c13c83dd01b2009c19e8119046a0bb42818929127625b40b886cb0aca139472383c4851b08ec377828d07850a1e211858521a101660b2911100b100be76580c30fea01b4017417d82fa139a06ad15f057e32540c680d482530a1c693407793d201dc4ec40258ff624a200fc01f004a04a217dc2b320e90bd64b6896912ca259c4af815b0b610106020838885cb1b041378f1e816b02d455541bf837e140a171c4ad064100761c0801c82e70bbc0b9426186ee0dca102c161040905663778158849b093411741ab8356483a0f2c28304c1039607281e485bb322c626819718cd01ae035927485a7105c28842c3884216043c042b78836115483090788543341c671819719350a6e14d82a1031a0644633822719510a8621e822719150a6e6ac8d1918de065c1138cb685232a9c2b28ac0850f35f40cb8cc6849b258c01f82ef069a4692108c09b12d1073e2b38563135107368f982ba834b25743d08715034905ce3ce8f83039a05cc09283bb217d06a6265802a82e325cc4c6415f82ca00720adc95b07c2259a09fd08703f104ee0e78a0a826b10c4183412f8e2a2a6206bc0e31bcd003e007893a819f059402c409d8276066c57240418e2a033c222812f011e0104334884112c6469c22b86390dd210d416985172222132c0e083e3013a072c05786c705860e8c201409da22202740af809f023a06a2067c445011e04bc22b803f039601048d3816b086a145c7f4903709961d3c04bc6c715c901063348445011e04bc16e8041012e115c01f816a812f115c01f83af039618e43748f11056e05c435e82850d8e466c20184c50746025c3a7829080830b743348445011e115c31c86e9108205c402083af013b10d4888805f02b6070412686671d8609ec0f6846120f6100a020c6390cd21114047812f108210d44b182dd08ae1ba412582b7074e24a4150809d056a072c2a98041206e10d401d84450c72097c37485171fd21af426586c72336118420180cf050e13148728dd1023e035c0288135018e0a641158f90825f1c5405140ad8306139a04bc4352182130c10880ad09e5023e09f809712da0b8c38a8ac112da274c374829b0e2a072c35e82dd075e023c097851f05ca2ada04bc09705bb0e141bf4097827e1c54374829b012e0ebc152812f05ea24ec4b189291e420b741b5837e85eb072c35e86e902d60b9681b90c118b6026408e81bb0996059a04bc13f012e0b8e22b803e812f1ba414d893b012e1c5435e895105c6115c4a142e385c625846de90f712ba257c1b585f085c7258c28c895c85bb20246d989510fd2) (q (ReplayFast.packedGroup 6 0xa44a188491fd2009a014c70b0d7a00a438a81171fd20a3c026805108ae01940db804080a31c5408b80290d7a1c2c7f4828f009a1c4c03383ae805318dc38a8117000a00a4008877f039601445288a490aa23b8c1af8d5880b301646b040679dc60bbc16080110e2a1ba4187834d0996096c3e482b50806046c19e40658e2a072c01480111ab20b0402cc491086500a6389871500b21c2c00880291dc602cc25883910396019403382a300a20672033c71503960e44374896308661af41519037050a1b1c0bc40658e2a072c02c801100523b8c38580b309620b040288d611aa20dec38a81d712c5016601483911fd60162028c715000a1ef2014c39100221ba435e870b00ca0a9401481170a2e0a941c88011097a1ab4261911f00ce2a4c1c88093155e2b2402883e10c960322033c3910e2a0e5c3a7800514c229945228a690c9a0d62014c6110c0a110421f912d023a00a426581ba80cb019428a832280cb1af41c8836106020d8c38580110dd20c8c02d871301fe081410986670dee074a028c00514a90046385801080831c545538a6715820f9450740278e2a072c032845712be25b44a88937015e1b2c3808247101236cc90f835d06d60b9c02040119b7a001438a801102c2072c032894301022942008c71300ce017c0028395222236f421d8715002245dc90280b90cca47d41298415049e3e8c01340118e2a115c117805f0a2e1ab437482df0362068c1a687c103aa1d240438051002214c410840678876145c2658dbd000a1c5408b828f00ce0a941d786c702ce072c01d8c8b012e02246ac8457039205ec16f82111aed019e332843b0d2e145c2658dbd0e2a1ba40b3808f04b60224041862b21d2426c73084150f0a02440334097928640dc62d408f8a2e132c17140418e2a1ba402040658e2a1ba41c182f1008306240d74009800a0e0c13c40058e2a00144228715000a258c38989690e1625b476b80411b7a257c889880d0eea190c35e863721ee00241b580f3026a24dc49d8211078e09140c289648083001476b826523d21c54389800512d209944ad870b109225b44b186bd0d96444c406880b0f8e1edc00480f3126e18744ae83cb23e2138410885c507ba3b840ad40098d7a43dc002870b0e2625a417f8040800b1c547688009000a0bfc3858715007e045c14786bd009b1c5401f81cb0dd240dc142809680130bfc35e8005007e130c374803b050a01d2002c2ff000a1af438580ab0e2a00fc08b828f0d7a03cc81b8008802304ec54f40098e2a072c572818f227e374411640058e2a1c4c35e870b157a001400483790485002638a81a70e161c543898abd000a1af40558009025e1c2c38a8ac115760bfc01f8117051e397c40687d70eea1f4c5538713157a001432186bd0dd2041c1028115145600440798a0f04660b7c122818519f9004638a8abb1572400c1e392170b32283c0478a8c80131c2c38a8713157a0014560864305fe00fc08b86bd0dd200441478aa70d961bf4406880b0eea04bc25f804d05ce06ec0048a2b00ca2ae41e3824280cb1c543898abd0d7a173c70d81e100ca090e0798a0e809b1e0c38a8ac10dc648f40f082431572173c70d40118e161c543898abd000a1af405540058e2a2b0432182ff007e045c0eb828314ce2ac41749009000a01343648aa70ace2aec0088a8c851f0a442a68553155d0a0e38a83b484fb069453c4279872a045a132c1a512b1093e3748637221508d608083008463002418f8516830b18741b587750f8e06141324099886a18ec04c8d2882031ab417c810100e9086e13d912080a718640294219884a108c2c3420385e21ae20f4c50312520b7c10880d0838f07dc1c941b58db6161a0cec37b1ac1062636d82ea82b30bcc0f4412b888200aa091c54b2455003e51981591c8628b4007854b0a9e048a007ce43145a05640078117240e1594091ca230246289a007ca2b02b204ac513855714520584007412b9c8628b40ac812b0246288c2ad8f59145105667218a2d24321c043828a2f0d96288c4028a2682a319cc33c81d2829b072c0d740bd810602f427a41438d822f5a09fc14f035d049e1c3822e823f0024054402582a2009208bc9c9022e273c2988928822f1c5408b41039fd2040a00bc0172415045e4e4922713a1040e21d86ed0c663bac72b82e1093a117c888807d02060f4410c81271bea094c82f40dd8d0a101a05acf4f0675024672e83ae80f7040c775401f807e072c387801e80d734140c08c88803f00fc0e58715022e00fc89c8025038e33bc035804b00f603ac06e81cb0b061c5c19f801f02de25d41e9809107ee36f41fc4091807e050c2418439012208c405283e7029229e45938afb13ca159c3e640918d7e00fc19f82f7019e3ccc19e840f041e126413a83e7023e29e409d8346803f00fc0e38cef00d6012c03d8975007e44e401281c719de01ac025807b016a072c06e80eb0b061c5c048833f07aa12b409f86a1230e145c00f810507ea09f419d87e5093209d41f38149042a2c9200fc01f1faa03141fb413f8d9e1e8c142813f098610ac03a413f820a0fd48808f3d019e01d41d786ad067502d601f81cb0e2e160c30289751b5e432428b86ad230e0cf42dc87a2812300fc19f8483012219741fc8dbd12e902467f8897480f703ac01f807b095a1afc31982852336) (ReplayFast.packedGroup 6 0xfc04f81d50682067c2c3804b80ba12cc1f3827c804f08e40b3803b0d8e1fc404481f503f21e3c31a875b0686009c0da817500ba43c2023c6ad03b201d2020c0050e1e08e400d83710dda1b4c36d86d900823b7c0fa8fef06620c04023404180361bb436982850db61b640208515021207641984041800a1c3c1b88daf0a2e0104192900b008f359401d803f21fe09344af848903ba067c0a440418a2e1ab46d79111038208e437681ed0f1e017c24287070fe100d61f3895c8037001400d8239002a1b4c36d81610f960d446d6912b015202ac027871909921454197832d008200941a182bb19de1044494893b12da00d424180a1008d01062c3817500ba43c40608393001a07a200dc6d305ee02a4027816509961324196802b02d2077a00ac6db002a371c00d83510e2e1c3407c81ae802b0014020801b002a1c5c38686d30db63d7402589cf009e0dc40f14041800a006c38b870d0da61b6c0c3804b009e0dc438687170cee19f40c38f5d0dda019c020832b023a01b421f808480db061c7ae84e680831b4c36d8040809f02a46db84c902d1012e7ae832700830c040d7401b800a1b6c369870d0e2e005436c847500820dc400d803f1b8e258c0f1895f12c606840d184191ce2048c49d836f1b05006e36d86d30e1a1c5c00a86d900821bb41428e8903961b1c23b85030035010605581610299006e002896304ea078a00ac005002a1a1438686ed0da61b6c36c834f008a039c07084a900360c046e38fd5098602ac194832706e23adc15c8e03054a168c09981e48037005402280eb0e2e1c3436d81ae802b1c5c38686db082a3f5436d806d00e207440d740118142073c4c5400b869a002c0f5801b1e3e0e04135808d061e0044020870d00290106187834d0d823f140f380410dbe054403c912e802b00141d7829500f2013a008c00b002a0bbc0908eaf074e004200ac00b069a006c78f827104f609ac1c081eb0dba18bc36080150dbe0554002834d0d821b7c386814300fa177c1a686c1061e054403c823f009501e61de84cb0255012e1de84cd1b0a079c7ad8418802b002c1a6801b1e3e09c40f581f10c5e0bbc360851104d2034c00a86030cb2010410b87c0802b0cec19e80150c520ad4069401b80160c6438681f10c5e1b0404382810036183c03682db1ba20a2402581ae80370bbc1a68f8b067a002c18c81eb03e218bc360828102aa006c301860f0dbe01e406982230561021e0a5813e80170014043834d0d821b7c33985e10ba21c3400582ef059e18bc7c5833d06ce4724046830f047a03dc0e98069043a44ba043c34d05de0b3c0a782d30446021c0888f8b0219021e1a682ef059e053c04386030c5e034c288401185de0d3419e86dd0c5e1b040f880310c52125432982230dbe01e478f826b1fe602340088316811b001403ec6ed009d01e620b8fc0807b0014133403185f245f2000cbad030e00040478094800334e45d6818719c6000414d8d19067e06442b88ca9012200c41a584a3093a1eac1e98d32806306040468d39175a161c38780310f56347c699403188c63e547d48079202e1004319919b0755000667181870396000401e81870396338c00080971a6a0f040c180e300fa34ac6f38de30061025e0c39286807b061c0e58d390e1e160c01e8d3709a2266c2b280b51319025686180051a72061c68c8f7320ee06442b88069195202443878e130b0e25b405e849d0aca05c2047d0c3011d00c66908031025100068618ce3067e15ac5d680d90822431418882550cca119463385851a6a00046998cef080102465d6818712c6072c047c29b02f6346201ecd391952064468c81870b0a160c69a8d3701ae32a469c82dd089a15cc3d8872f09fe02546958313078100c66548d39032234640c381cb044a00c465480cd1a7211ac0c88d19007a15ac2c18d37028210343da8445089a476416e408185d21b8440588090fda1c742f340678cee19f4166406585ee0e6c19d4059800a484a028c1a512dd01361af800c808f001414b807704e9010607e913a8073001438c402982de38fa013c2a9041e004602381d2800b1c540028ed080130bcc12e4005801200147f48264800b0024002895e801301440028041016d0016389800512d21c4c00280510a622a7a002c6bd009a43dc02c802900a2152c36587dd101a1f1c013818700220014004839514c2115c502861d07960b2c164803914c50136028805904ca14d40268a5e80b3016413282af00a1016602c806700ca004422b8a0880cf019435e90f706a600a4028854b0d961f7440587b7101a1dec013801104be0e241a682ef150e0e9408c8fc5067a0e441d381ff0f9e288a032c06500a2016422b89370a62282a032c05109261af487b83530052152c36587dd101a1f1c4058027030e1ba412f861d07120f2c78b822b05960b1c01c8a2502e60e9c18780bf153900e6249854b0d961f74407871f10161edc27d83a509c215f429883df026200e202cc005072a009a028c0270e2a0142014c7150052009c028c12712c500a6014870b12d901360b0802680830e1c01340298e160dd2013c041004e045c01487150396013400880270e2612c4059870b022e1ba402c84c3061d01360138041000a291c29a826480831c540138a990e2a29fc29d8962805306dc132402780221c543858117000a))) (q (ReplayFast.packedGroup 6 0x102029c2c302a63ed41a4401fa2ba0a640c6819118890006000801e807f00fc132400d801a01b414b400180a6000200fc01f0879012e02580d5015a250a03dc391037e374c04b40778302060c0028c88808302d403b403386be1bbc113803280030104000406b865e3e2c2134039810a0022013c7c900ba03d4360826f0fe5007e0c58194800702740408003207200e40b5802700fa007c0a2806b23b201ec363406b80d6045c05e819719c2060463240bd99320604625409d804e00e42568003022e01f404e82ab044e139a04ec0270386000a017c337005e0eba023c4ad0d3e011a04ac16b241211cc863408b98b62b940318199032606ac0d64063813a316a029c0410326066c64f403f828a007a001c003007e1c3c02989510072045c0278261077d014e01f800900723d646d7808b1bc100fe02789430072045c4a8896300c625b44a189510072045c1a283a9127500e601f8951072a013c01c83ad127609247e38053012900e602c803f0012441401c800281730b04004402fa3ce00ba05bc6690399000e001802e816b19a48ab40b38cd20392057c13d005d02ae3349130815319a47ff40a78cd2036a052c6690f4d028e3348f30807319a401c40a18e2e00ba04cc675005d025632a802e812319a4333408f894a00ba00dc6690035023606180a68047008c04c408183420362020c199008101e61c0815e80e71bb4142406182c208c202ac0ed01b901160228338805f00bc54f405182060152017d233005d012e2738ca506060352019c21f0019001610a8005006614ec02540438476096201ec25304ae006201bc56b007e0b040e240098012257a005c00b00f22a6429e807900a1002601b8951009e25b401e893b0012125c49b400992a200dc01e893b06b609244b686cb009e135c004854b0d4e15844b1895b12ba1acc25f900f101202046d989430a72256488891dd00c1002601e893b12a200dc4b686cb0e5620246d9835b0016002434a88068013013c047804312c200f449d8951006e25b4365810b2222013c1b586f1007a24ec4a8804f006e25b4365872b101236cc077894310161b9c4ae84bf0fda0b9c376800905fa00640f9809880c318ec376849d226e002400c4043837a013a01ec04f040e1bb401b896d0d96013c00189690086199421d895d007a082c8fd403d809e2574359896d007a3f3c05781250141010e4b4803712da013c4a8895b04ca389c404871d1b42250c02189371ea62572021ce27101a1f5c788896702da485c8ac8964806f1c3c005c9631052013a003c70f12d9000e4a887170e1a258c001803d00b6001c49d800b06b61fa47338803012a013a003c00300b600f438b89630e1a25444f7804f000e250c021803712861ad44b1893712da259c123862700c61924364868912523f6c1c882371091010e35a8951007a06e429780611271002e4a180079e520b64794834d0b460244052872c8007013c38b89630e1a2544001808d00160b0480e40038e2e1c34001802700161c5c4b18027069a001c0a186c106ae1744116834d05de1b040e591731d0618a43a480730441000e02187170e1a2544001867f0dae02a44b18943014624ec88381cb03c5000e021862f0e2e258c38689510152250c0ed86ed014624ec32c82d70496000a051c35b014502a600580a585823b42051d0590c3e14bc4c9404384be1c343348951006e1b740f0894305d21ad40218eb713de07fc49d824906b647bc184905906aa1e442f287790f060a7414f830b019604e411440438dba009c2ec85a30086057415b90fa80871c5c4b1870d0a5e010c05140a1887636f488891f480531afc014409786be05f204acdb90a5e24e2048c6bf0bb21b7a005c00b007101060cb83f080331bb40d48018802b0d3402081610029001600282be811f0014143408d800a0df2043c0050365021600280f080fb00140524079800a09da036c00504e9019e00287e280bf0014136405d800a126202dc005071901460028abe809f00144b5404b800a2cf2019c00515f100be0028aca804b001456a401b800a18f200ac041002a0d7c00286ed00820054369831d0986051c1b1836100b6444418986db0a2a0a141c7811706a20d3c08f80ff0426075400d80250e1e072c06380d509a203a2012c00503aa0d8c189838f0db600bc0128de706860aec071896d1276198c0bf90e9014e0142017c0c701aa13440178717027a08b454c402f800a1c642c3805d0726207413e401b800a1044019802f0fea006c1464041800a0e2c00a4027800a0e2a00dc28b2391005600286ed0da61b6c36c801b06e2009c00a825100960094888870f1f2e42cc1f3804104f9012e00291110da61bb412880150e1e009c00d83710db61b640ee8a9907ce42cc2098fd5049a1b6c0a38149154d011e1538502808310d43878f990396398c52e4015800a009c00d83710dda1b4c36d86d904a20054012823512be04140a483b31fe600d200ac0050dda1b4c14280150e32006c12883710db6161c0208047007e20ca023c0050e321b6c1a8834f0095010637681010661009e002801500821c6437686d3050a006c36d804706620c0428a82390dda0d44013832f009e00ec36383af03ea07e43cc82ad0eb5013e002911106e200fc0d1895f0b0e05240ba89a6804f001428a9111021e08e41b886ed004e) (q (ReplayFast.packedGroup 5 0x1f242658eeb0436009a004c00f20ee001c888800902ca00540bb804a8013061c004801b0019003e0038001030e02842c38011001d006e056827301a9003e88886ed002a003c067801b0816056405580d1227e139c00f817d04c624da00dd0370095003e00081870012003c0be4011a222001c00986ed06be017402f8101075e00548c4830f0496440410c833d0a2a082415a878f0401003e004800304e6011c172400d830e00ec004881d060a03d403a4007803a001c19a832f05da004c07d907d1e56161c038806906964444387800d0736000c0b38e73059e00f402f805503e600bc01190d6801b41f43878f2b2222004c2c3834b091a001c19b806901f60cd419783910dda003410e839316621b1c09b829303ee145c0578079019e096431f80910d3e02cc36f816f03c21714008800f009e259415e81fc8023024c08b400f80ce19b43f08da9001e1c0c0438296801b41f43878587075e0d2c19b8f2b07220bb408b835f037e11ec0358011001a24ea003c2ed022e004c376870f01f641f4795858700d20d2c888801b00c205a40678db70042018c0034021838e2cc413d80991d860242003c117000e24ec046895a8037045c00486c70115005e01b81610172000a009c0170d82006c83b850f087636bc376801d1e560c3c177834d1f8a1d24794807309920cf4018835f00b615fc1a4846900260acc10b401d82c200e200bc01d0036143c21d80531b5e000c0b08f2b022e059483b86ed22220d2400a80a1044e005c05880df09c60e4402e8033037e01b404d83b6803b000c0b080510036023c25380a48037014c2c38dbb002a1ab48c3802d00363dcc1208174803700b40298dbb002a461c356870f0b0e12741c9843b218e129c88880a1248e36bc376801d013e033c015809500120224010816f0cba006c24580a7067a0bb4281831b0e91008685280a92136373c01483af0089007621d8daf003a00e401d401d804201bc01680531b7600548c386ad0876161c863849d094e44440508daf0092058400e801b02de07bc08990a50406096484d82fb0675006e00d827f015100b60298dbb002a461c356869f0b0e127425983930876431c88880a1248e36bc00190370092033c0b08117005a055c030812d0146010c0ea833900ba013403d806d0069010e76190a500fe02a2016c4a702ea07ec021401788fe00b400b80ba80a7014c00182c1001200dc03e405382c2015c283911100a5015e0b1843b0b0a00548888dbb1b7a4324024918700ae0194208407d820a430c3608f590e1e1bb41878fc51e52161403984c906be017c904805323120ebc12580568083000c799806500ba) (ReplayFast.packedGroup 3 0x2c02c80a1002e0004861870f000a000c00381050dda00541878f290fe637fc080833d0a2a016c18d82b5075d0016000801719de002400980b7001a1c3c0038105002a44441fa83d3000a0d7c7994005a18647648628005042a01dc3e68d0d0049002600b8163000233bc00381050011003600b8163000233bc003810504ca00262c28009002a2d3c03c8040800f00041608fe9007e3d62000c6ed00020b04261800305ee058c6d7820d087210fc1dc83330189000600b80010106001c01d90c10032000a004ceeb07b21cfc2314007802e004c0008061018500063878017022e003c0038001030e1bb4004835f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23425 : (runProg 6 (evenMask 217) (s23425,get4 s23425 0) p23425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z5084,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),Z6486,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,(R (R Z5594 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z2024 u111 111),Z6821,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4652,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1299,Z5718,Z1299,Z1299⟩,⟨(R Z2267 u60 60),Z7129,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u46 Z670 46),(R Z4851 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1531,Z6078,Z1531,Z1531⟩,⟨Z2498,Z7733,Z2498,Z2498⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4013 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z5235 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z6610,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z279 u78 78),(R (R Z4468 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1157,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1157,Z1157⟩,⟨Z2060,Z6904,Z2060,Z2060⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z525 91),Z4732,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1338,(R Z5756 u106 106),Z1338,Z1338⟩,⟨(R u46 Z2353 46),Z7206,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3341⟩,⟨⟨(R u77 Z733 77),(R Z4870 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1593,Z6150,Z1593,Z1593⟩,⟨Z2605,(R Z7824 u111 111),Z2605,Z2605⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4092,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5294,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z6702 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2807 53)⟩,⟨⟨Z332,Z4528,Z332,Z332⟩,⟨Z1180,(R (R Z5637 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z6965,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u4 Z566 4),(R Z4780 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5794,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2402,(R Z7284 u111 111),Z2402,Z2402⟩,Z3417⟩,⟨⟨(R Z784 u32 32),Z4926,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1712,Z6302,Z1712,Z1712⟩,(R Z2661 u123 123),Z3739⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4186,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z5510 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z6746,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),Z4598,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1232 u96 96),Z5673,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2210,Z7043,Z2210,Z2210⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u77 Z641 77),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u77 Z1479 77),Z5982,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2418,(R Z7476 u111 111),Z2418,Z2418⟩,Z3491⟩,⟨⟨Z864,Z5010,Z864,Z864⟩,⟨Z1782,Z6377,Z1782,Z1782⟩,(R u124 Z2710 124),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),(R (R Z5116 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z6510,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4440 u32 32) u96 96),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1126,(R (R Z5599 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2028 u111 111),(R Z6845 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2914 57)⟩,⟨⟨Z461,Z4668,Z461,Z461⟩,⟨Z1310,Z5723,Z1310,Z1310⟩,⟨(R u124 Z2276 124),Z7146,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z710,(R Z4855 u78 78),Z710,Z710⟩,⟨(R (R Z1547 u78 78) u96 96),Z6094,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z5239 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6634,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2780 117)⟩,⟨⟨Z302,Z4482,Z302,Z302⟩,⟨Z1162,(R (R Z5620 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2066,Z6908,Z2066,Z2066⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1369 91),(R Z5761 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u46 Z2357 46),(R Z7245 u111 111),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3355⟩,⟨⟨Z739,(R Z4875 u78 78),Z739,Z739⟩,⟨(R u91 Z1597 91),Z6186,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2610,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4102,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5341 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1935 46),Z6719,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z339 4),Z4546,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,(R (R Z5646 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R Z6989 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z581 68),(R Z4793 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5805,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2406,Z7429,Z2406,Z2406⟩,Z3424⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1735,Z6322,Z1735,Z1735⟩,Z2670,Z3762⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4262 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z5516 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1984,(R Z6761 u111 111),Z1984,Z1984⟩,Z2859⟩,⟨⟨(R u68 Z377 68),Z4614,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5685,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z7070,Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨Z2423,Z7504,Z2423,Z2423⟩,Z3500⟩,⟨⟨Z892,(R Z5020 u106 106),Z892,Z892⟩,⟨Z1796,Z6394,Z1796,Z1796⟩,(R u53 Z2725 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R (R Z5121 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1838 4),Z6546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2751 117)⟩,⟨⟨Z248,(R (R Z4448 u32 32) u96 96),Z248,Z248⟩,⟨Z1130,(R (R Z5606 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2033,Z6861,Z2033,Z2033⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4676,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1325,Z5731,Z1325,Z1325⟩,⟨(R Z2290 u106 106),(R Z7160 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3298 128)⟩,⟨⟨Z714,(R (R Z4861 u78 78) u106 106),Z714,Z714⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7784 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4072 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z6656,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2784 117)⟩,⟨⟨Z317,Z4512,Z317,Z317⟩,⟨Z1166,(R (R Z5625 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2077,Z6934,Z2077,Z2077⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z551 4),(R Z4744 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1375 91),(R Z5772 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 Z2361 46),(R Z7254 u111 111),(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3375⟩,⟨⟨Z748,(R Z4883 u78 78),Z748,Z748⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,Z3690⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4116,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,(R Z6728 u111 111),Z1954,Z1954⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),Z5656,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u46 Z2149 46),Z7010,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5822,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2410,Z7447,Z2410,Z2410⟩,Z3462⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4989 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1750,(R Z6338 u111 111),Z1750,Z1750⟩,(R u124 Z2697 124),Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4370 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1113,Z5551,Z1113,Z1113⟩,⟨Z2000,Z6785,Z2000,Z2000⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4624,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5691,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z7076,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u77 Z651 77),(R (R Z4839 u78 78) u106 106),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1507,Z6034,Z1507,Z1507⟩,⟨(R u46 Z2458 46),(R Z7594 u111 111),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3527⟩,⟨⟨Z901,Z5028,Z901,Z901⟩,⟨Z1805,Z6426,Z1805,Z1805⟩,(R u53 Z2732 53),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5185,Z970,Z970⟩,⟨(R u68 Z1854 68),Z6580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2755 53)⟩,⟨⟨Z264,(R (R Z4463 u32 32) u96 96),Z264,Z264⟩,⟨Z1137,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1137,Z1137⟩,⟨Z2055,Z6891,Z2055,Z2055⟩,(R u57 Z2929 57)⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨Z1331,Z5746,Z1331,Z1331⟩,⟨(R u46 Z2349 46),Z7193,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z724,(R (R Z4866 u78 78) u106 106),Z724,Z724⟩,⟨Z1573,Z6138,Z1573,Z1573⟩,⟨Z2581,Z7801,Z2581,Z2581⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4082 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5267,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z6668,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117)⟩,⟨⟨Z327,Z4520,Z327,Z327⟩,⟨Z1176,(R (R Z5632 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2081,Z6940,Z2081,Z2081⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4758 u78 78) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5784 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u46 Z2365 46),(R Z7262 u111 111),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3385⟩,⟨⟨(R Z779 u32 32),(R Z4888 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1698 65),(R Z6222 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4138 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z5376 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),Z6738,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z353 4),(R Z4588 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,(R Z5663 u106 106),Z1221,Z1221⟩,⟨Z2194,(R Z7028 u111 111),Z2194,Z2194⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u77 Z637 77),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1471 u13 13),Z5962,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2414,(R Z7458 u111 111),Z2414,Z2414⟩,Z3471⟩,⟨⟨(R u65 Z845 65),Z5001,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),Z6358,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u124 Z2703 124),Z3794⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4422 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1118,Z1118⟩,⟨Z2010,Z6794,Z2010,Z2010⟩,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z422 65),Z4642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5707,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,Z7084,Z2242,Z2242⟩,(R Z3209 u110 110)⟩,⟨⟨Z666,(R Z4844 u78 78),Z666,Z666⟩,⟨Z1517,Z6054,Z1517,Z1517⟩,⟨(R u46 Z2469 46),Z7661,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3538⟩,⟨⟨Z914,Z5040,Z914,Z914⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,(R u117 Z2738 117),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u27 27),Z5086,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6494,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4434 u32 32) u96 96),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1123,(R (R Z5596 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2025 u111 111),Z6823,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2904⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4654,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1300,Z5719,Z1300,Z1300⟩,⟨(R Z2268 u60 60),Z7132,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u46 Z671 46),(R Z4852 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1533,Z6080,Z1533,Z1533⟩,⟨(R u128 Z2499 128),(R Z7738 u111 111),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4014 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z5236 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R Z6618 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z280 u78 78),Z4470,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1158,Z1158⟩,⟨Z2061,Z6905,Z2061,Z2061⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z529 91),(R Z4733 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1339,(R Z5757 u106 106),Z1339,Z1339⟩,⟨(R u46 Z2354 46),Z7228,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3351⟩,⟨⟨(R u77 Z734 77),(R Z4871 u78 78),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1594,(R Z6158 u111 111),Z1594,Z1594⟩,⟨Z2607,(R Z7834 u111 111),Z2607,Z2607⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4094,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨Z1919,Z6713,Z1919,Z1919⟩,(R u53 Z2808 53)⟩,⟨⟨Z333,Z4530,Z333,Z333⟩,⟨Z1181,(R (R Z5641 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2121 121),(R Z6968 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨Z2403,(R Z7290 u111 111),Z2403,Z2403⟩,Z3418⟩,⟨⟨Z791,(R (R Z4939 u32 32) u96 96),Z791,Z791⟩,⟨Z1726,Z6306,Z1726,Z1726⟩,(R Z2665 u123 123),Z3741⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4202 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1090,Z1090⟩,⟨(R Z1976 u110 110),Z6749,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z371 68),Z4602,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),Z5675,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2212,Z7044,Z2212,Z2212⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u77 Z644 77),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u77 Z1481 77),Z5998,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2419,(R Z7480 u111 111),Z2419,Z2419⟩,Z3493⟩,⟨⟨Z882,Z5011,Z882,Z882⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,Z2715,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z950,(R (R (R Z5117 u32 32) u96 96) u106 106),Z950,Z950⟩,⟨(R u4 Z1834 4),Z6514,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4442 u32 32) u96 96),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1127,(R (R Z5600 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2029 u111 111),(R Z6853 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2917 57)⟩,⟨⟨Z462,Z4670,Z462,Z462⟩,⟨Z1313,Z5724,Z1313,Z1313⟩,⟨(R u124 Z2278 124),Z7152,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z711,(R Z4858 u78 78),Z711,Z711⟩,⟨(R (R Z1549 u78 78) u96 96),Z6102,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7751 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z5240 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z6642 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2781 117)⟩,⟨⟨Z303,Z4486,Z303,Z303⟩,⟨Z1163,(R (R Z5621 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2067,Z6912,Z2067,Z2067⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z538 91),(R Z4740 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1370 91),(R Z5762 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2358 46),Z7248,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3357⟩,⟨⟨(R u77 Z742 77),(R Z4876 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u91 Z1598 91),Z6194,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2611,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4106,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z6721,Z1937,Z1937⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z340 4),Z4548,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1198,(R (R Z5648 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z6998 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z583 68),(R Z4794 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5806,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2407,(R Z7431 u111 111),Z2407,Z2407⟩,Z3425⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4982 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1736,Z6326,Z1736,Z1736⟩,(R Z2690 u60 60),Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4266,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R (R Z5519 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1986,Z6781,Z1986,Z1986⟩,Z2878⟩,⟨⟨(R u68 Z378 68),Z4618,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),Z5687,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,Z7071,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1500,(R Z6018 u111 111),Z1500,Z1500⟩,⟨Z2454,Z7522,Z2454,Z2454⟩,Z3501⟩,⟨⟨Z895,Z5021,Z895,Z895⟩,⟨Z1797,Z6418,Z1797,Z1797⟩,(R u53 Z2726 53),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3987 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z5125 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),Z6562,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2752 117)⟩,⟨⟨Z249,(R (R Z4450 u32 32) u96 96),Z249,Z249⟩,⟨Z1132,(R (R Z5607 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2038,(R Z6871 u111 111),Z2038,Z2038⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z490 u106 106),Z4688,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1326,Z5732,Z1326,Z1326⟩,⟨(R Z2321 u13 13),Z7190,(R Z2321 u13 13),(R Z2321 u13 13)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z715,(R (R Z4862 u78 78) u106 106),Z715,Z715⟩,⟨Z1567,Z6122,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7788 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4074,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6662 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2785 117)⟩,⟨⟨Z321,(R Z4514 u106 106),Z321,Z321⟩,⟨Z1172,(R (R Z5628 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2078,Z6935,Z2078,Z2078⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z554 4),(R Z4749 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1378 91),(R Z5777 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2362 46),Z7257,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3378⟩,⟨⟨(R Z756 u111 111),(R Z4884 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3691⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4118,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z347 4),(R Z4556 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),Z5657,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,(R Z7013 u111 111),Z2151,Z2151⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z4816 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨Z2411,Z7448,Z2411,Z2411⟩,Z3465⟩,⟨⟨(R u1 Z814 1),(R (R Z4990 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),(R Z6340 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2698,Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4372 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,Z5552,Z1114,Z1114⟩,⟨Z2004,Z6787,Z2004,Z2004⟩,(R u128 Z2890 128)⟩,⟨⟨(R u65 Z415 65),Z4626,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5692,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u123 123),Z7077,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3180 u64 64)⟩,⟨⟨Z663,(R Z4840 u78 78),Z663,Z663⟩,⟨Z1508,Z6042,Z1508,Z1508⟩,⟨Z2459,Z7643,Z2459,Z2459⟩,Z3530⟩,⟨⟨Z908,Z5029,Z908,Z908⟩,⟨Z1808,Z6430,Z1808,Z1808⟩,(R u53 Z2735 53),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z5188,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),Z6602,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2756 53)⟩,⟨⟨Z270,(R (R Z4464 u32 32) u96 96),Z270,Z270⟩,⟨Z1146,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨Z2056,Z6892,Z2056,Z2056⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z514 u27 27),Z4706,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1335,(R Z5753 u106 106),Z1335,Z1335⟩,⟨(R u46 Z2350 46),Z7197,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3317⟩,⟨⟨Z725,(R (R Z4867 u78 78) u106 106),Z725,Z725⟩,⟨(R u91 Z1590 91),Z6142,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z7805 u111 111),Z2582,Z2582⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4084 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5277,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),(R Z6678 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2789 117)⟩,⟨⟨Z328,Z4522,Z328,Z328⟩,⟨Z1177,(R (R Z5633 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2082,Z6941,Z2082,Z2082⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5785 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u46 Z2366 46),Z7270,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3386⟩,⟨⟨Z780,(R Z4892 u78 78),Z780,Z780⟩,⟨(R u65 Z1700 65),Z6226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4142,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z5380 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),Z6739,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),Z4590,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,(R Z5664 u106 106),Z1224,Z1224⟩,⟨Z2196,(R Z7034 u111 111),Z2196,Z2196⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u77 Z638 77),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1472 u13 13),Z5970,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2415,Z7462,Z2415,Z2415⟩,Z3472⟩,⟨⟨(R u65 Z849 65),Z5003,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z6362,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u124 Z2706 124),Z3801⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4426 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,(R (R Z5589 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2013,Z6800,Z2013,Z2013⟩,(R u128 Z2899 128)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4646,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5708 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2243,Z7093,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R u46 Z667 46),(R Z4845 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1518,Z6070,Z1518,Z1518⟩,⟨Z2472,(R Z7679 u111 111),Z2472,Z2472⟩,Z3540⟩,⟨⟨Z915,Z5041,Z915,Z915⟩,⟨Z1817,Z6472,Z1817,Z1817⟩,(R u117 Z2739 117),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z945 91),(R (R Z5102 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1828 4),Z6502,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4436 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R (R Z5597 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2026,(R Z6836 u111 111),Z2026,Z2026⟩,(R u128 Z2905 128)⟩,⟨⟨Z440,Z4656,Z440,Z440⟩,⟨Z1302,Z5720,Z1302,Z1302⟩,⟨Z2273,(R Z7134 u111 111),Z2273,Z2273⟩,Z3237⟩,⟨⟨(R u46 Z672 46),(R Z4853 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1535,Z6082,Z1535,Z1535⟩,⟨(R u128 Z2500 128),Z7739,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z6622,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2761 53)⟩,⟨⟨Z281,Z4478,Z281,Z281⟩,⟨Z1160,(R (R Z5617 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2064,Z6906,Z2064,Z2064⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z531 91),(R Z4735 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1340,(R Z5759 u106 106),Z1340,Z1340⟩,⟨(R u46 Z2355 46),(R Z7235 u111 111),(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3352⟩,⟨⟨Z736,(R Z4872 u78 78),Z736,Z736⟩,⟨Z1595,Z6162,Z1595,Z1595⟩,Z2608,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4096,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,(R u53 Z2809 53)⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨Z1182,(R (R Z5642 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z6979 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4789 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5801,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2404,Z7405,Z2404,Z2404⟩,Z3420⟩,⟨⟨Z793,(R (R Z4966 u32 32) u96 96),Z793,Z793⟩,⟨Z1729,Z6310,Z1729,Z1729⟩,Z2666,Z3754⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4204 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5512 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1977,Z6754,Z1977,Z1977⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z372 68),Z4606,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5678,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2215,Z7048,Z2215,Z2215⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u77 Z645 77),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1485 77),Z6002,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2420,(R Z7486 u111 111),Z2420,Z2420⟩,Z3495⟩,⟨⟨Z885,(R Z5012 u106 106),Z885,Z885⟩,⟨Z1788,Z6380,Z1788,Z1788⟩,(R u53 Z2721 53),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),(R (R Z5118 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),Z6526,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2749 117)⟩,⟨⟨Z228,(R (R Z4444 u32 32) u96 96),Z228,Z228⟩,⟨Z1128,(R (R Z5601 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2030,Z6856,Z2030,Z2030⟩,(R u57 Z2918 57)⟩,⟨⟨Z466,Z4672,Z466,Z466⟩,⟨Z1316,Z5725,Z1316,Z1316⟩,⟨(R u124 Z2285 124),(R Z7155 u111 111),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z712,(R (R Z4859 u78 78) u106 106),Z712,Z712⟩,⟨(R (R Z1550 u78 78) u96 96),Z6110,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7754,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4066,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5242 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z6646,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2782 117)⟩,⟨⟨Z306,Z4490,Z306,Z306⟩,⟨Z1164,(R (R Z5623 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2070,(R Z6914 u111 111),Z2070,Z2070⟩,(R u121 Z2944 121)⟩,⟨⟨Z541,(R (R Z4741 u78 78) u106 106),Z541,Z541⟩,⟨(R u91 Z1372 91),(R Z5766 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u46 Z2359 46),Z7250,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3359⟩,⟨⟨(R u77 Z743 77),(R Z4881 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1599,Z6200,Z1599,Z1599⟩,Z2613,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4108,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1939 46),Z6722,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z341 4),Z4550,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),(R Z7006 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z586 68),(R Z4795 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5809,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2408,Z7438,Z2408,Z2408⟩,Z3427⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4983 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1738,Z6328,Z1738,Z1738⟩,Z2693,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4278,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z5520 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1995,Z6783,Z1995,Z1995⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4620,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),Z5688,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z7072,Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1505,Z6022,Z1505,Z1505⟩,⟨(R u46 Z2455 46),Z7540,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3503⟩,⟨⟨Z897,Z5022,Z897,Z897⟩,⟨Z1802,Z6422,Z1802,Z1802⟩,(R u53 Z2728 53),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z5126 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1851 68),Z6570,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2753⟩,⟨⟨Z250,(R (R Z4454 u32 32) u96 96),Z250,Z250⟩,⟨Z1134,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨Z2044,Z6884,Z2044,Z2044⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4690,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1328,Z5737,Z1328,Z1328⟩,⟨(R u77 Z2339 77),Z7191,(R u77 Z2339 77),(R u77 Z2339 77)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z722,(R (R Z4863 u78 78) u106 106),Z722,Z722⟩,⟨Z1568,Z6126,Z1568,Z1568⟩,⟨Z2560,Z7797,Z2560,Z2560⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4078,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),(R Z6664 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2786 117)⟩,⟨⟨Z322,(R Z4516 u106 106),Z322,Z322⟩,⟨Z1173,(R (R Z5630 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2079,Z6936,Z2079,Z2079⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z555 4),(R Z4750 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1379 91),(R Z5778 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2363 46),Z7259,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3382⟩,⟨⟨Z758,(R Z4885 u78 78),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2639,Z3696⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4120,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6734,Z1963,Z1963⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z351 4),(R Z4558 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1211,Z5661,Z1211,Z1211⟩,⟨(R u46 Z2154 46),(R Z7019 u111 111),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z592 68),(R Z4820 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z5954,Z1469,Z1469⟩,⟨Z2412,(R Z7450 u111 111),Z2412,Z2412⟩,Z3469⟩,⟨⟨(R u65 Z840 65),(R Z4992 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6342,Z1761,Z1761⟩,(R u124 Z2700 124),Z3787⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4374,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,Z5559,Z1116,Z1116⟩,⟨Z2007,(R Z6790 u111 111),Z2007,Z2007⟩,(R u128 Z2893 128)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4630,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7079 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u128 Z3197 128)⟩,⟨⟨Z664,(R Z4841 u78 78),Z664,Z664⟩,⟨Z1509,Z6046,Z1509,Z1509⟩,⟨(R u46 Z2465 46),(R Z7649 u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3531⟩,⟨⟨Z911,Z5034,Z911,Z911⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,(R u53 Z2736 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z5195 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6606,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z275 u78 78),(R (R Z4466 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1151,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨Z2058,(R Z6898 u111 111),Z2058,Z2058⟩,(R u121 Z2932 121)⟩,⟨⟨Z515,Z4718,Z515,Z515⟩,⟨Z1336,(R Z5754 u106 106),Z1336,Z1336⟩,⟨(R u46 Z2351 46),(R Z7199 u111 111),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3331⟩,⟨⟨(R Z729 u13 13),(R Z4868 u78 78),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R u91 Z1591 91),Z6145,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z7806,Z2585,Z2585⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4086,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5283,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z6680 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2805⟩,⟨⟨Z329,Z4524,Z329,Z329⟩,⟨Z1178,(R (R Z5634 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2083,(R Z6943 u111 111),Z2083,Z2083⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z563 4),(R Z4773 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5788 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u46 Z2367 46),(R Z7275 u111 111),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3412⟩,⟨⟨(R Z781 u32 32),(R (R Z4908 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1703 65),Z6294,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,Z3729⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4154,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1070,Z5413,Z1070,Z1070⟩,⟨Z1973,Z6742,Z1973,Z1973⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z365 68),Z4592,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R Z5665 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,(R u124 Z3098 124)⟩,⟨⟨(R u77 Z639 77),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1473 u13 13),Z5974,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2416,(R Z7471 u111 111),Z2416,Z2416⟩,Z3488⟩,⟨⟨(R u65 Z851 65),Z5004,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,(R u124 Z2707 124),Z3806⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4428 u32 32) u96 96),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1120,(R (R Z5590 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2016,(R Z6803 u111 111),Z2016,Z2016⟩,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5713 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z7108,Z2264,Z2264⟩,(R Z3232 u64 64)⟩,⟨⟨(R u46 Z668 46),(R Z4847 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1519,Z6074,Z1519,Z1519⟩,⟨(R Z2479 u64 64),(R Z7702 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3547⟩,⟨⟨Z916,Z5046,Z916,Z916⟩,⟨Z1818,Z6474,Z1818,Z1818⟩,(R u117 Z2740 117),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z947,(R (R Z5115 u32 32) u96 96),Z947,Z947⟩,⟨(R u4 Z1831 4),Z6509,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4438 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨(R Z2027 u111 111),Z6839,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2908⟩,⟨⟨Z459,Z4658,Z459,Z459⟩,⟨Z1305,Z5721,Z1305,Z1305⟩,⟨(R u124 Z2274 124),(R Z7142 u111 111),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u128 Z3246 128)⟩,⟨⟨Z705,(R Z4854 u78 78),Z705,Z705⟩,⟨Z1544,(R Z6090 u111 111),Z1544,Z1544⟩,⟨(R (R Z2502 u110 110) u111 111),Z7743,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z5238 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6630,Z1871,Z1871⟩,(R u53 Z2762 53)⟩,⟨⟨Z301,Z4480,Z301,Z301⟩,⟨Z1161,(R (R Z5618 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2065,Z6907,Z2065,Z2065⟩,(R u121 Z2941 121)⟩,⟨⟨Z532,(R Z4737 u78 78),Z532,Z532⟩,⟨(R u91 Z1368 91),(R Z5760 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u46 Z2356 46),Z7239,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3353⟩,⟨⟨Z737,(R Z4874 u78 78),Z737,Z737⟩,⟨(R u91 Z1596 91),Z6174,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2609,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4098,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z6716,Z1931,Z1931⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z335 4),Z4538,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1186,(R (R Z5645 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6983,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z580 68),(R Z4792 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5802,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2405,Z7424,Z2405,Z2405⟩,Z3422⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4980 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1734,Z6318,Z1734,Z1734⟩,Z2667,Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4228,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R (R Z5514 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1982,Z6755,Z1982,Z1982⟩,Z2857⟩,⟨⟨(R u68 Z373 68),Z4613,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5680,Z1235,Z1235⟩,⟨Z2217,(R Z7050 u111 111),Z2217,Z2217⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u77 Z1487 77),Z6006,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2421,Z7502,Z2421,Z2421⟩,Z3498⟩,⟨⟨Z887,(R Z5019 u106 106),Z887,Z887⟩,⟨Z1789,Z6382,Z1789,Z1789⟩,(R u53 Z2722 53),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),(R (R Z5120 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),Z6538,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2750 117)⟩,⟨⟨Z243,(R (R Z4446 u32 32) u96 96),Z243,Z243⟩,⟨Z1129,(R (R Z5604 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2032,(R Z6860 u111 111),Z2032,Z2032⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z487 u78 78),Z4674,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1319,Z5730,Z1319,Z1319⟩,⟨(R u124 Z2287 124),Z7156,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z713,(R (R Z4860 u78 78) u106 106),Z713,Z713⟩,⟨(R (R Z1552 u78 78) u96 96),Z6114,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7760 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4070 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5243 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z6654,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2783 117)⟩,⟨⟨Z316,Z4510,Z316,Z316⟩,⟨Z1165,(R (R Z5624 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2071,Z6915,Z2071,Z2071⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u4 Z548 4),(R Z4743 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1373 91),(R Z5770 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2360 46),Z7252,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3373⟩,⟨⟨(R u77 Z745 77),(R Z4882 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R Z1603 u96 96),Z6202,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2623,Z3684⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4114,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1942 46),Z6725,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z345 4),Z4552,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1205,(R (R Z5652 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u46 Z2147 46),Z7009,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u68 Z587 68),(R Z4797 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5821,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2409,(R Z7441 u111 111),Z2409,Z2409⟩,Z3430⟩,⟨⟨(R Z809 u96 96),(R (R Z4984 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1744,Z6330,Z1744,Z1744⟩,(R u124 Z2694 124),Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4310,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R Z5544 u106 106),Z1110,Z1110⟩,⟨Z1998,Z6784,Z1998,Z1998⟩,(R Z2881 u64 64)⟩,⟨⟨Z387,Z4622,Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5689,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z7073,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4838 u78 78),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1506,Z6030,Z1506,Z1506⟩,⟨(R u46 Z2456 46),(R Z7554 u111 111),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3505⟩,⟨⟨Z899,Z5027,Z899,Z899⟩,⟨Z1803,Z6425,Z1803,Z1803⟩,(R u53 Z2729 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R Z5149 u106 106),Z966,Z966⟩,⟨(R u68 Z1853 68),Z6577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2754 53)⟩,⟨⟨Z254,(R (R Z4462 u32 32) u96 96),Z254,Z254⟩,⟨Z1135,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2052,Z6886,Z2052,Z2052⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4692,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,Z5738,Z1330,Z1330⟩,⟨(R (R Z2342 u110 110) u111 111),Z7192,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z723,(R (R Z4864 u78 78) u106 106),Z723,Z723⟩,⟨Z1569,Z6130,Z1569,Z1569⟩,⟨Z2576,(R Z7800 u111 111),Z2576,Z2576⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4080,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z5266,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6666,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2787 117)⟩,⟨⟨Z323,Z4518,Z323,Z323⟩,⟨Z1175,(R (R Z5631 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2080,Z6937,Z2080,Z2080⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1384 91),(R Z5782 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2364 46),Z7260,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3384⟩,⟨⟨Z762,(R Z4887 u78 78),Z762,Z762⟩,⟨(R u65 Z1694 65),Z6214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2645,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4127,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R Z5375 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z6736,Z1966,Z1966⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z352 4),(R Z4586 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,Z5662,Z1212,Z1212⟩,⟨Z2189,(R Z7024 u111 111),Z2189,Z2189⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z595,(R Z4825 u78 78),Z595,Z595⟩,⟨(R Z1470 u13 13),Z5958,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2413,Z7456,Z2413,Z2413⟩,Z3470⟩,⟨⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),Z6350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u124 Z2701 124),Z3789⟩⟩,⟨⟨⟨Z175,Z4386,Z175,Z175⟩,⟨Z1117,(R (R Z5587 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2009,Z6791,Z2009,Z2009⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z421 65),Z4634,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5700,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7080,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u46 Z665 46),(R Z4842 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1510,Z6050,Z1510,Z1510⟩,⟨(R u46 Z2467 46),(R Z7657 u111 111),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3534⟩,⟨⟨Z913,Z5035,Z913,Z913⟩,⟨Z1814,Z6466,Z1814,Z1814⟩,(R u117 Z2737 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4008 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5222 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z6608,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z276 u78 78),(R (R Z4467 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1155,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨Z2059,Z6902,Z2059,Z2059⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z517 u27 27),Z4730,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1337,(R Z5755 u106 106),Z1337,Z1337⟩,⟨(R u46 Z2352 46),Z7200,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3337⟩,⟨⟨(R u77 Z732 77),(R Z4869 u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u91 Z1592 91),Z6146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,(R Z7820 u111 111),Z2602,Z2602⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4088,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z5291,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z6682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2806⟩,⟨⟨Z330,Z4526,Z330,Z330⟩,⟨Z1179,(R (R Z5636 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6944,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z4774 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5789,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u46 Z2368 46),(R Z7280 u111 111),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3413⟩,⟨⟨(R Z782 u32 32),(R (R Z4924 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1706,Z6298,Z1706,Z1706⟩,(R Z2660 u123 123),Z3735⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4175,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R (R Z5509 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z6745 u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z366 68),Z4596,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1230 u96 96),(R Z5670 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z7042,Z2207,Z2207⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u77 Z640 77),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u77 Z1476 77),Z5978,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2417,Z7474,Z2417,Z2417⟩,Z3489⟩,⟨⟨Z859,Z5005,Z859,Z859⟩,⟨Z1770,Z6374,Z1770,Z1770⟩,(R u124 Z2709 124),Z3823⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,(R (R Z5591 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2022,Z6819,Z2022,Z2022⟩,(R u128 Z2902 128)⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5717,Z1288,Z1288⟩,⟨(R Z2266 u60 60),Z7126,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨Z669,(R Z4850 u78 78),Z669,Z669⟩,⟨Z1520,Z6077,Z1520,Z1520⟩,⟨(R u128 Z2497 128),(R Z7720 u111 111),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3548⟩,⟨⟨Z917,(R (R Z5075 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z6482 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23425 ok23425)
