import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30153 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 810742496027377708) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1022418279878557708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114718383) (lf 8191210140623480274976) (lf 17114718383) (lf 17114718383))) (node (node (lf 1384601) (lf 94566926483500) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 12080382004) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396576851988690042896) (lf 1022421580024102948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 1153035866567475262) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1116994971095728186) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 117660227125306) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 140754334384208) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326217)) (node (node (lf 12550627475) (lf 1117010364392734806) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 139653412798566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16040911015) (lf 1153011674492731412) (lf 16040911015) (lf 16040911015)) (lf 3473723))) (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 139649520484396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 1022431474152505358) (lf 1712329) (lf 1712329)) (node (lf 958563) (lf 1153025969217847332) (lf 958563) (lf 958563))) (node (node (lf 11476787339) (lf 1144009971924451374) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 98964368736308) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564352197) (lf 140752723427366) (lf 14564352197) (lf 14564352197)) (lf 16712114361)) (node (node (lf 1243006692703223812) (lf 15301927012) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538930286613) (lf 1116994970223067194) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690034775) (lf 8191093036038052151308) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 1319053) (lf 126452763508832) (lf 1319053) (lf 1319053)) (node (lf 103916399665325) (lf 963883576398102606) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007725) (lf 1153030366190682132) (lf 1007725) (lf 1007725)) (lf 3457357))) (node (node (node (lf 1351813) (lf 10604290124) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 113261375242286) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1022405086409916438) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8191201142220318539824) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863934074886) (lf 1144013270325116980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 786486) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232641372183) (lf 1022431476971077688) (lf 52232641372183) (lf 52232641372183)) (lf 1711436586065756220)) (node (node (lf 963853893275631750) (lf 9060483148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 117661569302606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609909481630) (lf 1153002877996924942) (lf 122609909481630) (lf 122609909481630)) (lf 3277089)) (node (node (lf 122608365609119) (lf 136348502556792) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796044446) (lf 1026938369496268886) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958059) (lf 1153025968278323222) (lf 1958059) (lf 1958059)) (lf 3342681))) (node (node (node (lf 335897) (lf 810742499986800684) (lf 335897) (lf 335897)) (node (lf 1515689) (lf 1116988373153300526) (lf 1515689) (lf 1515689)) (node (lf 122609439695047) (lf 140752723329050) (lf 122609439695047) (lf 122609439695047)) (node (lf 16712114357) (lf 8191291218610912624696) (lf 16712114357) (lf 16712114357))) (node (node (lf 5435957263) (lf 126452897726518) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1117010363385823286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068439) (lf 140750239850558) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099197104318)) (node (node (lf 12416393367) (lf 113258758144078) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 15301640282) (lf 66524279136281) (lf 66524279136281)) (node (lf 1859747) (lf 1153025967741452302) (lf 1859747) (lf 1859747)) (lf 3211569)) (node (node (lf 8191210140077751713934) (lf 1294432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 136347764326490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 1153025968546758682) (lf 15906676909) (lf 15906676909)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 11543167020) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 1958065) (lf 1153030366995988512) (lf 1958065) (lf 1958065))) (node (node (lf 1138699) (lf 810743599498428462) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 12080611380) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 1022435873675477028) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 1153030369411907652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1089612) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 140754334449752) (lf 136903762043081) (lf 136903762043081)) (lf 3260685)) (node (node (lf 10805797013) (lf 8926265434) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 1026938369496236108) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023721) (lf 1153018271562596372) (lf 15504023721) (lf 15504023721)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8486466138791496826924) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 974899) (lf 1153018272770555942) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 9150611980239078457396) (lf 130304812884109) (lf 130304812884109)) (node (lf 2007257) (lf 1022424879364341808) (lf 2007257) (lf 2007257)) (lf 141303956054201)) (node (node (lf 12147957909) (lf 16643981319) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 1144016568389992506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 1153018271025725452) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 1548437) (lf 1035953267681312868) (lf 1548437) (lf 1548437)) (node (lf 103916332548268) (lf 1026933971449757774) (lf 103916332548268) (lf 103916332548268)) (node (lf 909387) (lf 1153043560330412052) (lf 909387) (lf 909387)) (lf 3457359))) (node (node (node (lf 188423) (lf 10604290138) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 125356003328046) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 1022424877619511318) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859795) (lf 1153030368069730352) (lf 1859795) (lf 1859795))) (node (node (lf 113811198713999) (lf 1105974) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 1015862) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110882003) (lf 140754334187576) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529118)) (node (node (lf 1677910037) (lf 126452897726540) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 126457662455886) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690018385) (lf 1153006176531857422) (lf 53332690018385) (lf 53332690018385)) (lf 3260709)) (node (node (lf 105014032031887) (lf 11544018988) (lf 105014032031887) (lf 105014032031887)) (node (lf 5033746499) (lf 1026938369496318038) (lf 5033746499) (lf 5033746499)) (node (lf 2056363) (lf 1153035863883120662) (lf 2056363) (lf 2056363)) (lf 3473755))) (node (node (node (lf 1106053) (lf 94567060308012) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 1144009971320225838) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1022418281220735008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1153043562746331192) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 139647037456438) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 125351037190198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1022431477776384068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 14563877013) (lf 1035941173053407310) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 17046683738) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 13134568224772871192612) (lf 8191327224318187470862) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359031)) (node (node (lf 158336117121048) (lf 1294460) (lf 158336117121048) (lf 158336117121048)) (node (lf 56630687948871) (lf 1035953266943115364) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927727) (lf 8191102054232423186464) (lf 7449927727) (lf 7449927727)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 113261241024556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 140752723214348) (lf 13490512069) (lf 13490512069)) (node (lf 1941681) (lf 1153043561135718432) (lf 1941681) (lf 1941681))) (node (node (lf 5033271307) (lf 11678031918) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 1116991671688069172) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586627) (lf 1022418281623388198) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 1153035867104346182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1035930175722324026) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 7674485122781442850828) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211535)) (node (node (lf 1269909) (lf 126452897726554) (lf 1269909) (lf 1269909)) (node (lf 9224218816401005428890) (lf 125351037190220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2040037) (lf 1153022669609173012) (lf 2040037) (lf 2040037)) (lf 3227973))) (node (node (node (lf 1597603) (lf 9060139013) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 810743596881182766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 1022420479438716948) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023669) (lf 1153025969352065062) (lf 2023669) (lf 2023669))) (node (node (lf 11610988683) (lf 98964972716084) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 102259682132022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16443449493) (lf 1022439173015715888) (lf 16443449493) (lf 16443449493)) (lf 1024123)) (node (node (lf 10256632912558071889926) (lf 17046741118) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996995749) (lf 14362001484) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364451407) (lf 8191201122429109239820) (lf 69825364451407) (lf 69825364451407)) (lf 3326231)) (node (node (lf 88521357615247) (lf 1144039658134208517) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 1026933971449806926) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 1153009475603660822) (lf 1958125) (lf 1958125)) (lf 3260753))) (node (node (node (lf 1237127) (lf 126454441484390) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465358) (lf 1022435872735952918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 8191327243009885143088) (lf 2007157) (lf 2007157))) (node (node (lf 6420178585566483398790) (lf 117656670355510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 126450682921014) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881943) (lf 1130517868296405052) (lf 122610110881943) (lf 122610110881943)) (lf 115457101795695841518534718)) (node (node (lf 2214797333) (lf 9060712524) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 14362034262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457315920) (lf 1153011674090078222) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 122606218043535) (lf 927840489888661556) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 1117010363654537302) (lf 14161600707) (lf 14161600707)) (node (lf 8389501029) (lf 1153011674895384602) (lf 8389501029) (lf 8389501029)) (lf 3318163))) (node (node (node (lf 1646727) (lf 94567060422700) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 963869282075590708) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 1022435873407041568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 1153035866433257532) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 102263641702458) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 139646433230902) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 140754334285892) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 1269787) (lf 1144027564110495822) (lf 1269787) (lf 1269787)) (node (lf 136351858458792) (lf 1015904) (lf 136351858458792) (lf 136351858458792)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901)) (lf 3522871)) (node (node (lf 10805829785) (lf 1144031963700510806) (lf 10805829785) (lf 10805829785)) (node (lf 118211393151171) (lf 1022395190134030348) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958119) (lf 1153018272367902752) (lf 1958119) (lf 1958119)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 1712305) (lf 1153018272636338212) (lf 1712305) (lf 1712305))) (node (node (lf 10403029131) (lf 95666572050478) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 9150548929844295155764) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 1022424878693253158) (lf 1728659) (lf 1728659)) (node (lf 16712130745) (lf 1153040265822011472) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 1106010) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 9371873833230728282170) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844703002650) (lf 1153006176397639692) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326223)) (node (node (lf 10805747853) (lf 9060712538) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860085) (lf 8322285644) (lf 68723570860085) (lf 68723570860085)) (node (lf 2039977) (lf 1153025968144105492) (lf 2039977) (lf 2039977)) (lf 3211591))) (node (node (node (lf 303109) (lf 1294341) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 95665833558062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 1022431474555158548) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007219) (lf 1153035864956862502) (lf 2007219) (lf 2007219))) (node (node (lf 43433863553039) (lf 1026919680013271092) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 622646) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 140754334122032) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 118208171548823) (lf 8926216268) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 15435874380) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976598687) (lf 1153035863212032012) (lf 122609976598687) (lf 122609976598687)) (lf 3277083)) (node (node (lf 105014166282391) (lf 126452763689062) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 9371972923417646891086) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941675) (lf 1153022669743390742) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 335877) (lf 10604306556) (lf 335877) (lf 335877)) (node (lf 12416524453) (lf 8412679163596036030510) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 1022420479841370138) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566565) (lf 1153025970560024632) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 8926265398) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 113258019799094) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631447) (lf 140754334220348) (lf 122609976631447) (lf 122609976631447)) (lf 140204310257855)) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813353) (lf 136353804124246) (lf 31339772813353) (lf 31339772813353)) (node (lf 843875) (lf 1153018271159943182) (lf 843875) (lf 843875)) (lf 3440943)) (node (node (lf 8191075032088930599054) (lf 1294412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953832472922519257092) (lf 139646433230938) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389500973) (lf 8191183115727181119514) (lf 8389500973) (lf 8389500973)) (lf 3514795))) (node (node (node (lf 1646725) (lf 1026915281966759980) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 12080218164) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 1022408385884373028) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 8191246185913173721150) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 102263507599418) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 136347764326454) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769369) (lf 140754334302278) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 1270064576834265098) (lf 117656804655190) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1531963) (lf 15301836900) (lf 1531963) (lf 1531963)) (node (lf 13208400242012121219142) (lf 6789122476433113088020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309881)) (node (node (lf 2617548835) (lf 139648580960352) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1022405085738827788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114718439) (lf 1153022670414479392) (lf 17114718439) (lf 17114718439)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 90119) (lf 90119)) (node (lf 12013854883) (lf 810742496966901804) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022420478901846028) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 1153025968949411872) (lf 16040714415) (lf 16040714415))) (node (node (lf 1646745) (lf 94567060701228) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 125356405981236) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1022424878559035428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 8191327250706466537534) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252850316) (lf 102263507877946) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 12482986042) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 999917871176597592) (lf 14564384969) (lf 14564384969)) (lf 3178765)) (node (node (lf 12550627467) (lf 117656670666838) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 16644014200) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15503777959) (lf 7010510426915794632724) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1116987273641558060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777865) (lf 140752723230734) (lf 1777865) (lf 1777865)) (node (lf 958547) (lf 1153035864822644772) (lf 958547) (lf 958547))) (node (node (lf 13624270987) (lf 98965106638900) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 1144013269855060020) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728709) (lf 140754334040102) (lf 1728709) (lf 1728709)) (lf 136905641107641)) (node (node (lf 10182836929063844724740) (lf 15436128358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 102262903619642) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034767) (lf 1153011673955860492) (lf 53332690034767) (lf 53332690034767)) (lf 3293461)) (node (node (lf 1548449) (lf 8926494816) (lf 1548449) (lf 1548449)) (node (lf 12685107381) (lf 963883578277150798) (lf 12685107381) (lf 12685107381)) (node (lf 893003) (lf 8191291198819703324692) (lf 893003) (lf 893003)) (lf 3490125))) (node (node (node (lf 1613957) (lf 10604306508) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139599) (lf 1022413882503069718) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056419) (lf 1153024870511509552) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105863866925062) (lf 1144013270459334708) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026049777679) (lf 15301640246) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 1130517868027969592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711436586065690684)) (node (node (lf 963857191877664902) (lf 125353251864652) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 13825163342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139652943757470) (lf 6124994650483552600078) (lf 139652943757470) (lf 139652943757470)) (lf 3178789)) (node (node (lf 87421577519247) (lf 1144050653854679160) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1117010363385856086) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859787) (lf 8191246163922941165590) (lf 1859787) (lf 1859787)) (lf 3359067))) (node (node (node (lf 598041) (lf 11543814188) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 95665833852974) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 140754333941786) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007269) (lf 1153035866164822072) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 136348368306230) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 117656066375734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 140752723623998) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 14563877015) (lf 1026933973664432206) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 15435874394) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876069) (lf 1153029266276384782) (lf 1876069) (lf 1876069)) (lf 3260721)) (node (node (lf 1318945) (lf 15302115428) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1144050653250650202) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1153035864151556122) (lf 1957999) (lf 1957999)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 94563100704812) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 1022431474018287628) (lf 5436416069) (lf 5436416069)) (node (lf 16040730801) (lf 8191291205416773091360) (lf 16040730801) (lf 16040730801))) (node (node (lf 1006739467) (lf 95666571755566) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 139650057355316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912791167120) (lf 140752723410980) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 1153035866970128452) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1105996) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043033) (lf 140752723886174) (lf 136903762043033) (lf 136903762043033)) (lf 3293453)) (node (node (lf 12684894363) (lf 9060483162) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 1117010363385823308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2040039) (lf 6936804515414115024916) (lf 2040039) (lf 2040039)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 94564443177004) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1022408384810631188) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 7010591501604692099110) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 98964972601396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 9371972909123995729972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777813) (lf 1022425978875985968) (lf 1777813) (lf 1777813)) (lf 16711884985)) (node (node (lf 1253525) (lf 16644104312) (lf 1253525) (lf 1253525)) (node (lf 103916265447603) (lf 1116994970491748410) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825498701903) (lf 8191183108030599725068) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 1548429) (lf 1117018060839911524) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 1117005965339344974) (lf 1564735) (lf 1564735)) (node (lf 909355) (lf 1153006177068728342) (lf 909355) (lf 909355)) (lf 3178833))) (node (node (node (lf 319495) (lf 10604306522) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 126455514972206) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1022425977131155478) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 7969930285327948841008) (lf 1859763) (lf 1859763))) (node (node (lf 96217938911371) (lf 8926101558) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 17046683702) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748119) (lf 1022421581634715708) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 2214797335) (lf 136348502523980) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 136353267253326) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018337) (lf 7674566188674247294990) (lf 53332690018337) (lf 53332690018337)) (lf 3309861)) (node (node (lf 122606218076303) (lf 11678236718) (lf 122606218076303) (lf 122606218076303)) (node (lf 13356277955) (lf 117656066457686) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 1153040261929697302) (lf 1663147) (lf 1663147)) (lf 3490139))) (node (node (node (lf 1187975) (lf 963864887183458348) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 1035923580129165358) (lf 11745468587) (lf 11745468587)) (node (lf 8191291231262545068174) (lf 1022420480244023328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523817079) (lf 1153025970828460092) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 12483338298) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8322236470) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 1022435875822960708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 12416458905) (lf 1117005966212005966) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 15301640288) (lf 136901614280873) (lf 136901614280873)) (node (lf 13134604253569890156580) (lf 1153040261392826382) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408183)) (node (node (lf 158336117121040) (lf 17046945918) (lf 158336117121040) (lf 158336117121040)) (node (lf 98530627489893313900199942) (lf 1144050653250683000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735119) (lf 7674638256163890004000) (lf 8523735119) (lf 8523735119)) (lf 3539303)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 140754333827084) (lf 14027399367) (lf 14027399367)) (node (lf 15906513073) (lf 7010510435711887654948) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812062219) (lf 11678048302) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 963869282344288308) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1022420480646676518) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264353848) (lf 8191327255104513048646) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013723795) (lf 14362001415) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1116994970222952506) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 1152999579327774732) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 12684845197) (lf 136348368306266) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 136347495645260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876169) (lf 7010609506107596963860) (lf 1876169) (lf 1876169)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 10604290102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 8412526041208705155118) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 1022421578950361108) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 8191246172719034187814) (lf 2056437) (lf 2056437))) (node (node (lf 11611021453) (lf 98965106933812) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 927843783054671926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1613973) (lf 140749300326448) (lf 1613973) (lf 1613973)) (lf 1040507)) (node (node (lf 10256777027746147745798) (lf 17046757502) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 737356) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 1153024868095590412) (lf 69825364418639) (lf 69825364418639)) (lf 3162395)) (node (node (lf 105014166282395) (lf 1144039658134208519) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 113258019946574) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941731) (lf 1153011674626949142) (lf 1941731) (lf 1941731)) (lf 3342673))) (node (node (node (lf 1368199) (lf 136350046134392) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 1116988373153185838) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644899552838074382) (lf 140752723296278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599349) (lf 1153040263674527792) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600770206283894702214) (lf 117656804573238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 136347495530550) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 1022435875286089788) (lf 119311441649815) (lf 119311441649815)) (lf 141304358953183)) (node (node (lf 3825410069) (lf 139646903238732) (lf 3825410069) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 14362083414) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457315872) (lf 8191102044336818536462) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309863)) (node (node (lf 122608365592727) (lf 1144013272002838580) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161633475) (lf 1144031961553010774) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 8191102050933888303130) (lf 7315693645) (lf 7315693645)) (lf 3375457))) (node (node (node (lf 1187973) (lf 94566926254124) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 98964368441396) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092016033906830) (lf 1022439171941974048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 1153040264479834172) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 927843786745823290) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 1144039658134208566) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 1022431477910601798) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 1270046982567772170) (lf 117656670388310) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136351858458776) (lf 17046683744) (lf 136351858458776) (lf 136351858458776)) (node (lf 15369543845) (lf 7969669061156398088212) (lf 15369543845) (lf 15369543845)) (lf 3178809)) (node (node (lf 10805829777) (lf 10603987034) (lf 10805829777) (lf 10805829777)) (node (lf 127007486173379) (lf 1022398488668962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 2089199) (lf 7674674284960909033504) (lf 2089199) (lf 2089199)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 126455380754476) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1022420479036063758) (lf 14564270277) (lf 14564270277)) (node (lf 17248690353) (lf 1153022670682914852) (lf 17248690353) (lf 17248690353))) (node (node (lf 11476770955) (lf 1035923580867362862) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 9371909858729212428340) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1022425978204897318) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 1153043564356943952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 786439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 963872580879171642) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696389844702937114) (lf 6051252709085342334988) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178773)) (node (node (lf 12684894357) (lf 139647037456474) (lf 12684894357) (lf 12684894357)) (node (lf 68723570860077) (lf 1144039658134208588) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117019166727536808) (lf 7969876226739257507860) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3260743))) (node (node (node (lf 565253) (lf 1294469) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 102266258800686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386436) (lf 1130517865612050452) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056439) (lf 8191327237512327004198) (lf 2056439) (lf 2056439))) (node (node (lf 9961448974183116652550) (lf 1026919680147488820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 13825065014) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 1022420481854636088) (lf 52232775721031) (lf 52232775721031)) (lf 2056379)) (node (node (lf 118208171532435) (lf 9060433996) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 16643981388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202699579551) (lf 1153040261258608652) (lf 140202699579551) (lf 140202699579551)) (lf 3178785)) (node (node (lf 122606352326807) (lf 126452897906790) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551768223) (lf 9372062995410194464846) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958115) (lf 7010609507207108591638) (lf 1958115) (lf 1958115)) (lf 3211609))) (node (node (node (lf 204817) (lf 139648581017726) (lf 204817) (lf 204817)) (node (lf 1384613) (lf 9150548926545760272430) (lf 1384613) (lf 1384613)) (node (lf 114912858267791) (lf 1022424877887946778) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566517) (lf 8191246182614638837816) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 9060483126) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1144027563506122806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 1022424880303865918) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 5973155865) (lf 113258623877198) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813337) (lf 14362312790) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876195) (lf 1153022669206519822) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 8191210140627843104918) (lf 13825720398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1117018059967332442) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 1153022670011826202) (lf 7315497005) (lf 7315497005)) (lf 3375461))) (node (node (node (lf 1253521) (lf 1035922481221517356) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 113261777895476) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 1022413883442593828) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798647) (lf 1153030369009254462) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 102263641817146) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 139646433460278) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 1022435876628267088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227913)) (node (node (lf 10671579283) (lf 1026938371710943318) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (node (lf 13208400242012121219110) (lf 7969714097152671875092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359035)) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1022407284762116108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 1153024869437767712) (lf 16040911055) (lf 16040911055)) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 810742497369554988) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 1022421578413490188) (lf 4899528773) (lf 4899528773)) (node (lf 2105583) (lf 1153029267484344352) (lf 2105583) (lf 2105583))) (node (node (lf 1646761) (lf 1144008872278605868) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 126455917625396) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632368042000) (lf 1022431475628900388) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783975) (lf 1153040264614051902) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 102263642095674) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 12483035194) (lf 3557187619) (lf 3557187619)) (node (lf 16711885015) (lf 1022439175700070488) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 102815008776339) (lf 117656804884566) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 139654620758136) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076870067985174806694) (lf 8191102047635353419796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8412643133699505373228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 140754333843470) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 1153043561404153892) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 12080685108) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 1026919677798645812) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728661) (lf 1022418282294476848) (lf 1728661) (lf 1728661)) (lf 17249018073)) (node (node (lf 1243022086067363844) (lf 15436144742) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 33538661720085) (lf 1144016568389943354) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701915) (lf 1153012773467504652) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 12684796045) (lf 9060712544) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 9371909873022863589454) (lf 12685107373) (lf 12685107373)) (node (lf 892971) (lf 1153035863748902932) (lf 892971) (lf 892971)) (lf 3408207))) (node (node (node (lf 1105927) (lf 113260301951054) (lf 1105927) (lf 1105927)) (node (lf 3288670247) (lf 11677679662) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 1022418280549646358) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056403) (lf 1153025970023153712) (lf 2056403) (lf 2056403))) (node (node (lf 96217938927759) (lf 102263507337270) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 15435874358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 1022435875017654328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347516)) (node (node (lf 963857191810515078) (lf 125353386082380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 13825212494) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139652943691934) (lf 8191029986742780477454) (lf 139652943691934) (lf 139652943691934)) (lf 3195173)) (node (node (lf 105014032031895) (lf 139646903238780) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 117656066408534) (lf 1597507) (lf 1597507)) (node (lf 1859755) (lf 1153030366324899862) (lf 1859755) (lf 1859755)) (lf 3391835))) (node (node (node (lf 598057) (lf 11543830572) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 1035923578652721198) (lf 3154485291) (lf 3154485291)) (node (lf 131406606491847) (lf 1022407286104293408) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443547829) (lf 8191327247407931654200) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 136348502523958) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1144031961552699446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 140754334236734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249067257)) (node (node (lf 10805780629) (lf 1026933973798649934) (lf 10805780629) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 16643981402) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 13134604257418382426180) (lf 1153030365788028942) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309873)) (node (node (lf 158331889188880) (lf 15436333158) (lf 158331889188880) (lf 158331889188880)) (node (lf 47834058006599) (lf 139646433460314) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735143) (lf 1153040262198132762) (lf 8523735143) (lf 8523735143)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 102266124582956) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 1022435872064864268) (lf 5973286981) (lf 5973286981)) (node (lf 2105581) (lf 1153035864554209312) (lf 2105581) (lf 2105581))) (node (node (lf 1812045835) (lf 837765197128482862) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 963869282075770932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 140754334023716) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1153043563551637572) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 13825515598) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 12483264570) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 140754334498910) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 1319067) (lf 125353251864666) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029082) (lf 117656066375756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892553) (lf 7674674278363839266836) (lf 1892553) (lf 1892553)) (lf 3178821))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 1116987273641672748) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 1022413882368851988) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 1153022670817132582) (lf 679987) (lf 679987))) (node (node (lf 9887797105876965343236) (lf 98965106819124) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 9150620987438333214772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16443449541) (lf 1022431476434206768) (lf 16443449541) (lf 16443449541)) (lf 9445854497302812229816)) (node (node (lf 1482901) (lf 1089660) (lf 1482901) (lf 1482901)) (node (lf 101716973740197) (lf 1144016568390221882) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909938767) (lf 1153022669072302092) (lf 52232909938767) (lf 52232909938767)) (lf 3277079)) (node (node (lf 846764701211852940) (lf 1117018060974129252) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 113258019897422) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 6789122477532624715798) (lf 811083) (lf 811083)) (lf 3211601))) (node (node (node (lf 581639) (lf 10604290144) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 136351119769646) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 1022431474689376278) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 8191291214212866113584) (lf 1728691) (lf 1728691))) (node (node (lf 113810124955787) (lf 113258623778870) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 117653516156982) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881991) (lf 1022424880169648188) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902398014)) (node (node (lf 3825410071) (lf 8322121733) (lf 3825410071) (lf 3825410071)) (node (lf 34638307581975) (lf 13825441870) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 8191075022739054264334) (lf 53332689952801) (lf 53332689952801)) (lf 3162407)) (node (node (lf 122608365592731) (lf 837768497341087796) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624713411) (lf 1144031961552781398) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 1153043560464629782) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291))) (node (node (node (lf 1253511) (lf 963864887317676076) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 1116988373421981742) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147495) (lf 1153029269363392572) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842846736) (lf 139646433181750) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061472918) (lf 1022439174357893188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 14563942553) (lf 1117005966346223694) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 15435874400) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076771388835266596) (lf 1153043559927758862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 1297089471455625232) (lf 117658348109910) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 124805710831654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 7969786161343779700768) (lf 8523735087) (lf 8523735087)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 11543461932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 1153012775078117412) (lf 2105553) (lf 2105553))) (node (node (lf 2885902347) (lf 927837189810274350) (lf 2885902347) (lf 2885902347)) (node (lf 95119232770189) (lf 963869282746941492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 1022421580158320678) (lf 1761491) (lf 1761491)) (node (lf 17249018103) (lf 1153043563685855302) (lf 17249018103) (lf 17249018103))) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 927843783860142138) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033349713947) (lf 1153002877862707212) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 1269901) (lf 136348502523994) (lf 1269901) (lf 1269901)) (node (lf 1548349) (lf 8322236492) (lf 1548349) (lf 1548349)) (node (lf 1876137) (lf 1153024868632461332) (lf 1876137) (lf 1876137)) (lf 3342661))) (node (node (node (lf 106501) (lf 102265185673274) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 11677384750) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1022424877485293588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1153030367398641702) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 98962489376775) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 963872580610506806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2007189) (lf 140752723509296) (lf 2007189) (lf 2007189)) (lf 1007707)) (node (node (lf 84023517546404981246148614) (lf 113258623778892) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 786508) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357932668993614) (lf 1153025967607234572) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195163)) (node (node (lf 122606352326811) (lf 1144039658738401380) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911243935) (lf 1144027563506270286) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056429) (lf 1153012774138593302) (lf 2056429) (lf 2056429)) (lf 3424599))) (node (node (node (lf 1630343) (lf 136350046150776) (lf 1630343) (lf 1630343)) (node (lf 1384615) (lf 927837189072076846) (lf 1384615) (lf 1384615)) (node (lf 122609573945547) (lf 140754333909014) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121131109) (lf 1153043562209460272) (lf 8121131109) (lf 8121131109))) (node (node (lf 7600842263877932630150) (lf 8926216246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 113255738097718) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 1022439173821022268) (lf 135804250415255) (lf 135804250415255)) (lf 141304358953151)) (node (node (lf 5972893717) (lf 139647037456460) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 125358687682646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401457250336) (lf 1153012773601722382) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457325)) (node (node (lf 122608365592719) (lf 1294390) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 125351037239386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693613) (lf 1153012774407028762) (lf 7315693613) (lf 7315693613)) (lf 3408225))) (node (node (node (lf 1253509) (lf 94564442800135) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 1144013269854765108) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 140752723378208) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 1153043563014766652) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 927843786880041018) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 1117019159478976566) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 1022435875957178438) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 1270064574753816586) (lf 117656804606038) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 136351858360472) (lf 126459138850916) (lf 136351858360472) (lf 136351858360472)) (node (lf 9003074083391570215076) (lf 1153003977911222292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 88521290481808) (lf 10604216410) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023044291) (lf 1022399588180606988) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958095) (lf 7969822190140798730272) (lf 1958095) (lf 1958095)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 136350985551916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 1022424877082640398) (lf 1646789) (lf 1646789)) (node (lf 1153052362329948336) (lf 8191201135623248773156) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 13624254603) (lf 1116988374160179246) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 98962489688116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1022431475763118118) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 1153043564893814872) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 1106016) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9150548933142830039098) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 7674566187574735667212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 1319061) (lf 125353251864672) (lf 1319061) (lf 1319061)) (node (lf 68723570810925) (lf 136347764326476) (lf 68723570810925) (lf 68723570810925)) (node (lf 909421) (lf 1153029266679037972) (lf 909421) (lf 909421)) (lf 3342663))) (node (node (node (lf 1155205) (lf 1294343) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 837765194645454894) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124497688531386380) (lf 140752723279892) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023651) (lf 1153043561538371622) (lf 2023651) (lf 2023651))) (node (node (lf 9961593089371192508422) (lf 1116991672560844852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 14362001462) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775720983) (lf 1022421581366280248) (lf 52232775720983) (lf 52232775720983)) (lf 1711436586065756268)) (node (node (lf 711652314142883974) (lf 8926265420) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 1015884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699514015) (lf 1153043559793541132) (lf 140202699514015) (lf 140202699514015)) (lf 3211553)) (node (node (lf 105014166282383) (lf 1144040758250029158) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 1144027563506499662) (lf 105015844126878) (lf 105015844126878)) (node (lf 2056431) (lf 1153024868766679062) (lf 2056431) (lf 2056431)) (lf 3227993))) (node (node (node (lf 335889) (lf 139648581034110) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 963865986091106350) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945487) (lf 1022431474957811738) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852564533) (lf 1153030368606601272) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 117653784674358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068487) (lf 1022431477373730878) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106302)) (node (node (lf 10268893333) (lf 113258758094926) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 139652339056726) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892579) (lf 7010609502809062080526) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 8191210140627843104910) (lf 14362591318) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953940559313576148996) (lf 125352647884890) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941733) (lf 7010609509406131847194) (lf 1941733) (lf 1941733)) (lf 3391845))) (node (node (node (lf 1384593) (lf 1116987274514333740) (lf 1384593) (lf 1384593)) (node (lf 6862972516324592599178) (lf 117659824472116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 1022418281489170468) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 7969930293024530235454) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 12482871354) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900403601495359512) (lf 1022439175163199568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260681)) (node (node (lf 10671579275) (lf 1035945571099918422) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 136354877866086) (lf 33539064487979) (lf 33539064487979)) (node (lf 108203214782563297027211302) (lf 8191075026037589147668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 11476967587) (lf 7895990184446622285868) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022408384273760268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 7674701306558673305632) (lf 16040911023) (lf 16040911023)) (lf 3391859))))) (node (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 9371756731943835041836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 1022424876948422668) (lf 5436416071) (lf 5436416071)) (node (lf 1958097) (lf 8191246169420499304480) (lf 1958097) (lf 1958097))) (node (node (lf 7379454317793767374980) (lf 1144008872412823596) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 136351522422836) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448521) (lf 1130517866685792292) (lf 14027448521) (lf 14027448521)) (node (lf 17114783959) (lf 1153043563148984382) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 1144016568994218042) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (node (lf 14564384921) (lf 140752723837016) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 102815008776331) (lf 1144031962157006934) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 17046683772) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 1153012774004375572) (lf 1892581) (lf 1892581)) (lf 3309885))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 963864884700430380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302231115) (lf 1022405086275698708) (lf 5302231115) (lf 5302231115)) (node (lf 974931) (lf 8191147093527231856678) (lf 974931) (lf 974931))) (node (node (lf 7453250302387237781643) (lf 12080021511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1144013269855109172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777861) (lf 1022420481317765168) (lf 1777861) (lf 1777861)) (lf 17249018041)) (node (node (lf 12147925139) (lf 16644087928) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 102262903668794) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001999) (lf 8191147079233580695564) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 1220749) (lf 139647037456480) (lf 1220749) (lf 1220749)) (node (lf 12685058221) (lf 113256140849230) (lf 12685058221) (lf 12685058221)) (node (lf 909411) (lf 1153040261795479572) (lf 909411) (lf 909411)) (lf 3440975))) (node (node (node (lf 122887) (lf 117658348478550) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 11677728814) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1022420479572934678) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 1153029268558086192) (lf 2056371) (lf 2056371))) (node (node (lf 113810124972175) (lf 1089590) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 16643981366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511405016791359471638) (lf 140752723574840) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089087)) (node (node (lf 1253401) (lf 126452763508812) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 125358150811726) (lf 34638441930791) (lf 34638441930791)) (node (lf 1144036915261587614) (lf 1153003977508569102) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227941)) (node (node (lf 122606218076311) (lf 139647037456508) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 1144031961552732246) (lf 4765294659) (lf 4765294659)) (node (lf 2056395) (lf 8191291199919214952470) (lf 2056395) (lf 2056395)) (lf 3440987))) (node (node (node (lf 79791760605869320014184452) (lf 94566926090284) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 95665833902126) (lf 3959791659) (lf 3959791659)) (node (lf 122609439662223) (lf 1022413883174158368) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007221) (lf 1153040264211398712) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 9060712502) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 6443188278) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1022425980218163268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249059064)) (node (node (lf 12416393365) (lf 1035941172919189582) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 1015898) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 13134604257418382426148) (lf 1153035863346249742) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424565)) (node (node (lf 1297089471455625232) (lf 16644292728) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151028807) (lf 1144039658134208608) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927759) (lf 1153043560733065242) (lf 7449927759) (lf 7449927759)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 11543347244) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1022439170599796748) (lf 5973352521) (lf 5973352521)) (node (lf 1941713) (lf 1153040262600785952) (lf 1941713) (lf 1941713))) (node (node (lf 2885787659) (lf 837765197262700590) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 1026919677798481972) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1022413883576811558) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583224) (lf 8191291226307494019142) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10403094675) (lf 13825531982) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 5903597691702104670220) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 10403094669) (lf 125353386082394) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 6443188300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892521) (lf 7969822183543728963604) (lf 1892521) (lf 1892521)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 98967723868206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 1022418280415428628) (lf 13893197963) (lf 13893197963)) (node (lf 111830139851395718072385586) (lf 1153024869840420902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797121270329483268) (lf 927840488345157684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 12482723894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564237461) (lf 999895880944042032) (lf 14564237461) (lf 14564237461)) (lf 2056315)) (node (node (lf 1237015) (lf 1106044) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 13825065036) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 7010609501709550452748) (lf 69825364451415) (lf 69825364451415)) (lf 3293463)) (node (node (lf 88521357615255) (lf 125353386279012) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705591) (lf 1144027563506221134) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1171591) (lf 125354929872996) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 11677958190) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 1130517865746268182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056518695862450) (lf 1153035865627951152) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113811198828687) (lf 113258757996598) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 6443073590) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653084887) (lf 1022431477239513148) (lf 135804653084887) (lf 135804653084887)) (lf 14093884496544365527102)) (node (node (lf 5972893719) (lf 8926494796) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 139651802185806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287299617) (lf 1153009475066789902) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 105014031999119) (lf 12080889908) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 1035945570361720918) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 1153009475872096282) (lf 1941613) (lf 1941613)) (lf 3162463))) (node (node (node (lf 1384583) (lf 94566926204972) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 12080037940) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1022431475360464928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 1153030368875036732) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 102263507484730) (lf 9731956877) (lf 9731956877)) (node (lf 1369121227708629008) (lf 8322285622) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798001593970114710) (lf 140752723673156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 14564139161) (lf 113258758373454) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 16643981408) (lf 101716906541208) (lf 101716906541208)) (node (lf 15906676933) (lf 5903633724897170210836) (lf 15906676933) (lf 15906676933)) (lf 3473719)) (node (node (lf 1297089471455625232) (lf 117658348159062) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 17181925475) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 8191147090228696973344) (lf 7449731119) (lf 7449731119)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 11543511084) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646791) (lf 1022408384407977998) (lf 1646791) (lf 1646791)) (node (lf 2105521) (lf 8191147092427720228900) (lf 2105521) (lf 2105521))) (node (node (lf 9597722763) (lf 963865986829303854) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 8412679166894570913844) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 1130507971215212582) (lf 1728707) (lf 1728707)) (node (lf 16712130777) (lf 8191327260602071187536) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 1089626) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8412643141396086767674) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002698) (lf 1153003977374351372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293455)) (node (node (lf 1548443) (lf 8926494810) (lf 1548443) (lf 1548443)) (node (lf 33539064504365) (lf 125351037239372) (lf 33539064504365) (lf 33539064504365)) (node (lf 2040009) (lf 8191210134026410508308) (lf 2040009) (lf 2040009)) (lf 3162439))) (node (node (node (lf 172037) (lf 102265185689658) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 95663954509870) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 1022425976996937748) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 8191291208715307974694) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 98965106982964) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 102261024309302) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 140749300523056) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1007675)) (node (node (lf 10256777044238889312262) (lf 113258757996620) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973625493) (lf 15301640268) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699579599) (lf 1153030365653811212) (lf 140202699579599) (lf 140202699579599)) (lf 3244315)) (node (node (lf 88521357582479) (lf 1117019160485757030) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 1026933973060452430) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941707) (lf 1153018271696814102) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 335879) (lf 10604290172) (lf 335879) (lf 335879)) (node (lf 11879653541) (lf 963865984212058158) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 1022405086678351898) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131061) (lf 1153024871048380472) (lf 8121131061) (lf 8121131061))) (node (node (lf 7600842271574581174406) (lf 9060433974) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 113256140750902) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976631495) (lf 140752723607612) (lf 122609976631495) (lf 122609976631495)) (lf 141304358756543)) (node (node (lf 3825475609) (lf 963883578881130574) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 126458199326806) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 8191147080333092323342) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 7010483411371519295630) (lf 12483543098) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 8322285658) (lf 1613893) (lf 1613893)) (node (lf 8389501005) (lf 1153018271965249562) (lf 8389501005) (lf 8389501005)) (lf 3490145))) (node (node (node (lf 1384581) (lf 94567060471852) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 44535523156041) (lf 140754333990944) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 1153029269497610302) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 963872583899070522) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 126452159529014) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769417) (lf 140750776721478) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 1270064576834265106) (lf 117656670437462) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1892455) (lf 1153006176934510612) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 1335331) (lf 139648580960346) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1022401787203895308) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958063) (lf 8191183119025716002848) (lf 1958063) (lf 1958063)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 11543740460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 1022425976594284558) (lf 14564335817) (lf 14564335817)) (node (lf 974965) (lf 1153024869706203172) (lf 974965) (lf 974965))) (node (node (lf 10403045515) (lf 95666572329006) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 1116991671688183860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777875) (lf 1130517866820010022) (lf 1777875) (lf 1777875)) (lf 16712114393)) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 963872583160873018) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826911) (lf 1153009474932572172) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 12684894349) (lf 125353386082400) (lf 12684894349) (lf 12684894349)) (node (lf 1423171021246464044) (lf 963883575995449422) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 893027) (lf 8191246162823429537812) (lf 893027) (lf 893027)) (lf 3375437))) (node (node (node (lf 1220741) (lf 1294471) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 11677564974) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 140754333892628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023635) (lf 1153022671488221232) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723237347941498886) (lf 98965107212340) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 737334) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 7895918115861830975622) (lf 6443073543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 17046683724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139652943757518) (lf 8191020979543525720078) (lf 139652943757518) (lf 139652943757518)) (lf 3244321)) (node (node (lf 122606352326799) (lf 136348368339064) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044462) (lf 117654187360342) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958091) (lf 8191210135125922136086) (lf 1958091) (lf 1958091)) (lf 3277145))) (node (node (node (lf 598033) (lf 810742494416699399) (lf 598033) (lf 598033)) (node (lf 1450153) (lf 95663954804782) (lf 1450153) (lf 1450153)) (node (lf 131405666967695) (lf 1022435873004388378) (lf 131405666967695) (lf 131405666967695)) (node (lf 2040053) (lf 7969930289725995352120) (lf 2040053) (lf 2040053))) (node (node (lf 3288473615) (lf 125353386082358) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 117654187327542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 972881979761164350) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230)) (node (node (lf 10805780631) (lf 113258623926350) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 786522) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859779) (lf 1153024868229808142) (lf 1859779) (lf 1859779)) (lf 3178801)) (node (node (lf 8191210140627843072142) (lf 1294426) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369543875) (lf 126452159529050) (lf 15369543875) (lf 15369543875)) (node (lf 1941677) (lf 1153024869035114522) (lf 1941677) (lf 1941677)) (lf 3424613))) (node (node (node (lf 1646737) (lf 1116987274648551468) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 12080332852) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 1022420480512458788) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114800375) (lf 8191291221909447508030) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 1035930177802911802) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 140752723771472) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293449)) (node (node (lf 12550660251) (lf 1117010364258517078) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 15436054630) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911047) (lf 1153009475469443092) (lf 16040911047) (lf 16040911047)) (lf 3440955)) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1022413881831981068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718415) (lf 7969849211738563002400) (lf 17114718415) (lf 17114718415)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p30153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e62c88b790b223b7c1cc8b068667318c319863b06661ab42c88b790b7a33247788f8d087218744a18b110c7618cc35685990b2e162c35c86bb0a0a2f544cf8bc9010e14bc17d8d0d075214fc09687d696233404319863b0b16165c2cc86ad0d72171c2de854d1a1a1414255853f0fae021c774804f08d91f5e32385c70b7a1aec319806b01e60bec23683a907fa0d0401882208873055c2c585970b32186465c824d01d22ec4278868b0a0a129c67884390a5214945e04439807611d41ca86b90d5e1aec68685510a7e117422c87d7184a33e43ec8047080a207c41681ab06ce1b0c7b08c131ee210e45884bb19762325a7c6c6330c760ccc28786ac9f1714fc1ff8d0d088a33e2778c5910d722dea76ac5050a7e34324c7c98f131a021a64bc99d133e021a411c22f0d721aec1df882297df1d1437c4823847a325a3b5ceb50ed50cce2c585970b221aec4118bef197218644a1833307520bcc14c8c8d04863b54651433386da0ccc646824319463bc417b8ed497df09141248ca3191a0ccc7804bb18d7212245d88be7172e3c945ea48238d56165c2c8882317de318e0d18c7697df32e40748d0902b206a461f80371a12191431984b700860f841e58cf9032e01342048c6300ce042437ec6fd02421fdc39048238b2218644a18bef16f20e544114f7b8df620143d748238d56162c2cb82610d5e24845ba8823104a205436086c30cb63dec76f8f8985f6021a411c6b916f619cc2f28b610c8a18ec3f188230af23d841f1851f0a5e13945aa49439a02010c01e8cf1182610dc4a14f878b9216f47788087009e0b923a3c8050e8d3e1607a80869f0706ac1574f8190563da47af4f7f82de021a7bec53117453dee5bc85d914313de617985f705c13dde0bf8eab874a3aaa7bac7850f161f327b9c6b90d0a17e436e4f718d6e0ebc7a34f6f81fa07d23dac80d0f693b1e76387c49edb1e2c3c24f6b8ede3da63fc87e89e1f16bc78787809e1b1adc1d78f0c8d97208c3bd86298d661b2c314837e9ecf3b2440a4f65891e148428b4f6390321f52789c5591e253d8633985e50d913d7e1f485789e431bd47904f2b84ba0dda3f7c41d010d1f163e287ef1e551cce40887329ebb1d04781cf0300cd1dd640287748ef31f443bc4f5b891e13127acc7f30b5d3d5e2f986da9eab17dc16e4f538d0e1b6a376c6ed102d3c6e35a84290bae3c6a7a8c2750b993d3e067846e8f8720943e14f218d6a146c28c85a91e411b3e35986ce9e9b1f542aa4f4b8bd61b3a7a4c5f30dc13d1e33b86cc8deb1ac441188270dea1bb440a87c51e8d1bc637887d69e8f146c28c85a30c461af27a2c11102893cbe2ec8f2f0d913d0e24b849900653d0635d83b90dc53cfe06382fc89db097c17e44e789da18fc2734f3d8bda1acc33b83b30d953cee2fa85cc9e7310bc21680329e6f1acc35e86ef1e6b1acc33985e50d953cce2ac857c9e6315742fd83f70d121612797c6ef0d853cb62ae856104713cae28b862b0b5d3c2621e8f090f3e18ac3f6c6f50fda16ba794c5af058a1fbc40c87569e4f16bc40a88250fd91f2e37887ca9e4b175c791c5310d66046435e88150dea1f0c4118ebc823314c421585eb0d66187c31186c90232145a1e9c8190f89046676387c4814b02941e9811900653c5e78b88289e43189c3644f1f8abe15840194f1d8cea14cc36447a18ff21e8278dc8270dda1f1441186f5102a1af431185169e331acc3654f078d763c1a3aec0cf04ea0ed417046ef8eee208a225c5590efa1e0437686ef0eae1f943f982c70afa112c2d746f38de61d7278bc80d0fcd3c5613482c486e70dcc2d74f1387d215f2788c5af0f923c3e3fc87f29e1b0c241bf4f0b84d20c241c146c98d661b22784c517087a1f0c412879e9e0f05fc1c94f058f861dde41288148eb71fe43ad436786ce019c3bb8f038fee1bf22c0c3cb07f50b46029858105a208e2780c041049e07ec111434580760554092433b867618e41a2411f82a2042408f81e91dff1c740bcc8130e7905de0bc800902ed3bf607181e480b3017402c808d0155396e185838a899f396c1238e3289931324267864e9df700fc0b380869df3160c20b8eec9def07ec1104ea184a2093c156446188c23a8277ac6bb04de1732779c16f08463bc2776c0531dd93bc60298253010d3bbe12683649ddb08ec01883fc9dd7137426b864e9dd3015420b80869afb35fc36b8d7c9dcf157435c86850c9d3b961ba836f0cc20d0a771c33306dd3b8640c87e48e8b204c3a24ed780a63b5a76dc24f1db53b7e1b6859115053b760b581f49db7014c0fd823a9db30b3476a4ed78476006c0434ed580a6094411e479790221e5a769c6f5102a1b12768c421010d3b3e2cf85a50c5e0dfc3ff880d0efd3b363d185af0de21fd2765c60308e53b26412877a9d773aec2a84ec78dda209a762c479084e10f2761c3f100653ac62ab865d0baa3ac2760c30b06853afe39588050e253af635985eb08561b2431385169d773a8c3e94eb98cb617641ce86be9d6f209c75ac8190ef93ace181837e9d63083c2b64eaf88f21542756c6b30f861f1437a86ed102a209c35e859d0d913aae137838e9d531acc2f682650d963a9e2d7882706e720643f7437186e602041b84ea58ca6175c35f438186120e02751c82510453a861e784009d3f149c21383e9089d) (ReplayFast.packedGroup 6 0x24246808cf1086e304a37dc04710221c3c05e45c78bca15e22dec8050df6019a1a2cf7b00cd0b361a286330c76165c2cc85bd173e187419982cd0b8e30ec63b871d0d5630fc64f4bef80ce2fbc1084c558fbe203440d4c3f9992055c68080eb01f203cc6098c250116011c05e8bc78e1e20443dec73b1df91c7668086330c7630ec63b80eb0d16342420781590a9e120c3d784ff900a1ef428043458c6618ec2cb85990b7a2e7c30e8333059a171c61d858b0d1611046808c7701d633943568d09081e05642a7834507fe328c67c80f3009a021c77d8161187e2f1c62a43459a02342420784410c8a18ec25c84ff0f7a1eec40288130f5e1c742428345194613ac0798d0d82c2021a1a2c3fb0b0200ac6788437182603e405a81ab0536069c66c8c8d187e0c941a24ce59a023394285808701e630946518449099a3432672cd0108821ae47c54c3b976223a43564bc7820e12fc27f813316231ee4393c8110e4d23a60b58b108b8f16f42e885c7009e015423688e90d562f1c6518c3a8ffb20643fe862e9947340467c8447184930ee322805100aa18ec27589591a1212fc67c4bc780a23152474c5c7009e16f402a846d00a21ae44748c55178e0d2c6644bc780a6328a474c8d7119e3c8c4744b9f86660b342cc85970c322e7c5e38c3b0c7618cc35686590ba2155c35786451df612dc1eb85650fbe203440d86bc99a33344506839913fd33461cd839d14ed330e4fd839b14751bf637e806698c7079c5d1cba30e5530ee6848cb90c8a18ec2e485bd00a2013c029805518aa309465182df19f213ac15d84bf112d2f363dd8bc990261c725e3c59706660b345cf861901b203ec07f80f50cb217442ab86af1972342463b8c13184a056401a808b008e1af440e87f90fc2159c2b282490506103403380ab177f267c37c4bb58e7e07ba5cfcbb50912141435c8b9e976b1aac30c85990a1e021c2de804f0b92014c16f8051199232e462a8c2519460d2c15d888a974b041c0994b9f8a7e343435c8b9f17432e8429085230a4a2e925d0cba1176a14b45e64ba18a5e14c45d04b9f8d722e7c5ec8baf974e14cc5df4b9f8d720d9c21ccbc70a4e2eba1b3c5290a562e7a166c58b0b320ccc2cb86b90d5e18ec2e485bd0c660b3430e83670d5a2f2461d843918c6327e287808698c718ec31986ad0d72122476a44398c7618cc3568c630d721aec287808701ea0efc28f863b0c661ab42e485c70b7a0b7c21c848908e6021c2858eec8873141421c470582c604f20bcc1790e0930ee2ab804f00a626644e389bb05be1794339889f11ce26941178525187615ea631cbc919c90d9e5e48366920b24145c34bc98d721aec411ca39170d1db6406876c86cf1aac166858b0b320ccc2cb8c63179201b40b3816106ce208c11d80310ac6191431983e1096d318e63185bd059a18742c583330d721abc35d8489170e2d9c5868a1f16fe2dc45a685e50ce6099c2ea852508563b1c3684c9789d614fa631c6ab0b7a0b3430e858b0b32165c2e48c63179203ec1588ee3055d321e32e87ff901a1ffc3174c638b9201b40b08367104608ec0fd8f830559313e40287bc97a71cec5dec8110e1d2ece0f387bd1747201439f48238d72191431d85c90b7a1aec16f82dd0782075406784e91a1a10e635c843917ca2ef42968bd2887310e47be8bc486cf1ae435d8bb2859b162c2cc83330b2e1ae431d86bb0c66186416686ad17460d9c03d81611472208c1798bb3877e3392411c6bb14720bf44118b7e947328e4586482399ca0b4c2ab86af0c8a18ec2e385bd14e62ecc4118b5a94e719cc2f284eb14e613a261dcf170da12ece33985e508de11b4539c51f07c61b4478b8578904719cc2f284390da220ac3fc87e91ebe2d3221cc5290a662eca1b3c5990b1618ec31986ad174618642ab86af0c8a171c2de836705ee3e1c0438ee907560b4c02889bb09d611b42f28673087229cc4c243678b32162c5d186bb161a24bc1b38b7f15920ec44114bc9925e021a166c2cd17471ae45c34a738da23e044b7499f90261c1221cc51f087214bc29889851746021c079846e8873147c4cc8bc5010e14cc079846f17590b3630c85990b2e171c2de86bb08722f5c5918999059a147c2958529175a2f14237850b01e6021a21ccb710b161aec29285bd0b8e1abc19985570c3210e458682cd859a28e46724367810e0bdc52742cd8b2e0ccc2b186190b3234341b3858b0d72171c2de82cd047200c4282853f0a860ff40ea846c86cf166435586190b161ae432386bb0c661a2c51c8ce518c6150c29f899f08ce074c1fe803107962f240a38169077e0bcc1108341075229cc6648ca3191a33c462a8c25048e012c01c840b069603841b34a738c8e18cc19f8cd11986313c64f8c8718760c941a58a7298c7142c5e4c08705ee0efa5d8c16d162303f40434a39875e2b224cfc6b90b8e16f4234846d01e6021c285854303aa033c6728905875e0ec451c44398a4a013c02a8905137611b42f2867311ce25bc1d786d110561fe43f48f5f0a0a2612199c5910b2e166421c833317622de435d8cd9133e0bec5884bb188720ccc2e485bd0d7618745bc8cd9133e03ec1588b11960e0e6c50c499f923e2484043494381fe021a3ebc0b3056110e619986470c761aec319859119b210e43568cc902d20cfc61f83211505)) (q (ReplayFast.packedGroup 6 0x1eca3cec7890f391e1e3e887868ecb1f443b247538fa21d4a3a5c7d10e951e3e409878e8e6b204c39a46e990221ba23e7c8110f9d1d36408874c8c5f200c31747f1900218ba380c7fb0c5d16be3fa85ae8dff1fc42d740678e02019a37cc6ff00cd1bde37c80668dd71bdc03340158dd60052763c6b31e950dfe35b837e87071adc1c146bd8d621af2361c6b10d853a963588ea48da31acc368451b8d6a146a28ec6b50a39145e35a85168a331ad428c45678aae159a2b5c5570ad515a62ab85688adb155c2b643cf80aa0f3a61fc04f187d205e2ef88168e0b014438246c58d721b1231dc6b90c753aae35d8eaa9d731aec7bb4eb384d63de272dc6b91e9138ae35c8f569c271ae47a942d184a20b422c0c0550b011d76301875c9b4701447a24d9f8bd63c726c1c6bb1cb5118602a84609a7f093c77b4d0984aa3be211bc053046d08e602982388477014c11d423f80a608fa1fec05507f9100602a840087f701541fd43f980aa0fe21ffc05507fd1b7e35c86de8dbb1ae436e46e18d721b8236dc6b90db51b8e35c86e2847b014c11e4221808208821c9c6bb0725081e2b0820687ab157c1ea40d5809e03522c2c55d0b0904fe028813e828301440a0414580a205120a1c0510285035e02780d681a3013c06840d3809e034a05ac03d016904f6028813c843f010410f42278082089a111c04104450896020822487c3010c1f0438b8d760e2a1c6c6bb07190e3e35d838e87231aec1c84d018d623ae22bac55b0ae932360278c8c98571ac46154c138d62304a43dc04110f5215e2ef885699f3014c7964cf1850a0a0469146e98dd20052672c0d10142332605185cc87a30ff42af83d10c9d328e327811b191d327e2e2827b04f2193c24ec49b093a00ca648cdfb1ce2153c7394c8f8b8a170c0538f1e8af717942bd4c8d81ea115c61f4c7784d603d407d82df1db60aba1e7c3cf07f530fe05180d29877013c02982de98571ad435b8b2298271ad43598be4932f265c5f4c05509cd2efe2ab855917d1205e17d8816973f358415d8e30938b1a0c32f89b98a0a1ab24cbc68309ce13a41e883fa92a7125425b492382c60584356490382de0dba43dc06f0046088a439cda31a7e111c6cf48178bea122430e478584ce0ebc78687850f16240a3bdc6b10ef51df62ac85e90cf61df23f4c65904d21d561d887548f8b3d8c40b477d845e15ea3aac5ed0d971ac436546bf8cb21744330c6b10d7d15f613782ae803724b43588591059a006c42b857d123e229443185d10cb2231c3e288eb04ce0e6c33086c512621dec78646c58cfe18ea330c30910ae218c1cd82670b22247c32c85d10d620eac4a9457d8036215c496859100820c5c48f8863073a083c439857d00ea0c5c03b801b0b22247c42b8863041e0dbc4638073008201e47108e1b068e38542c58ed68afb006c1da883a80d31fe43aa401d9c3e36541918e56803724b43588591007e010400d86350aba192c034801d123e22444758923114a174432c83430682231c1ca8357075a0c24117867b0d8a0d3c3b6881a80d301a403b801b1e5a1574039803d00822244491801d114a19841d088c705fa218c1178c8f17fa0a0c63c401d80361574491889100d201dc7968075007e010418b88c706de08bc6488c2b064631e200dc92d0b2200fc02082cd003615f400e891f112223ac45285570bda09a41d888c70b1619dc1848923045e15ec3f287e910321fe43be876f1e1a0d3c1ca835706751f161d18661807e01043308ec08afb1ac42c8858b003a247c448893111d6231c49185570ba219fc7ab863b04d217a433d822f0a3e0ef4319853d1222243448b83e908561f14770857c803b00fc02088a50cc221ea00dc5910b1600744cb86c700ea0c5c03b836f00d2006c11b803f00820efc44888eb118e248c1d8822f1371265e4cb891e937338ac6c183231c25265e4638891124608bc0348077003608dc020833310c6083c70a444b8e6605ca00ec07500e60b3400e89310cfe3d5c31d81c103e900762c5892d0b220b3400e89310d6219fc7ab863b07560ef429e891f112223ac4638923121a17441cc8269070a17a433d822f08951b0635886c0870b09a4759401d80ee01cc166833305fa24c433f8f570be618ec30e8017003a26e41c28996937300fc01e8017003a06b41c489978b9a11542184291852217323bbc48f0a5e1462365c6bf0eee1b2a3d4c7f90f51260e29786c892a70dfc3bdced30ef5251e18a864e92731adc13483ad06fd240e4178f34866700f40208332910300fc020887b86160e8c1a148738752387a42bc03d00820bcc13582ae8fe7170430e47e7841e31fa38ecbbf00cd1c3e16582d307251abe0338bbf015d0cce13783328c7717cc36e46338a763d5a2e4c7e7101a1e9a199c3a505650b36166803d00820ccc2cb85c90e1e186415786190b16155c35c86af0c8a18ec35d871d0ba618cc4cb89c5120626e4440842904ce19cc2f285af0fe21fcc40687f90fce1f242bc83e3085201cc4d1848b1eca260c42b853910d714142724633807e010c35c86af0c8a18cc32c84b70a0a24e4442886f10e621ec43584290a4a19cc7568f64927300f402089388fc31fe43f04939997232341418c128e3b254c4a388ef129e219c49c86730bca0e6c38e893c8e1f1c3c166471d8a4a3cba387c03d0086) (ReplayFast.packedGroup 6 0x12408386fc8c0f183c30385cca1671a9c1bb50b180ca018402e8bb3976613ea106c6ab0846166c858857480231e3c5e4806500c204840928011041a0f72858c6ab215f17742cd50ad8f3a1cc2238c3c707b111ae2358470a15717e437146f98df21d9417550a98a9e3a72853c3d90f131e2438650a581021442849d0931bf1428e03d8510a14304c484fc00f0461427620b83fea13718041dd86e0a1331e24392509782da144284ac19d1b11424e2a58e66a12316dc2e582ac9f1705747c544ad849600e4024814d1e05128625084ad0c9d423e22d80d4a0b703bc82d508d8e3e1c4a845c107024142260839078a10f1a5c2cd86890a2142160ff8222a107093c11b508182460024055507f89a6050283ec109024141ee22c84df07f141e63fd90778e5241d65e48120a0e71d343a1474b8e961c8a838c99f0e2140c60919031026541be03d848aa0db0c3c01940bf811602fa835c10b02ea04cc3958736a0d3025c07780d28c533a8c7648628a0cf3c6475bceb706fd3b0e24e904509ca04ec761506584de3de41d2830b06220ac4159906384ae088a817cf39205d418612c8220a0bf070407e8edc8fdf010c3f7505d99a22a2450f83971619416e04b80b4a0b30efc06783c0a0af14bc7dc5055943a0e6c58550538cde13d429084c2a0a3167478c504f98aa1592826c10b0261412e04980bca09305841ba50479f0e1b02822c49d09d1410e3398f351e2e171a820c11b006540fe03d8374a07b020c1ba48e9882223a281dc1f9042140e614d82209e6f196479b50378bb21b0a81ac15f0285035e07880d6a067048c818cbc90e5140be2fd85cc86531d9c1944fe186023f827ffc2751ffd40b632986c0a0571c24390502984ea0e4a813c66b0d9940960b88390a047327c1c550218bae1b0a80fc111027d407631385a90a2d406e18083509fef09d47fb8f58a03309bc1d2838aa02f20b440f86cf0d9a167480ac61f0d79404e3358ff2a023199c327500f841e19742b3500d86021ffa805c399070940262f686cea00f19b43ff500584d60ac2801c20f064d400610e83429fff0e8c6c14ffd87463f7a7fdc12d1f91114e21585ef08a53fe63118f2e9fef065c1c94ff59e7217327f9c6bd0dde1b327d5c5fb1f5516b62d685169fe30e4c0cb838a9fdf025c0194fed8bb21af27f5c4f50d213fa634085849fcf087419d4f538bae3d4a756cead1e413f9611782c49fc73c5c3be4f6b8cf608bc3be8f6b069d3f862ac867b0ffd3f7e185838c9fbb1bd43664a738bde29ca7edc667025a12da7ecc27b071d3f5e2cf86bc9fab1c0440a4f5d9eba07927e9c22f1c613f463298f2e9f9f172c1584fcd82c6050a0b2c165096d3f2e782851a9f93199c19f4fc782d60dd27e2c30b067d3de61d28f789f87057c09e4fc1843a17842ba4fbf84de0e2a7dec30b0c9d0d161a284809f771f2c41686cc9f7319ac3298fa69f6f1bb435e4fb58ba2196435e4fb384de360a7d8c2791f5f09ec7a14fad842e0ab27d5c3f708d13ea634285f90db53e9e75685170b4616a435e86ef0d913e9635e859d0d913e8e75185170b521b227d0c6ef0cc13e7e0ff821e9f3b0f2c1fc4ee39e5e11e4771881e8c5f1edc3174f9b827a13aa704ce0d1c12111c6a74f9984aa08da7cbc16706dd3e561e9851680cf0f643c480669f271ec44034f918ffa209a18dc31b0acd3e3e3e5862e9f1b027c0684f8b821a04f27c3c6ed10113e060888f7d82c204f27bdc6550d1d3de613783909eef1f443e34f6587460e427b1c25d06dd09ce17082e304e608ea7afc4c30f6a1f1a7acc27507153d5e37c876505d93d4e78286609e9717643304f49848e15ea7a3c09f01a53d1621487f69e5f175c35e480188f22002796c6531e3b175c7708f0b9e0a1af2784c0f501ad3be63d487c89def17fc7094ef1899a1442771c6f10aa13b862478edf8852145a76ac42b0a2d3b4e088813c9d9f10a428d4ebd8df21d941774e9f8bae3cda672c4f50d1931de33f8ba58bfe1b6a3d3c7a70f6a130a539c2650fbd11ae2df846a91d30f2c1fe482586e61f9240cc2bf0fbd204e3598a7290231ad478446af806a1aba406c6b11e5d202e0278ce485e30bc463b45a18b423b3a402c6791ebd200e2988ebc9003179c74f457b8ab215ea387c6bb0e1d0e1635b83848ff701245d245c78ab2171a319c6b90c651fe612e88e88eef1acc3bb47f78d6a3d923fac16106dd1f8e1d68f0a8fbb1acc7a345658aae15922bcc5590af1084e01c8212842b00e410a4211807208421edc03b07b50f6601d83d887bb00ec1ee40ab806a02aa056c035015902be01a80ae826b012409a4133809204ca09bc049026d04c60248130824700dc09140bb808e02ea05fc047017d02f602380bc8187011c06140c1808e0302118c04b0461049601b81248467012c1194121806e04821c0c6b707010fb602683ec87df01341f743eb809a0faa366c6b30d991f6640c87dc8e03209438047b1904a1f8a3b4c8250ed100563fb80148f271fdc3c947518fee1d423a4c7f70e911c263fb87088ec71fdc3b147158fee1c523cdc7f70f611e463fb879a8f1720143c8474f900a1d3a395c8050e551c7e402871e8ee31e2c3b847b78fb21eda3d1c7d90f451f7e3fc8f588fa320344054767901a1d9a3cac80d0fbd1e263c487948f831e243e047b38f12))) (q (q (ReplayFast.packedGroup 6 0x2437d521f857645aa90ec04301f6021c01283e0a4371d8c3a0521981ea035290bc0fb01693b4612f8ed0a42b0c34019521380620882841c1fb2105484622e920f81ea122a906c5d7085210ea4a1c15f12851dae18483550ed60dfa905c6870c7548263728e2a9f7b1aec7de52078c020eec36e5205861a0c3c79c4ef59ef23bd40c0c18303023c7a165c2cb01e6202a901c4270875479620983faa147412c08591e49d2f2ef439380bd001204c2171c07f21450b6e17185c105b53a4e32990f89ad335a474b84471d2548060ba87330e3545560839154a373102c1e384452371422e0a4908aa3ff137c09f51fd810201f40fa51fb8116036c0564295852a17328e9c3c723a547e60fc8230a3ef00ec2058f02a3eb105404351f3812646528f8c03501d646b60a591aca25f44bc056511f83a2447a8f7c41308b60fe28f6c467037e41a28f5c74103cd0ad604691d885570aac2dc82b4a3d30c5c09151e78a9e07b28f2cebf026146360b6918c8f7713f483a87baa3c715cc2cd51e182de0dd28efc41707f947762118510a25b44b40f251dba37e048a8ecc0e7086e02b28ebc08d0159475634385372315474e20383eaa3a3052c6318132a39f098404351cd82da03c40fa51cb82da07d28e4c7790e5d45560a4907722a9471e129836ea03f06bc80f51c5836a07d28e1c08b01b602f28e0c121237f2f248dec73d03c91b1637286c4a377041c8b851b989820faa8dbd069076a44fa42ec25b1dd1216e42e885b010d46d62ff86e0a36709841bb51b1883e1442010c0190042021a8d7c017003e021a8cec1c7233942064cf9080a17342e409251ad80923d728d5c41f235303fc24551a7879a0f82799c7fd0fca3cca8d2c04d078e019a8d1c32d04454686130859aa33f054483e409b813602742e6519d89a246428cdc57307c1466622480bca32f0b0405d5103849e440a8cac44701791bf601b86fca32700dc0aa840f0df93e360e48f8ca323058c80f518f892a13ba8c6c03d01ee021a22bc45708be17328c5c5ff0dc53bde329866085ab14dc77b42cb85960b542e65189838e407a8c3c4bf0265461608483230245454e1239152a307058c268813ea303052c0858c6302612f360908bcd09f530fe2318c3ea2ff0444382517d87fe100403f802b01a945ee23383f8a2f3090c0fc8214a2ef119c7a35175892a141432f84b6a113052484440018f223c0c00083eaa2e7028416580d4a2e3079c77f8120a2df10442338f9c9da30404768516d80761034781516b812602ea8b4cc0b0a9e30328b3c09f1e3d317e62f854f18b945762e2915ca2cb2c148b1c3af158145866148c7d19760c94617515f81ba30828aec2b320c60ac28adc43701ce02ba8acc32102a6048a8abc14922ab041c0985153868e0d928a8c325207540f681e859a9d433a8411d514f81de025c068514d81c6452e04680aaa0c7156c2b09062a29306fc1724c29a29230c418f8c28a2930c841918c7ea28f333c2a78cd297df07e45f75143a2861bda8a2c0e301d6302a840cbc92101450e5e48124a2830cdc8884c178096011c60b513f812e035288ec415223931ce6828c7118e615246374d059a0a33ec2a58cfc9a0b153c2a68d04a27b1cb4099513b80fa01ec1bb5139810602141bb513782662c4427d513581b63c0a899cbbd017544c6071808d015644be0bc81e6a25b42dc39d512b880e1bda894c55b0aba09842cd808306ed44462ad85612221449e0a58132989701340248c4aa24b18f4324855d0abe13ac274845907f5448e211859aa243156c2b0825b0445447e22e90688a3314842478518a23b15742af84cd07f91be615d86f8a237341c67f854f18e9446620c83e09ddb00fc77651179e020b7288ac0fb0915444e3a686eaa22309641114baf8d8e2e845d7510f84c20dba776c10f01323c7a26dc0491a8e01340258d651aaa160c26d4c2384060c5226dc04b1aaa01346b28c251846443c11d802d0406444426d8eed028144460268d65221e197c33184170b3541fe0b1907ea21f012c12a8d54a21b095411d510b8f261efa26dc4db09c6193a884c1ed0e7a2f240914eed81060204776510784a608ea882c10d02ba0502881c1fb043d414e24790529467196c32c8a32a2030c4413c838a9c833e642c24e1d84b615d2698cd311c3a0a0c720451d891e1472859c26102d642ca866d0cd100d43fe0e68544a1fb15743449011892a404287dc675091e3e9a7a9cf531dc143e67d086c8a1ef123c78248058ab22012782c6bd1e0a3b5287ac5ff0a7a3d02879c66f09ea43c635e8f870d1943be1fb90e909de1614382825521db00b411b50eb82c2050a3d8c7b1102943a61fb868909c9260e33a8982976b16f45da506d84da09c483650e784ae0bf2174c0e505d202ac4cf87609f271a347c98578a1cb3c642d5837ea1c717cc70950e18fbe1fc286fc25b044d437620e83e0a1b71f2c40f86c2a1b314947b04faf8c9a42f47d78390a1af08742f082ac8fb31f6440450d582da434e07f81f4a1a33a8c78c50cf856a0ac410b82710065433675186c8a197196c1cc8660a193166400d80868227044c08a869f8d3e1a5c32750c781ba0792862c3230421430e0a090c1822a044c32747198f3a1c6285fc107024542f61888279072142ee091836521731de439150b78e4e04c285ac0e3006a) (ReplayFast.packedGroup 6 0x4a5c82884f10ad60f5c7ed50518ce21a32403c809100e1bb47519050a61b03a4177921ba43607927fac5f51fe94c2e2928ff2a26f053c89b528b8bae4a2a2cfc5d707073fcc797859f0a2620547518ec907054c061cd92f8a5fb14e48744ea988523aa2919c6550ba6159a417c39525f220bc9199236a5eb180c97a5237a5fa2a22417c39526024be491b8f6d105e3dc4984c52516cd48ce1ca83af061219c491993078fa2491632b9244a60b1604275530389ea1542980c39525f22dc297fc26b0bee0bcc16e52fd874e287a97dc5f705bd4be633886530b554bde2928edea5eb033c16f4eaf8a563aba786c3f709dd14ce2f585330da116ae18483af0b4a19842d58f0ca5e709ac16f5253851e0a742e64383a4a60e0a978c17d0196077280dc35d20354bbe13782fca5db08bc5b64f0d8b4a3e822d5c8150b563b2478652eb903a1f8492a52d584d21dea868c6ef1f691dee3bd837e8b3f4b542cf85a721a21af2974c5bf05bd4b9e3b383269e2315642f48f109fab155c7ea8fb4a5cb0fc41ea52e380a2013c0eb43298652206a970c3b325611dfe117877f0eda0d3a2d6c07d018a09ca0f5c81b102a1ffc3e185ac83d307a402d81ea9f6f3edc40452df82c2050296ec42109154b4613492d0a5b709ac86b526f8d6e099c213926ea5b3095411e52d78346077296ac6b10ffa1ffc413881b20a14b4e2e582e0a5a317bc21387eca51310ac94452cf974604da966c5c105614b2e2f68e92a593177c1575051a0a21af2963c5df05611d561cd82670bb21d52962c52f13dd0e161cc8384a58703c4069521f81be487a960c26b24a94afe343864e86630cc432752bd8be61b8a95dc041007e0d0a92bc15d24ad2e5e2ab8b96a5730fdc34485fb1c813a9e2f28ea6a56f17b47d052b5872619043714f298ab217a41178f28a56718542354fbb8a5e3eec3bb52b18bda3c62868d0d1102948ce3bf882921c90e1691983849ea317dc7a850cb8bee432a957c41709cd1b7e29d86dea55b1a1c29d8f40a557175c5cb5033820e052481952a987763d6629e918a87eb0fd472043b7876e3d62766cecd24054a9e23a846aa5331a1c3009298a54b14ec37152a38a7a42aa94cc53b25314a861dc8702a53f1a1c272529d87723ae294dc60125330eec371529784120cea803c559200d4a560bf83c28e0705fc7fe46e98dd21c0a949c78f0f593d961858f64a52309d4947c3b5071d4a36185925ea517109c3ef52898bde1f7a943c05300aa1612942c5cb055d1d4611887510e594a0e2eb843d885210f2940c1fb047149fe5e981e6a25f0234071912ea06740cc098527d8212048a884c10902a2442293dceff03cd49e6383914ca00315648004947805e00c44a345658baa159293bc5590bce1f7a93ac25305b5400633c87fe840f0c3413682068ccb19948004fff876a3ffa806c671201949ce040807b05f949c607c80b4a4df176c3ef526d84ba0bf2935c3cd08613ece1d08fb2a07f01f481f526984ea0e3a814c3b72051499e12e837487eb01541fa8032a4cb014402781dea4c705841bb526186ea0d0270ec5751c3a087a7a7c6031e9d497e13a83b507253e564c1848f0a5e3e54413525d8bbe1872162c34f058a1d6c3b74fad84da3eb209fc161027d496e13a8d82a4b3031c2355257821a04fa92ac2f30bbe0ab41049250a4a716ac78c52518ba219642b34fcb88523f2c7da4207842e081a927c17f249b0c2c7bc524b8bbe09bc1565249a17a3de411052478bee09ac17985df05ba3c0415650cb84d6177c2e64fa19f423c62805d0cb1ece402a922c35d0ce21a3a799c5591e6543262cb90c8a05f15748174ec38a723b0a811c6bb2045204e2ac8812902310a44084ea78d663a9a8ddc14b23751eee0aa87baa34b10148d24001809a00028b8c15122e142ee0a990baa10f106c8434c9f8d76327a1e8c05507a1442e204910aa3a3042c8e84e938cd63a4a921c14b03cd42d60a590b4a483055c863420d84c2083208fc037023d48de1849236a46b17e491a522b82c648aa910c1532441487620c921c928701444a1518582a646128f9c0e123e546560709194a33303848cc5187829e461a8a8c24322a148fe0a8812088e31024238523d829e42fa862c24b218948ee3368f7aa45b058c9164f0984b63c223c4c45d0f11489612d9224a36f05b48d851a381de46da8cdc259234545de20e919aa077090c81d515d8b664572899c1cb22ed20162f38804a0f7104c83d40bf81b602fa81cc25720713d263398f488af719cc2bd47fb82921fea2e3c6730b8d18ce34386328fc71adc3f1475f81be0bb4899875ea2e703cc8b944db808e136a89fc0ef227d42ae34290aa9f8319947e04f9d88223e72166c5b50599160620885809a7f010469f52398c06033c172523784ce0ebc1bf52358d0a3902753c5591d4e3cd290ac30f24292f360aa8bcca00b0bcc80252339eda208436052098cfe4822918c1f303e2021a833c5310a3516962ce85a520cd3dfe12e8f7ea45f0f8401580b4a217053c1e384bf07ba442c27e522d89aa0502915c4cb0281478e209845907fd3c2620e91e28f130744784421383f2084a057c06500ba02bc3c483da9e8f03d422e81cb1e8d48a62db846ea44f180c23652258ae6088a003c03b0f1616f400383d8a44717042e58472a4430c8c09246fb8e76)) (q (ReplayFast.packedGroup 6 0x165c2cc8086a737359c2268e90a7333a6c74a84471ad94e5e036807124121444343849527114e56291847926034c049c9c3d30dda3fe476f53918cda1a329c7c5f90d0a4a1a79fcf4f1e7d4e3656483ad149d2176020885ca717105483f84d3005e0fe29c4c05100aa13ba6fec5491bf947d602a91f4a70f05848c45385860240062479000a70717b436553818f8618ac76a537f9e6a3c5c2bd537d88260ff2789c6791e251dfe33986d08cf719ec3bf537b8aba1a241fb85fb1e1a193c2c290c1184510be21780cd08e54de62ab85d11e4e1afa9bbc8150d854dd62ae855b0b354d569aa8814a6e7207475bc7e1201d1b2e36593730c4a3ada9b9cf190c3e1b2a872c67721c94dc62ab85d3084e16ba9b7c25b04414db6188827907254dae3338343067e09647e34f138bce3c4a9b4c48f20cf14bc33a8fa6903310ac83342c38586206204cc09900654d9e2e88f36a6cb199c020803f06814d8e0bf8f6488732e8421c52618cce01dc020803f00ea498273ec54d1cf92b56290852715a94d86290852717592fbe0258beea68f1f7c9a3535f9ece1afa7c9c66f07d2179c7c94ce58cde33929aec39b144139062f88e40a6b7105c1fd50058bbe4012968c6b725a14d5e2e8904f1f693f167e28acaa4770ec49ab50b7903a206c7b487d10af60d1c91d4b2395aa0e0c58a4aeb96460e0c5754773a16e1dcc77753598a562c529abc3b3155d4d567518f3ca6a70ecc7d053518bea11a27d1c7c31f452e567578b94a69f0fc42345113a22608ca80bc7cb202d4d361349288a69719dc36853498cee2b1a9a3c81d1f694d162e88f04974b14f45d253438212476e0a891da87e70fcc72045ab8cee16aa3e2c7c50d813eae30a8faaa1df17ec87753418c221732225c44b0e354cfe9398f6ea65b10ac996533d8cbe1ab299dc5ff08d14ce620a83fca66f067425b4f0b8bae189c30f8f0b1dbd4cd678d90170d9a1f2c31392f6a6671f543e983d31d464bdc31386cca6631f142aa47d78bbe1f5a997d02b2115473e21091cea65b17ac7ca52a78aa20f8c953532b8a7a31da994c52f1e394c9e24a850509d14c9631186bca63b19fc3714bef84862fba850c72b0e9e428297cc08b01754bae0a1813d0d064302973c3a520a14a3e3908122a4ab05fc92f4825904a1df2928c22f17013e3e35a8f45091e3e3a7e2cfc5170d43466808a20a0db005439c8172a0a309d40bf928ea08f34041ce820f25ce206a803d019252a3de27e2c653167e3cbc40d87d107022c3c33892450d1e2a2c1ab8fb78746315609687018cce3f122b2c48f0a5a3b5228ad25118aa3ed2289c40d081e48321efc71d22990e061c18381263a194c528851307be28842ec839b25c21982289c3ad0706194c1c28a8a87bf0e0c4998931263a194c09683a7043a2dec2e883df06ae0cec10492f924a10f7e98e8383126224cc10e8b7b0ba2194c3388fb6843b0e9c0968fc1043a19941ef906c8877041c37e438187060e04545931d2456194c823924487030e0c98e865306121adc338838116ba10ec9758a210bb2198440d88150a261c0480385571702161c5bd443b8d6e434421d8513891e2da221dcfd516f50e061c1931d0ca60c2435b868b092a2dcc373925525d628842ec82670cc2207440d881513d61e843e88ec907022da42b28b7b264a1454289905109e23f6c1eb8b3f08764c242a78b4f0a7239d40d18e10a64b194c330881b200e161c5c04565a63a0e0c329925525d628842ec866110361f4440e87e1092a41442788fdb07ae1592975c26b074e4c8c59f8b7b25d63a9292ac395073643445108b7b04d6174497c9254a64709ac17983a721ad4c860678b4ea63f10a43ef4fb79f6e1a3a915c39915153d4635d8f50a1f7149487d45338cea14ca36fc6870dbd403e2ea900e822b0454915519b83fe466a98ec383170d08762f083a7025a3f0410e82b30cca0f7c0589214905f20bc91d477f86121dfc49c4f0f84d23c3c49c40a3814649aa868c39507320e6c54590d114414c6e20f848aa633096c19d5317840208fa98ac3d30fed131e0268049098d4c4e03b8041007e01d41ba833a9d97033c7654ecd884e3b32984c47924054c063ea8550a5c33d9c49c47b19f6a1ec43be52db86ba28ba49cc309127140c608390309fcf09a41bf4f0d8d123c322b5cb430a4a2d121c1c3830ad63dc47f39301142e149450a4fe7a6122dc2417c7d924650e0e1d7856b1e6a4b6c3388f190b3a4b847b8882f06120e0c2cf8b671fce4be662a86bc870714945b8838316694b6e329865516fe4b062c38b78a1a30bcc96d4fe796ce29149608b608b3f161c5b1456b875e19c4184856b26023f9c3298a150b3e283a7f3c56b0ca60ebc33883091fce4be42cf90d1166d4be62b58fe721a22d827f3d2f90732194c41783af0ce20c2498983571fce4c542cf8a78a62b20bc33892f907324c4c1ab8a7f1fcf04b47f353138ca620a43e8868ea6230f2c1f0456b96e22d9c2b58b5b104e0f4c7a28b3c8ad72dc4988812d16ce149424a882707a620ac41786b726260d5c19d856b16f2087450f8267167a10a476f85db0c561f7c2f2858716fd15ae41487d110561f8441786550ad54c4e4148671104e2d9c29283d30fa22cf476f86230d1d4c465449307105145260e09148a61f17d4236529781c63d722b5c12d06ae) (ReplayFast.packedGroup 6 0x3b41764f838c2a33ba783c1b703e93bb61228bed19513b6625c855d0abe12f42608ceb2672339a750c1b9036e336c19c8c1c9a0f03740718c1d180e073c169809701b20342671d3c319cd332e0af93ba8533192c31a8299067e418a623c19d18d930ce0cf8ccc983706846034bed8c2e33ba461c151024523069eb827f01551d7e1e88ce68e1f0a1c81d4547848e0d2c11843398aba158415b82c1047e326216ec91f201e218a0c0c2552759022604489ea819716ec2e2837e811306040658089075616ec2e28a5105ba0ce41bfc04f00a60b9216ec5bb0b8a157476d906305b90ce60658d07159602242e2855b0b6615742b0837f068e0ce463f8c931d420b6219cc0cb0672060452885c50b660ea41798f8286ff032c6838339030202241d58a510a8e32ec1d482f318350ce604483ab0b8a192c7834181959602241d585c50c960eb44f58b0f126624c40c040cb959602241d585470b8a192c9b280cb075a27ac5878933030349441c940cb94a202241d585bb0b8a15740658edb05ba0bcc9eb40cb8a8e192c31a93b706810226565905f17da2944065808912660ce430b81808673156c5bd8b87019602241ca8b0f06121afc40a8ec906fe099c1798a20830316cc00d833919c618f431a85470d5a192432586432192248c0b481810e1e06ac65143398aba1584128823a81971d7c2dd85c501960ba416f40cb81121d7c619864b0a8e230c4608a8b0672306c1e085c50b7630ec2b0855f0196049c0194c33918602241d18a8a91834d9446043398a8e192c31a83410b8a16ec61d86490c9615742b0855f1db60ce416f82dd0782032c0e781c92081230e5c38089072a156c46183a516f628849b986be985300fc2b0855f013e043c0194c1b8b76171417482dc91870c5c2e285bb0ebe30ec04485470b660ea44989121055e4f340d28c3305d20f040e782de910b0c243bdc2670ef51d7e5f68a5086b7073c08d42e98aba1584886408997da22140448cca85b32a2c9de8b7a8113151c65d88c30c9618d41748c4705b24d9419f8f8b021a06e40e78f1f18d6306c044815706b3037477a80ba85b30b6454542e98a8e32ec2ae85610696443464942d98a8e32ec461855d0ac20d641ad8c93047e0b6476c8edb1836329c63f91610ebe31647768c030506022c174475f81261d7a1adc54719760d6c18b855b0ac20d2c62393e727c602040ae822318514f9e18b8547197604348908c28a7c704f40e281b9039e31646358c1b27c303748b58ef5977a325639d81e49187014402993e0910b151c2ad8c951dea21ec4619161138e0e741cc8885120d3bd664a8d079dea2e1a64ac5470c9618d4096833e97db15742b082b7047e2fb41df8d0719292fb615b855d1a0e15742b082b7047e32541e193e3072a192c803855d170217a42ad8b7b056e158411f8bed144209945c3937916d210a459f53e38b8a192c2b0855f0722061c0c28933126200ca9f0cc470696324a9efc083010a0dba19ac1670669441e2ae8561220d4f061fd8ce6a5eb18d425b5251830a061c78f505f9f8a2e12683cd0714a122162e2864b0b660e440c78884a07b171432593c09efb07341c84d07a4a22b2a2a3c54716e5338e2dd85c50b660bdc16f80f50c39151e671903d0d4e1aac2ae856104c208ec2dd85c50a8e0b7417280f31a0e3b7430c911a9a0f16ec2e282dd0c7a192491c935b0c32446c8a484e527bd151e671903d0d4e1aac2ae856104c208ec2dd85c50b2e417c30c82df0a8e4bd40ea81cf132e4f7a2a3cce30b8a16ec2ae856104c208ec82f861905be03d49e7903d0b2e1a9c3558021224a341c63a854b1a1611742a3402182c200847be53cf837a3b7282fcce3207a1a9c35585c322364f3c0b58f6f20be3d3c9f093df8872342a671cb73207a1a9c355855d0ac2098411d93e306de338c52893df2236328415c861919694f9658783ad1595338e81e86a719c640f435582610b8a0efc1e193e326c60dba9f1c6490ab6157c31a808302ce0f8425b53e18c7a19240e081b909d14f7e81e836d0d4e16ec2d993e10c3a03fc9ef53e1a07a0db435385b301fa4f7e49990c8a07b1574130855b20794f7621193d8a7b709849d653d984be4dd29ebc55b0ac24eba9eacc8517f610dc64153d398ce0a0463553d1970e48ac58753cf8b7616cc353861c910f300c6668437199d22161598887110a06029e6c6490b8a192c2d985610abe0abc0d280b103264102800d00110354f2e80787958f2a206c6804ef5951624c42dd85c30c9616cc915839d161e3bd451053c998ca31a418f8c6a997b0e4c1d44c81994a31f41418c0098f7092c1268c7a9867320465e832318654f1e31e86350c2a1ab29e2c24d01d20bba7c4c55b0ac2010412b8f8904414f0e2ae855f09a60ff23f3c39d0fcd4f060c08390a77f451c63553bd841e2882608cc8b196a0a0c60853bb837207d29dccc8b198e0c8c61e53b783520cf29dac25519f14ece31e86490c96190c31a81b90366328a9adc55d0abe4d6a9d8c52116d10a662ad856105324ebe12b822087bf31b46038c5b01c605441ef51678222459a1a7c301069d4eb62109374a757038c9d4c15103c94e9e214842b165d3e1620f8f84a74b393c71182831a7148a62d89228a7471bd47b053a18652198219ac33506dd4e7e40085c91009415e2479056a73b)))) (q (q (q (ReplayFast.packedGroup 6 0x15842af803d01310cfe04f8ce90ebe064c0108cbf02a6001460e829f0e420474325863506b60c5c19f81230212065c62d435b8042047414c8ca9008e32fc0a980370ab615847808225193209fc37c4005853e1c840288021197e054c0028c830082459c62d810902460c5c8904005853e1c841ad8ca9013e33a43af819300a2008465f8153006e0c8c8c2812318b6001400791670dee00f43a28c07050608421adc051004232fc0a9811d0532320c19191850246316c082835b22cd0a7e04f8761053d0b3e12882cf19f10a7e01b809f19d2064c0108cbf02a63c0c0258c99004232fc2ad829f1e02320c19188a6853f0474325855d0c6a3b6c1a041938806103c2038ce319d5027e0108cbf02a60474325855d0c6a064c62d8109053e0c5c1a0812305321c6c6548bbd013e307476d921f1931027e07a819318b604240108cbf02a60a7c18b81230e461de408e864b0c6a0d0404f855d21763b6c64c91530696336c6248bed199631b25f6c19318b604240108cbf053e0c5c08e864b0c6a0d040a9812317921cf414c8c32853f064c62d8109004232fc0a98cef02462f2439e8bed18da0a7c619cca901d207925f6cbed1db2320c0c98c5b0212008465f815319de048c3908709195230cc60382831d4130ce6548ed91906064c62d8109004232fc0a98cef02461c843a48eed050230ca776d03b05d30ba464c4ed981fe064c62d8109004232fc0a98cef02461c8c3bc811d0ab6158414c82231e0232a40408c991dde0d2c1a38c492776336a750c08d01ca02aa677c021197e306e19191211905064e0c9818d18d9064e0108cbf02a6047460d80e901c603746548c07183a0a6401e8193009e3d1c8b3916119da312476c90309837008465f81531836079204fc24d013d306e0108cbf1182320c8908317004232fc39e8bc902a60492460c73d17924882010ccef0c2a00821efc19719990f0e04580aa86b701d40e1813c85d70b4c7c6429f8c3633ba04fc6191951008608e80370c92192c2b0855f05d6441c64c804b0ec20a7c6548245078631b40a88c1b19b63a8415b82bb183a013c010809f007a03bc04b803306b6034204fc0210786441c64c829f1952091402582eb006e301c46083de80430a7c6549107193200dc02580210ec209141e18c6d02a20bac60d8cdb1d420aec60e804f056e2f242b0855f1f1a027c0398033020a48fa750c2eb1ead306e122804b05723d5a1e1c29f195200843b0899f183623048a583c29183156c2b0827f05064184641429f80421d148838c990ec2267c7768c1d053e301c04588c118da02ac13f93d71d42320a460ceed183a0a7c603808b0042441c64c876100960bac674899f006e05444608c8323f6090c2de873f0e2602f423c81e6853f3bb460e825d220e32643b0804b05d600dc2ad8561207203e464182431eca0a7c0c982fd18b60adc049819f18da05442de871301753d962b0855b2072320c0108bc9199a0c940ca81a118b631b4461c10911853bb601087611792013c7b28c831dda31b40a88f83007a025c78f810503563334820c32502453e0e01b910719321d847b28c8304860bac0258eed18da05442de873f1dfa301a7b2c04f04ba00844cf855b0ac20104888822120720c5c13f8c072102452c0a48c5b22ce3122776c0210e8a441c64c8c830342301c750c1a3199a0a1c8a8476199d21d7e07380eb180e068463642eb88060baa010d10700410f0e0c68c5a8043047401b8c990096008462481491dda0f0c37b875f19d2039c7508c068ebf008462481070ebe1ca420f84130ec233aa750c64b0ab6158407680eb195231b412e9039033e05ac772475f8042312439481070c7a192c321855d0c6a1d7c675912507a21d868c38ce68787100c17583c30ebf098435593ac8787100c31e864b0c86157431a8ceb081244943af42eb8ab615747508ce880431c447c18cdb07860bac654802100f21d840b0926700a24e72683c0db25f100863b0825d02c2014401080870372073c01e8c6d183a301c68392f88ec315742af807f01e6040407c8c1d19d2301c05f8441088e4f02175cf8319b6058464c804b006e16ec2e2855d0abe0b9c1228f6505be073c82082eb00fe032407880f507f631b46748ce702a244aa175c1611f06336c2e285bb05ce3d9416f81cf2082326412283c300961d8401b855b0aba432463681510dee100c17591a0a19305847c18cdb0b8a16ec1738f6505be073c0fa504181b203a40fa8c6c9ecb3e0c66d8f6501b2039407480df180e31b460e8097037203427b2cc99048a0f0c7c18cdb02c2012c3b0803720823d9417586f702a24eec63642eb85ce0584028840304c21a9c0438041007a30441754f659f06336c64c804b006e156c2ae8f650dee100c8d04f658b8a05440aa8c6d19d606e48bf83bd1eca0dc2820c16100fa0dd43538cee87873e0c66d81611932012c01b855b0aba0adc1e18ca9048a0aec60e81cf027a009c068807f01b203c407a8c6d19d2054437b8ea1881e33ac35591a087873e0c66d871104ba1fd418b83c31d421b5c6774ea184ba482482443c3856e02241e18ea1039e074c0e28c6d183a33b462d8d07209614ac8844f8382c232641d58f8306720ae460e8ca901e64104044825d056e0eac936836f1f6648ea820c6c524cd3e0e64c876117da32a41228f8319d2) (ReplayFast.packedGroup 6 0x193425b477b8ef620ea424c52310911dee1dd86c48ef317442ec88788ebf194c879474b8bb21dea37cc08b01b6003c97c440180a6013c2e585bf05c90f461bd8172867f1044988411f830a0c4c92f411b806a011c89a409fa18a1d2c8c2405f829644b200bc017034e005c0ca801701a21924325811b00be027c60a80e101be047c637409f8342005a02fc03d0ac2157c37c401781a200141eb86490c6a027c072801700be4cdc633405f8c32017a0b2c19d026f192400283d725e9017e00b809f01ca036c07380d101b200141eb86490c6a31bc6268c21195a0b3c64e813719820d2c0b28cfb189a18f432481f5037e017a09bc2cf193a33ec626863d0c9205ac9e781f519ba06fc1a6805f99fa13a425e8abc802f027c07280db01ce034406c85c30c96017c6378c21195a05b40278017067e447420a813704ba3dfc77d81f500823b9479f83a706dd04de31e864b0c6a0cfc321855d082a0f4425c809f01ce017c88e8cfd002e039465680db18420b3c64e8c4d19820d2c07380d118de05b406d8c2100b6036431e81f5037a06c409b8cdd1eb2317439480890216023483587350a4a458c0b9433f802e027c06d80e700be30840688c6f02da039465685bb0b8611a40df8f6e802f017c04f80e701ca32b406d8c2101a231bc06c8423059e013c0b6855d0abe0fec00b82d384be021a00bccf3189a18f42dd86490b8a005c06a80d322924a6c67e84ef01121304453895680bf0b4c8d580050c32027c07280db183232fc65583c71886017c220845d196213041f587991792422c2558c2c85a7027c07280d1023f319c30d8c74813f0cfc60480d117f21d7c08f911d037e2fc40708c0b013e104c892411f8ebe0cfc6048bf501a22fe431e85bb0b8619242ae855f080213a408f841507f61de45f882d308dd273613f82b705f91de602a80d117f215842af81bd175e03340678c05006601dc67c8bfd069a231a200cc0f0c7a16ec2e1864b0c8615742af8635013e10041e88c0b08de3d3c0428415037a33e46068c0517fa12f42a4834d15bd1d7e0688bf9033a0cfc604855d0abe1d7c6078779013e2734200477997e61de45fa49cd88ce302c0708bf08ef312e4083805b20f11d7e19f8c0901a22fe406c863d0c92147c3af91cb09d11d7e00283d70c7a192432586430aba18d41e88415096d0cfe5fa863d0c920f8c08f8bf3020e0cfc28f84ef0ebe130400283c7193627bc29189ec8ebf130428f8005078e0f8c0688bf90c7a16ec64d875f17e206f437188a701110cfe08f80d117f2303c19f8bf1037e1de400283d70c9218d40b684b68ef303445fc80d903e90cfe0708c0b05a7037c30c8bfe823f03440ce8bf881a3320c06886192289034664180eb00b6036400283d70b8a192c2ad855d0ac218d401e903905a6301c0d58c85009e025c1678ccf1e3e3274082819518ba0e4464c833f01a233341a18c3919ba1c8c192837b0ef2047c4e6915303a233041068d0499330b4c603804f007a025c64c8f1e999b333c01e833f208230e264dc05b00be326a65fc45b197d331658483af158932fe2ae855f23c90b4e30c8c8281a3073c16980d0993319243258c989937326c0994ca9878e0faa3a8c7510261326e396879107d5320e07480eb190632b264cc1a7023532568cf8bc90e7a07a2641c615196931b63c8872098b740ac8eb4c51821245c23d9c4071e050ce693d8124800b0ce4002470d9d7e455a175c0f305d5121638687b30909312608486fc988f09843f7433f80a20cfa61ac15902963142619c04d0096326a614ccd116e130760ab8cc4983749fc8b54c0781d6457a5f6c10b226d2ede1308efa975f192432581b70362046a58bc5bb0b664f6430e4a25829240c2453c4410a562eba3afcc09089a303a38bcbb7144a0e6c58b443b829210ea1b3c7530e2d0ce62ad855f21b9064e1a588d282fb196487d410f8e56461a053c367175d026632c93568043057c80f400fa0e202aa002c005186a00fc01080a70132043c007815d021a06440d38c8f03a204f2087c63d0c92014402a84ea8197042c09940a7800a30d40539257001f31240028c35032206740078c5a814f00840028c35007e170c2e280cb00a20574086918903a23c7c0d380a681973124065875f18b5032e0108005186a00fc087819302fa073478f8c1d19b6014c0658c9906721d861a6888a8ebf001461a819d001f003c63646f9809e3fba1efc7271929003e0a58005186a06a40d38ccd180e038c007914d06b7267c8de433f821a3c7a174c37b16090a7e0e884ea8043001461a84ab004233b40028c3519d6152c6234021800a30d404c8ceb032206a40ce81a718b633346368c0702b200820c9c04f1851027e2ae855f26f9026600284ab18690086898800f84fe0a1c1428c8327ae32a2002c005004232fc08e824d049632a414c8c82800b027c0108cbf02a6001462481070132301c0c981230ec2003a0c9c021197e156c2b0831706460c846418ccd054a089204cc0051892041c04f8ce9004232fc0a980e7001e048c18b8c1a801f041c0248ce9004232fc0a980370aba157c38d87210e4e3c0c201840719ce0ff425c813506960ba2002c09f19d2008465f8153006e01440c9829f0e421d7c0028c1d008e1bdc3a2833f19060c8c8c2812318b6041400782110132301c14383de8133)) (q (ReplayFast.packedGroup 6 0x23f62028ca891f3090c8fc48f381ba45aa24dc49b25c923be3338fbc867b199c19e43438cce0d0a458c495116123ae3588fd483d71ad40f548e38d1243ba46ec6b125150e1632d838491b31ad494448d58cae4032468c03b2349006e2928fa6801b0064211825f1761001e8cc854d24fd000e21b80070e0e02b4001800d00351ece07587b2919b10dc36543a18292041c26088632279010e2a48042842f27a44eb839b1391060e00c924d0742199c09681831d82085c7a148cba6aa3cba463ceb7105523163449286917b16c42db846c917318c431b84ea91630154028850511571a0c27548a59b86111c6e3489180aa013c7058d4d088e381a446cf451df2200204fc1f9013d0d063338340910313447e6487d82c204f40a184e1218121e61428ea090df00648e7486b81ba306a433c15311823bf2431c7150f2202f400683ea90af041c8c34851878e10141ee484d84a6059c197836e8feb102c01d80eb02ae1bda3cac03501b61baa2e4c45b01a515e624a868310d512761f49052885f15e42e4844e846b0064301868907ee1614765842f046a3ce424e813b09dd1b2e07191d68afb0c041ae8834886b03d484742dd80321904326938925ca00ca169c7f52092199c9754077838a3e0203ac14f026501ce00c82d280cf0064768404382aa12f427d8b110ff5010600c80511a1900fe1a49156807b00d407191ac803700ec21b840b00cd0066039803d00322244475803f003601d403b8374807f231c4968935007e010419d839526be24e200dc2dd125a24d432c80730086006449886c52412006c48486e5077a147c2ef863310c6244448b839b1ea50b7603988ea80f324e47b38ea480e701cc01e401b8dca006a01ec8a5008624c403b80750d960ddc4968935124e01dc03c85630b361e5447584350c2e183416e803d008215f221ac435118e1afc41dcf8724891e5634285d10032224432d900b0be60eac371883b0a3e14ec29e8baf12191b2e496804312621644372801b0bbe0b76431879505b910d636584349083390c69482871c3120d632e90028fd319bc7c747558cce3b02021c04312591b2e01f8041063e0c846c04435807e010470d83251b210cce1cc83b110ad010e42088350086218c199843510a2340440a8ea31e7a237221ac435073a229221ac2650bda242435986bf26f2207421487e10d9610d475888b08d971afc40e8069121209942eb828d041e2292199c0191122010c484884100e6175c2f6833310f223f4132839b0d950cce021890900e6218c32c85570bae1d54462867707663aa447c4043807e0104199866700860e8476040438666177c42688eb00863f0448485d70032247c3f48890909b199c01f804100860e5495d833b2626193400d86a9096d0cce48485d7066620d4426900b1149213642688ea8667006419983b111210cce2ef801910ce0ccc44648678766231a42bc26927051b2e1d886ca90a70e6c3654851908222e2426c5df066520d600c889080e7199c440401980e6247c2c880188877012421d407380e620d2422c3d31dbd20d6484892d0ca319647974073906a0064021803f22ea2054751884d0ca201d4039807700f23b5c42286510cee1b247b088510bd6259a422c84512ee14944b948518ca219dc7b886cd1ec221441d588ff04ea48e2426c58b00312116294852f131120d600c8043007e45d440a87c311a2232c46c8f4511a920ce2978f528fb310a47ca40198032214c49a865111960e0c47788331156253c180835d0caa411c42b88668033215c00c8853126a194443788d5070623e441988b1201e1f6492248338616498200cc93510a620cc00c84f10caa1944335868d10121bb479789a280331954328803f008620d44af89a31e5e415c40a89771d46125425b86310032268479a90b711b1006603a801907ee4bf47cd48359e4a268a419c92d126a19442928fcb02e2214c7928833108a20d44798383119920d64298651109a497a419c9350ca214947e581710ba6214c335865526160eac7dc887d117a20d41c18832917b0eac429865104ea0e4c426c639109921f649a8fcb02e21234328885310fa23ac1c188c690fb033c03a803f008601e413a925f071e18e425b81a30a2214e40ee4853926a19445b789bf1f6a207440a87e10f863a8c42b887d13261494790817111c63dc4807890110a64a3445e49359082247a426c66b007e010c3298fd1103620543e887c30d1a339427884b7091a125497b8972909317ac87c48418082010c331897a8ef7155c6434779850a385a328c9310ca21dec3bc92a910751de603a803f008601e431889ee8ca31dec0208043125a194442084950ef225fc4b589930aca1f2c40f8fb512f626aa3bcc92d108212543bc895f12ae256c2908f2d12691de6420863f0ef2147c94d884910991de64968841092a1de44bb89891e5a24f23bcc92d0ca2210402186530c7e01043bc897b8bba15d24b1c4f50cde1a42420c651125a1dec03a803f008601e425b84f10a224a644298845109a194c4248ee310811946496877b0c621944331883b25324a6c28f897b0ef225fc4b589ab12c6264a4bdc9771312257c4ce8963891e4d123bcc83b2536147c94c8bf1131a258c4bd90f710ae1de25f8cfb510361f445f88ce512ad2fc62e88baf922243dc48b49ef8c7e1a1c28884b6914f) (ReplayFast.packedGroup 6 0x3c2c59f401b892a128c0c1877b060a006c33a8a8d098e2a4a00dc305030629fc24684950792128c0c1877b060a0c1c00d865906360c642c88a96863716445474319891a128c3bd85251f46205400d8659092a0f240c18305060e175c3ec8f1b0d8617b436683950756164445d8a33127a491c668430795322a7c54885750fb219642f28aa90b0e2ab2182c4a30ef60f2460984950c9a123432d83050b5215d45e18b930a52175c7978ff3103620541d58ea30d92169c2f687ff14c20c0c7fb8b20860b128c3bd8c13092a123418283070cea0c642928f0b0b222e2218cc59117810c1e32d801b060e14a418c8f2f1036205475186c90b4e1ffc180859115d10c662c88b90860f196c00d8b50860b128c3bd8c13093e125424b84a5091a25344758307060a3ed440e87e10ada206c2e8865b0a2a0264807831b063a0c644c181ab0346065c2c591df14ce368468a8d7f1aee01341e380e3229602343744a678d4e18546bc8d8f0a9e36324c1cd950d4e362a3bdc18309460f2424a848d13062dba18dc31b0ef5260e5a98983153a419c32c85911549260e32d906716bd060e53384950306260c2518b5f123a2cd4560852f1e363dc458283a312792a862f287d894cf060c24a8b52930719dc33a8ade8307128c24a848d0306187c33b8675159a3cbc40a87c325ee2b724a6c67516a22cc4263c5251e15060e32683c90946131c24a818316a22ccc2c885290bae2d8432c8fb51fe620541d58ea30d9217b45228ff7157e3dc45814183891a006c32c85250c9a12944a68645074e199478d89211586060c7b88982929b123400d86590a4a3e8c40a863f0c8a175c78d86c30d923d841ca85e3129a260c49e92871249260e2c88b06929b3dc4349c39b141119162c88b368b53187c33a8bc30aeb14942ba44c7892a12345b28525098e19642bacfa721f63c2c5c544c796ee161c5b28b3b0a4a3c6c7b08b7c89874a1c4db44a3892a123432684a3098a130c59e44c58a5214945e244c3891a193424a84a309861f2c97b8b66898712544168b5b0cea1b343648f610bc62dfc1d5863f0c9a4a1c51c89bf1fe1128e5e58bd7173219d4593842913061f2c4168f950d9a17b41d58a671fee28e21e4cb8f091a193424a8b8d164e19ac24f84a3094a16a44158829104e20b47b487b50fa20f4c378898309ea154c2a884c3098a131c5ca847501d60f8c203814b079215d476f894d068a3d243494575975a33942fa89990932192432286370caa195c5ee8aa10bba15d410c8973176225ac050846c972b15945ca4b278a5214bc5eb43c98cd61a2c4c184f50aa2130c262840707922f7c2c3868d0caa2f721e4c7f707920fb43cc86e71792422c6d3498397ae3b7c5cc45a98cd616a45eb852f13061b342f683ab14ce3fdc593838315dd16a633585290d921b342f683ab0b52298c7fb8aea8b5319ac29486c90b523d8427a8d9f1f46145c3e987c70aa615443da80eb20a61314203814b03ca1cec39e879717920fb484583c71b352e365e28b8d17964bdc3e5882d0fba32a41d585ed14ba3fdc58f838315c52e3e24a8cdd16a2339c3298829104e1f443768f2f19ca2e3a673cb5f0ca619ac29486c90b3a43ca671c81b0fa2339266ec65320ae1254335848d00362d4a66dc281063e27fa666c08d02e532fe06d914a996300d40728f02995703c48994ba3869207b45d18930995319ac29286c899470e4485e864b06262ec264fd23b146a0ebc51d4c9da3b210dc8534751821605d2367c5250fba1b3436787cb2039002e12290a10e2602ec004800b0ea1326e0dd92569933036c93f8d06991f095c19e48138cee1a0c28289c5092a0d5c1a8812f10252be6209845b241d2bde266853e8fbb1494416902715ee207c36686cf0fba187c2ce86bd15f12bde2c58525105a1f74292882d0d9e20b440f85250b3a2bdc80a86cc95ef14944168af70eff17943bf4c87a4122dba127c24f2501003e8e1808b001d0d9e04d80b4846323cc1b3823099071ad498f4c4d8696017a2b6c039007617442b64c438cfe1ab2616cd171a7612fc69b4c2184b20dba60dc8051e2e367a60cc3011ed5305632d88328a670ecc299456d8cb215b23b9c14d06921dca607cafd073229e2606c10b02e5302e15e88f298130964169c16103720b4a38ec0e5048a1c747504c07a2a20c943a4872112011e9e33c83e90bce14b4215848f0f4e113a00cc0191f09301600c93b297ff006481e4bf580324e725f8c01924612fbe00c91f4843b006410e4bb180323fd21fac01907e9250e00c8942975f00649024b11803248524f7c019219d26fe00c8fb0935700647d749a3803240ba4d0c0191d85267600c904493270064811498d8032327a4c4c019194525fe00c8c8e814b0064052497780322ec23fcc0190ff125ce00c8f3892d700647a1496780323bca4afc0191dd100ce00c8032810f00640434533845e14ca4adcd330506387a4abc6b9257d253e00c864706260c441378ff48a673c4c78b8532927b00647d8864d1f5e0e2c0b883ab1fb924d62ab865d06021ff2498c14d02611ece02687b28087103c021405f8216017a496c03917dd249e32a8f92923f149499949178a4a4cd2488c6b52699243632d904691d7196447542358a7208d2484c0f1279d19ee1d6867a9203052485f48ff821245622e4c0f50b91))) (q (q (ReplayFast.packedGroup 6 0x11aa102c205077d15ae5e0856b169d1d46049875098b7039c62d4d1b8c064b4c9134589867e1624474428185020a1468d4b8b97164e6c9cc480b81c203b46ac400b9e0e002a16bc2d710153c7e12582471c293bfe77f8e349e2f05440a58d749e2705440ab8d909e0f372471c834b1cc53c0606e80e31a253bfe1a58dc49df745546c4431193f6287c506900b13fd061e0c38311006509ce7b982729df3080411b4ef58292054c6dc4ef38c6a192c32489889de3052c0ab8db88017393c71c8e631b92359c06f814d00153bbe1a6834b1cb1308e6e08db5068e36e218aca17073a2a02102cc23062a081416f407381f201ca776c24d1eb93ba612d8f9e9dcf10147ae4ee581e601ca76dcedb14d20d022c2c585246a080c773456d8ada3f225cad10109462e522b6c56d06753b66337866d16ad3b5e0b691c486b7058c67342a186b602aa148c2a105213b4604290a491a3001461b8c2f02ae2342750c16f1d412a9688e8aa49d9716cc2e282b29d870a4c15185cc9a9b16dc7e745b18b624b3269fcd3f1a993b0632d8a869d7f10541ff4eb7873a283a153ca6f073a282214ac2a705293aa62db92849d4344e42884a6b806625ac1ea4a63a752295677f919e80f329dc5378a89150e28bc03c8a788f4f295452e8a6b0f4e298a624c151189135e612c83769a9b35346b7814d1af13a6623584151c2d251e20a8ef087f7251c1fd4e51812633b24a3c55f128d10e621c8ee69c3703ac024814b23ee47aa6a1c0491a85385e2ff846f08d610b41fe4601a15609ce30082729c170f7c8934d3f82a234fa703c14b259e07926e1d08b1b5f2f2439e93a89b5b20f47ae4d9b8642337267ec32119f902fe3ca8bbd017d350e02580471a85363e8588bb4978f2f1c8e14d8d977a470a49ec54d0a9e39422d5c5ab1279362e07380db1acd360601b91429ae742344794d71811646626a6c15302a205246d64d4b997232d432743c39a720f0c6b34d1da2b602ac0458d62971f353c68f808b171d23366eb8d29119a391a05ad1af0169344602980869a1f095c12e833a96532ca468880e701c2343a688cd1d01b6352a594c0e301d6037468849839652260a69fc157029635c269bc04f01de021a698c9d7075e27aa67cc12d19f23fea674c41919d1349e69389e8971f347c6bf8b8f1b61349e28a89e299d303ec6744d218d7e19648274d0d849a33f2682c5fd250d33be0a88cee99fb054c85c8368999309dc66482de99f309641a14cf180a633c25ccc2bd173133c6588803303f60d0a677c155029236ba676cef5017933ae0a581591ae533a68d792168673054419c4ce78222050266ec151237e0492668c73d27551fd65e487f48ee7042c3b94c9d82be03c47834c13993e29425efc71f024127c63528bca93db27c44f64bdd8a222f6625c9088979710542698bc582c61442591c5250a562c8c5d54bc3864228925e0c5230a562da25d9c40b078e32725d0c6d70dcd1c6622391f30e3223f25ccc2850df11e1e14d92708e474264428439fa4fa0dec3918787073d0d960a48349007e47241b24b959fb200ca1b0c68909d50d461b08351029e1a42005c2bb00150e8622683a09723101c22283a0971f4cbc05546dd8db6070436e4b8d9ab2111c7244b8ba73211242228d649713344c2238d36965335042238da0964f092c1268e188007102c00148419082256e678895a930736446a08d771aea361c0a6898295d3176413286b1085617bc57487df0f92207476a86231fd92ba631586211e092b762478f5f0ac92b3632d8e9e956f05ac07f886e8bc309ac2ad85e10b992ad62c58a4a90a7099c4294ab39d923a8c18483af21c90cc6333833095633f8c79e4aad892a140c25b4019809e0062554c1fd043d2a9e2078bec954b170c2dd846c87db111c8f9871907d92a8e2b9921322ed2a7e07d8a9b8832122a54bc15917652a5607a804f02de21ba168c1fb05a210742b98d3f234e494a09fc111027d2a4e08391269523125c25b4a8d897e041c3dd4a69840608ea533c1d703b6033c29f4a3d8a9e378a4fcc54f1b49260e1a590a28ccb19944c189f8946737e4733854f1cc527de0298255010d1e8e3d1843c93e745d419f857893e327c42928529152527c654e852f152927b65538aa30a422a6a4c1d2c513e5253669887798ef20a041438d268ef31de4690493da1523a6a45ec67d1f1d1dee34193268dd32ad45598ab7273e2ac2332c66513ee14844f846658a5214944f645ab8a9a152c74c437f8b7216c41bf45a98b522ca457883ad14d116a62d48a3d07662ada2d4c3b1075e28da053cba1014d10e601780310629029e053843917b10b5e16b8c8d0b99169e2d186230a2d15d632d83990b5515b61868220898f01ec1b744a3862606141c643c986ba19c4348431b84b609841a0430789120bdc0648305917a18720c1c6591e39006e00d8b7300362cfc00d8307060a0c6c0c183170cb62da4587922b0a423d4a0c1c31b060a0c1c0c1801b094a19342468acb16d22c3c5458309063a23ac1ca839b16f61994510430580360c145c3431d8bae436c7a24305803624cc1828307003619344df8b69167e3d143e5881f13d605fc9b18f7921a22a2a18dc01b170d0c660ee81e103e205020c1c183060f125400d8b5c8307006c5c3801b03062dca182c01b16e5060e00d8b690a42) (ReplayFast.packedGroup 6 0x3114634814d188131160a581571889022667580890ab615746298cc719420d2c5638ac515922b0c32985e5201947ae9ed861ca3bf17cc85751d78e4e01d284cd23d213211c21a2c4470689473e27084d911dd472e740854f1d09454e30493409847308c1a49152a393199c32090c2a38b1384882420184023e628d7c4d11bc946b62338a6aa34b177470e5199939e279c1ae89d49bcb108c5e244558bea173422a861c947b28f46f2518f8052007c01382711761462620991149ddf38c47778dc0a15f42bc30e4cf5880a103467a51678be617d42a250e58c6243921b0c3f706c145962c58683092a45d4282930499d733ac82f5163806e00ec6ce515fa1ee3d5c2918beaa2a70d347165133a26629e27becf7d071545265c18a8906ba2b228a2cf01211e347a89bce871d0a15247404bab8a5614945d54be397c6393a5cfcb9f1c8a38a41608d58a0c3418469d4f938116465a5f1ce491ab2391c38c8dd68fe716e43f94bbb97c6148c5dd44dd86ca3e4c6c444d7889a412a1fdc4dd09ae0fea868c583047d3d5e5b79137150133ae335934895eb19ac33b8af495e344d453b4993892a13aa154cceb15e106160c28992852f0a5c15485cc94d3497c13a82db21a229a24cec4e700aa267231bc6310c6e13a26f6c449209535ee51a92db14992bd63398af4853f0a7c2724d6f82720dba677c5491bd92bc66778d7b029e35ba503c23f047a00a403e80d4940b2bfc5a583811575142e2858509010d15ae2b58f569407281c502852514052b5e56b8af0a2134424510514384b6087a89ec54f154d44de1ae8ac0a26b2c2c1ae8aaea2672cec1ae8ab897d72fac5a543fb882e0fea898d1750b0215e2896c3b90d89131e03e84c6a257057c861428d841e175414650a78a7e429a892c3bf1d0d1d7e672875f1012168c98a51179ec2367c5a450f3a1e62e1a0f5c48f0a4207aa1e4c657079144461c28a44868b101c1a247e98caa1fa27c9cf931c7d2f96027805517c944068808a3ea21328241d989faa2032cfc1d98ab8a1f315642f48c8287fb00c41fe50f794fe2afc1ae8b6495c319d45704a998ca6196c54c50f3949e0ecc5644a738bb229ca877c5d7141d288e81b902d2042288a570c67715c143462fe82e0980315646004ce78cce43420efc1df19ce0772872c63f096d436e329868ca1a32fec3564ae18cd62b82867c3af157d114e16084528ddf1bbc81650cd8cd64ac2864c171016e04bc0f04bfd8aae2ff2862c3091ed542fe32086aca17739cc6de84bd1ce910be1f4842ea173075497950b783ae11740ed50b184ea4bba854c5f705e64972853c0a71ce924a63268928817f011c05f4e27857a0b0471350a58cb24da2851c5a91cd5428606d90a29af733ac6778d7aa11f3c0406d8d4e9d7b00d412682851d7924a64df8392922724a427a8912a103272483cc9e9073a273a2d5c5ab20f128f651e8dcea0c3347c2a78d388bc3178413591169d7b03b475e45ab8b56418283cc5ab1c1d164e2ca8593010d07f60fe93aea0e302340498d1285973234309860b059541be07f8edc93ef197c99b441d883a27da2e4c5c9005647ba833c6a10d32193a830ce110a923832827c15502454126084920124f9411e0849201118524c61a48930a08b273c4f4839913ad1a768d3869ca083105c2354bd397a6412a81ec5d12555385612282491c2940c61909342a05f03ac02f502b82960792811c33f0b0e23a234ec33f17c905e677e81792299024634e86950c9d023e048808f0fbd33b606e8ceca03f106420983d48f8b17643e250138ca6404a80ec66b219a1a3a80ac5292761403e5818f4515f940362e890f897f70db45fd5003810641ba7fac26d0065394606e8e509fdf03ec1b34119823243ea7f6c5eb0cb243e27f1ca7f073a28527eecf450f961f727eccb71160a0e645404fd581ea4c6a79dc5df1e7516fe2db85bf0c393f3e560838116093f2e82f8b03157e0e0c5b24fc18d123902500c3230506280256bcad70a622b9a7dec5f324b93ec60ab921b27892f962fa847295d72f845758be49f5f107c9084beb95760d7453d4afb97d62cb41c08afa9dcb3b9400c861c9f4f013c02a846a870f0c4c1c38bb09f3f17cc95642f585ea0bdc04342f985f20bec0434f919d0e380c2a68e808b4f1b0c2d386c098031acc3398f911ec12ff635f85d1122220725fdc36b010d2fde08c86c1102a1f0c751880297e7174419947c58ba2286230fc52517e61f143e986230c3e3e8a3e2c7c517e714942a8409f98022fdc5f98bfb013e2ff27cdd16516e5219e69c8e0d1b4a398c4338e229dcb013c7724f93864638625cfcb9f05720af46aa43659c7e36dc6c483651c890fb620383ec9f1b09848f04c13993e4f946094f858a9a079a7c1c0e31ef13dfe3fd88630e593de60a58e0b8216382a7b3c99f0d9534860859126929f192c4a74c0581ba079a001c0e70005001e0758006830f06f46024185830a061a552c5d11a410c1e2fb83068f2b011c3ca45c3954a170a675c15119d52a8e12d8aa28427090c109449b885a126a7b2c53926f510be2f3842e9ebf196c9d043f58d120fd27accd3d050638927abcb73168a14c45af4e138a76384a7a1c68725493cfe29c86871eb2073c8c74f3983ae13440ee4f219c8a36dc1a48e3e9e0f0d2470345c38b8616ec2374bc18a72)) (q (ReplayFast.packedGroup 6 0x6740d481a7002e04b48ae4089800a067404485c50b6600140d482b1002e185404f4017802e00140c881a917fe12ac0968c73185231c463d409f811217142d9800503520ac42b0855b26de049c5ff81910b76192c675861d067a0604255825e8113069c002c09f0112049c00283d70c9218d49ee9336813f027c2e285b3026e0ac4044864b0ab615849b7834301a21854859885f054104de0d08088813f068c044c089024e156c2ae809f04b6166c2118136813f027c32583430b8a16cc156801717fe034430a905d0e3a31ac66a854d199d027e09380d10c2a157400283d70b8a192c2d986350356065c8f582af026e108c106937506820954768809f1902049c37383a91f3e466204fcc4119ea00140c3809f0e161d940b2855f000632b49e28cc082cb00146378c2718d2054c00140d1859e03442d98635024e18f432485c50c964f6c9d68fc904b60ab46458d4b19ae336c66340d1802e0b3c093864b27b64eb418d825b035617142d982af0b7618f436d8d0b277230445014017802e186406881a1033a005c0c6828101fa07d430b816481a30a0c0688bff002e049c32593dd0c2e170c7fd90628b87446c325833d1fb2335a141c017024e4f749ec8127000a0f5c3248fdb2271034600b81a90113049c9ee8136802f005c0ce80170956005c0448bff0b8a16cc0d382b10322049c325855b0ac24dbc06893db03020cf412fd05d050503462e285b3034e0ac42b0855b26de192c12f833d20ba034212fc127025a44a2068cc6b228e1c72044c1a9002f04dc093863d0c92192c3218635002e06340d08281235e47344c4401784be04dc88e851f024e001401d85c50c96156c2d9855d08464dd48d091af00fa0904768831b04b6095400b8c45189612e4156916117fe022430a86ad0dd636043cb8c27187230dc46880d108f2474a044c127201a417416a808884bf049c09b863d0b76192432586430ab616cc2ae863508464dd48d091af04b606ac0cb89891f5e18742e2864b0b660abc1a081270b8a192c5d08cbc830f317404f40d1800a00ec0688bb482cb049c0418b16824f049c0c3819d0b761714325855b02ca097c0c681a1072223b42e18fc910f6457430c9161187622ec45188bf10c2222418483ad056b196414cc39b0e95059612f81650b8a192c093818d07220ad40c388ed0342067400283d70b863f2414c915d22c222b445f88610736221a2e1c6ab02c9061e0c386a50b86049c0ce825f0c963f240d0915d17fe1fd20c3c5c3278e061a2e1c127030e03fc12f85c50b6605ac0b2841f0d52021c5fd87f904b22ffc15687f4830f097c5ff812702ca05b431e85bb0c9606340ce81a1056a170c7e4829922ba45847b7818705021b8c82e8cd50a0a27b22e1c1270a1a1fe215ac127034206742e2864b0ab616cc2b082b10d563f24112905d0543192c7e4915d000a0f5c6538c3118fe300c4438a01197505960b28126850318f432181bf03763bca12fc1a3024f049c35282a10502192c12f87e71f91097e09384ab056a418c1408619024e097c02785c30542458445788b7115a0ad430c847919fd097e15a8281024e108c150825f0c963f2419e81691f11097e093850f056a418c140825f0c32049c21182a10b6616ec5fa8ee505f20bd406c85c3276a4d6c60b86ad095645845ff905d18d630c465d8c7f0abe092c6c0485f97fe41723fad05d19ad0ad609386a5056a1f9e25581268e3b156c5408b7116d61f9c50b42b58542049c32586ab1f92448415a46ad800a10142058cf2854306a415086190d5a1a9409346ad850247ac15a455f82a2055c61742a18502049c352855f032e0a822afc5bb0b660a6430e42a18502049c35286ad0aba157c28293390542001463a8cff191630f46308cc704961fd48c246ad824e1a94167c5bb0b66187215ac68b0c7a192432586351a9630f466393b91a190a063558127826e064409393c7024e18d431e86ad0c2e0a02150cc1f059e30ca140ccfb0b8a192c6448127183a156c2d9856119ea0a049df91ad056243ac9b7833d054231bc63493c918ca4f4c633885f1d790a8662f8c85011a0a1c1504281824e322467a8cfb026e307400283d70b8a192c2ad85b30ac2069c158936f067a310415a8875127e22d464093d5063e221a093c13703221a9c09b91ef034e45040d48ecb0b8a192c1c881670c32441c8b48cb50506328463c828112fe049c82e42818096001401d805100aa30d463e8f5d18ae2fe4140871c98b32c1450b839b16e125fe43780f512fd0a0e002803b19a631646388c0318fe329c649840d0506012c38e51ef826e064435391ad223632242e2864b072204dc8a08ecb025a30a466b4c89835204da642cc890a9e32128d6c1a7026d45a60688c6701ca2fe28adc541077214fa0a1c4df02853176002914b22b63172875d16917f133d60688c6f01da319a652c1d321d531f667a8004856b001401d86f7176a267c6378c57056a2fe263dc00507ae31ac4438c03225e3162638cc6b02b2334a620cca518f6092463e4c35986a310260ed1ad183a31c260fc04d008e307a8f5c55b0ac244841d3936e99f70014205840d19f546b60ad815918d1329663d8ca4988331c40a78c4098f309241228c78a1cf0a6c873446388c603348d6500d8b7616cc96e861c99d716ec2d991ea98a701c40379374988b) (q (ReplayFast.packedGroup 6 0x6ac0d38e431b120c849a180dd185e356413f81cf073e3912551ce4907a2090404080850356069c7218d89064233f4512868b097e2f747294795954639240ca8d29171a37c43ca8c33881210141698e52971b34a46db83d106ae2e3472a81cd1e42064477d4b8d81c636dc2608b8d0392356422691c30e261cac5498bc7832236225c6c3d11b6e0d5c7908e06954739241e8802d0386071c6f88d591caa055c2268195178e34a23cac3d1005a36dc0a68357048206c40d981b51ab23c8472a80db0f2a113474b464b9c922e3422281bf1ca917860c78dd684232a7c2fa821087a3098471f42d3894e391a0a1c52d238503de0168db70216041c3f78dd680b73624201841f0832104c7298e471c9205541e3844d09760fac83a8798805b00b40c68dd6805b057c64e802d0372332c8698e4f1ab203dc694808b00b61c1c8ec8cbf1c8e09fc0d18aa31081016e0ce8d89197200b40dc91fd05a638fc0a9871f0c96305a016cc9d1ab206746c4815f00a2391401681af0376375c72a81090126068c721837b02e61cdc39c871f0e2a23fc71f805b08922adc727405b8126412c061805b058249f47148317238d00b664e8d591c8a136c0ce8d89006e057c65c8ed3027a47f40fa90d3206a375c016810501b203dc72780931a520f4472a8881028613847298e49171a170c0aa840f232a003c333871304fe0dbc10f85bd164e38fa1e8c0930892412c38881a30e6a0f4472145b1855616c46a685e09863068c1c6435186a22da25e9c0dd17a6301227fc73f06c613fa325ccb924fa23fc1928e3f0c963862617c0e301ba34a482d8d58985306446eb4c279b12041c60fc0eb22e130760d08d28982f068c72147ef831236223a1c4591f391a8639e841d9792422a205c0eb01ba393c00c8d58852f103c203840b1ca639247238467099a3e7214ac1951a51034e06c80eb01a611747274213829605446db8f8b1b11084665c80fb0832305c108842d22ee06ac8484211997203ec20c8c1704fe181c14b82950d42390c70c82130422051c0958d89064a0494390874922a20804714421188320f840128e43197203ec60b827f243a107443782411c5238fc0fc831f04221d24390922104db069c6c44213997203ec20c8c170d4209b414a8e19052e390c303844104fe158c2c38595047e38a410987430e922ef43908c1d0fde34dc0288d591b6e301c6c48199031e37c46eb80dd2095307665c80fb0832305c0a38cb9052a386414b8e43034e3624192927d183306546eb4c1786ce17749174c11a29e3234303905a8feb177c3fa44ad820e12b4191928e9813202c6f6495f84c2257a1e1cd8b0786362c68e4c03890e41025ffcb3916c62dd45ab855711792fee25e8a96914b22946a249f993f2369a5fcc54f1cc92fa62a6854b1cbd2ec619090328d5f362c35747a59a7a347c2a58d3a8c57273c540852327261e942eb8f2515162ec454386531e5a3f447828a7d102a18ac94c8f9f145e4b4453b4bb18be61b942c58e13150a200453e4ba38cee4c2a5d0c16b1ec503e607c90e6962f0dec6064add82160d340984603857a0d622fec6030bfa1602386c34d0e1a465a559c423010e098498c4a8f9b8e39841a58e36951b35541a58d4694e70bfc7f34a038b861c12500c45923c90f9e1f3904293db1ac4539498980a22fa2229c67908a525fe35b8f0e92af03740758450929f0ecc33b92b68b4b169455993768b431a0c32f84950ab9114e1f485590d6e123c21587fd1e6643843d284530b411ede2d787cb1e8914663e586f10f6e14642a98551205e3d6a36bccdf0dae340a49fc2db18250ca632d8d01073a0ca2477cf7303a63ea2468c8ed125e0e6c432427184e23fd245fc65321e122ee5818b011e5a2bf245bcb030736285245ac5d921dd22be9ae8b0e8ab7156c4ef48ad873a2882451d257035902260458088911325cc9a78032904b1774412488785063f2243ed0cf1605061e0c390068dff15647f086fe90eb0e8c38048618ce2406a42fc677157116be2ac85e90b5d214e24a929e885f19e4217482584c6157a3fcc55904d22092002c005239d1fd6002918e8fcf00148a9474b800a472222ac00508a90a5e00282968e3b0014895470b800a419a165c0050595024600280908dc7001476146ad800a3fba350c0051e750e1e002838685af001416b4291800a0a4234fc00521850a56002829486630014198464f800a3322168c00505a10b4e00282d28c9700146044367800a0d9a324c00510f9190e00289568c7b00145d84635800a3d42303c0052195173600288ee8137001404d4457800a115a2e2c0052021170e00290c08227001408945bb800a181a2d9c0050d3d128600284a08ac3001477544c9800a13222afc0050b991576002864e8ab7276479289da8a130f5c906448586ba30621f7c3c707dd0f662ff90ab256a23a42e5933a86a329141d98abe86372cdc7928b46859f2e0c564838116190abe32d865915050a8632d8659151d081e6788206851f095476d42838c7242fa140c0050d4221f2044c40b0111097e0a58ba2841b02a4847400f81b6003a0fec509255d061e2ef894e813b02749354181851e07f20b2c67106a104de35d8ca2824f14b456e40d18bb2214a04fc4091519022621b80e7090a476200bd29307b10016002812718a500160448619000a) (ReplayFast.packedGroup 6 0x37c447980131b6e052c5de873b218d004e00980431be223cc5de873b1972018c02e81d31caa046c71f884d022a394c0ac80c2822b04342588115245a157208dcbbd0e76010c9208df08187152c602405d80c6004c0218df111e62ef439d817101ba02dc0ee805d238a043465c884d25be136425a855c80c7010c6f888f3177a1cec06e80c280c3102454b4013808637c44798bbd0e76018c0218df101ba23cc0098e2900c23864389811b0e8e050c0b383172076069c420416782ce001c1b74143800e0cd208dcbbd0e76010c0618df080c3010c6f888f3177a1cec06e806101874ea46c44061808637c44798bbd0e760374030833700c7490471f406180c236dc1a58e3f02ce3082030c0431be20574610805d9c7e055c0f240139c52010c6f888f3177a1cec06e81e5008637c447987130e9e23e470c878b000e0184031815902a2055c1188e531b1238fc0fb8013095e0cdc1118e470ac60f7202dc14b2099010e0168db7008639540da81bf0382375c6ac8e450126046c714834d00b61c4c388872b0e6a455c6c48b170336390a02dc02d1b6e010c72a81bf036a375c0e08e4500b6046c714805d1ca605b46ac82c105b612e4049800722d6341c06180d9101634a45f78e4f1c92107c8d883e9231a162c44d405d869a356416084b9029e12fc56e8e490e5e1cb43a9871522d6017440582331c9e15dc8f1411b80a6001c5f8805b005a36dc08d8e53097e105c724411b808639540e081bf000e046c139805b0972107c20a8d1b0a7d046e02980431caa06fc6ac81b51bae001c08d8e53028608e42bb817b083e106c20a81b08287010c72a81b503824db40218e55038239140038143047906c67248e4f1c8e0f1c1f6411b80b612e40168db7097e046c724418b9ab2110422c904b1016393a0a1cf731825046e20b90d10b060ff202dc0431caa06d46eb802d1b6e042c02d8e5300ea1ca40a18e4f154e06fc6ac872d0e2a024c40580bd08f2046a0a1c0431caa070472281bf1ab2050c0d88053031506c6210817b800e2fc20a1c4210086395429c91a880b700b46db80431caa06d40e08e45037e3564003816d0366050c07f805a8287010c72a81b5037e06cc003814300aa2fc20a1c0431caa06fc727880b005a36dc0da8d591c922f8c32584071efe12bc6c44043805a36dc00380431ca605b40a18d59009e03c400c8bef010e393c724841b0982391c8dc879d0e6206c20a1c0431ca600b46db8007028613047248055082a2fc20a1c0b70286010c729817b0367107c20d841517c505ee0038bf1028600b46db8dd700aa3924226817b0e5a06c63fd909482f71c543c891c323e623f46948e4f0422391a0a1c7ef036235640a18e4f0892202c0d98e450086394c0b6802d1b6e001c0a481071722392402a841517de463469491c30e261c7c39589311c7e47a42634143836639140d88d590086394c0b6802d1b6e001c07f841f00b734440438e2905b60b043b0404382f600b46db80431bae067c72780ff097a042c03a872d0e2a1ca439a81a11a52050c4848d5923860674220805b091505ee0ce817a833f12f42a48aa682f738fc0168db7097a010c6eb810b00ea1ca45e48d8911fe305a021c17b1c7e05ac0c481b31c8a06c46ac802d1b6e12f4278851f000e362408380431c9e03fc02d80871a2226240c5ce2905b60b0444b417b836639140168db70692062477d4007800e00b40c5400786ca067c0038dd707a20d5c120817b1caa071c12d84dc82f7001c6eb817b1be20f44729815b0f2a09042a5891b073e070c6ac80dd03da1d048b68e470796165486e439f82f6394c6f8854b06ca0f441ab8f2115810d960cf8d8907a205ec729815b000e375c0d981c5039a07246f88db71caa356425e854b01ba318c549419f800e30a20bdc0071bae05ec14a418b9b6e001c6eb83d106ae06cc0c4818b1e4236245d88e4282f7001c6eb817b1b6e06340c88df11b12066635093aa82f7001c6eb817b20fe1e5208dc99f0e6a068469491fb1ab206f40a140078f2a0f4403e8085023637c40ab81991a52038c0cf8e55000e2be4727854d225e079c21b873d1c8e2f242598297a33e3622003cdf1011a35640038e4f09161104676419f833e0664694811b1be21e541208af903a2393c6db829723e1067e08d8df1033234a4071803507a2055c12084db1eba35646f8807d010a3bf4728873d0882267c24584770d95066608d8df107a20d5c1208199034e0e7c0d58d891c860c849a1836501ba07546ac419987a2046c6f88199073e36da0ccce55023637c40b88795048204bc0ec8af91c9e03ac2a691d11c3612e42c48e4682370f4401680f71b6e046c6ac81bd1c8a24c43948bc90e6a050c694819f0332390c47f8d88828739140168db7011a30ca08dc3d1005a36dc0a680f706ae090403e8085034234a40a18e5503823914790893121421ca43968441133e046c24591fb08ef11dc7274143805a36dc0ce8d89182e024c0a688ff06421c6c5129049177a050a3cacaa31be230743ca8dd7011a00d41e88e49154637c40168db702162e3439687290e6a053461780db1ab206f47228c33962e305a617c04d048230cc7814b8d805a36dc0a689310266391426081c11ca92a8e12083d11c922a8c694804d1866038c01a81571eb92a8e5518db707a21e546eb839f82ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1746db80ad896a1922030c047178d017e0238d89002600a400382131c7e079441e883913c21cfc09684f70b7a0d8c4e7405d8216011c6c48007042613d403a81a70e4e1ef46944047802600a402380370d16001c10989e109ea13dc66e8dad21120c5c12092631b6d00a607180291a51011e0218e431b3638fa021c1a91b12065c6eb919f035634a40718007042646fa014c00701ba356404b80d28033004c003919f0e362ef42a0844108ba412c6ac40158afe119484e40139caa152c4f080078026356400c8e4f15f2001c72980151b6e004c6ac80471bae072c72a84bd008637c42a580291a52038c0308e48808f004c6ac80191c9e010c6f880291a52038c0038e53002a36dc0a5810b15f2392401fc3df230d00660148019133e001c72980151b6e004c6ac80431be200fc6eb88cd227a067c25c84bf1caa45bc724403f800e394c20780431be2153c0148d2901c600546db80131ab2072c5fd8e548053001c72980431be200a4727854f007d00a60098d590052001c72980151b6e12fc57c8e48807f00546db80431be2069c6134029800e394c0218df1002a36dc0a5803f0e4e1cec01480131ab200fc396879101de084457c8e471c9223f422092dc807f00546db8043008e37c200cc0151b6e010c6f88729003200fc023c7fb1a4217846c4403f802a36dc39e80071ca6010c6f8814b0026356425f8e4915f200a672780eb23cd00660218df11a52038c39e8015205636da003c0431be200546db814b00321cf40038efd1a51001e0098d59008e010c6f880071c9e153472a81d5002a36dc0e58dd70216052c00c872902623c847228add1c5203bc4b340198032069c00c899f0026356402380431be2001c727854d1caa072c25788cc80332f240098d59008e010c6f880071c9e153472a81cb052e375a003c0431be200546db80131ab2001c00c816902de362471f81070052391401f87290e4e2f2439d9159275602b472140299b12004c6ac81c903aa375c72a8af90026356407a80151b6e010c6f880071972392426087fb144a1cbc394831706420c8c3a9899f1c86386402e9103044e087c5548e29005207dc2a382b70ae2115c06a4047802a36dc0098d59000e011c727801902d205bc6c48e3f00be00fc7228af90ff6075472484c11ca9017e00a8db71b12041c71f80431be21ca43938bc90e764564721805f01c602b60d58d2880bf00546db8043248637c2023c0151b6e011c6c481070086307c6f84047808637c407580151b6e052c0098d59008e39540e581d51bae3914085825f1c7e12bc0f391810e7a0d344cf8e29119a21340d2838d05d2390a023cc2902d2010c6f880151b6e052c0238d29225e10dc2578e46808f00546db80131ab2010c6f8800701de34dc5f7841b1c92391c26091b9215a348200ac0151b1212ac00a8d89002635640e88e550386375c0218df11ca605642a580471c9e017c694912f086e12cc723405f802a09b2023c047002635640e88e55008637c42a580151b120574027800701ea021c20184131c92016e25d8a96808f010c6f880151b12038c0d38d28802b004c6ac81d11caa010c6f88015008e016c729854b03d1016e0218df1000e058c2054047802a010c9d48df0802b010c6f880131ab2070c52a8dd68027010c6f880131bae00540e28db701ba06446e18d88802b004c6eb81910026375c00a8db7038e395472280431be203746c480c30e761cf45de899f032e0654694808b1a0e470c0559197056e11044208e290ad623bc1274015808637c40a580dd03ca1cec393812f002a004c6eb80070322362408391db22ae0c5c4818f20802b004c6eb80431be203747298159002a39540e38db7008e12e40c88d8907be1fea023c0131bae010c6f881951a52022c00a8e55039a39140e38db71ca6056406e8191032e362472181070e1a0d6467691db1c520adc22083250a7e38647b9824e802b010c6f88e5302b2004c6eb854b180a1cec5de80151ae20a5200ac0431be2394c0ac854b180a1cfc627873d133e1cec5de80131bae037465b8cb31c9e0654694808b015a02ac64c91c30bb6099422085ef089a3b34724840d082613ec25c84bd07fe36dc47780a68027059c6db80431be2052c06e819b0086059c6db8df1029603740f2801302ce36dc085809302e609a43a8805f062e010c6f8814b02360eac08a80dd008e1cec39e873f0e822ef439387450eea02f4690805b0bde19f42478309036219f42f78e3f058a0cdc00a80391c3106c60218df102960adc0038cb7196631347148f15046e420c3ac81f71c322c9c3ff82150caa0da202fc0431be2059c6db814b01ba066c0038115008637c408d81671b6e3e5c71f8013036217bc08583ab012603743a88173085609a415b80431be2001c65b8cb300be31347148f151df2420c3ab8e191d6a0dcc49c85cf05120e5418f82ad13fd06c60218df102ce36dc0a58e5083371cd48de417b8972382a0b3c11b022a010c6f880dd03a63954086815d008637c425584b31ca6391c0a0854b0287103425c8a968237010c08a8171016e07740eb80131c8a0b0471482b7000e441429d823726da304a08ac0431be203746c48daf1b12010c8cf8df08187010c6f8806381ba4ea200ac4b9088208ac1168f03002a100c1f283c507f2392202ec27f054a453469440138086) (ReplayFast.packedGroup 6 0xc241d682690fca1fac75a86f30ee21f8c16390c906a9046e1dc811b0a7a17fc98e92a121ea190495192ad253a05fc81492b504c6293c59e8b6715922d6c5bf8b83143e2a242ed84290d6a123c2f486570dfd046e87a86410772046c0bf8c3082370ee429e92a1026204fc0b390f50cd218fc32086310bfe4c7495192ad253a05fc1c681db072a04bc8828a23103a206c3d0876d0fa22dbc7ab86530d2213c408d84b708ea0f5c0c581691501062e573920d159d05a618092ed06a5059e29e83b921ea19042ff931d25464ab494e817f071a0e54511881b0d622dbc52b8a3114ca297c51b8653270904fe87a864124a904c61dc92a10a7a43d4334863f0c8218c42ff931d255a4a740bf838d072a068c0d48a2303b6207440d881f0f421f44378811b08ea121c5e284b707ae04fc906813116624c0c59d413fa1ee2d4453f8b650cb63faa098c521241a2cc208dc5ff256a172c8da83d926a227c425b411594fa2af41ae8b5881a729345218a3f01a6291207bced123c1034e2908f2c8123421404840c394fe02f605e80c314f502f605e904481872a243158a78817b3f6453b8a8920ba0e5405e8a7d0a72030c94c8a2f04d2303c2eb8a2f05aa177c9048a871fa2207487c8a851f564ae479885cb03f6185c15640c3951248ac53783af122e29e205ecfd91512148405e8a830cb23c7453c40bd951214846078f2d0b222a1a057c42b0fee1f1c3e8865319c90186255812b221e4cf202fc26908a501768e58e0280b33d94798830d1f31011e3e4882b1005010e50184d51f9900e62f487f8805b04447e140198032357c0d1802d1a2600646af80471ab601446a3806d00de353c106814b03ca1cf41b7833517920c5c4808d40805b00640d58d5e803300b46a781a1005a353c0ce8d131a820064012807107c235040288d4700a6355402c85731aa100660288d4700a6355468980591aa200b46a780551aca008c0378d63080a0f1c01c83171202010c390827f050a1e4c11080070ac600641ed403980a2351c0298d5500b2354401c887a808701546b28d63080a01446a381491a26011c480871b0e421c943cb87090f261f041e180431ad612fc84c84fd07de20bc428404380aa35941e3840500a2351c0238d5b00da46ac220804307d501661438c068073358c0288d470292041c02a8d650ac61c8c090402d80aa35940298d55004601bc02f802d1aa2087c43d827f0ac600e46898f0100b235042b98d63078e017412280af000e006621b801880bb01546b28d63080a014485a8d4680b321ec2b1806f0046087c13f80511a8e052c02c84b31ac5016602a8d6500ba00d426d88510f1e1e2c37b870700b2030a01cc05f005a354443d806f0046087c0298d550536001c12280e9017a01446a3814b00aa359426d80370ae63b9c6b1402d80a2351c0a580551aca014c6aa806d00de00e412180611ac6034c0d38d41180e00b413f872119d21ecc6b340d380c2358c0298d5500a2351c6898287180e12cc6a0406180a63554121803900a2351c0a580551aca136c20280611a263c0414386f7180e267c6a0914d018706446a4406180c202f60d38d4080c3014c6aa80511a8e01b4035806f00e202f202fc0531aaa01446a3806d00d601bc038812d1a82017c78080e9000e01846a880bd980e09fc05a4061803e1e1a02fc31700a2351c0968d4112021c843c98709179200dc0a580471ab601546b2802509b6017c6a8832d00c21bdc8bb8d63017a158c42840bd80a635541228007004601bc110903904fe344c30c83c280c301546b2806d00de309420284091ac635ac2b990870941017e18b80511a8e04b46a089010e421d2401b814b00aa35940298d5500da01bc26d824303f21c3c10a87b31e06344c2b18d67080a48746b1405d880a10246b184af1ad5011e0298051151a2322021c4b9097e35ac35591b0805b0c9448040198c32359a009c4bf11a5001e0098df1005a36dc00c8e5300ba12fc72480471caa06346eb800700be010c388400780ba12e40238e55000e150202fc4670315010e0098df100863624016841d1b6d01760218d89002637c407b802d1b6e1fec5128729031a267c5e48735034606846eb8e431a52023447f8b17199a38fc7228397121232fc6ac40478086362400c8e53002637c40168db7000e12f43fd8729179206340d18dd71c8623fc0cf8e3f20de393a021c013033a37c200cc0131be205b400390d3002637c40d08d29031a375c046819d1b12068c72180191c7e23fc39087091c9e47641694019802637c40b6802d1b6e001c0ce8d890d562f7403f8edc8027001c00c8dd70026394c021917f1b6d010e00c8dd70322362402181991a51010e60c8019800e32e400c80eb01c603747278d291822356200cc0131ca612ac00c40298e4e1ef200cca631b11004e02e8d8900be375c0848013005245c402f805d0086078c2a78e4f003208440d6401980be375c02e8d890212011c00980291c8e10343dd84b90031017e02f805d1b12011c0218e4309e2001c71f832113ce221c4e7405f80c2017c7274061800e153c4f0405f802601746c4805f00c242246db4061800e3e0202fc007097204fc2a08db708b212fc724405d985204b40d38d29002600a40218e43000e084c0f2873d133e41e48a640478026001c65c80471b12017c0308dd713c2)) (q (ReplayFast.packedGroup 6 0x4e5c6b441df8232077c02a805109e2139c48a41df923a4e3c02a804f0dca4e5c6b484f5136e22344a5411983be07dc10182150446046448e4223809e0154028852d114a123c4d3813f0f921f2c3d0881f1f6a25542eb8f2d08f24c249ca910b1d1d08560fb820303be08544d38987131213c49ca8954842b07dc10181df042a3c94598421583ee077c4c4804f00aa014429888a500da01c445884ab17ba21ca101c1df042a080c4c24215a65a271a0fbc1f7040722c437341f79316077c027805508d601444cd80a712ea24ec4528d9f08f220b474786f1097e3aba0f4c6811a09077e027805508d6243a0d2c1d30c9105a638591b2827f148c76a40c988463cc412a86890bf64a1c24a8f0d02c6021c09f846b24b20324471413f892a3c340b186890bf64a1c2118f3104aa122404340d3823614f4904805903da17fc36d86e105aa426c32083ab185604fc0698b6f17062cec5858b59149a2df45b285d704d210a43db40d3834a194c0b483090732030c0f481df01a6291a0efc1df218907a65b68bff124a08720b4c1691609077e1ca835706ba3fec06141a5872a2c345bf8a4f218a0d5c7fd9148827f04fc5b88b5b0456293a09fc13f034a3db4410902c834b06941138a46834b04fc069893902d32c0c45d8521160104fe5b78169034a24e45368a53027e296a0d2cb13163a2cac18e8b2082d31e0c3e5816903172e745e88f4517c105a67b688210f061f2c36190210b462cc43fb8b9280f314247ed405980f201640b441319e8a1ad421482651e21016635b837900f201640f6853d143e2cf45b3920904ce176c2148b83034a04c40c58b5b0cae2a2409681df149e3ca45b88b7f04564a8c1ca81c90419077e29e920903be2e0a0d2c53d24122e0c1d5938d23aa033c0d28b5a831714f49048b830852287c2ed82670d6e04c45ad818b149e077e06781a5841a2dc20c5c6b7143e099c2ed84290a7a48240988b5b03da2e0c3388309056e3ca45bf8b711f5213d42908f8f0dae32bc76882e305f904c60f6853d05aa475494c8495149e3ca45bf8f0d07ee073c959407983da14f408d88b500f20c2409881a50ca602040c5918b07560a644fd8a0f142a0c441348214831702040f68079034a194c0988309116a14f4904811b0d0e034c1d6826925aa062c1cd8a0f042a2852040c53d24124aa494c83bb2136033c04086310c7e1a1430d8e1708d63a64041841103bd069609880790a7a48240f68b3b143a0e6c51188151d9224e45269299045a2d62098c53d24122dbc0f68079061222d4358865302624aa494c8685142e2db45a9839b044640045af413183da0c245238a17075a069203cc11b141a14f49048b0b15fa01640f68b051fa220743ad81311602475494c83ab1476099403c8b090bd23f9203cc6872532475408d86b900f2080c82e413183ee2bf202cc53d2412046c02c91d5026207a457e8b0b160a2c040fbcfd11036205440f87b50f861bc40fb8b0283d304c429e805923aa48240f48b3b143a2d645b7839b045b0c745b241e983da0c2429e8131116a016490482e70ca60204116823103d2291a118c1ed061214f409888b500b2475490480d3045a07a61d692d4810314f48c5863f0c624a8c8ea85ff019e0b84300922301023b4447481dfa66e077a098c53d00b2462c33492a323aa046c90481ed161a2cf45b88b8316b62dfc0988a4f019e08345b341318bd208bc098877c80b30eec08d853d241217fc35c81e9072a41744688059149e287c5868b3d16e22e0c14282650bb604b435b8b67085207241068b5b0d0e17141018baf16fe11bc2d784750f45072682d81bd039206b2101c667040501661dd853d023607a482e866724121ae445a8cc3045a2bf45858a0d04ca2c147e8881d102a1f0c45b90f91e8a2c24580805921f908b629e811b198622d482e920903da0c24134839b141e287445b8a17042b194c0f686710cce1ae47e8881d03d643e45098a1b0d0e080e2e28059892a01620f4c3bb0756046c29e920903da07a45278a4d147627ec45a8653110907a608d853d241207b410181e90456288c40a87c31d920852115cb0d167a2d9c49c8f751e8907a608d81ed045607a41118b7084572054764822792722c12111c8b51ded080e1d5811b0a7a48240f682230d0a01e45118a1f161a2e0c5ad8265092a19c479883f709de08a4097876a80f314f434283bb023648240f686b910362054764893916022c2c95c8f31260e080c2e28078844730ac1118b0d15fa2c2c5848a0d160622d42148fd10ab217a41328f26844724e43c08f6d1ed220843be8b7f205a2df210ac939201d084e3428584842315740cd830d07e5083627a85211e8a1f1c3e187b50fa64a9c82941ed83da2b220fcc54d19dd07b60f68a350a7a48245638ac1077607e408d8abd019e3acc55786930ca6033c7598ce30ca63d2c7528a0a83f307b494c8a3483db046c0fc8abf155e47541d584950d0e14f490482b70d621ae41348385158e29bc32986670b8a01645628ab90ab217a40f641f98a7a48245608abf15722af42908f2d158d07de27a852120a61fdc2a883e3084a11d49a841ed8bae10a47938f2e83d314f464341b38bbe416a0d8d2e10d8106961cd92d48337199c588855c8333003c163418ba016030c96a416982362c320b3c17103b904fe18e8a608263) (ReplayFast.packedGroup 6 0x14c71880511b8224bc0fa806d00d601140378071006e0e840a489010e421e6c78184830902091412189170bae001c28a90130c1204d42c8898e802f02240098e8100aa39ec203804f003203840298e3100a2370449781f5008a008c03780170b0e063c6cc80370292089c24083450f5a0914121899f000e38848fd821f053634d2113c0551cf6101c027801901c2089c3d78483122e264456688b2844f01446e0871f2115063e04480131d02015473d8407009e00640fa8025045612cc73b402581c212043d587ad177a267c82591fb1bc2063c69a4017804a01c443d8e21002e0f8473b401780a638c412180551cf6101c027801901c201446e083c7044e36641158017090108ae21b81a71a69089e20380e10875080e200930f121d07d64978089002608cc02a804f0032080c115844100da01bc11b938f0d8a0dd40fa8347044d08de02780551716110429f4233a41608ac027801900aa080c1608893215210041bf8635126624644688bf684073a042238e7a83ef01ac03790b1042a0bf20a6c5570ab226a205ac55712fd02be13290f88113004c0448055009e147c5c5846b12c202bc4ac90e312e214944ae40af8a422572044c14d121e02bc0fb89c70026022442c938f0c66261410188e68113004c11580af03ee271c9c78089215226ec44f822f11cd02260fb859112a201b4035807100de02d401283e10046088400980af03ee271c044888300d601bc9d282fd07762162044c04f0032015422384791712022474441f7907e07dc2c5814d002608cc1dd890f04562494464822f112508ce05789328457013c00c805500a638d42238e3883ef02bc499801303ee18cc41f41f7802605340fb4227846e2392101c04f003201b402a805300a201bc1ba81f51dfe0fa449241f780de01c49c791df0be61ae4358806b003e009421881f713022564598897d0ca6109c2eb8f2f103a49dc131855f0bbe0bf41dd884683ef4e3c02780550306252c49b893b129219bc5c583e91d22210c0e089411c12153c0934183803e0094218938f00aa060c4ae899107d23a4423c898a830717cc9c786b91e5a3c74770896d136e188432c87c90bce237441289ac829b02bc7d3892f029a08ac0c141938a7a08b448a418380da01ac0378071138625544cd8f2d130e14e442d414d815e24bc2c8814d12aa266c4da88b10cb23c744c3414d802616444978fa70a6e4cac05cc843108e212c0c1884e815f013c1d58055015e02e47d3930f084a05344e09027104e0f4c4cc89a50fee261429c8858829b0eac2fa81350756409c4858f1b123104d64ca894b1e363d843668669098502e60578013009e00641d5805300a2243c7638829104e1f4405c81f7026a05340c984471b9238e41a588e68327015402980511dfe239a0a6c66b0bd61acc009804f00320154029805100de01c4101859b21b617c44628193088e103c67b8e351dfe091c46f88310ba205320c9c05500a601447488dc91c7212fc0c9414d809e006402a8053008a014407084470886371471a8eff06e6053415f9112840701bc03885770b3507de1d58ec710521f442f5892b0cd607dc329901c83ef3dec4d740b9925e161c49280af017224aa09ac0af125502e61d58ec710521f444158f69015e004c027801900d601bc32980b903ee04d415b82fd000e0aec9bf41f78bd6407209ac0131e920eac33985870ac6013c00c80511836410c86d937f088e056c6e481f70696080c7118f091d1604d43c68850826b1c9c3a6909f0269080e8bc907311f102e61d58ec710521f4405c882a83eb398c2238e5c8173004c85483e70ca619cc2ac8f690bd6013c00c80510d1e410c86d937f06ae3d240ad84471b920d2c44581f704fe004c027801900a6011402880b9057e002c49688dd1c461abc14d8d38815f0eac0098055009e162c057846b171608cc41386ed0b2225947da896e815f01542c583ab00da01ac027806f00e202bc9878591084a172c4588203044e209c1e986ed03ea3c6c7da898e844f3d84366867512f9080e4a889491276251459886730bca3d8432c85d1091e209c7d08c011d4e0f4c1ca82ff06fa147481288f083eb080c4a840af8d8e093a009c0130a3e24bc05786e703ea0eac1138933049e0154027930f1782109448c823d202e145a11ec627091e1b3478d8b3084673d84763896883eb01b40358013125e02bc11981f50dce162c11e824f916214fa11ec055009e2f0449289191266242c5508914846720fc373858b25c624940b8851f12324e8c49940af8dca004c9c78233107e14ec05789b7132a26044b685650f923da440240af802624bc119883f0a76247448c8915015e243a11bced911a6233c47088db11ae0fa427a8126846724bc009851f045714dc115891484632dbc4a08f2d131508b642a88431e5a212a115c92b0ca6246478e890a844f22c42a14223933623ec1d88898842b014c02785f705c9080e4588985134a3d144cc41f7a48a23220efc05500a625c44de85fb1fd1046645889148027013c02a846b121e046402a805103be262c0098527272e139c4ba4013809e015402888a50232077c4c5806d00a601bc372939709ce35a41ba81f71d1e2a3c00941f7809e015402888a500a6011423d854f1122067443981072326422425f84ce83bf077c291891c83bf046402a804f03be))) (q (q (ReplayFast.packedGroup 6 0x95e12b808685a7037426b42c78a962782162c1611da606b2161c4190202010215fc0eb1f090a961288086853748940189176805b06bc01642979a620e941d1839513c2277c4f589e91392273c2928677101a17944f2806b0b16279a14ac8ad15150a26179826b25910a161d2924a84fb07840ed80f101a909c629289e0846308c4586407989e2153c03c423184e208c414286e5161508c6582813504fa2bfa041c2310106064a030c12d00c1069624a89c50a0a16840d284eb07f616041979174850b09c44eb83bb050a3dcc5848b051606223457f42858a7a426a09ac65309ea04d213ec08113ad09ce796852113c109c6580929913ad04d62938ee2817f123c2978c00805700ac11a80be805717ec1f940278056009c058813480a301446fa8df30a9237da136c26921f1099e0fa8b08826f05fc137813684bf057c869425581ea0b5a052c667061602949b1424f9ed21df2121c7d1079103261fb80c8847b194c3af42118aae17449a3406b80d62762009c0130421066e009819a846f004c5594235802609c2119c0131111061e00981868463004c673422d8026118a115c013156d06160098184844f004c2854223802624a210fc0130b2508760098386842b004c17a420d80260be2039c01300e5080e0098b9483f3004c5354137802604da0fbc013188d07d60098234801b004c00641e9802621ba0efc013176d064e0098bf4831f004c5f84183802608720b4c0130c7905360098bae80cf004c0334135802627ba08cc013137d043e00989aa817f004c4d140b980262682052c0131319022600980a4810f004c4bb4071802625ca037c01312d500ce009803280db004c043406b90763f4202ac93d1c95014e49e8e4c80a32fa45fc8e60809f013c741854f1cfd013e2a58e7c804b00946e5404593f235f2012cdb10a9e3722011cdef03f237aa00fc5f30abd00660a581591b95005e75d86c8802724bc0098017003222a42ba88c8803300642c5801311522494476865b121623240128017009e01bc74f88cb0756224c755883f03ee29a200cc025002e1b1c373804f003201bc036801306ee01540298051125622a43358653119215d41ae8ddb1b7238b472e8093069a042c40381730792043c39b4013808a007c00980170756085464f40138046178c00f8045002e004c49788ed1192034433b88651e32209c376860b074e0222011c01f008a005c49788ed11920e0c4958071124a008c79a83a7104e1bb40358089a1ae2484328890a80d7005c46488ed070624ac0388023124a1b1c009861b05e6232402983bf1fa6224a00fc8c9008a005c363801f04d60efc64f85c111263cf4035882b00e23da43be892480e301540298fe880d701b4029805100de1b9c1ba8eee803f007c4648045002e008e468886511da1e14492401f803e008c022827d002e07a446488ed070624aa022c0251ffa0eac00b891d125e246448b890a804b009428f8171002e20fc0bf88ed123201ac3e5882d008901ae3bb8819122a14e448740459ee22322012c18d107e05fc476926502e2005c48c83ab008a239c1c1802502322702022c91d0d9e149437a40258cea3eea00bc0170c2a004a00bc01300d601c4499848b002e4e3c03780710b3631dc28f82d5271e034c05c892e802f004c16a806d002e16448d84017809e004c2ee938f01a60b5422086b9003211d42c88619000e022428f8455004a098c00b898512f225d459889812602175c9c98f0b0ca613dc7e884f91012207434787a121f2093405f9282802f19e400b82311349005e00b8999132a24ec2eb84f5117d005e0228951129613d400b40459e8a1f0c3e98551045a0112044c01300aa013c2ee938f0b221864003866301a60b542ff86b91c562f94911863f0112048c356813512b621a443b887110da083443f4135872a27844218859108e0c744254123855a06ac754408980261864011806f1e1212dc7ed81a703524b1c10f4045934a261427a89c0804b26444a489bb12fa3cb44db4017a602210a009c01300aa013c04481f5125e005c485802524161b1472d80450406147c0c988cf112a0eb447a40458c76190403786c5271e01c42f990af203207da012c055009e243c2fa930f060a1004012883f00d601bc75c82fc804b013c02a890f261e10041118025120e223c2f6883717821f6447b4025809e0154487930f08023e9c28f806d00d601bc0388025026a216c4e18bc11e5a261a012c3b11125005e009808903ea24bc00b814d0c7618fc32086b900da01540298045009e014400c8dc11d0238c473d80e1080e00942408d990f5e00dc08381490e3e16f40918247062e05a472c414d8d8a482c0368071029a25d44ca898b0a2213d4742414d8d8a4e3c0298183042a053432989b7113a3f4c47241838d8a396c28f920b00aa013c2e5930f030625620a6ce5b0a3e482c9c7821500a638c478e88d3112e08bc4be4017925e1ac40fa808900260154029804f002e25c49878955084a10042eb88a1026a270c3298f2f0032338471882c3103904d6027805512e24c3c20088a1133625542eb85cb084a3e9c28f86b10b1616440ef814d136a17a432c88b1130e19e47a9848f1dc20e543e487c70fbe1ffc13482ff0716241a00bc0890026005c09a812d1b3104d600b83170112004c74080551cf6101c027801901c2) (ReplayFast.packedGroup 6 0x11040108dfb000639d44f0854d0a9639c4739841f222a46440d64043804237ec0018e750086016c1638e7280b711040018e7509a639bc222844d00b639c2021c03b0882000c73a8495015a04140218fa9253e44c42c08fdb06e2457c72b40ad888200846fd80031cea15342a58e711ce602b402dcfd51abd010e09c84b9004237ec0828e7300b6010c738405b8076365422080211bf6000c73a80bb00b62a5c8b88e6f05c204248f28ddf0b06019c0e281c302fe24fc7354105807636540108dfb000639d426980ad1cde357c22281c31ce2377c05d8c50807712ac0108dfb1ce600ec88284b901bf010c73880bb152e103419140bb81c6037469980971abd010e075840f152d00ee0108dfb000639d4016c54b095639ca010c19d005a00ec001802105d239cc6ca84b91ce2103c73a854903d100ee0ce80210076377c25c802d1ce6057c6ca81550212048405d871f034234cc12f80031cea06dc0218d5e817703fc5e6840d05c239b410f9118807706bc12f4021a06a00846ef802d000639d40db8d5f033a36540848e7302aa048438f81a11a6600ec021c0930e261cdc8e1852302e900ee6ca8109012600ec3898737238605d42968b52807739cc6ca815517bd00b601d8043005a04ec86a402d8086107c4a1802d1bbe057c09e81b7037239ac17c8d5f0126003400382bd01be02ec389871f0456096c72b91851c3d010e0168ddf0076134c73784b91ce2010c0db8d5f0e32039e2538e6c8087336425480428077057c0a08fcd0042377c0d08d33021a365466c81b71abe036c056904b0e2600ec72b80f70d461a6c38e40ad800639d4220844d271639ba01dc71f020a054c0904003800606ec4408003037600ec0568d3301ce097c738403b807634cc056c1a1000500ee0f78e571ce6056c0568ddf0006057c0dd803b1cde137c15d91ff193600bc0828d9520f639c416b84371cda05ac07d86fc807707bc72b8e7302b6102401a804d00763c0c39080ad1bbe000c83e82f8807702b46ef808d03de395c001815f049a03ec721803b00ce39c20fbc1a11a6507be00181bb19b21924333815f050246ca056c18d000500ee5d98e6c800737ec01d8003015a39cc64881ef270e32946ef8e6b03ee074488f88a283ef05840ac8d5f01260bba0f7cdfb015a39cc0ac8003192207bc6ef81f703a607447358d5f0126180c18241f783de395c6fd8003015a3244739825502b200ec18f92571b2a06b401b911f09b60c420f7c03b038e368a056d19d1bbe37ec18f8a6300af12ac6ca4003807637ec18f81ef1cde000c9c38ddf00ae07dc6af80ad02a20b42056c1e70e762ef412540579bf600ec00193871bbe329473581ef1cde0c7c739815903ce1cec5de80571abe024c4358c0b232e0adc7218e2f04ba43b496f405788ce074483488a2800707bc737803b1bf60c7c72b8157052639cc15d832d08ce07448b785c920d2495c7368e711a6602b402b8002865b07bc73782931ce60aec6fd803b063e136c88280ac852737ec72b815703de39bc01d831f233a377c0f3873b177a07dc6af824ba09611049c541f7882a07448bd802f230507be0f7919d1bbe07dc6ca81091bf60c7c8b841f7807644120f7c03b220a39cc2048dfb009a00ec18f8d95015a4e1c6288dde815b36540568e7281f7395c12581f6815b37ec01b8159176a395c6fd815903de13fc19c403b9bf60c7c25c84d109be39cc7378159009a102401d8d95006e02b407d8d330526363a0fbc1f71c3d0a4e7398409009a324430c8dfb1ce6324472b8d9502b2001c149824d19623d1c390907d1bbd03ee0568e570076365401b84d11ce6137c7378409009a37ec0ac831f01f63244188ceed060b186472140fb9b2a39cc20484b9179a042418240ad815a0c1407d803b1b2a134473984df1cde102425c81e982122f3207dc0ad02c2134464880fb03d10b162109114815b05842688e7309be39bc2048dfb02b212e418f832d058a00ee6fd831f19b200ec18880ad034e37ec18f84b909a239cc26f8e6f081205740ac832d838e074c0e88a971bbe39ac6af8c9120e20bbe30182ee807700ec191c4b31cd90c7e07580e301ba39c4699911f1abd0c460ae8e5709a239cc26f8e6f081201346fd815909722a5c7768c9105df019c72142d1a20a3652165c0e91dd90aee20782e120f639c2149cd5f1bf6395c04580a9000e055c07481e506b21cf415b82bb133e38bc055908310810956206840905c2152c7368e6f1cea0cfc2c38a008367025c22d8e6f08ba39d4260845f0882336408581330e5e1cb43b2879111fa39b41158e5705260b2c0d98e6b0c1e0952149c44108b639bc22e8e750982042c099872d0f2223f4736872f0eca025c0de8e6b0c3206ce699800701ca09343b982ef062e0a6c420409783420a4c82d80ef012e06cc06a84351cde001c6fd80e908ba39d413f805b1ce62a547d88e5680b7152c204805a836706cc1684305832a377a168d05b04d6336422b80ef25b90a4e82d8cd905250a8e66c80eb01d203747388e431abe416c149c2930546115c179913e83ef395c66c8247049a38bc1688e4282d7013426d916f1cdd03f67388d3302d603f43c9895f03ee00347378e6d1ce610dc23842f9833a365217ad1c31abd0ba60c68dde853b0a742b8936e85c310242068e6f079639b216bcc5b20f9)) (q (ReplayFast.packedGroup 6 0xdc0248cd90e423c0c0088e57095a091c1268e1f1c5e390c0fd858321a2005414e84610592157a008c0011b7a01240018d95006e052400e8e73007e39c420787211e0600b425f8e6f09720084648803b000e0914008403f800236f40018d95020e052401f91c11bf500fe01f80571cde104c8d4403f807e357c00e8e73000236f40018d950882016c0328e6f097e3dfa032c01d000236f40018d9508b242ec844405b8042007473980031b2a000402d8dbc807f0074739803f000242ec6de80031b2a041c0a4907700e9016e2799088807f00fc7378057803a39cc0008dbd097e00b201fc021003a119c021803f1921010e23380f123da06fc65592c3187e34cc06b8ddf0142010c20992108087336473880430bfa157c2b7833e808700046de80031b2a0524736843705ad00fe07a805680430084016c0011b7a000c8448d948043007473980011b7a000c6ca81070292012425c90bb097e39bc0908721005a464c8b680211ce100b60008dbd00063654083814902421c943e0801d1ce60194280802d1bf64554345824106be3f1c72b402d800236f400191bb1b2900760008dbd000636540838149024200b473880431cea00046de803f13c215346fd809702da000c6ca871b0e421c9c3fd84b90982149c2948e6f082a1444355801d13a231dc4e9403f800236f40218e75007e377c0168e7100063654083814900b637ec0b681212112455438d84b909822ef43938e6f082a14443558e5712620d2c7358e2f037a0a946048d5e812f05b40008dbd008639d40018d95062e2404512871b097213043938e6f22ae105428886ab1cae0d2c008405b820e03ac2a691708087010c01fc18d007d010e0168e71000636546ef80431bf603ac5314043805a39c42788ddf000236f40018d95020e052409091550e362ef4399805b037e07046af8e6b0126010c1d68c0c80b7377c28f89e1000236f40018d95020e0524090871b0e6642240f181a10aa634cc3ea82d7011a0f4c21987f702e9010e070916a807f00b473880011b7a000c6ca8dfb01d6370a01ecd73233d00ee0d080fc803b0c5c0008dbd000636540a480491cae007412b800701da09348fb829b1cd900b60008dbd000636540a4841f005a377c01d81e3035a445422080971ca2357a01dcdfb000236f40018d95020e052401681210e362ef40d08d331bbe46ac22081b305e900b6016803b01fe3b5a01dc0031b2a37ec02180011b8636f2016c1951a6639d40008dbd000636540838149031a37ec071803b1cde00b4090917115f21c6c2938d8d1abd00b66fd80011b7a000c6ca8107005900ee6fd80011b7a000c6ca8107098200b689387270e764eaa008cd091c5d000e0ce81a7000600046de8dfb029634cc07184ab096639cc736840d005a32440c88ddf021600ec008803d007e39ba01ec00723c600f412285831c5d00f6000803d1b790046255802d192239cc00180011b7a040400884bf1cde116402bc4130915004669981911bbe00446fd403b9a6606446ef8dfb000236f4071814b02f500b60c884b31cda34cc01684371ce212ac739840d096a12946fd80e3000600046de814b1bbe042c5f6808d03ce12e425f812d0e7639bc39991e308b2104c0b990a707f20de421c402d9a6600046de8dfb029606448978dde80431d0c736401181c600047bc8dbc800737ec73a802d0956000485d8e7301be37ea000c001220a015c6ca80211bf600447398159000600ec02d8d5f180a1bec8b8405b804237ec0018d9500ae31446ef80010222070c0a24057804201360218dfa8023000c00080211bf644141ad8d95192a377a001c0211bf6000c73a854b1ce61534738841f0002058c5e28cd902260502000c04d1cda000473880031cea00846fd80111ce6152c07581428003004473980211bf6056425c80031cea152c0268e6d081a13ec627873f000239bc57c8c051abd01360108dfb002239cc0ac80031cea152c25c804d1ce2103c27d8c4f0e7e00846fd815900060afc73a404d800239bc1e5833f0cc600846fd80111ce605640018e750a962be46af804d0e763012026c0031cea00846fd80111ce6152c4f08d5f01ba000473784e3097200ec5de87cf2096030429a8ddf056e1b1c0e28185214500060268e71097200447398409007600846fd8159000639d42a584fb0f721e5c1f583c511fa39b43df80570176000202bc24101f60b0c00391770492387a026c4b9007600447398409004237ec0ac80031cea152c27d87bf0f3603ac2414011804237ec008815100ad00460108dfb000639d40088e710a9a03ac02d84d31cde135425c8cd9015a013433185c30e0a00ec0108dfb000639d40e182bf1bbe1cec39e87971792474c8cf8e6d095e3652056c4d3002239c425c8e6f004237ec0018e750a9a00ec15f873b0f2e2dac5b891d31549013601d80211bf6357c4318741180900460108dfb009a02ec008404d8a0a132c26a80211bf633640ab81511cae3654258855d065e0dc2008c05b09a639bc02684cb09aa12e401d8cd90956129c2548d951cda458c2ae88fd0f321e5c5e4878f0dd60494428824100220c5c2b190851c3d016e2698e6f080a039a021c0e3054634ca01dc03b1b2a00846fd80ad0086377c084805b183e39c202dcd95017645c2021c04300b6110400181c51cb6429a02dc0430076) (ReplayFast.packedGroup 6 0x77e084844b024107160bd8b42815f176c05741c3845a075a0d9c3b91f7d06be29c8232834b0cac14141899d0a3a1c2a58e0282c7058c34f41858dce1a1c95e418190fa2da20becb7d0b222dd20bdc059008105d6247866f0ab218bc24e416f846228ea0b6c3a3031205ae185936a82bf0544301800923b5056e0b786ab23b9054e08589308293199c195855c80a7014c6f74145964a148c58c414396de2eac5dd413d95ae2c8c576852315b504a65288129148e149452241299e6a292c813858b149903ee302860d0abd01de185806d00ee1fcc1c8807982fe010203bc12d00ee0c2c1db80fb00f23f2409490b107121b1481f40fb86160d0c7e48079249a03ec1c8407786160d0c03b839104ea03e40d6407786160d0c7e4807900ee3ecc6c1925b01f749cc0c0859106e903b600d8fda80ef0c2c1a18fc900da199c35d838905d601dc09e814301da15847be90ff22ce11b40a2842d22ee03ea0a2c6bb0cce0c2c2b0899281db01b40768143827a0c2c7e4807700f2199c35d816f099247840fe8215252904f6185813d00f20c2c7e4816f06ea0c2c7e486670d761a6c00d855c827b0e24185806d027a03b60bf80ec827b3df42a1406d80824d8c020806d061616e42e0826f027a108435d817f18aa40fc0ef8367035904f60ce936a826f04b46d441299b060ee402041239c4e354c15c8d5682271b94621406d80da0db40948700822329244fd8a51149e292c2ea8f36820f029c0838111169a2d045a78b4302fa2d1a088c11116a22d745ad87c51e45044606f811114a22e1c5748b688223445c41386ed022604445248fb5149d044e5618fb5159104461d9853316fe2d8c5ba87c50cb22e8a083cac116e6291c5b68b450a662d4a036c06d06d6315207ed01516a214945ae406d86161aec2d0806c81f704b4872406d80da482418586bb18aa006c385406d81f601b424380c881f7122406440df93f628245108a110a66286a064c53f22b61b12060c5cb04f609e40fc407984ba323a035c3771e5649d2015c04116de00ac7e7817f00822dbc01586e71f9e2dc40358a4716be2dcc946929124be2a041b88f57166a0e5417f8ddb1e4a175c0d181ab168a3d7c6fc80cf1e02298a035cac116e63cf441386ed0ca63cbc59a402b96de2dc432986b900f201ac5a992990d0e2c145608309148e0eb41348b5f16e22cd414c81b10bae3cbc50b8fd9103a20542ef85c5030643e4187830d16d62db4015855725a22d12035cb6f00f22c145af8b710ca6123c337806b168a01640f680810612291c47581b116d6060c7ec406b96de2d7c0358b7080f32d7c2f98b71255a046c5a98b4500d714b47968b34808301ac36380410dce01e44f4404193d201ac4ef827113c21b1c06480c113ce194c33590571f7203ec4ee848d0fa227642ad8f1b122e3d8465489e50bda161c2c7858d06c20fdc4e589e3060e349c7bd8f8b008227541049199052e0cea060c06b00f3277c138858b13ca3d8478d89d880d727ac4f48079139e196c4ef806b13b610ac4f0852313b24e542eb847927263cbc78287d5103a205424885550f421f0c0ac8ec52612144c28d80e31dfa1cf44cf878f22964dcc1ee407980d6276c4ef866701be150424a86870b9a03044f389d913c2147c9ca847927261f542aa8fd1103a1e8403c40c18d0e1ae437280c10d89037e90489e700d604444ee84950d0e173495e89d7075648244f386530cce1ae406484950d0e03fc42984e9077a3e2c17f84b705320f2c4e483a701be4012035c6b9019203f44ee84950d0e475416a853709ca0eac37283f113ce194c03585cd0b8a066c4eb82ff0fea0a644e4406b81fa277416a86e513ce273c03589d481fb27644ef89e10a4209cc4f381071e3903264f089e913be03244f580fd13ce14144ee9369020f19642c889e281fb27a44ef80c913d609c427886530cd603ec3e890da819327a406489e30b22279c07e811113b903f607e89e909e2277c08389db272a2762083c61505a9032607e847513d213c44ef8fb51036207c3e886f10aa2147c29185212412276c4ee89e70192010c4f240fd93d217cc08989e30cb23ed440d87d101fa277467289e70dca1a5c08340fd93d2044c4f185d109e214144f380fd117d044e4f484f10b22161c4f389e50cda22fc2eb89d88223277c13989d8820f27844ef850513ba1484287850d020a27644f489df1ea6420410b849f0b990416106925c81ff125432140fd8ce2275207dc81b10523e92078c26b056216d42d840e78342039a048c25b0d76173404840ed8b562782073c26f258d007e35c801e809f013c6ff8dfd1c0103862ef82b281bf181c058843081af304c89240d390361f4440f85210cde13d41e485188183162c0d240bb875e0c2433b85a4815b19d42478fa3102a1b0c2ce85a31f2902865d2868501a5025e1d4905d000101d61d2813680cb16dc091405b8bf2084a02bc37910450136323821c808719549c84027874e009a01fc6470e9500ee06490e8806f01c416e402d98463bba010c00d050500766d982871a2d005631c88a6802314949ac40038d0626e2000c003009a007473980011b7a00b485d84bf1cde00440218d5e8023000c06d81f6800700046de80031b2a041c0a48121003a39cc0008dbd005a12fc73784b9004200fc73885491cea103c0018d950292)))) (q (q (q (ReplayFast.packedGroup 6 0x4db435d80cd03ba076c7c885ab20b60d4488484a90956450c2e1816310ce013408f8d7b2292457c5748bea823f39a42a68df8819b147c381837102fe4db475c80a300061aec0b480231fe218e418980cd0a72055c26684d11e723f04503811e819b147c29f80cd02c6129c0e141698a3e05a417180cc82d301f428f853902ae129c25484cd234a3f04891415786e228cc02e8d7b229243dc5f58ae92211047e0168050819b0dc4519805d20be35ec8a4910915c217b41d9821d1019028e00083b90c7501c66ed8df923a236e2026c5f5019a06ba00aca89143e083c5bc4003814605fc92f92e70d763ffc82883b526da013413a80710006193432085f7034606a400a850522ea0cfc14f858b221a0b9200ac6c50c8218e429f8a6725e2058c00a926b01f5000e1da80710d8a028c0bf925f0c8218e47ff9051023e068c0d4800314ce248c0a0400380064594491910e80e301c40bf925f0c824b9c7ff9051076a4db402682ff06f2055c373929b0a762d6c5b88b3d16f22d9c0f48b8282af45241b88ddb034606a40d58df91b2234b4046815103bd028e0bf83b526da09d408f86bb014501c60bf83b526da09d408f86bb014601c404a905125ce3ffc0bf925f076a4db4026839502ae2d8432c87c5157e2d0c33b884882af1f1418d839502ae05a45fb8a7a82d30e540b493cb142105a633b8fec82af0e545fb8aba80e302540bf83b526da147c03886c70ad501c613a811f0d7605a43ae80710c263d3a04ad2e720a23ffc0bf925f076a4db402686410bee025428f8f411442055c12e8aaa82af4b9c04a85f702fe497c320851f1e822da41da936d1ffe0bfc828804d023e082c5ae8157144207ac40d876704ea18e41238395106a2ee42918be68417147c25c852d26420c6204ac095102a07ae97390511ffe05fc92f83b526da01343e283950d85055e13a811f0d7605a43ae80cf0a72184c914409582fe0ed49b68275023e1aec04a80a382d218443ae40958f864b9c8288fff02fe497c1da936d009a1f1432082ff072a025405192070dca055c87b8b3303d62f6c5d4813517a907ae35f881b0ece1f440f58ae716de28ac2be8a9c83d719644b18a87121a28b20abc6b1091e3b8415086611036055c3ff81eb172d055e337867d15a5028e5b48ee1167d025682892e71ffe05fc92f83b526da013431c827506f2028c5ae8247012a282453a815715e502563e28a2116d21da43e182ff072a097455589b313622e6c32d8ecf0cc23b7c7af881d1036189c2498491211201a43b38353064e08a41058f5520da0b9c0468095051509769e58a8a848f0d5c82f80030c2e162c8868f5482af0bfc48640a3a5ce41447ff817f24be0ed49b6804d0f8a190417f8395240e4a6c372853b16b22a6408a866110361d9c0518a0914e220d456140a394fa284c2be8b54809b18e41da85f704ea46942c385dd221a18d402680a305c9012e6ad8df91c5a376c72c8f1305824f8201ace3d009639a47088e3d1a7a055c1238035252d03c6078905c84af241458642558d563e32126c16104a60dd2125c5cb25d1092633e87f084831f3441085a6840f0234823414585f61f5a008c011028901be09684970932081c037423987a61bb4992813e81d703ac0f2873d133e022c676847923f5084e6b5854f1acd05e614381788367034c81640ad8a5e02b20bac6211fad03de13483b10bda18a206cc3d30dda169a02fc3990cb60c0c02f40d580fa040411c8b9e809f0c545b8402389da1fca000c67f0056008c027864113aa046c000817f205201461098ac8809f008c94e89d48003000408d8ad48047010407b80010d0a19fc34386410772046c0bf92a120520e341c9837104f64c5c13e91051bca05d48b981b701aa45f490c80d9009e0144011834717d6457c1268e3b1b0a374c719891307ca31246f4417582fe4b5a07bc0f70db21b4c28f86411fee05d4020416d8ca6196c54383a302da3ff203bc3a300ed05d6320901900021a1433f866902fe4a841c6839306e20e5498b8a23005a206c09787b50fa205d427a83c91eb629fa0baca870602196c0f58b6481ef01040bf80f70db219041c6867f02ea2e0a07bc0010cfe1a1c0d986d50772090407b84f517050906000852113e903de74e80f71f6e452473441b3800219fc34386410082046c0bf92a126c240a41c9837122922e0c13d84f504fa379473241318bb604c20bac68516fe2b2400083a31512195c180804102362d9c5a686b502e9000633f86870cd219041208b590ca606cc509800114860edc1ca8f4b10361f441d18079822a1a3a000c2410d0e06cc509867f16b2194c55e8001072a3d2c40d9307074629f2000c6870cfe06cc12082b71426190403c800104920e742dc8a7d072205b60b6807680f3190436a8079071909262f98a1300020e7453e806d00ee4a8499f861c836719041d281b3008109063438b5a846714ec34386b9092a17140cd814d07e23cfc23942318be60412116c6e7000108ae6078b3c818303041c7421d854e2b2210bc19323b9084e51a8abb157e2ba4504420d83b601020fdc4c727be122a0fbc42b1a02207440a938113d907be51c8afa824f22bc5c340df81be284a03fcb5d157a0ebc580407b888e049a02ac07b00fe0eac60985f7042a16b2029d2990081008e01180530a9601520f4c5570fd1) (ReplayFast.packedGroup 6 0x28c53c865b00da01040288b2f023607b40408afd045606c451f405180da2ccc051804100a219fc89685910dca481c57e822b166e2ff451f405180da2ccc59a85230be6028c53c80411676055c57e822b060601441208b311eda3d0c1d592991fce28fa051c04100da028c59892990a764a8457e8b33147e09a42f992091e862cec55c83ab0ca612541848299141e060c59b85570ba21ec47da8b39103a021446c8b2e8147028c32c81ea81472cd459980a3047a2cea051c06d00822ccc24792a115fa1ac42c886c50dca2cdc1dd80a11572155c2e88a3f165e2444051406d80da2cfa0f5cb370ca6164459d406d808207dc0f588270dda055c59e8fb50c89008e036802283d707dc0f583ab000603cc8668f3d1e6a2b4c2c58ad083d7080c0f5885f03ee000c95880f283d72cf40fb817f1ffa209c376820103ee3aac7fe8b3d03d63d2c507420383ee000c36391008403196c53c41f795722bf41c18b3b075e2cf459a8591166e19642e88ba31665073e13585df05e60ab410d8fad004e051434182270b1608ec97f92fb078207540e7899c83d729e475b8b3c83d3055c82e41e79432442450d8a2126ce287a098ca09157a2b140988abe83bf34548448d1683bb42e497f41c38be61b9433f86dc8367076410680c5077d062660983bf031106be3fa806e833f2b3c56f8f5315cd061e050804081870e64061418599220ea4148925c82ef37648a58d2a82db2d6c5bf8b4d10022cf20afc11f0d7903c61ca926901e1027e106819d013e3a1c7428dc1097a42246cc409f803608340ce815f0dce1a2c4fb816d1b7e3a0c6cb809f1cf2162c474416d841a1b9c0af866502d707c40b4c1f30325057e3bd820d02be095425c8041030a1b7c6e08e59034606741168bc31b31057e020877b09ce07840c28e871d0a37846e0819f15f23a020abc0170081052e001804080db0e8c036413384a200da074c14b01d20794301873b0012475a03dc109177a1c9c399904b22ae04cc3a8867d00f50456096905c82232da45818575157d00b604a9149023e466487b8f57022235ec016810d15e206c42f98ac714de08f41c2811502530eac7a14111a29202548cc90f7023e00b408686c1102a1f0c94c8081022a15945f54095a332417c8a4811f21ee44cc9948f251e5e04545f58815092a02147518f570a4a3d84088402d8d8e45241dc811b012a17cc75c8f4322be00b208fc6531d8104465428ac506ba2df2086d149017a0e6489a40f3802e44b4079924f0e060eac2c58591022103ce5278017225a28bc32d80f3075604a441386ed1e5e28fa079c017225a291c5288a4f1d7227ec68088151d4604a41a885251ec22ad2011d24f26c601dc0f9802281ab148c11c8f4c81a74a7402040cd81d2057a048c695012100e635b803880df0e9c03740758bbe01d2032c5cb00c903068a28b8e802717ec00940b98c562a22051c3090491021629c803a80e327142d09131065e443a028c3990365013682a8b828097084c6a740378116341c4e680aa806b05448e040178006005c373811b253a00041dc92a11f3e4af428f802d006a00ac028803716ce2d9453f8b510ca634047c38962806f00dc5a08a4314fa07dc5ad4037806e2d345c18a890aca13d412187c6806f176401b8a87169607dc5264037891e194c78286bd01a629ea01ac003002e1b9c08d929d25423e7c00083b9257a147c016802b13fe284c50a8a11143a195c2b28f7712c500b66bd914921ee2fac08a86b115d2123c2b28a090f8e1f2c40f89ff143a05d446a401782fe0de40518017075600d40d181bd034206e40ce816b06e200b46ed8d9120e23bd40ef4035802e0eac0518077006a00b60168f56806b028c001801700ee0dc46fc804b20be0dc46fc817f1bb60de402680351cd21494298852f006d01361b88df902fe376c1bc81770e6a1cf40268e6903a640ac6dc404d8e6a1cf439c8715009a073c6ad82d320963974220852b2716079c0ac8e66809b1cd439e87370e5636e47788d210a52079a025c0e301ba34b46ad913f030e416a01bcdf91bb631440388d91039e12ac6ad8e6702b22f4a01ac1d503a6356c6dc80dd0126042c0b987370e721cac38a8d21265a412a016d05f229243dc48b9132802f028c001817f0e063ae49b6802b005a19041c9838d04f608040d181a90356005c01a8023006e05a40ee403586e200d430c8b9f1af6012a01ac02b2432117485b861922863794003818901fa3d648844017840200ac1b88689006a00dc23a8af92432117485b80171cd213548494037804603cc3f9403583ba13840eb402d8006028c3818eb902fe4db401a81a303e207cc1c78203071a128c11685cb04f60804011864d203e00b41e5864d0c724cdc24591b1128e00da016d01f06e20f54253848b01720504016821c806b000c05187031d7200ac1b8817f26da088c0268035019a075c0868e41047e030482f8d7b229243dc5cf80d502da0bf487d8085022a14e424540c19bf203046ad410d88b2137c29f40c19bb639649b68e41047e38b4160803d1b2206a408684b30181033622e878915f23ebc64b4035809a11d400180a30e063ae4015837102fe4db40ee905b15f2390411f80171cb239a41a8852520bd005e1b8905f1af643dc2928af50bda3a5400b84090069013600180a30e063ae4015837102fe)) (q (ReplayFast.packedGroup 6 0x206c329800b0cc603fc17f84950d0e17cc55d8043030617345088aff053204a40204043a60e29ea00fc6630ac6175c2a7854b241a10f476f8ecf07ae12447ed897b07ba3ba43c5827f24f1002e02f805100022d6c5a88b4116b2175c29184790ca63f4411c8f0526023c2c40e8809091a13c43d0920307ae3f6c5ad8b590ca601e2000c0510972002c0218b8316ca3d143e5881f00023ed45bb4001808612e40058b651e8a1f2c40f8b830bae1774361815f072a04b40c1804d000217343aa8119021e0864044801e8087014403e804316ce29fc7e8881b260e2afa03ec05100fa010c5b38b61026a060c0e2407d808613d43378b670ba222fa03dc6b90fea06bc0cd4043847a010427a8ac900f62dfc03e8b79124e010c5a6880f01023da43be8a4e80fb0144020807b16fe1564564848f0d6a3d1444687c7169a235402c8183151101ee96080411592123c35a866f0aae195403d87fd126a0c2454492a1161901ee27a866f10121a32039c1cf00a1019e0f68ad880bf1b94005863300810116358821080171b141d5920900be0114048804103a607540e680c100a21b94050867f0a1a031c2c58ebf1a86143c09684f1038644b418b85910be61ae4059800b08fa11fc03380730162127c0a483311a7e260c6c081251e3e1c6c6ed8d5b00f636e2033c47500f9002e37286670a1a031c287812d09e20c5c904851f0aa21f541e98eb50dda019c064911502b6002a064c6e50cfe162c27886b901620e5424f90210aba2c3453987a680cf019c03982071b4a37247a28a24818f162c96c407d842e040c03e815b035615b2060c6e5008a199c62183570cfe162c9048041039a070c050912d0122017c28f85910be60eac02880b30182031c0648a4b01a63b7c7a286230c5a28a414c8bce81a701443e487a902da1f2c40f87c904d21f147da817511b21c5c81040c98756482428f805f0122010489686e501420114333858b0cfe310c1ab81c3039a030406385910be602cc02880c901a60c2408389fd14ba0ad452c4107911a2902069c091146903268628130818f014451d8b090dd23dac3be862d108a1f92060c0510b16482428f80c1162a2c2458d842708f210ba060c6e50cce310c1ab858b0cfe17cc05980c1148a2afc33d8b6281230eec04840c1916e2d9a022c045016b1b940c3409d8556025a022c65f2412017c2a083bb0b1642742cc8597039a07540e980c9008a044c04e91150c32482406486e50cfe15040e180b1075209fc08992d90b221ae4030849f1a7e157484280070182385498640b180c206b204ed20901921b9404b86e50a1e08c2022c599241207340ea81d303860eec28f86e50be61ae435584c7221e07ec7cb8147147a01140128109024242243908709016a0bf413f80c701621b8c04e8a910861031e594914b185902d62f986b91f7a16fc82e818480bf482428f86e50756024489680a10776073405a858b160a291c5a285ef16be2dc45a98a8100be2db205ad12d160a070c37280a1225a482433f85910be6014428f80b501670e9c09681ad0166020c287850d2636041205acc59016a034c0638b6a81a71894184819f15dd031e5b8865905323d4c51340b5974e2f5c5ea8ae714be109c2f7903d0169024690486e5030e1502034cb67222229fa00ac041002a041c35d817f01a618e432081630a1e05a40eb80c7042d005602885910042010400a86a91f6e44b4034804f012101a6020912d075613c411180fd00d10056020912d00060eac27881450046164402880150a3e01a4111c021044608945ad8fdd170d089648b829484473f8c5b340158042010400180510b22008c896814502fe0eac27880fd00d20e5485e82251c4a008400a8fe3122e0b62034c051000603cc0108069043b088c180821d0cba155c2e9823b16d222f45ae423b800603cc4a7822b96b6089e7ee8b66843b2de45bd8b61043a2d52111ca89151629f453f821d855e20ca034ca09158608743f0806914de0994758828d086e2b2c55f861f159108763e4821d16d23b84572421d90564022083c041225a041a10dce8d1a7a10dc74d41078b22162c0018021020d051601080030046013c048805081a705fc35d82230b6502465b98b7116a62a0460a8b5e8043034c0208003200e008432681570c2e0a142c8809081cf055c03ac1f1032500860208003200e493c0ab83a500ea039c5d0802080eb010403a8eb902fe177c00190070c82055c927859120ca468c2c5864d0c7209bc35d814503b2032410d828311564f7c8cd83cf0fce0a1210dc50502ad051613783a5028a055c109c9230325083e37c8d6c841b03cc51d42079bc6383469c82071b4901965bd905f27a22c3c2e88a8b0606196c0328a5118264b52032c5df27a21afc40e87e10ba22a2c32d85f705e609ac105861d059a16ec2b3820900c9082e372811104022a2c32d820b103a1f842ef82f304d616445bd85d10ace082415681ab0511082e7da859116f5080e09390371441080629282010a4a1b3c7b0858b1989080678d805082231b9402080bb96ce000c05d811114fd02ee5b38b5f00a202ec0fbc59116c102ee5818b690ca2205475181f7116e02ec55f41f796062da455f806d01fa3dc20f5cb7116fe43645b341cf96b63d145b3411b884e10a45d640a3877a4752028c051167901b61d381ce80a3) (ReplayFast.packedGroup 6 0x72c6a340098002047400e80410dce004c00481cd038e36c46e08f1701ba065468b808b0c06001c77e80eb06b21cec39e8dc905822ef44cf8101026636d2004c001001208b402c81ab00b5018e000806280b7000405b801d0082016c031cf390a7d016e000801d0dce010402d8dcf1c06347c707810902aa005c60982b71a0e2f7c389405b80020104373815100b6378468c808b00bf005c60982b706b1016e00086e7016e00748a28a6280b3000400e80410dce074c6d88dab01ba298a01bc0010a7d0026000801d00821b9c00481d31b6236ac06e80010dce298c6d840098002047400e8395035a02dc02086e703ae01646e78de101ba05449d4873d0e822f243b180371bb60c848ac88c1019a00246e8800706b20adc07c40378002010400e81d70dce093401b8dd5000e2e7c12282ec80b3000405b801d0dce024c02c8e0301ba05448188e59049a00dc5cf835880b300040848093016e0074373837b02e61cdc39a871f0e7a23fc02c80631bf1016600080410dce093401b82db173e083201bc16124cd007600080410dce07cc0e081bf036a06ec0d1819d034208b402c8dc11a8e35d46d58d1701260dec08480db1732333400387370e721c7c38a870911fe02ac01b8db904b2007202cc001034608b40d0819d008206d40df81c103e61b9c02c8d411b3235dc68a837b0216036c5cc8ccd000e1cdc39c872b0e2a1c240a98f93006e36441298d8680b300045ec853e80a7348c6bc8d2c809f2c5c0a787370e56032a022c5ab094e086a01dc65f0a0a254c2c889f3067e074c45540398bee00e4287850d042a064c2c585ac807317dc2c5808305ee16b2015cbc5212e0762009c02b000200e450b80130082000c5828b5f16e62dc45608575150216440368b6b214a2d4a01cc001002601040018b0500722dcc5b880d10bca00ea01cc00100723e6a021d2dd215100e60a580138056000400983790b5200045b98039104e3cd401dc58b16d900e65b886ed0b223ed45b54027902e064a009c01300820834000868300822dc45b98b050bda00840528a17009e2a0456085d90cb619dc9a940138082004c0138b050042285a009c01300020de42d48b5316be291c33a852f0bda1b4441383d31dc20142013c01304fe08342f68b5316be2c14297817f004e0e540278fdf15820eac9a5858b1056093c5b6402796be2d4c5b880ad00272dcc000c0010026017c5b740138d16004a00fc12d0cce10645564013800200aa005d3311fa10006005800101020102000c01f001602d400080270086055c009803916a22c0c8ea83ab00d1004e35c87f5016a055c0c1806f002642ac8ea8b5714862d543d88abc8027199c2f986b9077a07b405082330daa290c5aa80130f622d5a01cc00b016a055c013801f00a2175c00080390c7e125495e83ab00a500e600f80510bae002c05a815702be206c3b6881d004e0004016804103da01141d5805300760164585816f161200e453b405982be206c3b6811f01860c240d88a4d145e21848448f5e80a7290c580900b14f901162f990ab1e862d5c521826d160100e63388038808705ec0054027801614f4020401f80a200045ad8053001600045ad801f07ae126c29b849500762dfc8ea83ab0d0e02d45c18441149e010c013806700b201ec2428a8880872d9c0108043143e02bc3b74027801600040518b5a803f014400f8a4f001600045ad8537092a00ec5bf91d5075602d45c18441004e176c2e98a1f16f2060c5448041090a019a013cb670852002c0008b5b0a6e125401d8b7f003e293c2f4855923aa0eac34386b5016a1104013876f00862c3413487ed06e601043cf875700ce016421f822f04fe0662021c0b5170619b42e68a89005a2b2401cc22f069d009e87c826902ae2c3200fc00100a62d6a005c00b00fa002c029801f161a014402f8b83004e293c2ed85d3143e2de40c1858715122dfc564938d0909009e00f8b0d149e09a45a685ef00a211e45b385230d6a046c02f8b8310222b249c68309004e2de42ab865526e22444968897f0f961bc43b7880f0fb63b3c2aa816502f248ca013c58700722dfa00fc05f00a21ac42eb801f16ca2d0c7e88427103a009c5818043148a17bc134804524ee167c5b0404380a6002a013c07d0015007e028800b092a1a1c02f8043003e01e45a58b471fa2206c3b380270042173450881e914f615f455d402780a2017c03c8b4b1fa2205476486530086007c5a385d70016125434385f30d722bfc0208f4325320eac5208abb20161ec418487e3036202f45a4829902e20e54333812d0b8a0c34187858d1422016c1fa85df067e026c0138fdb035a343c043407980a2010c3d085d70016125402f852308f24c2476283d7015201e43298fd1272a0354782881509e213e4071862d0f863f6c76780b902e201040f28a630a761cf41b8802d133e0ca40bb40798016017c03c8b0b00fb3e7c020407980be010c00f8b770aae01442eb800b1222014c526404380a2017c3e4881d1fa22d2c7fc813e803f002c33180ff0bba158c9d380510bae1ac424a868700be1e843d4801f1696148c23c93091d8a0f5c2c3897b02fa07fc2ac85e7089e023c228885101b61e2c38380ab04fe49bc70e85cd1615007e005866301fe01442eb84951fa220543e1804308f24e5406a84f709e2007a021c0511fa2))) (q (q (ReplayFast.packedGroup 6 0x1e40d181a1002e0272004c1e1011a033c00b80628003001c1668041002a000400481390b1601c2000c01d004200640208003004603cc0098011002a16ac00380510b2e162c2c8861925b24b7486f911501ea020409881230ef2000200ec0190026004400a808f002a004c00885ab0c320072000c001043901960008064812b00041014093800202ea048c00103cd023e0008188811b000404f408b8002095a044c0010459021e0008b688107000409340818002037a03fc00100fd01f600081ee80f700040c040558002015203cc00101d901be00080fc80db00049e8406b80022baa034c00121e5015e000805680cf00047e540638002304a00dc0010035017e0008fc480b700041c0405980024162029c0010dcd013e0008b8080970004565404980022e12023c0010a8901160008b0e808700045ae403580022cb2018c001170d00be0008a8a805b0004510401f80022dea00ec013002200542d580070b2e4454307858b0b3217dc020900325ba0074178800101da025a00ec0c50b220adc2d582cd2232469c01780310c0e088400087a5028206cc0cb894d041d0056003858b0002001c286801b0a1e197c00e8015014e004402082cd1d7e00a410a801f000217dc0c986970b6603142d68163040a045c0d9401f8002001c287801b0a1a085435585f7094e12ac16681930b660a3c062830d061e0b7c125827703f1007628280068023001c0b58040801307f42c58996800f010400b8001000e0024373801d0051001e0008009003a1b9c012800100a2001c00e801101520024373801f05c6129c98d821a803f000400d801d0dce00240968da9062e0adc0288007002202a402080131d3a3f6c0aa8f9d024a3a5438d8bbd0e4e341c42b8d6d1b9a32740628a9b0089001e000801d002202a400480410dce004c25c8025062e04b46d490891b9a005c0288029056e001c74e8155024a1c6c5de8d071ada32740628045003e122a003c0010dce002400e80410022005c0148051097200940968da92112373409c83170152140c25382150436001c8d580e519ba3842014c00101ad0096000837100490076000905f002614ac0008041002e281200cc001014d004600080090dce004425c80290342000400884b900121b9c0098035003a006402185ab222a00b489c8e688087000400884b90dce002401a801d00323a840168e68806b0004014c0a71a79006600c84b9003a00043738009025a36a418b8013032a006c6f3805100520b8c98d8e9b08fe4d0a014c0130b562a7c7ed401d800212e40534019800212e400486e7014e3842008c0010022002402086e70032068401a8e10803300043738d1f03e2068c0c6819d045a346468a80191a2e289418b8321064a014a00cc10903e206e40db8d351a2641c41bd81730e6e1c7c8ac8d2d04aa093469d8d25209e0b0418b806b04190046000800900821b9c009801d003200a469e80170022050c1c0813c805300a401ac0010ad500a600080090dce37346d482c50002014437381951bce078c00985ab1d362f2c23c84a71d2a3a3447e8c6d233d009604a8e68803b00043738009003a06542b58d3c803b000409781e30012010437381db03b2007411681a90356077a00ec00103c6002402086e700260e5400c81ad039203bc021913e8033078c0d384ab0f4900260008019035208b437381a709560644004801d0a3e004c09684b300a214fc25c80251c1e373c68f8e05029e042c04680cb086e013c83587290aaa1cd448f8ccd06f24f42012c0010a7e12e400c812d0dce12ac0c88009003a004c0128f83005a376c89d9139091628f2012c001003204b437381a70956007400990610842122c016913b1a5900660008009025e00743738013003214fc25c90891afe27e40128d15222a462454f88b915590096000801900261b9c00e8009008214fc25c90891afe27e48018da7025e0aa407180251aee07340e58d991a8203a4783800724ce3642012c4b90052348200cc00100120074373853f097200648448d7e8033000429f84b915ee002437384a72112458c6ce8da1080a006412a8d908033000425c90890a0e140c0978f1700920d5c01682cb1f6e001c10a83bf18263662004c00100821b9c0048019038e06446ba40198002002437380351aea069c00080090dce00d46ba8dab003a36c40098d1701c606a411684ab004a00640f2873d133e21e430c8006806b000402380350dce010400e81d103a6018c02581a91a8236646bb8da70126056402f404b80021b9c02081d1003a074c0318013045a00040d681d1228a074c00b804b1bc234d474282cf02b200040f28fcb20be1cf448b8f66809700046098eb30229011e00080350dce010400e81d103a6380c68f8d4f1afe05740d4822d1732001c00b9267030237e4096810c806b0004373801d006a069c6bf403580021b9c020801d03a2074c0318013034e0b144fc40098002007402086e70026002402c803503a2074c031804b058a0004373804103a200746a78d491a26019c668403580021b9c02080091a8e07546e080591b56042400e8db10a3e016c89f81ab000608b41bd8b0f16062bfc02385eb08561ea44ab803480b700043738041001200746d880591b56016c68b4067811a04244cf8bc90e6a4534461817304fe0c5c1bc809680b7038c5314059838e) (ReplayFast.packedGroup 5 0x1f403b803100d614943ee8e871c2200a43e58059056e35b40288ecf007a04da00fc01f003201dc008401f802600c45b38525003201dc586801f0b162dfc564877f061220a43b68812803f2d9c01887dd0f9601ca00dc047000100660048040802b006c25b400f8026003c01885910d4a007c04c83d700f200bc9e5802d00420192007c6a70b161644352800f003200540158b7916fe07ac2f2882b0fc23da42bd822900660c5c09680791ff60d041eb9237041217542b440339ed2162c5bf859116f22efc35286170c0a1834323830d061e2b243be8a4f0c9e00cc03c83cd00a203ec2e98263190500ae1008012803304445b18a4515622afa00ac00f0d4e16642c8830b10ea0e8c19e81912491003e2c585910c2e181400a800f004200645bc8a8916fe07ac586865d10560c0c7b480bf0b8e15ec5ad83e3045215e40158a4f03ba0102015cab11591006601080130a4a082c00c8f61104e1bb406c8fb501862c1a00ccb75150a2c245f98a4a801f004c292800f0f8a0abc35e88151d463d845ba8a852796286a00ac11116ce2d8453f8a450ba20ccc581802127962852007cb79143e2a2446381ea801b1414005850f004d002e01b8000801305ac00581bd037207041d58015031a068c00981f100a6001c0448c030bea014400d800d003a00ac0048104801700540c681a30342004c0f881e30032014400d800d02d6014c0038089088200d423a91b7090e00240c78c9d001e002c10a80f1007e33e2007cd351ac2007413f800e8017022c037800b1bce0dec5854035834605ac044800700a6005400c801b001a004c0f891dd226e00d460180cf00c500d62fa81f1031e041482e8cf900f205348118468801b07cc0f88193033a068c0d081f303e200d40f881f3043e001c24d808500a6012c0069123046e096c04e404b83e607c425b90e500f218dc27280970276217411a80e0806b001c253821f067e139c64e8c030d3900660f981f1003214e40c98006803301440dd81bf002a06740c681a30342004c01b8441006a40140258019003b00740418917116d012e00a80110346005428f803503424014028807b00fe004c77087cb103e3f44416831d1f6a02540268f610b22162c5ba4035806e110402881bb037e147c00a819d031a068c0d0801300c6006401a804500872d4448b8042808b018c02b8087010601b40258045091e060c33e830911d6007a02bc5d7122e19d47f980670cb207da01ac01500c60144009801d845600c200ccd5d1b2634bc6dd8ddd01b6412c846908a802b07cc07340119472015c01a4009891201d400481bd00a6121c0c781f10912186410f825b0d3a)) (q (ReplayFast.packedGroup 4 0x1c32f82cd004e00343038597025600542c891a68023001c0018013012e0044020809300a20c7403f80428023001c0098395008200441d5801d00a1004609680390c821a647e440078022000c009800716ca012429280511e36245c7858f6107561b245be85ed149a005c5ac90fb015a196408f839516ee496c991804c802f07d4020401180be1a2c00981570022149403340118d16004402081570006001c00980170032415c02889171e36327c1bd807f1ec2099a00cc68b02ae019a00bc68b02ae000c33586530d163ab403340118d16004400980410a4a005c03340118cd6000c008859d0dde1b22008c68b0112068c00180130ca6198440d87d11d261794965868b000e33940088a4b1486125404280408023194c330881b0fa2339440a8ea3204e0eac335868b0082005c067887d00fe3ab429c81668007010400f80290022000c00c803100262d9c5448ac90a4a0c0424a808516fe1dfc414876d1026009200fc01f16b500a600f80110a722d6a008c0190016001c34189c500c2443c0b09164800700440018068803f01440188013044e2d9c01880131e8a1f2c41681eb0b16005c03e4019803201dc0088013006200a4262801f15c21b3441383d3003201dc035805103163f7458f805b15c500a600f80070082006403b80130a72) (q (ReplayFast.packedGroup 2 0x445402e4003800e000c32f82cd0d0614144e284950b22018400a89f3067e14e414088aa8007000c009806f001a0144008806300860114810831d102a021c58180f714890046001800d00a2175c0038013004216442c58041004603cc157813101223cbc4658265103a021c87c804e801b00340a58010801b) (ReplayFast.packedGroup 1 0x800f00a500060098007059a197c00180010016006c34185050b42271424a858b00120184130803b0b2e45946b780050426071c0d28055035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30153 : (runProg 6 (evenMask 217) (s30153,get4 s30153 0) p30153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30153 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5076 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨(R u117 Z2847 117),Z7458,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4182 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1087,Z1087⟩,⟨(R Z2053 u56 56),Z6366,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3027 121),(R Z7786 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4410,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u42 42),(R Z6672 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3359⟩,⟨⟨(R u78 Z631 78),Z4612,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1472,(R (R Z5646 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u116 Z2646 116),(R Z7094 u64 64),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R (R Z5126 u32 32) u96 96),Z913,Z913⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6078,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u57 Z2916 57),(R Z7538 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4252,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,(R (R Z5395 u109 109) u126 126),Z1117,Z1117⟩,⟨(R u106 Z2164 106),(R Z6446 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4448 u32 32) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1300,(R Z5563 u109 109),Z1300,Z1300⟩,⟨Z2402,Z6803,Z2402,Z2402⟩,Z3417⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4654 u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1531,(R Z5718 u112 112),Z1531,Z1531⟩,⟨(R u53 Z2723 53),(R Z7157 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4074 u15 15) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R (R Z5236 u32 32) u96 96),Z970,Z970⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨(R u121 Z2938 121),Z7649,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4310,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1146,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1146,Z1146⟩,⟨Z2207,Z6510,Z2207,Z2207⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z543 u91 91),(R (R Z4488 u102 102) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R (R Z5599 u32 32) u96 96),Z1338,Z1338⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6900 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3472⟩,⟨⟨Z741,(R Z4724 u126 126),Z741,Z741⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5790 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2745 117),(R Z7264 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4128,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z5289 u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2014,(R Z6290 u64 64),Z2014,Z2014⟩,⟨(R u121 Z2976 121),Z7720,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4352 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R Z5478 u91 91),Z1179,Z1179⟩,⟨Z2234,(R Z6597 u64 64),Z2234,Z2234⟩,Z3261⟩,⟨⟨(R u68 Z580 68),(R Z4528 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1404,Z1404⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩,⟨⟨Z757,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z757,Z757⟩,⟨(R Z1761 u102 102),(R (R Z5835 u109 109) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2786 117),(R Z7369 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5089 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R Z7473 u64 64),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨Z175,Z4192,Z175,Z175⟩,⟨Z1094,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1094,Z1094⟩,⟨(R u120 Z2066 120),Z6382,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3039 121),(R Z7802 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,(R Z6688 u64 64),Z2276,Z2276⟩,Z3376⟩,⟨⟨(R u78 Z679 78),(R (R Z4622 u109 109) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1487,(R Z5674 u102 102),Z1487,Z1487⟩,⟨(R u116 Z2696 116),(R Z7117 u64 64),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5160,Z917,Z917⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2922 57),(R Z7577 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z228,(R (R Z4264 u32 32) u96 96),Z228,Z228⟩,⟨Z1122,Z5405,Z1122,Z1122⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6462,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3097⟩,⟨⟨(R u78 Z478 78),(R (R Z4459 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1311,(R Z5571 u112 112),Z1311,Z1311⟩,⟨Z2407,(R Z6828 u64 64),Z2407,Z2407⟩,Z3424⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4676,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z5726 u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u53 Z2728 53),(R Z7171 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4090 u15 15) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5241 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,Z6202,Z1986,Z1986⟩,⟨(R u121 Z2942 121),(R Z7672 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z317,(R (R (R Z4320 u32 32) u91 91) u96 96),Z317,Z317⟩,⟨Z1156,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1156,Z1156⟩,⟨Z2216,(R Z6532 u64 64),Z2216,Z2216⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4496 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R (R Z5603 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2459,(R Z6931 u64 64),Z2459,Z2459⟩,Z3493⟩,⟨⟨Z745,(R (R (R Z4908 u15 15) u32 32) u96 96),Z745,Z745⟩,⟨(R u1 Z1672 1),(R Z5796 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2750 117),(R Z7282 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4144 u102 102),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),(R Z5297 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6306,Z2024,Z2024⟩,⟨Z2999,(R Z7731 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4368 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R (R Z5482 u91 91) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,Z3317⟩,⟨⟨(R u68 Z587 68),Z4536,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2583 u52 52),Z7028,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3572⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1782,(R Z5855 u126 126),Z1782,Z1782⟩,⟨(R u53 Z2819 53),Z7420,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R (R Z5116 u32 32) u96 96),Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z6026 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z7487 u64 64),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4202 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1104,(R Z5360 u102 102),Z1104,Z1104⟩,⟨(R u57 Z2100 57),Z6406,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),(R Z7822 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4434 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5527 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2293 u112 112),Z6725,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3384⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4632 u109 109),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1498,(R (R Z5681 u102 102) u109 109),Z1498,Z1498⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7127 u64 64),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3914 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5201 u112 112),Z938,Z938⟩,⟨(R (R Z1919 u102 102) u109 109),Z6130,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2930 121),(R Z7604 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4282 u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1126,(R (R Z5419 u91 91) u102 102),Z1126,Z1126⟩,⟨(R u106 Z2178 106),Z6482,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z514 u15 15),(R (R Z4466 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1319,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1319,Z1319⟩,⟨Z2415,Z6845,Z2415,Z2415⟩,Z3430⟩,⟨⟨Z733,Z4689,Z733,Z733⟩,⟨Z1568,(R Z5732 u112 112),Z1568,Z1568⟩,⟨(R u117 Z2737 117),(R Z7201 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4102 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2001,Z6214,Z2001,Z2001⟩,⟨Z2946,Z7679,Z2946,Z2946⟩⟩,⟨⟨Z328,(R Z4334 u91 91),Z328,Z328⟩,⟨Z1162,(R (R Z5449 u91 91) u102 102),Z1162,Z1162⟩,⟨Z2222,Z6548,Z2222,Z2222⟩,Z3237⟩,⟨⟨(R u4 Z557 4),(R (R Z4508 u102 102) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1364,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1364,Z1364⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6958 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3503⟩,⟨⟨Z749,(R Z4941 u15 15),Z749,Z749⟩,⟨(R u65 Z1700 65),(R Z5814 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2758 53),(R Z7319 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4160 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z5318 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2028,Z6330,Z2028,Z2028⟩,⟨(R u57 Z3003 57),(R Z7758 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4376 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R (R Z5493 u91 91) u112 112),Z1211,Z1211⟩,⟨Z2242,(R Z6628 u64 64),Z2242,Z2242⟩,Z3337⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u116 Z2599 116),Z7042,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3579⟩,⟨⟨(R u78 Z785 78),(R Z5028 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1802,Z5954,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7433 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5121 u32 32) u96 96),Z899,Z899⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u116 Z2904 116) 120),(R Z7511 u64 64),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4224 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,Z5387,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6418,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u116 Z3087 116),(R Z7836 u64 64),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1290,Z5541,Z1290,Z1290⟩,⟨(R Z2318 u46 46),(R Z6778 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3390⟩,⟨⟨(R u78 Z689 78),(R (R Z4644 u109 109) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1507,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1507,Z1507⟩,⟨(R u120 (R u116 Z2710 116) 120),(R Z7144 u64 64),(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z5220 u91 91) u126 126),Z966,Z966⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨(R u121 Z2934 121),(R Z7622 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z291,Z4290,Z291,Z291⟩,⟨Z1134,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1134,Z1134⟩,⟨Z2189,(R Z6492 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z526,(R (R Z4482 u102 102) u109 109),Z526,Z526⟩,⟨Z1331,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1331,Z1331⟩,⟨Z2445,(R Z6873 u64 64),Z2445,Z2445⟩,Z3446⟩,⟨⟨Z737,(R Z4702 u126 126),Z737,Z737⟩,⟨Z1595,Z5742,Z1595,Z1595⟩,⟨(R u117 Z2741 117),(R Z7247 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4116 u15 15) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),Z5279,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z6254,Z2008,Z2008⟩,⟨(R u57 Z2951 57),(R Z7704 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,(R (R Z4342 u91 91) u112 112),Z334,Z334⟩,⟨Z1172,(R (R Z5462 u91 91) u126 126),Z1172,Z1172⟩,⟨Z2228,(R Z6568 u64 64),Z2228,Z2228⟩,Z3256⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1396,(R (R Z5622 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3539⟩,⟨⟨Z753,(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),Z753,Z753⟩,⟨(R Z1734 u42 42),(R (R Z5822 u109 109) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2762 53),Z7350,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4166,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z6350,Z2032,Z2032⟩,⟨(R u57 Z3013 57),Z7779,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4390 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1221 120),(R (R Z5506 u91 91) u126 126),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2261,(R Z6652 u64 64),Z2261,Z2261⟩,Z3352⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4596 u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1447,Z1447⟩,⟨(R Z2634 u52 52),Z7071,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3586⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u15 15) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨(R u117 Z2843 117),(R Z7443 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R Z5080 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R u117 Z2848 117),(R Z7460 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4184 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R (R Z5346 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6370,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3028 121),Z7788,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z384,(R Z4414 u126 126),Z384,Z384⟩,⟨(R u57 Z1242 57),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2270 106),Z6677,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3372⟩,⟨⟨(R u78 Z633 78),(R Z4614 u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1473,Z1473⟩,⟨(R u116 Z2649 116),Z7098,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,(R Z5135 u102 102),Z914,Z914⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z6098 u64 64),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u57 Z2917 57),(R Z7556 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4256 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R Z5396 u109 109),Z1118,Z1118⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6448 u64 64),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3094⟩,⟨⟨(R Z464 u42 42),(R (R Z4450 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,(R (R Z5564 u109 109) u126 126),Z1302,Z1302⟩,⟨Z2403,(R Z6805 u64 64),Z2403,Z2403⟩,Z3418⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4666 u112 112) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5723 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2724 53),Z7160,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4076 u15 15) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5238 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1981,Z6186,Z1981,Z1981⟩,⟨(R u121 Z2939 121),(R Z7651 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z307 u15 15),Z4312,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1148,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1148,Z1148⟩,⟨Z2210,Z6512,Z2210,Z2210⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z544 u91 91),(R Z4490 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1339,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1339,Z1339⟩,⟨(R (R Z2450 u109 109) u112 112),Z6904,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3488⟩,⟨⟨Z742,Z4728,Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5793 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2747 117),Z7275,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4138 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R (R Z5290 u109 109) u126 126),Z1023,Z1023⟩,⟨Z2018,(R Z6292 u64 64),Z2018,Z2018⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7722 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4358 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R (R Z5479 u91 91) u126 126),Z1180,Z1180⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,Z3263⟩,⟨⟨(R u68 Z581 68),Z4530,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1409,Z1409⟩,⟨Z2560,(R Z7015 u64 64),Z2560,Z2560⟩,Z3548⟩,⟨⟨Z758,(R (R (R Z4985 u15 15) u32 32) u96 96),Z758,Z758⟩,⟨Z1765,(R Z5836 u109 109),Z1765,Z1765⟩,⟨Z2806,(R Z7387 u64 64),Z2806,Z2806⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R (R Z5090 u91 91) u102 102),Z869,Z869⟩,⟨(R u4 Z1831 4),Z6006,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2895 120),Z7476,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4196 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,(R (R Z5351 u32 32) u96 96),Z1100,Z1100⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6398 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3052,(R Z7807 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2278,(R Z6706 u64 64),Z2278,Z2278⟩,Z3378⟩,⟨⟨(R u78 Z681 78),(R (R Z4624 u109 109) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,(R Z5677 u102 102),Z1495,Z1495⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7118,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5165 u109 109) u112 112),Z922,Z922⟩,⟨(R u53 Z1885 53),Z6118,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2926 57),Z7579,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4266 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,Z5407,Z1123,Z1123⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6466,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,(R u116 Z3098 116)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4460 u32 32) u96 96),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1315,(R Z5584 u126 126),Z1315,Z1315⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,Z3425⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4682,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1553,(R Z5729 u109 109),Z1553,Z1553⟩,⟨(R u53 Z2729 53),(R Z7187 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4092 u15 15) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5242 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,Z6206,Z1990,Z1990⟩,⟨(R u121 Z2943 121),Z7673,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z321,(R (R Z4322 u91 91) u102 102),Z321,Z321⟩,⟨Z1158,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1158,Z1158⟩,⟨Z2219,Z6534,Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4504 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R (R Z5605 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2461,Z6940,Z2461,Z2461⟩,Z3495⟩,⟨⟨Z746,(R (R (R Z4924 u15 15) u32 32) u96 96),Z746,Z746⟩,⟨(R u65 Z1689 65),(R (R Z5800 u112 112) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),(R Z7286 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4154,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R Z5305 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2025,Z6310,Z2025,Z2025⟩,⟨(R u57 Z3000 57),(R Z7740 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4370 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5486 u91 91) u109 109) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2239,Z6610,Z2239,Z2239⟩,Z3323⟩,⟨⟨(R u68 Z589 68),Z4542,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1435,Z1435⟩,⟨(R Z2584 u52 52),(R Z7030 u64 64),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3574⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4990 u15 15) u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1787,(R Z5872 u126 126),Z1787,Z1787⟩,⟨(R u53 Z2820 53),Z7428,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R (R Z5118 u32 32) u96 96),Z887,Z887⟩,⟨(R u68 Z1851 68),(R Z6028 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2901 120),Z7492,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4204 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R Z5382 u109 109),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z6410,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3077 u52 52) u64 64),Z7824,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4435 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5529 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,(R Z6730 u64 64),Z2308,Z2308⟩,Z3385⟩,⟨⟨(R u78 Z686 78),(R Z4638 u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R (R Z5684 u102 102) u109 109),Z1499,Z1499⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7128,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4062 u15 15) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,Z5202,Z942,Z942⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,⟨(R u121 Z2931 121),Z7615,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4284 u109 109),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1127,(R Z5420 u91 91),Z1127,Z1127⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6489 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4468 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z1325,Z1325⟩,⟨Z2418,(R Z6847 u64 64),Z2418,Z2418⟩,Z3441⟩,⟨⟨Z734,Z4691,Z734,Z734⟩,⟨Z1571,(R (R Z5736 u112 112) u126 126),Z1571,Z1571⟩,⟨(R u117 Z2738 117),(R Z7214 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4110 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5255 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2003,(R Z6230 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2947 57),(R Z7681 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z329,(R Z4336 u91 91),Z329,Z329⟩,⟨Z1163,(R (R Z5451 u91 91) u102 102),Z1163,Z1163⟩,⟨Z2224,Z6550,Z2224,Z2224⟩,Z3243⟩,⟨⟨(R u4 Z560 4),(R Z4510 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1365,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1365,Z1365⟩,⟨(R (R Z2477 u46 46) u64 64),Z6968,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z750,(R Z4951 u15 15),Z750,Z750⟩,⟨(R u65 Z1703 65),(R Z5816 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2759 53),Z7329,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4162 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R (R Z5325 u91 91) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2029,Z6338,Z2029,Z2029⟩,⟨(R u57 Z3010 57),(R Z7762 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4378,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),(R Z5498 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2247,Z6630,Z2247,Z2247⟩,Z3339⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4590 u109 109),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u116 Z2602 116),Z7048,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3581⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1803,Z5958,Z1803,Z1803⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7438,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R (R Z5122 u32 32) u96 96),Z901,Z901⟩,⟨(R u68 Z1859 68),Z6062,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2905 120),(R Z7521 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4236,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,Z5389,Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3088,(R Z7841 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z436,(R (R (R Z4443 u32 32) u96 96) u112 112),Z436,Z436⟩,⟨Z1293,(R Z5551 u109 109),Z1293,Z1293⟩,⟨(R Z2319 u46 46),Z6779,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3412⟩,⟨⟨(R u78 Z690 78),(R Z4648 u109 109),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1509,(R Z5697 u102 102),Z1509,Z1509⟩,⟨(R u116 Z2716 116),Z7147,(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5222 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1945 u46 46),Z6148,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2935 121),Z7624,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4292,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1135,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨Z2194,Z6494,Z2194,Z2194⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z532,(R (R Z4484 u102 102) u109 109),Z532,Z532⟩,⟨Z1335,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1335,Z1335⟩,⟨Z2446,(R Z6877 u64 64),Z2446,Z2446⟩,Z3469⟩,⟨⟨Z738,(R Z4704 u126 126),Z738,Z738⟩,⟨Z1599,Z5751,Z1599,Z1599⟩,⟨(R u117 Z2742 117),Z7248,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4118 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5282,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2010,Z6262,Z2010,Z2010⟩,⟨(R u57 Z2953 57),Z7715,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4344 u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z5463 u91 91),Z1176,Z1176⟩,⟨Z2230,Z6570,Z2230,Z2230⟩,Z3258⟩,⟨⟨(R u4 Z566 4),(R Z4522 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1397,(R (R (R Z5623 u32 32) u96 96) u126 126),Z1397,Z1397⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨Z754,(R (R (R Z4980 u15 15) u32 32) u96 96),Z754,Z754⟩,⟨Z1735,(R Z5825 u109 109),Z1735,Z1735⟩,⟨(R u53 Z2763 53),(R Z7352 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4170,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2039,Z6354,Z2039,Z2039⟩,⟨(R u57 Z3014 57),(R Z7781 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4392 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1224 120),(R (R Z5508 u91 91) u126 126),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2264 u42 42),Z6654,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3353⟩,⟨⟨(R u78 Z626 78),Z4598,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1450,(R (R Z5642 u32 32) u96 96),Z1450,Z1450⟩,⟨(R Z2635 u52 52),Z7077,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R Z5060 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5974,Z1814,Z1814⟩,⟨(R u117 Z2844 117),(R Z7452 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5081 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z5994,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u116 Z2890 116) 120),(R Z7467 u64 64),(R u120 (R u116 Z2890 116) 120),(R u120 (R u116 Z2890 116) 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4186,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,(R (R Z5347 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2056 u56 56),Z6378,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3036 121),(R Z7790 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,(R Z4416 u126 126),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2271 106),Z6678,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3373⟩,⟨⟨Z637,(R Z4616 u126 126),Z637,Z637⟩,⟨Z1475,(R (R Z5651 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2665,Z7104,Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,Z5142,Z915,Z915⟩,⟨Z1871,(R Z6100 u64 64),Z1871,Z1871⟩,⟨(R u57 Z2918 57),(R Z7565 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4262 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R Z5397 u112 112),Z1119,Z1119⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6450,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u116 Z3095 116)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4452 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1305,(R Z5565 u109 109),Z1305,Z1305⟩,⟨Z2404,(R Z6817 u64 64),Z2404,Z2404⟩,Z3420⟩,⟨⟨(R u78 Z695 78),(R (R Z4668 u112 112) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),Z5724,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2725 53),(R Z7162 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3682⟩⟩,⟨⟨⟨Z88,(R Z4078 u15 15),Z88,Z88⟩,⟨(R u4 Z976 4),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,Z6190,Z1982,Z1982⟩,⟨(R u121 Z2940 121),(R Z7659 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z315,(R Z4314 u91 91),Z315,Z315⟩,⟨Z1151,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2212,Z6514,Z2212,Z2212⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z545 u91 91),(R Z4492 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1340,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1340,Z1340⟩,⟨(R (R Z2451 u109 109) u112 112),Z6914,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3489⟩,⟨⟨Z743,(R Z4730 u126 126),Z743,Z743⟩,⟨Z1659,(R (R Z5794 u109 109) u126 126),Z1659,Z1659⟩,⟨(R u117 Z2748 117),(R Z7277 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4140 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z5293 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2020,Z6294,Z2020,Z2020⟩,⟨(R u121 Z2981 121),Z7724,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4360 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z5480 u91 91),Z1181,Z1181⟩,⟨Z2236,(R Z6600 u64 64),Z2236,Z2236⟩,(R u120 Z3295 120)⟩,⟨⟨(R u68 Z583 68),Z4532,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2581 u52 52),(R Z7021 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3550⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4986 u15 15) u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1770,(R (R Z5837 u109 109) u126 126),Z1770,Z1770⟩,⟨(R u53 Z2817 53),(R Z7391 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R (R Z5102 u32 32) u96 96),Z879,Z879⟩,⟨(R u4 Z1833 4),Z6010,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z7478 u64 64),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u1 Z180 1),Z4198,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R Z5354 u102 102),Z1101,Z1101⟩,⟨Z2083,(R Z6400 u64 64),Z2083,Z2083⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7816 u64 64),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4426 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2282 106),(R Z6708 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3380⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4626 u109 109),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1496,(R (R Z5678 u102 102) u126 126),Z1496,Z1496⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7122,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5169 u109 109),Z928,Z928⟩,⟨(R u117 Z1909 117),Z6122,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2928 57),(R Z7587 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4268 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,Z5409,Z1124,Z1124⟩,⟨(R u106 Z2176 106),Z6470,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3101⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1316,(R Z5586 u126 126),Z1316,Z1316⟩,⟨Z2412,(R Z6838 u64 64),Z2412,Z2412⟩,Z3427⟩,⟨⟨(R u78 Z699 78),Z4684,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,(R (R Z5730 u109 109) u126 126),Z1564,Z1564⟩,⟨(R u53 Z2731 53),Z7191,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4094 u15 15) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5244 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,Z6210,Z1995,Z1995⟩,⟨(R u121 Z2944 121),Z7675,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z322,(R Z4326 u91 91),Z322,Z322⟩,⟨Z1160,(R (R Z5445 u91 91) u102 102),Z1160,Z1160⟩,⟨Z2220,Z6538,Z2220,Z2220⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4505 u102 102) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1358,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1358,Z1358⟩,⟨Z2463,Z6943,Z2463,Z2463⟩,Z3498⟩,⟨⟨Z747,(R Z4938 u15 15),Z747,Z747⟩,⟨(R u65 Z1692 65),(R Z5801 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),(R Z7291 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4156,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z5310 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨(R u57 Z3001 57),(R Z7747 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4372 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5487 u91 91) u109 109),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2240,Z6618,Z2240,Z2240⟩,Z3331⟩,⟨⟨(R u68 Z590 68),Z4544,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1436,Z1436⟩,⟨Z2585,(R Z7035 u64 64),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5021 u15 15) u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,Z5903,Z1788,Z1788⟩,⟨(R u53 Z2821 53),Z7429,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R (R (R Z5119 u32 32) u96 96) u109 109),Z888,Z888⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z7500 u64 64),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u1 Z192 1),Z4212,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1108,(R Z5383 u112 112),Z1108,Z1108⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6414,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u116 Z3083 116),(R Z7831 u64 64),(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4436 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R Z5534 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2313,(R Z6747 u64 64),Z2313,Z2313⟩,Z3386⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4640 u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1500,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1500,Z1500⟩,⟨(R u120 (R u116 Z2705 116) 120),(R Z7136 u64 64),(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4066 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R (R Z5209 u32 32) u91 91) u96 96),Z956,Z956⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u121 Z2932 121),(R Z7617 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4287 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1128,(R Z5422 u91 91),Z1128,Z1128⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6490 u64 64),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z517,(R Z4470 u102 102),Z517,Z517⟩,⟨Z1326,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1326,Z1326⟩,⟨(R Z2426 u15 15),(R Z6855 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3443⟩,⟨⟨Z735,Z4692,Z735,Z735⟩,⟨Z1593,(R Z5737 u112 112),Z1593,Z1593⟩,⟨(R u117 Z2739 117),(R Z7226 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4112 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5266 u126 126),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2005,(R Z6232 u64 64),Z2005,Z2005⟩,⟨(R u57 Z2948 57),(R Z7686 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z330,(R (R Z4338 u91 91) u109 109),Z330,Z330⟩,⟨Z1165,(R (R Z5456 u91 91) u109 109),Z1165,Z1165⟩,⟨Z2225,Z6558,Z2225,Z2225⟩,Z3244⟩,⟨⟨(R u4 Z561 4),(R Z4512 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,(R (R Z5619 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6970 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z751,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z751,Z751⟩,⟨Z1706,(R (R Z5817 u109 109) u112 112),Z1706,Z1706⟩,⟨(R u53 Z2760 53),(R Z7331 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4163 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z5326 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z6346 u64 64),Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R Z7767 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4380,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1215 120),(R Z5500 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2248,Z6634,Z2248,Z2248⟩,Z3341⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4592 u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2611,(R Z7052 u64 64),Z2611,Z2611⟩,Z3583⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5034 u15 15) u109 109) u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7439,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5124 u32 32) u96 96),Z908,Z908⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6070,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u120 Z2909 120),Z7528,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4244,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5390 u109 109) u112 112),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3089 116),(R Z7847 u64 64),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z440,(R (R (R Z4444 u32 32) u96 96) u112 112),Z440,Z440⟩,⟨Z1296,Z5556,Z1296,Z1296⟩,⟨Z2321,Z6787,Z2321,Z2321⟩,Z3413⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4650 u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1518,(R (R Z5705 u102 102) u126 126),Z1518,Z1518⟩,⟨(R u53 Z2721 53),(R Z7151 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),(R Z5228 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1948 u46 46),(R Z6166 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2936 121),(R Z7631 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4302,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1137,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1137,Z1137⟩,⟨Z2196,Z6498,Z2196,Z2196⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z540 u91 91),(R (R Z4486 u102 102) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1336,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1336,Z1336⟩,⟨Z2447,(R Z6882 u64 64),Z2447,Z2447⟩,Z3470⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5752 u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7256 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4120 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5283 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2012,Z6270,Z2012,Z2012⟩,⟨(R u57 Z2955 57),(R Z7717 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5473 u91 91) u109 109),Z1177,Z1177⟩,⟨Z2232,Z6578,Z2232,Z2232⟩,Z3259⟩,⟨⟨(R u68 Z574 68),(R Z4524 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R (R Z5624 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6992,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨Z755,(R (R (R Z4982 u15 15) u32 32) u96 96),Z755,Z755⟩,⟨(R Z1736 u42 42),(R (R Z5826 u109 109) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7353,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4178,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1070,(R (R Z5343 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2041,Z6358,Z2041,Z2041⟩,⟨(R u57 Z3015 57),Z7782,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5509 u32 32) u96 96) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2266 u42 42),Z6662,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3355⟩,⟨⟨(R u78 Z627 78),Z4604,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1452,(R (R Z5644 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2639,Z7079,Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u65 Z843 65),Z5064,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u117 Z2845 117),Z7455,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5087,Z859,Z859⟩,⟨(R u4 Z1825 4),Z5998,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z7471,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u68 Z174 68),Z4188,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R (R Z5349 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u120 Z2062 120),Z6380,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3037 121),(R Z7795 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4420,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2272 106),(R Z6686 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3375⟩,⟨⟨Z639,Z4620,Z639,Z639⟩,⟨Z1478,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1478,Z1478⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7106 u64 64),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,(R Z5158 u112 112),Z916,Z916⟩,⟨(R u53 Z1874 53),Z6110,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2921 57),Z7575,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z225,(R (R Z4263 u32 32) u96 96),Z225,Z225⟩,⟨Z1121,(R Z5402 u112 112),Z1121,Z1121⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6454,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u78 Z472 78),(R (R Z4458 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1310,(R (R Z5570 u112 112) u126 126),Z1310,Z1310⟩,⟨Z2406,Z6826,Z2406,Z2406⟩,Z3422⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4672 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1543 78),(R (R Z5725 u109 109) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2726 53),(R Z7166 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,Z6194,Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R Z7666 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z316,(R (R (R Z4318 u32 32) u91 91) u96 96),Z316,Z316⟩,⟨Z1155,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1155,Z1155⟩,⟨Z2213,(R Z6530 u64 64),Z2213,Z2213⟩,Z3211⟩,⟨⟨Z546,(R Z4494 u102 102),Z546,Z546⟩,⟨Z1346,(R (R Z5602 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2452 u112 112),(R Z6916 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3491⟩,⟨⟨Z744,(R Z4732 u126 126),Z744,Z744⟩,⟨(R u1 Z1663 1),(R Z5795 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),Z7280,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4142 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z5296 u112 112) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2021,Z6302,Z2021,Z2021⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7726 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4364 u91 91) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1182,Z1182⟩,⟨Z2237,Z6602,Z2237,Z2237⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u68 Z586 68),Z4534,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2582 u52 52),(R Z7026 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3566⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4988 u15 15) u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1771,(R Z5842 u112 112),Z1771,Z1771⟩,⟨(R u53 Z2818 53),(R Z7396 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R (R Z5115 u32 32) u96 96) u102 102),Z882,Z882⟩,⟨(R u4 Z1836 4),Z6018,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z7482 u64 64),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u1 Z181 1),Z4200,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1103,(R Z5357 u102 102),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3074 u52 52) u64 64),Z7820,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4428 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2284 106),Z6716,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3382⟩,⟨⟨(R u78 Z683 78),(R Z4628 u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1497,Z1497⟩,⟨(R u120 (R u116 Z2699 116) 120),Z7123,(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5195 u32 32) u96 96),Z935,Z935⟩,⟨(R u117 Z1913 117),Z6126,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2929 57),(R Z7596 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4272,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1125,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1125,Z1125⟩,⟨(R u106 Z2177 106),Z6481,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3105⟩,⟨⟨Z493,(R (R (R Z4464 u32 32) u96 96) u126 126),Z493,Z493⟩,⟨Z1317,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1317,Z1317⟩,⟨Z2413,Z6839,Z2413,Z2413⟩,Z3428⟩,⟨⟨Z732,(R Z4688 u126 126),Z732,Z732⟩,⟨Z1566,(R Z5731 u109 109),Z1566,Z1566⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4100 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,Z6212,Z1998,Z1998⟩,⟨(R u121 Z2945 121),(R Z7677 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z327,(R Z4328 u91 91),Z327,Z327⟩,⟨Z1161,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1161,Z1161⟩,⟨Z2221,Z6546,Z2221,Z2221⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4506 u102 102) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1363,(R (R Z5607 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2472,(R Z6945 u64 64),Z2472,Z2472⟩,Z3501⟩,⟨⟨Z748,(R (R (R Z4939 u15 15) u32 32) u96 96),Z748,Z748⟩,⟨(R u65 Z1698 65),(R Z5809 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,(R Z7306 u64 64),Z2753,Z2753⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4158 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2027,Z6326,Z2027,Z2027⟩,⟨(R u57 Z3002 57),(R Z7753 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4374 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5492 u91 91) u112 112) u126 126),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2241,(R Z6626 u64 64),Z2241,Z2241⟩,Z3335⟩,⟨⟨(R u68 Z592 68),(R Z4548 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u116 Z2598 116),Z7038,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3577⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5022 u15 15) u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1789,(R Z5950 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2822 53),Z7431,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R (R (R Z5120 u32 32) u96 96) u112 112),Z895,Z895⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6050,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u120 (R u116 Z2903 116) 120),Z7509,(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4220,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,Z5384,Z1110,Z1110⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6416,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u116 Z3086 116),Z7834,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5536,Z1288,Z1288⟩,⟨(R Z2316 u46 46),(R Z6763 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3388⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4642 u109 109) u126 126),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1505,(R (R Z5687 u102 102) u112 112),Z1505,Z1505⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7142,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z5215 u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u121 Z2933 121),Z7620,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,(R Z4288 u112 112),Z281,Z281⟩,⟨Z1129,(R (R Z5424 u91 91) u112 112),Z1129,Z1129⟩,⟨(R u106 Z2186 106),(R Z6491 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z518 u15 15),(R Z4472 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1328,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1328,Z1328⟩,⟨Z2444,(R Z6868 u64 64),Z2444,Z2444⟩,Z3445⟩,⟨⟨Z736,Z4700,Z736,Z736⟩,⟨Z1594,(R Z5741 u126 126),Z1594,Z1594⟩,⟨(R u117 Z2740 117),(R Z7237 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4114 u15 15) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),(R Z5278 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,Z6234,Z2007,Z2007⟩,⟨(R u57 Z2950 57),(R Z7696 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z332,(R (R Z4340 u91 91) u109 109),Z332,Z332⟩,⟨Z1169,(R (R Z5457 u91 91) u112 112),Z1169,Z1169⟩,⟨Z2226,(R Z6566 u64 64),Z2226,Z2226⟩,Z3247⟩,⟨⟨(R u4 Z563 4),Z4518,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R (R Z5620 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6979,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨Z752,(R (R (R Z4966 u15 15) u32 32) u96 96),Z752,Z752⟩,⟨Z1712,(R (R (R Z5821 u109 109) u112 112) u126 126),Z1712,Z1712⟩,⟨(R u53 Z2761 53),(R Z7342 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4164 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2031,(R Z6348 u64 64),Z2031,Z2031⟩,⟨(R u57 Z3012 57),(R Z7775 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4388,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1218 120),(R (R Z5501 u91 91) u126 126),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2259,(R Z6649 u64 64),Z2259,Z2259⟩,Z3351⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4594 u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1446 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2613,(R Z7067 u64 64),Z2613,Z2613⟩,Z3585⟩,⟨⟨Z811,(R (R Z5035 u15 15) u109 109),Z811,Z811⟩,⟨Z1808,Z5966,Z1808,Z1808⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7441,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R (R (R Z5125 u32 32) u96 96) u126 126),Z911,Z911⟩,⟨(R u68 Z1862 68),Z6074,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2914 57),(R Z7530 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4248 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,(R Z5394 u109 109),Z1116,Z1116⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6428,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z461 u14 14),(R (R Z4446 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1299,(R Z5557 u126 126),Z1299,Z1299⟩,⟨Z2401,(R Z6792 u64 64),Z2401,Z2401⟩,Z3415⟩,⟨⟨(R u78 Z692 78),(R Z4652 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5717 u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2722 53),Z7155,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),(R (R (R Z5235 u32 32) u96 96) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1949 u46 46),(R Z6168 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2937 121),(R Z7642 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z304,(R Z4308 u126 126),Z304,Z304⟩,⟨Z1141,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1141,Z1141⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨Z541,(R (R Z4487 u102 102) u112 112),Z541,Z541⟩,⟨Z1337,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1337,Z1337⟩,⟨(R (R Z2448 u109 109) u112 112),Z6898,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3471⟩,⟨⟨Z740,(R Z4722 u126 126),Z740,Z740⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5789 u109 109) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2744 117),Z7262,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4127,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5285 u109 109) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2013,Z6274,Z2013,Z2013⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7718,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4348 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5474 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2233,Z6581,Z2233,Z2233⟩,Z3260⟩,⟨⟨(R u68 Z577 68),(R Z4526 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1403,Z1403⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3545⟩,⟨⟨Z756,(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),Z756,Z756⟩,⟨(R u106 Z1746 106),(R (R Z5830 u109 109) u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7361 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4180,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1076,Z1076⟩,⟨Z2045,Z6362,Z2045,Z2045⟩,⟨(R u121 Z3026 121),Z7784,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4402,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R (R Z5510 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2267,(R Z6670 u64 64),Z2267,Z2267⟩,Z3357⟩,⟨⟨(R u78 Z628 78),Z4610,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1469,Z1469⟩,⟨(R u116 Z2645 116),(R Z7081 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5982,Z1816,Z1816⟩,⟨(R u117 Z2846 117),Z7456,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30153 ok30153)
