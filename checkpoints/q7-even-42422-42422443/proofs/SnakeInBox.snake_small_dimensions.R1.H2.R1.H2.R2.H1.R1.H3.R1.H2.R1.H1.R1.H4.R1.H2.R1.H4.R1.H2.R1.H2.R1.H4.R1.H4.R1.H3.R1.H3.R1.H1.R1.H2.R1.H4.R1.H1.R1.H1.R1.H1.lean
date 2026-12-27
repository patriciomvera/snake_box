import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s34068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 1044919785474965518) (lf 90117)) (node (lf 1297089471455674384) (lf 138547391594550) (lf 1044931881713664038) (lf 1297089471455674384)) (node (lf 1450145) (lf 1026907583170576414) (lf 1450145) (lf 1450145)) (node (lf 1144036915530088654) (lf 981901275053113428) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1384601) (lf 3342663) (lf 8191075026037589147668) (lf 1384601)) (node (lf 3959808043) (lf 1035953267547095140) (lf 1044957171957874748) (lf 3959808043)) (node (lf 14698504387) (lf 8486466138791496826924) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 1022424877082640398) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3506559) (lf 7231916392896497319958) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 113261777895476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 837768491838160948) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792527724592) (lf 1022418282294476848) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1269787) (lf 1134993976576671774) (lf 792721499508572192) (lf 1269787)) (node (lf 66524279136309) (lf 138552693194836) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1080966172667117626) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 6493974566855176880140) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1138823) (lf 3227941) (lf 7969741115451901263886) (lf 1138823)) (node (lf 55528894341157) (lf 1144016568860000314) (lf 8191327237512327004198) (lf 55528894341157)) (node (lf 125908377182403) (lf 981871586628550686) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1080981565830070358) (lf 1859683) (lf 1859683))) (node (node (lf 13624270987) (lf 3162463) (lf 7674638249566820237332) (lf 13624270987)) (node (lf 33538124849165) (lf 95668115193886) (lf 1044953874765119568) (lf 33538124849165)) (node (lf 52232104501263) (lf 1080959575597170734) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 82470016368662) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 12483338298) (lf 7674737329858134196246) (lf 14161207443)) (node (lf 3959857203) (lf 14630469686) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 963869282746941492) (lf 119311307530389) (lf 119311307530389)) (node (lf 974899) (lf 1022431477239513148) (lf 974899) (lf 974899))) (node (node (lf 981886983952621706) (lf 95666571755566) (lf 972865486348337184) (lf 981886983952621706)) (node (lf 94905178124557991190806554) (lf 139652607492186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331868874) (lf 9371972912422530613306) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980549821) (lf 792710504392294412) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1155205) (lf 3244337) (lf 936826793187852302) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 1026933973798649934) (lf 7674737344151785357360) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 1144001175227400222) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 1144034160576036954) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370651179753903570950) (lf 3391851) (lf 127553281441812) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 9298086850338686091310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 127558583795738) (lf 16980517101) (lf 16980517101))) (node (node (lf 47832447049751) (lf 16107217008) (lf 792718200973688858) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 131953878499386) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1135009369000722486) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 1022431477910601798) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915351) (lf 98964972421172) (lf 6789194542823244169252) (lf 52228882915351)) (node (lf 12685107381) (lf 138554572243056) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 1026940568519524428) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089201) (lf 972854491232059404) (lf 2089201) (lf 2089201)))) (node (node (node (lf 335897) (lf 3440955) (lf 7674521155976508391444) (lf 335897)) (node (lf 3825541157) (lf 117656670437462) (lf 7969876246530466807864) (lf 3825541157)) (node (lf 14564270279) (lf 94563100704812) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 9298240003512342544486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3424633) (lf 6051252714582900473878) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 102266258800686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1035923578652721198) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 124805576114212) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 86870344515614) (lf 6493992592248802672672) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 119854821228598) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135041811574325428) (lf 7674485122781442850828) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87421577519247) (lf 1144013270325116980) (lf 1044938478649311268) (lf 87421577519247)) (node (lf 69823216705567) (lf 8855247890182446678046) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418639) (lf 9371909873022863589454) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 5903633721598635327502) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 6936696425724523053070) (lf 286727)) (node (lf 10805829777) (lf 102263507484730) (lf 7969822193439333613606) (lf 10805829777)) (node (lf 13356277955) (lf 9371873817837565493278) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915261587614) (lf 1135023662652194900) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1138699) (lf 3457359) (lf 738671706910261268) (lf 1138699)) (node (lf 11611234443) (lf 1144039658604183652) (lf 972891874627551294) (lf 11611234443)) (node (lf 42336231399437) (lf 981879283209945132) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 1022405086275698708) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 11543814188) (lf 6936804516513626652694) (lf 1204243)) (node (lf 132503030849709) (lf 12080382004) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 927840484519936052) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 1022420481854636088) (lf 16175177905) (lf 16175177905))) (node (node (lf 10404369013426501148682) (lf 837764097616855084) (lf 1044931881311010848) (lf 10404369013426501148682)) (node (lf 11511025036863824265240) (lf 125358687682646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764505) (lf 8855364999165921312826) (lf 119311441764505) (lf 119311441764505)) (node (lf 1693419988264353848) (lf 7674566187574735667212) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1204363) (lf 3227943) (lf 792711603903922190) (lf 1204363)) (node (lf 125905424130211) (lf 8926265420) (lf 1044936280431329328) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 9298140884738121613342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892579) (lf 9371972927815693402198) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3490145) (lf 7674674278363839266836) (lf 1155085)) (node (lf 97318390292645) (lf 10603823134) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945547) (lf 837765196256067630) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 1022435872735952918) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 622599) (lf 1044949472826228758) (lf 1220629)) (node (lf 12148170899) (lf 16107044918) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 8486484157588052852788) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023669) (lf 114355853721662) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 954858787440328750) (lf 7674728328156437577760) (lf 18144022454295)) (node (lf 1126003273486450858) (lf 983136) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956382669815962) (lf 1144016568390189114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975096895) (lf 7969786150348663422988) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 122887) (lf 3424565) (lf 7674728318260832927758) (lf 122887)) (node (lf 127005338443943) (lf 1135020364855738446) (lf 8191327243009885143088) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 783720899605282860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 9371972930014716657754) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 113810124972175) (lf 3408241) (lf 7969930269934786052116) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 113261241024556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 8043744282121173909550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 124805307678752) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546408279848181766) (lf 983047) (lf 8191183115727181119514) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 13825065036) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 138546787221558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 1022435876628267088) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696838159) (lf 927840488345157684) (lf 8191147092427720228900) (lf 34636696838159)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001999) (lf 1135026961187029068) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293443) (lf 7969930265536739541004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1106053) (lf 3244349) (lf 7674539170375017906196) (lf 1106053)) (node (lf 12416524455) (lf 1135024762768031830) (lf 8191327247407931654200) (lf 12416524455)) (node (lf 15638012101) (lf 1144008871808253996) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 124805710831654) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 3219847) (lf 720658407912374294) (lf 2214731789)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 9371972905825460846638) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 127558583877668) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 927828393717252126) (lf 7674584212968361459744) (lf 3825475609)) (node (lf 34638441930803) (lf 126457662455886) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804116066455) (lf 138546787385398) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 720663361889681550) (lf 113258623778870) (lf 127554355183652) (lf 720663361889681550)) (node (lf 69823216607263) (lf 981871586225602590) (lf 69823216607263) (lf 69823216607263)) (node (lf 105785658228184424664121374) (lf 981897976518230094) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 6789077437138304417806) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 8191075022739054264334) (lf 548875)) (node (lf 11208532131) (lf 963872583764852794) (lf 8191201136722760400934) (lf 11208532131)) (node (lf 14161600707) (lf 9298113863140357341214) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1144030862041350228) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2885902347) (lf 3244369) (lf 6494001592850987663380) (lf 2885902347)) (node (lf 12550758563) (lf 1144040758115811430) (lf 127557845057598) (lf 12550758563)) (node (lf 5436448781) (lf 8855473077860397006892) (lf 5436448781) (lf 5436448781)) (node (lf 1941707) (lf 1022420479438716948) (lf 1941707) (lf 1941707))) (node (node (lf 5570207763) (lf 12080685108) (lf 1044936278686498838) (lf 5570207763)) (node (lf 11879686313) (lf 12080578612) (lf 11879686313) (lf 11879686313)) (node (lf 5973385299) (lf 1080962874132234292) (lf 5973385299) (lf 5973385299)) (node (lf 16174948529) (lf 1022425979412856888) (lf 16174948529) (lf 16174948529))) (node (node (lf 102815008776331) (lf 94566926254124) (lf 7969822190140798730272) (lf 102815008776331)) (node (lf 101716906541208) (lf 138552827412566) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311240331416) (lf 8855419042361449857082) (lf 119311240331416) (lf 119311240331416)) (node (lf 1007707) (lf 6789140486433576091660) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1044931880103051278) (lf 1597587)) (node (lf 125906229502117) (lf 138547391594572) (lf 8191201142220318539824) (lf 125906229502117)) (node (lf 56630687899719) (lf 1080950779504492574) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 9298239994716249522262) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887797105876965343236) (lf 3424613) (lf 7674692292762348781588) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 10603986974) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606508239) (lf 95663954690094) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194605) (lf 1130491477735243802) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190675) (lf 14228185172) (lf 6936696432321592819738) (lf 99516071190675)) (node (lf 1482805) (lf 12482871354) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 1080962874132398132) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023651) (lf 124809468690494) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 1026916381478387758) (lf 8191246169420499304480) (lf 18144022421519)) (node (lf 1126002723126591642) (lf 15301804132) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6107603021) (lf 1026933971449659468) (lf 6107603021) (lf 6107603021)) (node (lf 14093884496544902398014) (lf 7969822179145682452492) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1171591) (lf 3473719) (lf 1044949472289357838) (lf 1171591)) (node (lf 1035920284480454790) (lf 116557293027412) (lf 7674692312553558081592) (lf 1035920284480454790)) (node (lf 4899528773) (lf 810742496027377708) (lf 4899528773) (lf 4899528773)) (node (lf 13208400242012121219142) (lf 1035953265466703968) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 113811198697611) (lf 3359091) (lf 1044957169273520148) (lf 113811198697611)) (node (lf 34637904994347) (lf 11543511084) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412361) (lf 981880382721572910) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523751535) (lf 1022431475360464928) (lf 8523751535) (lf 8523751535))) (node (node (lf 7895918115861830975622) (lf 17046683653) (lf 936833390257618970) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 786508) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1035945568885194806) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 127557308473424) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 981883683739484212) (lf 7231952429390097743908) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 53332689936415) (lf 1080989262411497548) (lf 53332689936415) (lf 53332689936415)) (node (lf 3383707) (lf 5534689832924518449166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3547567) (lf 6125039689778361270292) (lf 1646727)) (node (lf 15637749925) (lf 1026940570734198874) (lf 972880879511126076) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 9371783753541599313964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 1022413881831981068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436088337) (lf 3441021) (lf 1044923084546768918) (lf 5436088337)) (node (lf 1071953480082866342) (lf 126455514972206) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131955422773392) (lf 9298239972726016966702) (lf 131955422773392) (lf 131955422773392)) (node (lf 17114718383) (lf 124805710331942) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780631) (lf 981871589245796382) (lf 6789149504627947126816) (lf 10805780631)) (node (lf 31339772698647) (lf 139651802185806) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 126451891093558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 999887088878010510) (lf 117656670355510) (lf 7969930278730879074340) (lf 999887088878010510)) (node (lf 11732696719070564040734) (lf 1144001175226859550) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245099679) (lf 1135020364117311566) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 8191029986742780477454) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 6789149494732342476814) (lf 1138821)) (node (lf 12013854883) (lf 1080966174076698682) (lf 127554489401382) (lf 12013854883)) (node (lf 55531042086981) (lf 8855401012569777553438) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288929) (lf 8855419057754612645974) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476770955) (lf 3277145) (lf 6789194534027151147028) (lf 11476770955)) (node (lf 33538124898341) (lf 138547525812344) (lf 8191327254005001420868) (lf 33538124898341)) (node (lf 1695823) (lf 9371756733043346669614) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 1022407285433204758) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 1089590) (lf 972859988790198294) (lf 12013707411)) (node (lf 16174686353) (lf 622646) (lf 16174686353) (lf 16174686353)) (node (lf 5973385237) (lf 8855364995867386429492) (lf 5973385237) (lf 5973385237)) (node (lf 958547) (lf 1022439173552586808) (lf 958547) (lf 958547))) (node (node (lf 120409073868939) (lf 94566926450732) (lf 7674692299359418548256) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 126458467762266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 1080966172667281466) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056411) (lf 8191093036038052151308) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3457327) (lf 1044936278149627918) (lf 106501)) (node (lf 8412526040113556504708) (lf 981897977390645326) (lf 999895880608235568) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 9371972897029367824414) (lf 118210990497987) (lf 118210990497987)) (node (lf 134706081112293) (lf 1026940568519573594) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 94567664820356) (lf 3424615) (lf 891794094777942036) (lf 94567664820356)) (node (lf 130304007577741) (lf 10604183582) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 7896134300734210031662) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 1022424877887946778) (lf 8389501005) (lf 8389501005))) (node (node (lf 954846693886673028) (lf 1089632) (lf 8191075029336124031002) (lf 954846693886673028)) (node (lf 33538930286613) (lf 119859250413626) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 981886979388424246) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1022431477776384068) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1135002772535476270) (lf 1044949473497317408) (lf 52229017165839)) (node (lf 68723570860077) (lf 15436021862) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402709) (lf 116554675683404) (lf 8389402709) (lf 8389402709)) (node (lf 17114783967) (lf 7969840193544191967244) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 139271) (lf 3277113) (lf 5903633724897170210836) (lf 139271)) (node (lf 2751782949) (lf 116557159006292) (lf 936849882932035640) (lf 2751782949)) (node (lf 5973286981) (lf 810742497369554988) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1135039055815114848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 7674539171474529533974) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 981880384332185646) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 127558583844896) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 774706006252159006) (lf 7969930273233320935450) (lf 1253401)) (node (lf 103915996881045) (lf 983116) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 119853210615862) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 127558584352862) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 1080962875541815348) (lf 846766894060372004) (lf 122606352326811)) (node (lf 34638576148511) (lf 9371729702649489375262) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938719) (lf 126451891093580) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260681) (lf 666610814337318926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3162439) (lf 720657308400746516) (lf 1646725)) (node (lf 8560118009301034123428) (lf 131950321729632) (lf 7969930291925018607676) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 7896161321232462676012) (lf 6107553867) (lf 6107553867)) (node (lf 1080992018976014504) (lf 127558583681036) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11879456911) (lf 3383707) (lf 7305658333195195957270) (lf 11879456911)) (node (lf 1071952929991475342) (lf 139649654702126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 9372080992216517935150) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 1022431475763118118) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416393365) (lf 1080950780913909790) (lf 8191102054232423186464) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 125358553464916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 139646433427510) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7674521151578461880332) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528793617) (lf 125353251864630) (lf 1044957170347261988) (lf 53328528793617)) (node (lf 1548449) (lf 9297996769550045495326) (lf 1548449) (lf 1548449)) (node (lf 140202699579599) (lf 963886874932985940) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277077) (lf 6493947546356924235790) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 6125039686479826386958) (lf 286725)) (node (lf 10625756950164884619280) (lf 138547525812278) (lf 6936804525309719674918) (lf 10625756950164884619280)) (node (lf 103366442483872) (lf 8043708244528061857822) (lf 103366442483872) (lf 103366442483872)) (node (lf 1004422578034032798) (lf 9298140914424935563348) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1646745) (lf 3359055) (lf 1044923084412551188) (lf 1646745)) (node (lf 11745468587) (lf 1080989263820882020) (lf 936856480001851454) (lf 11745468587)) (node (lf 14698504331) (lf 8855401020266358947884) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 936826794463068174) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 3539327) (lf 7674638250666331865110) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 116560312827956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916691) (lf 7600896326860307644468) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 1022424879364341808) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738740763) (lf 783720902088310828) (lf 7674638256163890004000) (lf 50031738740763)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 1135009369000869946) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583224) (lf 6936696424625011425292) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1204359) (lf 3260709) (lf 8191102044336818536462) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 113258623778892) (lf 6936804530807277813808) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 8412697169198452523038) (lf 125908377215173) (lf 125908377215173)) (node (lf 827491) (lf 1135024762163822678) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3277151) (lf 1044931880505704468) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 98966650126366) (lf 1044957173300052048) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 95665565122606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 1022424877619511318) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 12482723847) (lf 8191246163922941165590) (lf 12013756563)) (node (lf 3959873587) (lf 786486) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 8855401024664405458996) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 127558584074300) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 837765197128482862) (lf 999887084515213344) (lf 981886983751221386)) (node (lf 103916399648939) (lf 15301640288) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331868826) (lf 9298239979323086733370) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980484285) (lf 7231916387398939181068) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1220741) (lf 3260721) (lf 972855590743687182) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 1080977169327194190) (lf 7969930285327948841008) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 783720896786710572) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 8486529214475047567450) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590043142) (lf 3457387) (lf 7674728321559367811092) (lf 81605370723245044590043142)) (node (lf 6936768500368374268044) (lf 11543167020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 9371873826633658515502) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177901) (lf 1022407286104293408) (lf 16175177901) (lf 16175177901))) (node (node (lf 84022336846697872777953286) (lf 16107233392) (lf 7674638252865355120666) (lf 84022336846697872777953286)) (node (lf 93091568007182266614972436) (lf 12483231802) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641470535) (lf 125351037075510) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 1022435875957178438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636696870927) (lf 837768495663366196) (lf 6936768495413189017636) (lf 34636696870927)) (node (lf 12685107373) (lf 139654083887216) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 1035947767908483148) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072817) (lf 999876089398935564) (lf 2072817) (lf 2072817)))) (node (node (node (lf 598041) (lf 3473723) (lf 7969669061156398088212) (lf 598041)) (node (lf 3825606697) (lf 117656804655190) (lf 7969930289725995352120) (lf 3825606697)) (node (lf 15638012103) (lf 94564442882092) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1135033558257041510) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3449251) (lf 6125039690877872898070) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 11677564974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553310987325458780586000) (lf 1080959575597514798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 1022424878559035428) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 86870478733342) (lf 6789140497428692369440) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 119860592590926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1144034160575987766) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969633027961332547596) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076311) (lf 1144013270459334708) (lf 936838887815757860) (lf 122606218076311)) (node (lf 34638307647519) (lf 810734802398773278) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232641437727) (lf 981897974907617358) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 6051207674188580175886) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548871) (lf 3195163) (lf 720654009865863182) (lf 548871)) (node (lf 88521290481808) (lf 927843786745823290) (lf 1044936279760240678) (lf 88521290481808)) (node (lf 13624713411) (lf 7896161313535881281566) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 1144030862041153620) (lf 6510338137) (lf 6510338137))) (node (node (lf 1006739467) (lf 3490127) (lf 7674584206371291693076) (lf 1006739467)) (node (lf 11745452195) (lf 1144039658738401380) (lf 999913472794427454) (lf 11745452195)) (node (lf 5167996941) (lf 8486484153190006341676) (lf 5167996941) (lf 5167996941)) (node (lf 109412288176133264657432618) (lf 1022407285298987028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 11543830572) (lf 828744798969462806) (lf 1543675923)) (node (lf 11879702697) (lf 125356405981236) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 981883680853688372) (lf 14698569923) (lf 14698569923)) (node (lf 16175145169) (lf 124806918291512) (lf 16175145169) (lf 16175145169))) (node (node (lf 85232590957989897410068490) (lf 94566926090284) (lf 6936804522011184791584) (lf 85232590957989897410068490)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311374647496) (lf 9371873833230728282170) (lf 119311374647496) (lf 119311374647496)) (node (lf 1693419988130136120) (lf 7969714092754625363980) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 1335435) (lf 3260711) (lf 7674638246268285353998) (lf 1335435)) (node (lf 99517413499043) (lf 125353251864652) (lf 846773491130138672) (lf 99517413499043)) (node (lf 1026937276495052932) (lf 9371927861033094037534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859779) (lf 8855473100950141190230) (lf 1859779) (lf 1859779))) (node (node (lf 42334217674763) (lf 3514795) (lf 7969822183543728963604) (lf 42334217674763)) (node (lf 97318390292621) (lf 113260301500446) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 9371783754641110941742) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 1022439171270885398) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 1105996) (lf 8191327228716233981974) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 983094) (lf 12550824099) (lf 12550824099)) (node (lf 134704470204565) (lf 8855419039062914973748) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007267) (lf 124808529051710) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 963865986695086126) (lf 7969876233336327274528) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 16912449632) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510305365) (lf 9372080998813587701818) (lf 6510305365) (lf 6510305365)) (node (lf 69826438225983) (lf 8191147079233580695564) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 188423) (lf 3473717) (lf 7674737325460087685134) (lf 188423)) (node (lf 127005338427555) (lf 963886877416013908) (lf 1044957171152568368) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 8855220876281263800364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 1035947769116541018) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113811198713999) (lf 3441009) (lf 8191291198819703324692) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 137999447212064) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 118208171548823) (lf 1106040) (lf 846761396502233114) (lf 118208171548823)) (node (lf 103915996995749) (lf 14227767372) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 981897974504865846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131093) (lf 1022439175163199568) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882882575) (lf 954862085975212084) (lf 1044931881579446308) (lf 52228882882575)) (node (lf 139100906021037) (lf 774706003769131038) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 125351037239372) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 1044949472155140108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3162431) (lf 8191048004439824875540) (lf 1187975)) (node (lf 15637749927) (lf 1135024762902249558) (lf 1044957171689439288) (lf 15637749927)) (node (lf 14564335817) (lf 837764093791649836) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 124807724097604) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3375485) (lf 7674566193072293806102) (lf 3288473613)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955422773448) (lf 8855473078959908634670) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040911055) (lf 1022413883576811558) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 954849991481524254) (lf 7969732118148251156512) (lf 5972959257)) (node (lf 31339772796967) (lf 131955220676686) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 139646433230902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191075032088930599054) (lf 113258757996598) (lf 7674728330355460833316) (lf 8191075032088930599054)) (node (lf 11732412989545260630046) (lf 86867861487646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658228184424395685918) (lf 9371927887421373104206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 675618013592076302) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1044923084009897998) (lf 286739)) (node (lf 11476967587) (lf 981886982274367546) (lf 936839987327385638) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9371900839435329765406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 9372081013107238862932) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5033385995) (lf 3342673) (lf 747678906165018644) (lf 5033385995)) (node (lf 12550758539) (lf 1144040758250029158) (lf 127558247759934) (lf 12550758539)) (node (lf 7315497029) (lf 1144008871808794668) (lf 7315497029) (lf 7315497029)) (node (lf 1941675) (lf 1022424877485293588) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 12080021511) (lf 846759197478977558) (lf 1812127763)) (node (lf 11879686289) (lf 138550545711156) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 1135006070465986612) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 936849884207251512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120407194820747) (lf 1026915281966759980) (lf 8191183119025716002848) (lf 120407194820747)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 981886981401952314) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 7231862344203410636812) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3457325) (lf 6936804512115580141582) (lf 1597603)) (node (lf 6641602578041397330052) (lf 138547525812300) (lf 1044938479454617648) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1134993975838244894) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134604257418382426180) (lf 1135024762164019286) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 774698310208405636) (lf 3457381) (lf 7969840197942238478356) (lf 774698310208405636)) (node (lf 97318390243469) (lf 125354929586206) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 1026916379263598638) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 1022407285701640218) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136283283) (lf 14630821978) (lf 720660606935629850) (lf 117110136283283)) (node (lf 33538930286643) (lf 113262180548666) (lf 33538930286643) (lf 33538930286643)) (node (lf 9002984002601856041108) (lf 1135006070466150452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023635) (lf 138003608223806) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121431) (lf 1035923580733145134) (lf 1044943975939096608) (lf 34636831121431)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (node (lf 8389353557) (lf 1035941170838618188) (lf 8389353557) (lf 8389353557)) (node (lf 14093884496544365527102) (lf 8191183108030599725068) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1237127) (lf 3522871) (lf 8191327224318187470862) (lf 1237127)) (node (lf 1035923583082487942) (lf 1026937272199315540) (lf 7969840217733447778360) (lf 1035923583082487942)) (node (lf 5436416071) (lf 7600869300864496861228) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012121219110) (lf 1080989262411497568) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 113811198828687) (lf 3391859) (lf 5903651740395191353366) (lf 113811198828687)) (node (lf 34637904994343) (lf 125355869110316) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 8412697177994545545262) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 1022435873407041568) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 972862187813453850) (lf 963853893275631750)) (node (lf 101716973625493) (lf 15301640268) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1080981565829988406) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 999917871176597592) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572064459407374) (lf 98964972765236) (lf 7674674287159932289060) (lf 86441664369572064459407374)) (node (lf 139100905971885) (lf 783713203023888414) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701855) (lf 125352379449420) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 5903624714399380570126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3195205) (lf 6493974571253223391252) (lf 1187973)) (node (lf 12416589993) (lf 119855693889626) (lf 999902477678002236) (lf 12416589993)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1022418279878557708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3473789) (lf 7674584207470803320854) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 131953073193006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080978823360086160) (lf 9372026949020989390894) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16040714415) (lf 1022424878693253158) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393367) (lf 86870344859678) (lf 747685503234785312) (lf 12416393367)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1135033558256894006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 6789077436038792790028) (lf 7986798679) (lf 7986798679))) (node (node (lf 999886538786652302) (lf 119855693643830) (lf 8191291207615796346916) (lf 999886538786652302)) (node (lf 12685090993) (lf 837756397210255390) (lf 12685090993) (lf 12685090993)) (node (lf 140202699612367) (lf 1144027563506270286) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178773) (lf 1044917586451677198) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 6936723447322287325198) (lf 1204357)) (node (lf 12013887651) (lf 102263507845178) (lf 7969930279830390702118) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 963857189729648670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 9298140915524447191126) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3391835) (lf 6936768486617095995412) (lf 13624254603)) (node (lf 33538393350181) (lf 139646903238776) (lf 1044953873959813188) (lf 33538393350181)) (node (lf 52232238784583) (lf 95662612332590) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 1022408384944848918) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 442375) (lf 999881586957074454) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 13825065014) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 9298086853637220974644) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 127558584041528) (lf 958515) (lf 958515))) (node (node (lf 837756402512576650) (lf 1135001673023848492) (lf 7969840204539308245024) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 131956025983066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 1135009369001033786) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 1044925282898968588) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3522863) (lf 846754799432466446) (lf 172037)) (node (lf 8412526040113757855876) (lf 981897977524863054) (lf 127555160490032) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 9298239963929923944478) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 1035947767908532314) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1171471) (lf 3457383) (lf 936830091722735636) (lf 1171471)) (node (lf 103915460010125) (lf 138549069316126) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 8043708253324154880046) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 1022431474957811738) (lf 8389500973) (lf 8389500973))) (node (node (lf 954862087049461892) (lf 1106016) (lf 1044923084815204378) (lf 954862087049461892)) (node (lf 31339638464533) (lf 12483035194) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 102261024309302) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056371) (lf 1022435875822960708) (lf 2056371) (lf 2056371))) (node (node (lf 52231030448159) (lf 1135002772669693998) (lf 8191327234213792120864) (lf 52231030448159)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402701) (lf 116556286296140) (lf 8389402701) (lf 8389402701)) (node (lf 17114718431) (lf 8191201122429109239820) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 204817) (lf 3309881) (lf 6789077440436839301140) (lf 204817)) (node (lf 3288670247) (lf 1135023663256404052) (lf 972878680487870520) (lf 3288670247)) (node (lf 5973352521) (lf 8855247897879028072492) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 139646433427552) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842271574581174406) (lf 3252619) (lf 7969687076654419230742) (lf 7600842271574581174406)) (node (lf 61027123601455) (lf 139649520484396) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192781) (lf 9298140893534214635566) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 1022408385884373028) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 783713205506916382) (lf 8191291202118238208026) (lf 1677910037)) (node (lf 134702322458773) (lf 16912449612) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1026940568519524406) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 5903597691702104670220) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 98964972961844) (lf 7674692301558441803812) (lf 88521357582479)) (node (lf 69823216705591) (lf 6862999530218191224862) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1144052852273938508) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7674512145478718750734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3211591) (lf 7305631310497920057364) (lf 1253521)) (node (lf 1400875) (lf 8926462048) (lf 8191291220809935880252) (lf 1400875)) (node (lf 13893198019) (lf 954857685445673004) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 1022408384407977998) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3408255) (lf 7674593214670058078230) (lf 14026940559)) (node (lf 1450033) (lf 12080037940) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 837768490630168628) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171696) (lf 1022435873809694758) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14563877013) (lf 1080950781048127518) (lf 1044926383752790048) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 126458065109076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1144052852273938486) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 7969669056758351577100) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297054836638023696) (lf 126452763508790) (lf 6936768496512700645414) (lf 1297054836638023696)) (node (lf 12416589985) (lf 9371783745845017919518) (lf 12416589985) (lf 12416589985)) (node (lf 122609976598687) (lf 9298122900026426048596) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293461) (lf 693632412101591054) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 6493974567954688507918) (lf 90119)) (node (lf 1297089471455625232) (lf 139646903238710) (lf 828753595062485030) (lf 1297089471455625232)) (node (lf 4765294659) (lf 927828391100006430) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088606) (lf 1026937269984690260) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1646761) (lf 3408207) (lf 6493992585651732906004) (lf 1646761)) (node (lf 11611234467) (lf 125353252028516) (lf 972885277557686334) (lf 11611234467)) (node (lf 981897982089117834) (lf 963864886311043116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811083) (lf 1022431474152505358) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 8925921287) (lf 8191147084731138834454) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 117659824472116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 837768493180338228) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 936845486160740400) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404224882845061103626) (lf 810742499852582956) (lf 7969786161343779700768) (lf 10404224882845061103626)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 8043708259921224646714) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466033208) (lf 720652910354235404) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335431) (lf 3309861) (lf 6789194530728616263694) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 116557158711372) (lf 828759092620623920) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 8855419026968287068190) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 843875) (lf 1144031961552781398) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3318163) (lf 828743699457835028) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 10603642910) (lf 1044957173836922968) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 837765194645454894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 1022425977131155478) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 12483354682) (lf 7969930271034297679894) (lf 14161240211)) (node (lf 12550840499) (lf 15301640246) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 9298122882434240004148) (lf 134704738771141) (lf 134704738771141)) (node (lf 679987) (lf 124807723647038) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 95666437718062) (lf 127554086748192) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 15435874400) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967331803290) (lf 9372026955618059157562) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 7305703363693911605260) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1351813) (lf 3309873) (lf 999877188910563342) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 113258758340686) (lf 8191291214212866113584) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 6862972516317008347180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 8855464095949909688410) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 96216999387275) (lf 3285391) (lf 1044942875622146068) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 102266124582956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 7896161322331974303790) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 1022408385615937568) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517438318590189256710) (lf 983045) (lf 8191147086930162090010) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 138550948364346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 131948912148534) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 1022439174492110918) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 98964972601396) (lf 7674638258362913259556) (lf 52228882915343)) (node (lf 16980091067) (lf 16912449656) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 1080983764853276748) (lf 69825498701915) (lf 69825498701915)) (node (lf 17047716080) (lf 127552744570892) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 598057) (lf 3522875) (lf 1044917586854330388) (lf 598057)) (node (lf 11342766245) (lf 1080981567239487574) (lf 8191291218610912624696) (lf 11342766245)) (node (lf 14027399365) (lf 1080958476085542956) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 9372081023002843512934) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473615) (lf 3473785) (lf 6493974572352735019030) (lf 3288473615)) (node (lf 97318524510351) (lf 113261375242286) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 1135002771931267118) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 1022425978070679588) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 837756401035460638) (lf 6936714450018637217824) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 13825212494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 125351037239350) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606218076303) (lf 102263507337270) (lf 972867685371592740) (lf 122606218076303)) (node (lf 69823216672815) (lf 9371756724247253647390) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 8412697195586731589710) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 6124994650483552600078) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 7674566188674247294990) (lf 155659)) (node (lf 2617548835) (lf 927843786880041018) (lf 846767993571999782) (lf 2617548835)) (node (lf 14161584323) (lf 954849988864278558) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 9298194957620464107604) (lf 6510338129) (lf 6510338129))) (node (node (lf 1812045835) (lf 3178833) (lf 7969732111551181389844) (lf 1812045835)) (node (lf 12550791339) (lf 126452763656294) (lf 127557308121150) (lf 12550791339)) (node (lf 5436448837) (lf 1135001672419639340) (lf 5436448837) (lf 5436448837)) (node (lf 1958125) (lf 1022408384810631188) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 11678031918) (lf 7674674279463350894614) (lf 1812111379)) (node (lf 11879702673) (lf 126455917625396) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 98962489573428) (lf 14698569875) (lf 14698569875)) (node (lf 16175145137) (lf 882806688678707256) (lf 16175145137) (lf 16175145137))) (node (node (lf 102815008776339) (lf 954857687928700972) (lf 828750296527601696) (lf 102815008776339)) (node (lf 12416622761) (lf 131955757547606) (lf 12416622761) (lf 12416622761)) (node (lf 119311374647448) (lf 954865382027067450) (lf 119311374647448) (lf 119311374647448)) (node (lf 1024123) (lf 8191075021639542636556) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3309863) (lf 7969786151448175050766) (lf 1597579)) (node (lf 125905692565667) (lf 131950321729612) (lf 7674692308155511570480) (lf 125905692565667)) (node (lf 1026937276696404100) (lf 1026907583170740254) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859747) (lf 1035945570093285462) (lf 1859747) (lf 1859747))) (node (node (lf 42334217707533) (lf 3375461) (lf 1044936278552281108) (lf 42334217707533)) (node (lf 103915460059301) (lf 117658348077086) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945543) (lf 927837185985052718) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 127558583762966) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981044251920580612) (lf 13825531982) (lf 1044957169407737878) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 16912449590) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1026919677798645812) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007251) (lf 114357464334398) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121435) (lf 95666437881902) (lf 1044942876427452448) (lf 34636831121435)) (node (lf 1126003273486385306) (lf 17046683744) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510305357) (lf 981897974504865868) (lf 6510305357) (lf 6510305357)) (node (lf 14093884496544902529118) (lf 1044931879968833548) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 319495) (lf 3408183) (lf 7969930266636251168782) (lf 319495)) (node (lf 783718705347707014) (lf 981901275925528660) (lf 846777889176649784) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 9371729710346070769708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 9298194960918998990938) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96217938911371) (lf 3457393) (lf 1044949472692011028) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 963865985822670894) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1022424878290599968) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 16912523388) (lf 7969840201240773361690) (lf 118208171532435)) (node (lf 103915996995733) (lf 14362001484) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215052822) (lf 1144027563506122806) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131061) (lf 127557308276816) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431767) (lf 954862086109429812) (lf 6936804524210208047140) (lf 52231030431767)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 138546787385420) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 8191327223218675843084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3309887) (lf 1044919785877618708) (lf 1253511)) (node (lf 11879653541) (lf 119855693693018) (lf 882808885621538876) (lf 11879653541)) (node (lf 15638077641) (lf 837764095133827116) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 15571116155) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957261) (lf 3391869) (lf 7969714098252183502870) (lf 5435957261)) (node (lf 131403384938639) (lf 11677728814) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912791167120) (lf 9298194936729743179822) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040911023) (lf 1022418281623388198) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 963857190736281630) (lf 8191093047033168429088) (lf 5973155865)) (node (lf 34638441930791) (lf 13825409102) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 1135032458745249846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 1044916486805815308) (lf 8523800679) (lf 8523800679))) (node (node (lf 999887088878043286) (lf 116557158711350) (lf 1044942876695887908) (lf 999887088878043286)) (node (lf 11732696719070832541726) (lf 86869472100382) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 122610245099727) (lf 1026933971449806926) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244303) (lf 7674521152677973508110) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 6936714440123032567822) (lf 548883)) (node (lf 12013838499) (lf 102263507648570) (lf 972868784883220518) (lf 12013838499)) (node (lf 1613893) (lf 8043744273325080887326) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 981902372954128470) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9597722763) (lf 3424599) (lf 7305658332095684329492) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 1135039056419192944) (lf 1044943978355015748) (lf 6862972516324592599178)) (node (lf 5167947789) (lf 9372080991117006307372) (lf 5167947789) (lf 5167947789)) (node (lf 1958115) (lf 1022431474555158548) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 12080701492) (lf 7674692293861860409366) (lf 10134659219)) (node (lf 16174686381) (lf 139650057355316) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 7822347327737772490804) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 1022431476971077688) (lf 974965) (lf 974965))) (node (node (lf 120409073901723) (lf 1035922479140667399) (lf 1044936279357587488) (lf 120409073901723)) (node (lf 34638710399003) (lf 14630518874) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 9371927876426256826426) (lf 6376087579) (lf 6376087579)) (node (lf 2072827) (lf 7674584201973245181964) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 828740400922951694) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 954876379760590926) (lf 936845484885524528) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1144001175227203614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382426148) (lf 1144031961552978006) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 79174300680324) (lf 3359079) (lf 8191201126827155750932) (lf 79174300680324)) (node (lf 130304007577765) (lf 126454441230366) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 1080959575597350958) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 1022408385213284378) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136316053) (lf 14630838362) (lf 7674566195271317061658) (lf 117110136316053)) (node (lf 31339638579237) (lf 116560715481146) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 1144013269855109172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023603) (lf 15571116094) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165847) (lf 1080959577006932014) (lf 7969930276531855818784) (lf 52229017165847)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389353549) (lf 113257751363660) (lf 8389353549) (lf 8389353549)) (node (lf 115457101795695841518534718) (lf 1044936278015410188) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3178809) (lf 1044953870335934478) (lf 1368199)) (node (lf 1035923583015338118) (lf 1035944471454072916) (lf 8191201146618365050936) (lf 1035923583015338118)) (node (lf 5973286983) (lf 7822230229749414133804) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1144039658134208608) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 6420178585566483398790) (lf 3424627) (lf 6493947550754970746902) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 131952938975276) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 8486484154289517969454) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 1022439171941974048) (lf 7584210991) (lf 7584210991))) (node (node (lf 963857191877664902) (lf 17046683655) (lf 999883785980330010) (lf 963857191877664902)) (node (lf 134702591025317) (lf 15435874380) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 117655797940278) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 1022439175700070488) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 1026919680013271092) (lf 7969822192339821985828) (lf 88521357615255)) (node (lf 1135011022429913260) (lf 8855220868584682405918) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938767) (lf 1135032458745249868) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 6124985643284297842702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3227973) (lf 6789122476433113088020) (lf 1253509)) (node (lf 15637815465) (lf 125353251864672) (lf 127555965796412) (lf 15637815465)) (node (lf 5302231115) (lf 94564443062316) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1022424876948422668) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 3539325) (lf 1044925283570057238) (lf 9731956877)) (node (lf 1071953480082866318) (lf 11677925422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131955422724240) (lf 1135002771931463726) (lf 131955422724240) (lf 131955422724240)) (node (lf 9372026984762097385646) (lf 1022425978204897318) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14563877015) (lf 86870479077406) (lf 7674593220167616217120) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 119860995244116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1135039055815114806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 675616914080448524) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 8926265398) (lf 1044949473765752868) (lf 1318945)) (node (lf 1548473) (lf 837756398552432670) (lf 1548473) (lf 1548473)) (node (lf 122610245034143) (lf 9298239990318203011150) (lf 122610245034143) (lf 122610245034143)) (node (lf 3195157) (lf 5903651735997144842254) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 7305658328797149446158) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1135009369605242938) (lf 8191291208715307974694) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 9298122870339612098590) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 9371927891819419615318) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3440987) (lf 792714902438805524) (lf 10403045515)) (node (lf 26941055082509) (lf 139647037456504) (lf 1044949476047454278) (lf 26941055082509)) (node (lf 44535523106831) (lf 981880382318624814) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 1022418280549646358) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 1105974) (lf 127553415659542) (lf 10403111059)) (node (lf 1466419) (lf 14227767350) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 954862083492184116) (lf 5704818709) (lf 5704818709)) (node (lf 974947) (lf 124807186726972) (lf 974947) (lf 974947))) (node (node (lf 981871590588432522) (lf 95661135872005) (lf 8191201133424225517600) (lf 981871590588432522)) (node (lf 94905178124558541550600218) (lf 14630715482) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 1144016568389992506) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 7674593209172499939340) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3178801) (lf 7674692289463813898254) (lf 303109)) (node (lf 1368103) (lf 113258623926350) (lf 7674728336952530599984) (lf 1368103)) (node (lf 118211393151171) (lf 9372026940224896368670) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132901) (lf 1080983764853325914) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863667727) (lf 3539303) (lf 972858889278570516) (lf 43433863667727)) (node (lf 130304812884133) (lf 139648580960286) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491791) (lf 927837187193028654) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 1022439171539320858) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813060) (lf 15301910628) (lf 8191093043734633545754) (lf 954862087250813060)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 1080966172666970166) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1022439174357893188) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 1144009971790233646) (lf 1044953871543894048) (lf 17044242358287)) (node (lf 11658900734477227950124) (lf 139653412798566) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389304397) (lf 1135023662652096588) (lf 8389304397) (lf 8389304397)) (node (lf 1148555360443678942) (lf 1044938477038698508) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 335889) (lf 3359035) (lf 675621312126959636) (lf 335889)) (node (lf 3825541159) (lf 1144030862511161428) (lf 999900278654746680) (lf 3825541159)) (node (lf 13490512069) (lf 9371756731943835041836) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 1144052852273938528) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 8191048005539336503318) (lf 7600842271574514024582)) (node (lf 34637770711055) (lf 98967723868206) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 9371927869829187059758) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735119) (lf 1022418281489170468) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 810734803271188510) (lf 1044949473094664218) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 17046683724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1035947767908483126) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 6051171644292049518604) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326807) (lf 1135006071070359604) (lf 7969840206738331500580) (lf 122606352326807)) (node (lf 34638576082975) (lf 810734800788160542) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909873183) (lf 963883576398102606) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326217) (lf 1044916486940033038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3227975) (lf 7674566191972782178324) (lf 1384593)) (node (lf 3154485291) (lf 138547391594592) (lf 1044949475376365628) (lf 3154485291)) (node (lf 14698537163) (lf 954857687056285740) (lf 14698537163) (lf 14698537163)) (node (lf 892971) (lf 1022413881966198798) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3441023) (lf 6789194535126662774806) (lf 10805715085)) (node (lf 62125695688749) (lf 102266661453876) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 98962489393204) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 1022439172344627238) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942553) (lf 86870345056286) (lf 6789194540624220913696) (lf 14563942553)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 927843783054819386) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8191048000041778364428) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756950164884619280) (lf 131950321729590) (lf 7674638259462424887334) (lf 10625756950164884619280)) (node (lf 1515697) (lf 927828389892030494) (lf 1515697) (lf 1515697)) (node (lf 140202699579551) (lf 9371909876321398472788) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 7969687072256372719630) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155655) (lf 3293463) (lf 6789122473134578204686) (lf 155655)) (node (lf 10805829785) (lf 139647037456438) (lf 7674674288259443916838) (lf 10805829785)) (node (lf 5570601027) (lf 8855364983772758523934) (lf 5570601027) (lf 5570601027)) (node (lf 1144036915530023070) (lf 1080980466318442580) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 7379454317793767374980) (lf 3440975) (lf 6789140490831622602772) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 1135032459349426276) (lf 999907975236206654) (lf 12550774955)) (node (lf 44535388921925) (lf 9298122878036193493036) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 127558583697422) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 10604306462) (lf 1044931880639922198) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 9371783757939645825076) (lf 14430134467) (lf 14430134467)) (node (lf 16175177937) (lf 127558583975984) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404369013426501148690) (lf 94566925910060) (lf 8191147090228696973344) (lf 10404369013426501148690)) (node (lf 66524279119897) (lf 14362083414) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441764553) (lf 927843784262795322) (lf 119311441764553) (lf 119311441764553)) (node (lf 13872496543863466033208) (lf 7231844329804901122060) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597575) (lf 3162407) (lf 6936768483318561112078) (lf 1597575)) (node (lf 99517145063587) (lf 119855693643852) (lf 7674674293757002055728) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 981871588239163422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 9298185951520720978006) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7231952420594004721684) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 102265185058846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300615) (lf 8855274920576303972398) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023323630321834) (lf 1022431474689376278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 1089612) (lf 8191291199919214952470) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 15435874358) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 981883681256456244) (lf 119311307415701) (lf 119311307415701)) (node (lf 111830139851395718072385586) (lf 124807857881150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 927837189676056622) (lf 7305793446681575456800) (lf 1302559)) (node (lf 103916399583387) (lf 16107044960) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020317460381850) (lf 1135009369001230394) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3375413) (lf 127552878788622) (lf 1613957)) (node (lf 96218610196643) (lf 1135020364721520718) (lf 1044949474571059248) (lf 96218610196643)) (node (lf 8486430125394151096454) (lf 7895990184446622285868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 1026940569861783642) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 96217938927759) (lf 3375473) (lf 1044943975133790228) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 11543347244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 954858786567913518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 1022413883174158368) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 1089656) (lf 1044931880908357658) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907479) (lf 8053686326) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389599349) (lf 127558584156230) (lf 8389599349) (lf 8389599349))) (node (node (lf 52231030431771) (lf 98965106819124) (lf 7969786163542802956324) (lf 52231030431771)) (node (lf 103916399665325) (lf 17046683768) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034719) (lf 119854821228620) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162371) (lf 1044942875085275148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3195197) (lf 7305604288900155785236) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 117656670634070) (lf 1044949475107930168) (lf 11879653543)) (node (lf 14564270277) (lf 1135001672419295276) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 1144052852273938552) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3187075) (lf 6789122477532624715798) (lf 5435957263)) (node (lf 97318524477583) (lf 116559910174766) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 1144009971320225838) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194287) (lf 1022431475628900388) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 86870344695838) (lf 738678303980027936) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 125358150811726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 126450683084854) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 122606218043535) (lf 8926101558) (lf 999889283538468900) (lf 122606218043535)) (node (lf 69823216672799) (lf 86866519310366) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364353055) (lf 8855419053356566134862) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326221) (lf 6493929531958414721038) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 7969714093854136991758) (lf 286731)) (node (lf 2886000675) (lf 954865384510095418) (lf 7674692302657953431590) (lf 2886000675)) (node (lf 13624729795) (lf 954849990474891294) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 1080980466855444564) (lf 6510338081) (lf 6510338081))) (node (node (lf 1812062219) (lf 3211601) (lf 1044925283435839508) (lf 1812062219)) (node (lf 11745452171) (lf 1135033558861054054) (lf 999917870841004094) (lf 11745452171)) (node (lf 44535388872717) (lf 1144008871808598060) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1022418280415428628) (lf 1941731) (lf 1941731))) (node (node (lf 3422724115) (lf 11678048302) (lf 7969822184643240591382) (lf 3422724115)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1026919677798481972) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 1022424879901212728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120407194820755) (lf 981879285692973100) (lf 7674674284960909033504) (lf 120407194820755)) (node (lf 12416622745) (lf 14362280022) (lf 12416622745) (lf 12416622745)) (node (lf 119311374549144) (lf 8855401027962940342330) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 1044923083875680268) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3326247) (lf 8191147080333092323342) (lf 1335443)) (node (lf 125906229436579) (lf 8926462028) (lf 7969840213335401267248) (lf 125906229436579)) (node (lf 1630279) (lf 1035914782559698974) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9298194958719975735382) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 846758097967349780) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 119857371365406) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 981880382318805038) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 1022405086678351898) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981059645284720644) (lf 14228168788) (lf 6493974574551758274586) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 17046683702) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972894631594852500) (lf 1035926877187604532) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007219) (lf 124809065988158) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165851) (lf 95666572099630) (lf 7674737335355692335136) (lf 52229017165851)) (node (lf 9224218816401005428890) (lf 131956697071716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402715) (lf 113256140750924) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544902529086) (lf 7674674273965792755724) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3424567) (lf 8191291195521168441358) (lf 581639)) (node (lf 8486285992611741450374) (lf 116557158809684) (lf 7231970454783723536440) (lf 8486285992611741450374)) (node (lf 1646665) (lf 810742494550982700) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1144034160576233562) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 3482023) (lf 8191327227616722354196) (lf 113810124955787)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 9298122879135705120814) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 936836690067718176) (lf 7584211047) (lf 7584211047))) (node (node (lf 711652314142883974) (lf 16912539772) (lf 8191201130125690634266) (lf 711652314142883974)) (node (lf 99517816152213) (lf 14630469708) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 116554675683382) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 127558584238160) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431759) (lf 963869285229969460) (lf 828752495550857252) (lf 52231030431759)) (node (lf 16980091061) (lf 783713201681711134) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701903) (lf 1035953265466703948) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 1044957168736649228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3350935) (lf 6051252713483388846100) (lf 1384583)) (node (lf 12416524453) (lf 119855827910746) (lf 936852081955291196) (lf 12416524453)) (node (lf 15638143177) (lf 8855274919476792344620) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 1022405085738827788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288604689) (lf 3416479) (lf 8191075027137100775446) (lf 3288604689)) (node (lf 792729753094504590) (lf 125356003328046) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1080978823360086160) (lf 9371981913024715604014) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114718415) (lf 1022420480646676518) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 981871589111578654) (lf 1044925284241145888) (lf 10268893333)) (node (lf 34638441930775) (lf 138552290541646) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 1080990361923141686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 6051207673089068548108) (lf 8523800663) (lf 8523800663))) (node (node (lf 999887088878043278) (lf 116557292929078) (lf 1044943976207532068) (lf 999887088878043278)) (node (lf 11732696719070832476190) (lf 1134993975837900830) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202699612375) (lf 1080977167783559246) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 7969669057857863204878) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 1044925283033186318) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1026922978548154426) (lf 999890383050096678) (lf 11476983971)) (node (lf 55531042054213) (lf 963857188119035934) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288977) (lf 8412697199984778100822) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403029131) (lf 3227993) (lf 1044926382947483668) (lf 10403029131)) (node (lf 1417261) (lf 138547391594616) (lf 1044949475913236548) (lf 1417261)) (node (lf 7315496973) (lf 810743596881182766) (lf 7315496973) (lf 7315496973)) (node (lf 2056431) (lf 127558583746580) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 442373) (lf 936831191234363414) (lf 10403094675)) (node (lf 16174686377) (lf 12482723894) (lf 16174686377) (lf 16174686377)) (node (lf 5973385285) (lf 927840485727911988) (lf 5973385285) (lf 5973385285)) (node (lf 958563) (lf 1022435875017654328) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1080958477495304236) (lf 846764695037116448) (lf 120409073868947)) (node (lf 34638576115739) (lf 125358956118106) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107586587) (lf 1026922976333529146) (lf 6107586587) (lf 6107586587)) (node (lf 2089211) (lf 7969732107153134878732) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3359023) (lf 7674674275065304383502) (lf 1089541)) (node (lf 8412526037914533249156) (lf 963883579015348302) (lf 972874282441359408) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 9298185920734395400222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 9372081014206750490710) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 94567463469188) (lf 3408231) (lf 1044938477575569428) (lf 94567463469188)) (node (lf 103915728511117) (lf 131951999451166) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 95665565302830) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 137999044558874) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 786437) (lf 7969714100451206758426) (lf 810731505810817156)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070629994644) (lf 9372080995515052818484) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056419) (lf 1022425980218163268) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 95666438078510) (lf 8191291205416773091360) (lf 34636831121423)) (node (lf 68723570860085) (lf 131956831289446) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510256205) (lf 1135020364117164108) (lf 6510256205) (lf 6510256205)) (node (lf 17114783983) (lf 846753699920838668) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1630343) (lf 3227961) (lf 1044957168870866958) (lf 1630343)) (node (lf 1384489) (lf 1080980467727859796) (lf 1044938479991488568) (lf 1384489)) (node (lf 5436416069) (lf 7896017206044386557996) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 1135033558256894048) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600770206283894702214) (lf 3473779) (lf 693636810148102166) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 11543707692) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434513) (lf 8855419035764380090414) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 1130525562998865952) (lf 8523735143) (lf 8523735143))) (node (node (lf 963857191810515078) (lf 17046757502) (lf 127553684095002) (lf 963857191810515078)) (node (lf 134702591025301) (lf 16107044940) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1135024762163740726) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549845) (lf 127558584303704) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 1035926879268028468) (lf 1044936279626022948) (lf 88521357615247)) (node (lf 34638576148527) (lf 783713204634501150) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1080990361923141708) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 6493920524759159963662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3342661) (lf 6936696429023057936404) (lf 1384581)) (node (lf 15637881001) (lf 126452763508832) (lf 1044942878306500668) (lf 15637881001)) (node (lf 6107537483) (lf 1135001672419475500) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 1022431474018287628) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805715087) (lf 3359103) (lf 6936723451720333836310) (lf 10805715087)) (node (lf 1071953480082833550) (lf 138550143057966) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728595) (lf 1144009971320422446) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 936839988602601510) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 1026907585519583262) (lf 7969741125347505913888) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 14227865684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 138546787582006) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 7305586270103599759372) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528793625) (lf 9060483126) (lf 1044953871812329508) (lf 53328528793625)) (node (lf 1548465) (lf 8855274911780210950174) (lf 1548465) (lf 1548465)) (node (lf 140202699612319) (lf 9372081009808703979598) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 6125012664882062114830) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 7674593210272011567118) (lf 1597573)) (node (lf 1351717) (lf 1135009369739460666) (lf 1044949473899970598) (lf 1351717)) (node (lf 125907571876035) (lf 9371909846634584522782) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738332016672) (lf 1026938369496318038) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476787339) (lf 3539291) (lf 7305703368091958116372) (lf 11476787339)) (node (lf 33538393350157) (lf 94568603549726) (lf 8191327260602071187536) (lf 33538393350157)) (node (lf 52232238784527) (lf 95663954509870) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 1022420479572934678) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 12482723845) (lf 7674728322658879438870) (lf 12013723795)) (node (lf 3691421747) (lf 14362001462) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 8855392017465150701620) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 1022424880169648188) (lf 974931) (lf 974931))) (node (node (lf 981886983952621714) (lf 95666437537838) (lf 936836688792502304) (lf 981886983952621714)) (node (lf 94905178115550791936065562) (lf 138553095848026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 8855464078357723643962) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347516) (lf 6789194529629104635916) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3211569) (lf 7969840194643703595022) (lf 565253)) (node (lf 56628540203047) (lf 113258758144078) (lf 1044942877501194288) (lf 56628540203047)) (node (lf 127007486173379) (lf 1134993975838441502) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644005) (lf 1135026961187078234) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81604190059559036492267526) (lf 3359083) (lf 999880487445446676) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 8486430111093989425198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 1130525562596212762) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 15301927012) (lf 747682204699901978) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 102262634922038) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 127558584139844) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870935) (lf 1144009971924451374) (lf 1044957170078826528) (lf 34636696870935)) (node (lf 1423205656064114732) (lf 16107110512) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1826911) (lf 117655797940300) (lf 1826911) (lf 1826911)) (node (lf 2089213) (lf 936825693676224524) (lf 2089213) (lf 2089213)))) (node (node (node (lf 598033) (lf 3391803) (lf 7305586274501646270484) (lf 598033)) (node (lf 3288670245) (lf 981902375571374166) (lf 127555697360952) (lf 3288670245)) (node (lf 14027399367) (lf 837764092583657516) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 9372081021903331885156) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3408249) (lf 1044919786011836438) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 11677384750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 1026916379263762478) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 1022420480512458788) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 810734803405406238) (lf 1044957169676173338) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 116562057658446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1080983764853276726) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 6936615359831718608908) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326799) (lf 1135006071204577332) (lf 8191201135623248773156) (lf 122606352326799)) (node (lf 69823216705583) (lf 8486313008707584557086) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 8855401038958056620110) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195149) (lf 5682272792713718054926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3260743) (lf 7969714097152671875092) (lf 1646737)) (node (lf 3959791659) (lf 139646433230855) (lf 8191327249606954909756) (lf 3959791659)) (node (lf 13893197963) (lf 963864884700430380) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 1022418280012775438) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3473791) (lf 792716001950433302) (lf 11879456909)) (node (lf 62125695672337) (lf 12080218164) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 1135006070465806388) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792661942320) (lf 127558583894054) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14564139161) (lf 1134993976442454046) (lf 6936768493214165762080) (lf 14564139161)) (node (lf 31339772813353) (lf 14228062292) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 102261024456762) (lf 66526963769429) (lf 66526963769429)) (node (lf 139654554501334) (lf 6051252709085342334988) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1297089471455674392) (lf 8926462006) (lf 8191147093527231856678) (lf 1297089471455674392)) (node (lf 1515681) (lf 86867861667870) (lf 1515681) (lf 1515681)) (node (lf 140202699514015) (lf 981901273442500692) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162391) (lf 8191048001141289992206) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p34068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9618a8287058d20ce4678832a57f0a0495f47af8f3e4c943d74889919e222242ec5d70f591f463e8885c8aa315443a153d9865e1d0a9ebc79305020f5c1cc53d5867e22ce45988cf10954f4e020804506120a0c16353d19072218a96dd2db0e4d4f3e12c8efe9bc3378403348b99172238c44353cd919e22ca9e5c6d70ca11f5e46d87d700cd206e44981fd10de206a9dad3b500cd4ede03393b704454f263a786b30c460d8c1b0821f076618d43cf93c79162238c47853c58aaa15740f847ff91ce1ffa469c8ef11a61c9a9ddc1fd1c074eec40147f591d21fd262ecc5d076e31c26f0c7df0fa9377640b82048b6716bc2d947f1908a22943f845b38b6a16cc6dc4dcd821605126e4cdc90b82170c2e28de09b9337246f985d51c4937262eb85db1bb936f66e48dbd1b9a16c47044dbd8b5616b46de4dc99c7e37242db8e02a78705d40a753c1889213229dfc8fd109f238c42748d591c62354393489791b6225a9dec8130fd3239c3f453bb91b6205a9dcc8bb10c51f7e47487de9c2f171470b53b7903e1f5244cc85f10991f6603387d911314ed63eb88db11212a2e02882f89043236c4104a8995122a2c04353b381f6021a0d0c17f010d067e0d08029033d4ec618c8317010d4ebe13f83b907394eb618488658dce0bd229bc39d10ca166a297c52f0e5a14da9d5c7990dde11f43de87330b414e863cc85a50b461a649d0539988221024296486590ca21c444f533d8f260f6c45448bf8eee4e6244ac8e311291a2e34586f9267a22fa9d4c87110c94e9e18382f0a74b0c1c17a48bb919e22ea995c79307b64caa47bc79306460f641cc47af91ee21743c787af0e420e629d1d2d311d54e8639987bc910723e4441539f8eda1b5c3d6539d81f2035a9cdc69d0e7a169a9ccc14106f54e5e2198650a72b11a404352ab8f364aa41d792ab06560cb49a85393830a204c404c8e710114e4640c938f8fb2019a954c79b0d4a0a4414992a890af236c42b538d84e219da42dc8a510b54e2e36887ac9187230c34553898d864d9623e9364a69b1e6c3a0832b065a4d342d453878a1600d29c2c79b0b461d041d848ed89fe16823e5c7cb11d94e0e26786fc8fa31f44475879ea7031e6c14683aca6ff1e6c14686f10f7a1cd41d8537d81a613129bdc79b051a1bc41d487350f794de62bb85308f671e3c3d953778f360a4c0cc83aea6eb01fc041820aa6e71b743d947a58f361e92454c7710f611f363e688a8a6e304740ce536f823a055a9b6c7570a6116362bc854a8b17162c041858ca6d714042818034a6d31e6c3de45738f3606549a1456d8ae61ccc2b653678dbe1e3c3b883e50f5d4d9637286a6a6c711fc23d8034a64f11f499353618f1e1db436b87ae8cab189432a535f8c521bac221877d0cc54d7613582650c8d4d6e314862d049d4d6695b87aca6af1f4445f868aa6ab1a2c47588f9117d4d4e477889aa6a3120c9a6534f814a065c9a6c48100694d2e018819ca6930f2c36482c4a68f4cbc47e53458c5618b401a53438a0a17c42d453418ede17843d6533f91da23bc464532da562231a41bc6b1265a1bec41b933d91f2231a99dc6d126731e3c3d753378c4e1d543628646a66b034c999c28d05e94cc631386c725f920ee99288f68f9f1f3c41d532f91c622e2996c27d05fa0b7a460c8c10d154cae1918398a6530a0419183a0a64f14142d047ad8f1e1eb2992c8f911d520e64678838a64720e446788fea64309343768250a63f015412686ed25c51f6646287d8a63b10242234367808a0994108823686bb0d7439783668167010415b80b2a637058c086812b03fe4c663fa88e91029062628285a2830f06240068186a62f03a40fd411b823604643a15315864a0ea2989c7350e8215aa988c54f0aae1d0a987d18904c64652986c04302f2021a985c211046a08cc3ae8360a613084411a53078c4e18ac2135305a5fa1a9c3cc81a4a60746b422b91b8a34f469c22984512351469e8d78457234d4c0625b840f08894bfe10b8294a5fb1e6c14386a6a5eb015497a52fb80aa09a404352f9822e04da97bc26307114b9e08b8179026d000612f800f00020a6c11192e706014bd6128803308914bce22f84ad09e54bc631487970ef21d0a977c2bb25d14bb608b8353026d4bae236870b0ced4ba602080b2a5cf20fc40fc8e9103d4b8602a92e0a5c7099497152e5801e000411186b704494b8e02a821104a14b86128801d010d4b7e02a826704a521e64738878a5bb1e3c3b883e70f694b6e46a88e310c14b660ca92d0a5af1bcc26452d5831e064c01a52d391f22172278c78f06461dc41d092c30f5d13ae275807f09e14a9e95385a8a4db10f401a4fb7a4da3edc247926ea5a31e6c14383c307594b3e36483d1059118de31187530d6e18da966c32506c9191631386448f4b0eac1d6872f0d261e92965c183074107460a081d0a5831e6496052c98f3214142f6847d0b514b1e3a886bb07761e7a962c78f0f621ecc38a867b0f3d4b0e47d885f91de217a960c50508fa17b42d052bf86420e6295ec7950f4918de1108636a57711a433b52b98f1e1b7c13e87af256f1a2c47d88c191de230295ac7470d721e7a959c32b04a14ac647c88f6a55f1d5c3d252ad8f9a2402955c5a70e820eba954c5a7254f142c28680348ce3172423a8433094519be33780850ce1) (ReplayFast.packedGroup 6 0x1dec3de541ba8361ef2a38c3f705e151be15e86a6a8db05c40a7546b84621b1c326546980f61642a33c6f30d4d519614383a8a76b0c943a144e5a76a139206ec09f01b9518e1439458a8c30a44a2fc29326d5517604c92e8a8b708ac162545987824c52a2bc02b065d51269ae9449049951562bb8780a8a713fc296545190761e7aa27c6ed0cb5513610a8232a8971b2c35354498422191aa23c40908890e6e3cf93a307355116374877908c211bc32d54438dd21de4331865b288309ac33c543f89fa14b2062c28f018a0bd2a1ec14f00520372a1dc14f0ae150e6135824c80cf106c4378066a86f1d243195435a54e130aa19c8e328631e04a17c87f11b950b614682f8a8570df41af540b8d8a502aa14c09d01a9509e3e588dea84b0474a11c173029d508613b8672a83f1d243c1541d84ee19daa0dc69b0759506617a82f705160942a0bc179026d505614683a8a827027406e5411823604da422c7d5108a0c0aa07c23106bd50363ad8644a8171d543225407813a035a186c30d0616021a338c4cd0ce14fd607d80daa7c3040c10553cb8aaa163a9e4c26d04754f0613a8672a75f0c4c1888086a72f04740a753298e9615fc3c053258faa211418253238ada15ac284814ea61714142d052ed8afa1e02443c2750ced152644388950a914b2e07c80da89831a6426052bf88121122956c78d279114de3c98536a54f0144a034dcd8c4e4fd247cc021278120de17e883691df1e6495348e9808a4c2a473c3e32645238e3b9939691c31e4c96544f187b613c2338c6d90ce1236e31292ac91b31e4c95f48d780963732468c6252795233e36193e0919b1b0c99248c58f264eba45ac3d7265122a63c788a8915f05e4976439d8f260e72319c6230c6504ae01d812a8ca318943284225807a0892111c03d0445106e01f841a815f00e405740b1807202c20a3c04b028d051602581448293012c0a441438096050a05fc049017d030602480c0818701240614241809a0902122c04d048904be01d812e84870134121412d807604b221bc04f086d10d602784348f631e3c3d8483191de20c2455c8ef115d1f6e47c87da90ff23e445a482b918a20aa411c8c510451f8e46287e29087231442147ef918a1fba43ec8c510fd21d646d88749053236c414480391b6200a3fbc8db0fed21c646d887c90a721c4429483590e220d2408c8ab1021230e46788c29163233c46648a591c62382424c8e3109121de47188b090df21bc43b489390de224a440c86f110121b6452886c908b2294422482d914a20b2412c8a5104921ce474887290cf23a4433480b91d2202a3e3c8e70f8d228647388a090d7239c435482791ce209a393c8d90e4d1f7646b87268fb7234439340678fba019a3eac7db00cd1f4e3ea80668f931f4c03340178f92005aa04c9030f69226e36786538c4a194a392c5df07c2060c1cd87250f1e0e7434487210d061ed447d88ef1136166a9b9c78f26e50e663c9839887431e4c1d0439b8f260e6a1cfc793073d4ad63c692b48f6b1e3c3da459b8f22166a31ac6230c69129e02b84a6a7f701449fd53ef8c564fba9e1c05327854e76028939ca64f1e6499353ad85064eb29d5c5f327554c7e132931ea643015499040b381fe02ca957c795255d4d76313935ca63b015c98e5349850e4d2299ac6f326694dbe029936ea6831b749a053438f324d0a0c4c79903114c563cd9314a603015c980530984ca4c22973c04325cd4be602192f8a5d709dc97552ef812e4bba126c0550499093e02a824e84a30154128425580aa0952224c0570891113602b844c888f015c223444580ae1112225c05708951ef63cb87bc84a701541294235808a08d2959c055256516963cc85a48b471e642d143b18f360ec22d4c7990b5116863cc85a08b4f1e642d348ed8f3223b205bc041016d02d602080b4843b18b410e44138c56104a09dc043027504e60218138826f010c09b40d980a2036206ec05101b9198e314866282a3014c0a8415380a6054a0abc05302ad0556029815481b7014406d40d580a2035206bc05101ad02e602080b8829f014c0a7413d808604f2323c6270c8d192e313864a8cc318a4330465f8c52197a32ec6290cb9196e314865a84670114119423b808a08ea11bc045046d08e60228238884f011c2134425808e1092215c047085510a60238428885b011c21643a98f360ea21d5c79b07550eb63cd83ac875f1e6c1d752c78f1a4b1a324c6270c911936313864c804b011401253d38d864f4a9cdc79927354d6e02a935aa60f011c98347c78f8e005aa03c0d5013e501605086a6a807112431584110e85500634f829305221d0c9ffc5070a1200d29fec69f0d3a029c9a252ad8dae194a445c78f0dba12943da92ad1115129e253840f088d4fee05080d6a7f3014402a82f2a6471b7c2f380bd25ba4c8c17153f7a7ee174c2e28c28a7ef38fc2ef8c32a7eb18b434f8237058d4fce23a84cd094933b636f86d719d94f06016847f27814fc627e8532a7df11842338412a7db45b4840833b232500960378025046d4a1e822928b093a4a1a9f5c021004606723e8c78d0fa14fa695888aca7cf261c4c183d713114f8e31286db0eea4f8a9f2c74f05024f7e1ef93dea7c708fc32953e1862a0b329efc6df0f5f1e343d753dd941216f450753db8e9e1acc3cfc78d0f3d)) (q (ReplayFast.packedGroup 6 0x8eaa5fc77d297d578e0178236abc31acca1555df8c521df4a6d55dd82524de2aedc5af15d5536e27e94da999351443d648e38c4a238a55fcabf15e62bb43e18cc8a5531d042ce92a90761576637785ff26d1575e22194d72b8e15d433193c304d600bc12655d58bde1ef2ae9d5ab0df1574657687bf1993332457b54338da61894a1955cf82e60552ae6c8f311621be2ae5c6ef26d14d362d4848326992afe55f8aecab9314142b555c788861df42b5485d8ede2172ad4c59d255537763eb8ddc997315cc0ca86a507612afe57a8cc915ee2bb41e287bf15f21d943688abf2b521eb447e88a51971570e3aa92bc99731d945768cb90f0215fc9578ae6ab53172cae18ae8957f1efc57c86d115da32e434986a90d921b145718abf15de136c37c94592b5157160ca83aaab8717142e785d315d62b9455085052b75570647e95bf914a1e02aded3a912064ce2addc19529f556e6ac58634ab6f03ac18080af0fbe20faadad58b0f0156ce3c095b1a85e1942ad7d3390d060e6228ac849114a23541a085150f0956b63c195ab914a232aad4cadd1196088443b8634ab4f09c411d55a5863e1f6aad1c469084d32e65768cb915ee1d1c57a4cb999721efc57c4cb98e8a332457b8af50e922bbc36292bd15ea1d3456e8cc915ee0f241e98ae119722afaad0c6d10d5e136c37c559d84fe0e62993c2fb0df532e613f95a10e8e2bdc3a48aef0d8a1d2c573871b0e2a1d14ace8aeb257a0ecc1cc93a912064ce4a6f86dd0b7e32e49938ae4ab3b1d2c573871b0e2a17143d888fb10be0e64ace83a0ab430f6c56f559f8da21d94acf559d872a0eccace8af7255e1aa43608ae315e61efc57a8aed15f21d9426d86d12b3f55f499c559d95c616ec576559b858a0b2c18980b4a8bf1d04ab6945f075d5666240842683a30f9c0e8542b91fe23f49e688a50c6a1e0c10f942aab2f1cd41af5587ab0e23faacac10125d1564e11886c70589564645588c8aa17542c47e558f8c6a562c3c1558d89fa163aac5c8ab11bd562637c86170f0153669e694d8ab0f22c437d5585a7d218d2ac1d2b10f5956063a883b70f3d55fe99687ac999316ec5714cb98b7e172c2e785c51972332423e88eca95b1b1ca5654bf8f3652faabed32d0df155ee9f1823f117a214c1bd557989d613d4abbc0fb099155d60a995738242047c3a15571812a03d405a556f8dda0bc240dc0f11036138aab6c32b05220ebaab5c12b2ad30e24ab3c85b0ff51ff62288405025a1ff420d55658d8e191a440c17304d20e42417c881105d558e3ff8827028609040d382cf01a95496a9287d2aac311bc33a864d0cee1afc33a44c78eba1932260c4c1098d557e37487bc90df106c43787e6aabb19dcaadc0810b1d556608284f4aaaf01ec2c75555820213caaa9c1430026090263ec7290e6614c263ccc7d0afe15f463c4c7d98fa15e464247fd90de1ff2aa8c17d0b1d553e042807d09e5553608e93c2aa971a4435282c4aa930e3420155478d921d6495e55458a3e14943a1554391761f72aa0c641084d54fe0918742aa7b042c096553b842a08da31fc34f026d0d6e138802f02360d6c31f8236aa73099412648258c8219e23f2c5270271018e031805f00ca088c41287fb0fca54de095800d015d54c6031805f001e004ca9855358aba054aa99c117027154c605794e3025954be086812c91471fbc451552d87a24abaa95c4ad0aca1112a94c0970169549e40095258fea04b2a91c0a30339548604580c101621f7c3f554ed825653b40a2551f812a03d406b551d8e3a1c8ca8dd3392a334b0c1cc55178132545608080b4a9f711f42fa85a8a4db4ffca7d856b029a49b2a89c26d046d54461378234aa1f16d45a8550d83620574a8081130fda200c0a25395808e4e52a85c8a50f05542693f92790c2a466aa83c5cb0bae38e29e3d3c70c6554163908398aa0703940719182aa03023c06054ff81e2039c80254fd88b63d3aa7dd3ff0add4afe22e92bea9f30a1435354f7914a23f2714c20d0445387e15982349c2f38a470b8e1ea9eb08fc47354f382f604f2a78c17102a953be09594ed8fea2002a75c09d033953a607a80b8a9cf1b7c3da54e5837a402aa71c7e30ff1538614683b0a9bf1d943d84e0f8afa15e47075401a8020ea2a6ec11d02a10dde18f83769b0336242668d80a9b71d7c3a154d9843e18d2a6bc6eb0efa110c32d54d588de19e2a69c2210ea618d2a68c3e71151533e1f487b0a9930fa4a6454cd8e421ed2a65c3b711b1532636f87b2a98f0f0ca3254c58ece2352a61c28305e9530614186a6a97f0c94a009314a97b0e943a154bba6c61a9aa07c75d281d52e63be8742a96f1d7432254b58de21ef2a59c57d0f0952c636f8ceaa5bb1b7496e54af82de053aa56c2310c8d52ae9a393e2a9531df432e54a78c4a1dd446a54a5864a0eaaa51c3d91b49528614983aca93f0a34a2c549d914a1e12a4dc0bd0dc20b82a4cc1a9035a4462a4bc1410afa4462a4ac15726de047c1d55391a72207eaa49c7d70fd922fe19188bea9230214a47c0810b21523605e86e127e516361b8878489f305043bb84f90b19522e35282c8a91305d40aa548787c60f64653548584d2094aa41c07d0102082aa40c23f241951fe3ad947d88ba109aa3dc5310a5e1d6c213547989fa14c2a3bc07b09e951d61928360a8e7) (q (ReplayFast.packedGroup 6 0x130a43ac6c30e25002e01f88750fae002c20d574981fe5c1aba3c0f9285154c634d86a50991018ea988062ae8b0cec0975743892a5482ba0d4430cdd59ce0d59672ae7f1a3434d82c4ae7b03ec06c573b82025ce604c80b4ae6f029405186a6ae6b040c27a547f89fa51faa8ac0972a295cce1938034ae6320540fe5539842254e2b97c4b32e5b03ec276547f98fa14c4297947f0ae15cae4779729832e00d244cc32306f622641cc53b58f364ed2b93c32706524d8ab92c0f9254d5c8e22f8446ae4314bc296875f25f1555e3f487ff018200340a142f780fe555a177c2f70d360bbaae1c6c52b855c7e39792bcae3b4c543ac971b8d264af2b8cc5a50b4e141430457178de20a3420082f483a317940e8571587ce2cb2214c62b0c4e10a2b89c6ab0c655c4628285ef0b410746a6881d110222402432c30f10c95c3e394873506c15c3601680310a16066c2d3570b88021c4ab84c0fd2e0f025c9745705adee5c0eb7f8baaae031d1c66456ff96ee16f45a856fd850213c2b7bd6f72df716e42db8b5aadf3169c0ec85a0a61717c498556f797025ad62dd8b4aaa4f042ca9354338ed215f43a39432aa7b056ca9e4871ad6a126c43856f5884a5b4420584beaa7f1afc3234125824a54fab79c4912de3022c07080b0855f0abc35356ef841a0902b76c023003605ec2358086add71184043569b811e5a6ab74c1c32d355b9e0ee820aadcb1bdc27556e38c3607f2166c61b04090b0e161869305995b8611b875f0a615b7eab894c2adbb05fc1c856db8cb20942b6cc2332c1a08dab20d64103f55b5e07e80b4adab04ac98c81fa8fef1fb43fb812aada703f497456d18812117421248a381ce127c30685950182228c2f456b981da123c058489182c606d4b63488f8ef617e4b4848719122223c43887df2d72114c21a53bb82ba06a49dd8144ad9f09dc04356cd89fe169ab34c85b100d549e0ad95272cd15b2e07080c0ad93118422256c7821659e2b62c11d02a55aee3ef88732d755b0e08a8152ad8316540e28aaead7f13fc2d156bd88d6163ab5dc49508365ae600880b0ad6f08541974355823604e21a3c355068e1d0ab5ac4530936138ab51c1e32d4554de3ef9536aacf059419c92f72ace04ba00ac015001a125443780b0ad67125405856b180f601fc2c784fd0b215abeab99686ad5b11ac08184ecad57102c21356a9809e101403356a784ee19d2a97c1632a5d5a9609284ff0345026604c809b0d4d5a8e2ac94dcad43127c0dc80c0ad3f0b7405f55ff84ca57fab4ec81703f55a6e24e80c0aa4b00eca925699967a2c2c1db8bb28fcb045c3f254dd82ea5372b4bc4fd0ae95a5625584b50d4d5a4e23584f490f711442028435083621cc43d56918dde1ef2aa3c7470f3d36f61e995468b6736f42d996910b7a2d3ab48c5b316e90ba62fa85a085cb0b9417486a6ad1f043428e87fcad1b078ca6e568b8a820512b44c10d067604aab33c25d2ccd20962348824ad0f05d42ac8150ad0b1f5442d83888ac315840908150ad0712e49fd56818896113403f802d01b159fe12c820d044959f60779606acf7027c17280d8acf307f498c812cacef117425d9446aceb0b9c127802b01b159ce04780beace32af455383df154159be2a08eac915718d445588b6aa1b02749a24e8f81c65432745ce8b1dba3c2419e8e8e9d0b038c742566d86720594095566b82b659a60858142accf0db41c456659e7e115c7a753cfa79e3ba2b31c33d1c515986386866eacbf011402082caacb31a7c39f86270c5a1cac16482c52c3a5962b2ec0e92cb7023405755138c4e18b4a89565986c208da748c16f022a04e2745d6591d220cdc745565986720cec76f5657807e00f477153b7841a4edab2ac0e901e239daa9bc7f52a6d594e010806b01695946364872b2c9f0f4495e564d86a6587ab25c09501b13d56ad586fa922b118448a4f499eaa3d243098f4a9eab187430a8f54a8431c3ca10564985aa3a1ab23c6ab2b3d591609b85308277045c09d560b82de582ab21c7e9017d590640987ff0285139624d84e4ac3f189c316961eac7f00a405a563d82ba0512992c0ef264958ee2378674ac7318a43168250ac5f58dcb178ed2ac6f186c30c8f48ac6b189c3168271046d2456314862b0aaa1122488c911122a021ab19c90d121e021ab18c465084d58be30b8ed0ac3b010cb0e562d9dd23a5c19d8f1aac571194b14c10109e9589e9738530ac0f1f5cb03562586ce0bc2b11c45f09911f2641387c8ac43064c0c79344ac3f09bc11b4eab9e8a3d542a08eaaac3b045c04b9344ac37189c3148083010219cab0cc10509e5585e3688765267152b63ae94ac8fb31f642c256158faa216c97b56138d1a1a4c17a561184320cbab07c3672bfe58363638644aa6b05d4a9a560b822a04da281c50302a5582623e84c48ac7158c2b48742ac0f205c101560584d20942b01c1152c0305bc0a955ff842208caafec0ff25d147ee16e91faabf7099c13a8660abf30cac14883a8abef198ca1c865aabeb19341388644abe7136c26a8cacabe30664a50523182f64be27ddcfbb23be0a7491855ef8e22100aaf6c0f7285157ae029805103e557a60ca934d2bd14e1e3528291270e1682af4c1952bd20ec29a6c741269957a63528291052623baa4ed49d11f9579e3b89338ab07560c46e55e584de) (ReplayFast.packedGroup 6 0x177c6f145dd9c8217746f9586783e207b4c32c09d01b1618e61a8c210bb63012340c6e70d01618628a88f0afcf17dc0ca97e6b0bf1994389585d8ef617f49b458278a161434c1386a6b0b7119421652438c36490aa77c10b02b653bac2cc5ff2d21604eb9b9812b0af5f4cafb580faec611bcc0755a58ed65692c2ac6e90cb5530636496512981614e233842cb0a31dec378984ab09f1b14326584d8bfe557ac25c5fd0f795fee02380450c995f66bec97fab0931dec2b558478b7a2d72a62c6252989611604c80b6b0871a743a15351864e4d42c20d64f0e851c8e34387230731581e26c9606b07f126c328583d8f02144cbb9583b80aa015c33158398d4a0b1a415c24110562012c1bc6cf0df560d63ae93b4b067084412758318d9e1d9c3295819a79a6062c17d40705e960b62de8b18b05703049ded3bd03f953bea778142b0531d9c3c14017905a005a9ecc03100664f62c13c28f051600d2c12c1250335608e2828742b04306041cf581f8da6602ac0ec0a10909606e379847d0d4d606620c9772b02f025c0d1581581e24eeac09c12503456046041980f810219e2390c6b10442563c31a872127a9603635586f8b017133c37c5809aee65646ac886f8af930a0cbe497c7263e0b127aac6ab1eaa5e22bcbc3272f2d227e37487790cb922763c9889d113e23549d48687074114563a58514afe3119c2125261a4c25fc2bcbc2852f2d601e34886a50595601602280410585600eaaf866eb003060c5cf57fb898e5fec32357ff805a00c40cd57fd837240a2bfdc4690849375635786ab1ba95fe601881a4afef1064bf057f5a30e44bc0e090e4afe71af4461440b88161212930c5190a3a4982bf8d0a70a2e42aabf7c287064a0f1c1d753838da64e0abf6c1b91fcd5fae11f97b8afd31a941d757e787621a6c35287bd0e6616a2bf2c8b10df9563e355958eafc7566c04b82caafc31aacbb997dfab221beabeec0ff01715f6e2348678ae375c6c1d757d9845e00d2bebd7b12f7610929a5c02d26955f562058424afa7015c2208034afa31a642d457cf82025c1aad8d5b10f055f36ac894d290ff21fc46357cb85e20bbc3799406a86b1a6c34f86a528695f26164957105dd5f1eb6f82c8af8b014c02881f0af875b4432284632f794e169c286a50b495f0698993c30ae95efe33b8646af7b57d433b8644af775ec404284692f754d769ae824eaf7708cc32357b98ece1b3c329942f0f055ede9ae97b58c8e4aec32657b38d8e0ac4323864d08d2221abd8c64d2bea08ca9bec6f326f95ebe04b80b6af5b4d5c46354d98e921aacac3961705f623fca6c82c4af570a04191823f06ea0b7c41c8850ab2f1ca4acb545b850a516abd4d3cd116218d414d86faaf4f1bb499382f0af4b032426057a3822a0542bd0d5cf02aa05bc1b0579f8d661d3c31a53518e820ca49a885a8af3b168c2d2850d2f37120c01a57998a1612042d0579784560872bcac6ab279a22c4bb9848d0df15e4e3cf93a311ed5e46361828705895e3ea859616af1b09dc33c55878da21aacac396168d030a0c36186a68a6f177c0c187b30f621a0c340871f0a6d5e2e231844490771e7c41d94d0af131d4cbb45787805600bc0ce55adab5a1beabc2c02b050a566aac5c6b70ea65da4ac594d291571aac45593e2af070f94bb494f72c2d20d641a88f4af030d9cb9f5451a8a24ce2bbfd5812746532aacec321076a5672bb4c3810ed61e0a936c5fb24d950063cd9400ae671e3cb9957438e5e531ab3cc1632cf15b1e0ae96c690e303b443856a988a25aa29c3c293270d59663479658aad70594ab5540380ae500aadec7712b795c060709742a777044c9dd56e981ce5ba2451c08f11455aee3b29700aaf703a4b5d48918c1e2242a57c115295d558613b9560aabb11bcaae551d8eea55ea33fc67f2a3937363478dcc906f1b5441b531b80764c6a474c26511d15d161919768abcf1b44af356a182ca5d12b44c1652d115a6e073969aad17039cb50416182c25a2ab86c4812e19598e12c9662aceb03e4b3a577d82c604b2a90c0e12a415dee2e994d0aef316bca8757778ece507aa46c5d129195d963bc9764aeb312ccbac571d87925c72bbac17d2d791f960bd87e4904b09c4412554188d25502b6dc26b2db50ba623e82e89c53096471457738d5650da471c6d911c554ae22f952a9c3f09b470f550381ce540aa7fc0f329fd4b762f392dc91b71db446d48d782b6235a468c76d11a122d63c988b4915f010c457577181ca0c0cb21d64310792b8655f8ae0aedf05dca99567b81f259eab25c0f52c95557e3bc955ea8d71d74a35544788ba511a253c45f094d4c7e108931ea63b117498e5309808a4c22bb6c6f301a60be2adec3db2b7a4caabb4c27f07b60e62b99c625256e4d82b27c3292e6531eeb278c7b0d761ac4bb6564faed25dbc70286a90eaa593abb7c6ab0d665db670387c31c115dae33d867d2a355da670486b91b715d9e3ac83cf25795d962fe955eaec711bc2c857619aea368c1eb8cf0834309cc0d0575f84da08cabaec46d0e1e0d5e13a8678827b05e409e835706a95d6e08080b88a571d6c32545238a4614ac3a1575983ce4fd2babc08501060934baac02f02a552de11994b704695d4e07c80d92cf65012ba8c5fb0ad90bb614782ed28095d3e07d84b32e9b0794a03574b8de6)))) (q (q (ReplayFast.packedGroup 6 0x342271fc5b716a5388e3ca98e49c372df45bb8b7931f62d2a706c7492f5137ee23385349bc711fc2624d19882a14d262ac7490d6a18d2392cad5076a2c3a33fc72518aa0ecc68a867f2ed5339645289029823034c18386f32985240e3a697688e4b0ecc3928d150ed60c8ca8d867f04fe5d14ade93a90dae1b74481933d0b9617145b78c1127ee386c66d98c51c993046adf867f0e4a0ecc3b58d1504fe56f436b86dd2e8a4ea4481933d16de174c2e586cd0d0e3042646d8c5172130467068dfb1822110cc6047258cfe0ecc3b58d1918aa345469983b30646546c67287a7079a323413f97452b7a4ea436b86dd1206395c6f8933d0e4a38fc6f185d7318a388a392c27f2b7a1b743438df08a6f1c949618536aed75dac58958ff8dba2dbac7ec56f0efa4c72bb5c3cd15b1382698e85329a3319fcadf83b31c1234563b58747265531563a6976a8d0f13fc23e954c8cff0eccadf83d1079e19fc3a68c55320213fc68c467f879e0f441d983db06461dac34388a5109219fc27b8d1531fe1d5cc7e99018f862b0413f97452b7a4ea436889031a6234ac2e2933cb1ff0ecc1e783d12b7e5dac62acc5504fe56f436887c31a3d34561d9876b07b60c8c33f84f70d0e22944248d150eae3464c7ec38106825776aee87849a330f3c1e883b30ed61f0c68c827f15813466ade954d0da21b7423e8d18b1f7136cb234d1587661dac1ed83230cfe13dc1e783d12b7e5dac68a8c5508fa09fcaa6576b87661dac1ed83230d0e2294bb44d159a2a5dac62a58e7888615d26fad61726721b746fa576b84fe1b74ade55bf97961dac3a5857f07660f6c19195bf0d0d330636f8cc0a6570c8c1ed976b0f3e4cacc7358f9aae20bcac7bc77d0dda1972c7ac07d00f60e42c79c69b2bed63c63be843b0ad50aa615482b50d4d330636e8cc0b1df1b8c32f55438c4a550c9f146698cd21df4371843b0cb563b61ed959d16255bf636f96fcb1d723845de58c980f663221bbc38106ed63a635f97d98eba5f62c1ec8a50e96188cc1e58e7aed65142995c8eb0d064b4c9954837847e20dac72c6f3298152e631494b8b1c71a649a158e18f4e1f12c6fc3230741145e3a58516b1bb047c0ab58cd90920cfa5e5cbcb16454e9637893a4a9d70794a754bcb97961efcb8158ad83c652525e5cbcb17594d3603d831a97974d34b8183c517965d0e3648c97ae864af25e5d34d2e06637c1e295c3179531d61e295c297971f0c5e58ba718ea325c624958b19bd31d63b598d3315a2e8a5e5d34d078a1f0c9c098cd07ce2f2c0ca98dd31c216c463a58e18b623434ac58dcab19b4d34a0a831d3199637e9a6971d2e05637671c8d272b163222c6dc43d08256366196819707552f2e6168bcb2b162f72c6bc05300a207a2c6ad49f19a1634e1f29826b1770c1cc5d534da69a5c0c3df8bacb19f1b24be454b98a0a52e29a6cb2316760f6c3b2934d0e96633c1c0978f174d633ec678b092e0663461e795c2af930c1cbe4554d87b60c8c2d085a70b7e0604aa687b0b19f2cec1ed8323269a63365d38ba3314f629cb0b58cb8442473a1a2c6b706890dd611f8861109e0dd2c64c14b040e619ac63c02f033563162fd80d331894d363e19702818f01f40639418840314142f6934d259107fe0ff805b0401630e47988f111762294c6158c58de6535c221953109820bd4236830f2ab1630ec14836d306163063be85f10a0a15d42b5865b02965d8a9dcc8b527724f8aa7ac27d29e962fe28888d4b13b0a04c4e58bda5c60bc2c5dc2832b2562e63e08bacab6b56d4bb958b78f2609fcbf9c4752fe5553696183a0a69b1df422195c72a9a15d2184c6e706114b6e135825291c308fcc1846858d121a1496d88e0997306542f8934d197122761ec832303062272c5ac76527155b5eb9b81a29167025cb6b43458442534c4598344b1670fa499c58b187c25672a8dc3df0dbe0a04a8d58afae6e066ac56c6ab0da223fc19a88b118b2325cc55c2fd0df50cd635587650e960cd2c54c2fd2b0d0cd647f88fd314e4f344528635066a1e0ac53c6230eca1e3c3a588ff11fa4f34452983db07a2352c52c0d30de64df4c51c6a505e95f3617e86d52f9a1beac50d2d31159627eaea86992e216276370847526ad626e06981f08293380c0a458998d360b22c4bc6df2d75625635f8644af375e64bcd85a0b1271b742f387acb1231b0c16453df877209fc35d93deb11f175c60b588d86420a041cf561584c65852bdfc2332f765efab3ac2672ce9622e1ee977eb113099c18d559b8e56189c984835e804b0094acd4d179a2e3432b81c50f2e05345e69884cf1a2d621e05b97af0136169ac42c1952fd1620e3bd8742b1031e643bd85ef2e22062434e8483304961fe23e85f50b495fa62f88188afb35fecbec4573832a5fa42b9587d8a0a17bc2d4587b808a010c1b258798de25752c3bc5f32d2157563bd95d4af4705bcbd1587588861df437595f6b0e71b5cb995871a30243fc0d89028b0df1cd43de57c781a60bba70ac5e51c290c2618497c6b0db2294c14586b832a538233fc78f0cfd61a63328646b0c71fa406158278dbe4ce2ad7d39b304e169a393c265049d145ebb985170f011a1e43086868cff19fc39388d527521a1e47e95ae8cff1a1c33f577781760b8a6f9d777285e236a6f1d3f71cb91776c3185dd0bce) (ReplayFast.packedGroup 6 0x63e416458d3a63204bac5dc10b2a49615623b88c28a6f0f8429b559b8e7e566ac0dc79930355ba604796e89147071445155938d7e564aa5cc799297160d63139834a9831e54a604dd58d5a3752a69c6b729a56036237941cabc31d3caf0542b8e9250aabfdc07d0cf14f5635b94d304424f52bf9d86701f207c21bac32306ea37d2bd4c0a108155dae23584ecae671de4c2a4bd987b20f5c5ec4c95876a3252b06c3432e662f2c2dc87bf2c1a2d6ab99cb5d2c1b16dc5e543a187b20e82aeec3d717a9574e36297faab5701ec276546980fe51a2aa6c0d325ad53e62db8b5ca9db546cad594489c7f1b3c71f54498da6135437c542f8d9e1be29fbc3d719314f5e3b588e1270750bc994533daae6053a71fd5d3265137d619193d69a2b042ca764ced8d5e4e0a66dc6d309aa6032646c77d31cd1d7647686878d224aba2cbc2850499152e2048426880f1d6cb064343880e641468a8a6b1a2a101c3b5854b0686634c57b43438a960d0c68a84070ed60c8c3c988ff11fa165c311874911aa13dc56c86b732062bda2cbcd15080e0d0c2a588fb10be1dac47f99050f262b6413f98ed17662d6c3ae85970b6e1a1c5c0459795ee1b7c5ad888916de63842e78597099a11d435f862509462eec2178665289263ba63bc4db0d5e1bf22a5c4071a2a0f6c2a593610ed64ce436e9905267a172c2e98c8c8a970d0c68a840719b61e4c19188fd0a96188c3b5874911f6217c45288ff06863454c82840707b60e840c08ad916b6165c5b792c925da2e422a5c3431a2a101c66d954d080e23ec42f83431a2a1dacc8288fd114a4ca45c084ff112a23fc1ed83230f260e840c08ad931da2ecc5ad86bd18ee19945dd86250dae5fccb998b6f08e64b24a7d85a917222aec2df857d02821e0438c854a98ef345420386bf0eba253c4a6830f0dce31da66dc27f15b131de322871308460c3c37387992d7e56bcb9798a298771b4437c467f8d5e31da2cbc6dd2fe50d0e191876b080e641468a8c3b06862ecc33f8cdb11fa2bdc3c987490c462354b7e8597173d30ee33f8d15320a101c1ed876b0f3230ecb0b9339267a634c3668cc119da172c678847d0c52333c36194f8987723f43b583230f2637d4311874911aa13dc61d4df5868634542038bb298771dac2038d15068619fc5d988ff15ee2d6cbd4990e8cff3454c8284070cfe0f6c3b58e3f267a174c18496171bea304461d4e3f87b623fc9e6867f060e0a0c1a18d15320a101c5d98b5b31f631545e0821f0d860b12646cbbb16de323455d4343880e641468a834314d72e7c38bc5ad16b50d0e1a193f711fa229468a9905080e1dac38b932917011c5e1a193f7322223f445288ff1a2a6414203867f0ed613fc58994ad14d61c5c71f8af705021a1a71fc8bb15ee4f8c5ad8b6f177611d43328e3f0d5e2f02535d46b084208c4363875b2ff61e0c3c0837d0aee15f4a07835d2b2e04d4aee805300ae15c453555dda8d652b4234964f275e5daa9fbcd15320a101c1ed876b2c2e4ce499e98d319e2330467685cb0cca535c66743439a2a101c33f98bb16260d0c363867f05060c1c162821f1a2a641420383db0ed60c8c1c095dd11fa63949fb933cabbb1d3445287850afe15f45c08b910eb657721a1c67f317634542038b130d8e0a0c313879930363454c82840707b61dac1c0874d31ca22943c2857f17021d6c1a158e591fa63fc99c434389fe1d341c0867f05060c1c162821f0ed60c8c1a157a98d126392aeec4fd06854fde60893f68687212445295dd0685336e99e98d30b8a336a68ad9052f523454c2fc5bb158d564e371985eab1316bc2dd8c729a2b64142dd99051a2a16e45a5554d880e638268ad91f1a2a562433f876b09fe2d5c18a99170462564caa5954cb22f56245ab991f09fe19fc3b58b530c461acc184991715c5647ec82991d8b5e2d3ac8dc5af1735345668a83b715fd64660bf8402a9771b94a5d5917b1a6640c47f554d84f65532ac4c747320a0f6c3b586d12c2e1ab447f88fd11622294ac45915ac2e23f445296470c2e546ac82c4070f4e6414c89c6f70f89644667288fcb21316d4563580b9162602ac82cba73212543cc8299091a2a0edcbd4867f0ed62e545688b09062a6444576830985061b0c184591189fe0a04c6988ff16a21ae4aa699030d4a188cac98ba2b21f188c35a8e3eb21b0494197590b884e14d2c84c407175564165e58b76b2070a0471f98e588e65532bd4c3b91a2938fe3c986df0502230a70dd8cd10c1101e1ed8e1b0a1e5ea4b0b88ff279a38fcc8198e5320a591cbb984db007e24a420359078bf6571ac82c5ad16a5640e1ed97a92c2e23fc3688b5131ca5e545d1590184565e1271fc3db2f5219fc71f8b95169e136cb239744b1cb19fcae158c18d924ababd4c7c32f522e9cc53c5ad16ad5ea63e18e3f17355dae1449592a9f353e4c3a5769870a0e0c9c8440787b6585c47f93cd11fa1dac19187930c461d24ac3978f2c8e5dcc46a80f3070a0e0c26f840700cd5d16ae18b969c7f19fc1ed876b0f86386c27f95c3255e1a44364954d04fe38fc56a55bfaee6546c20a85770a5938fe5688ad331f62b1a70dc67f2b860f6c71f87c31c35546e3a487809c9b1f0c5be4e3f8f8619fcae18bcb1c9a0f6c19198a71c7d39367268bca9b63135426d8db09c9b16dc5ab4d0989b6)) (q (ReplayFast.packedGroup 6 0x670e1eb98e5967e08fc65548218d3e1a541fe93f705e2208477f8f071e6a0b4c57c5847b3862b6ab02c6950d3e1a3c18398e4a9fb582c7565421a9fa3d5a22ac4551ead4fde314862d2c092a4e314862b089217b42234a079d8e53824dfca07152608fc4df4ec7831a06449a24e13a7ee341a6bdc6270c5211b4a1048218c5218b413b82510d2a1a7c313866f0cea3b1c23787c307fa0bc46bd8e0b308e20826bdc73d0e5614b2410c6291cca35ec7338cf91042384ace1cb4707722f22c50d4d331425672cd8d9b11629670623799bf84ea1ebacdec6270c5a66a2cddce7509223ce262ecc5d07760ee46834ec78c4e18a413b84690ce93b0e7378ec7053a3b0aa13d4270f0566e623787aeb36f01fc03e87ae9ce73c0476e829d1ce566d6314862b0aba1122cd9c5270851611ec238b82b3632b6c1108bb4aad70cecab559af8ee6194acd6c1e72d0d33be36a86cf19dd66ae1e682348853119c2144e498b823922158c6270c5a0ac4cd4c26d04695df6006977caa1b0474a8654318ece1d24a188652ac93592477f59a7a8d2669623584f29c17382c5d459a381d266860b181fa9c172f2c705599f88d616429d9c46b276566765e58ba8b3372e842d58bac949f2f2c527599987762442499c939129a16bc499599788d25bd2ccac4fd26d919c633888b911c5649e0cf819b09fe00acbcd579d8ece1e02bc2c6dd324d5716374877930753886230846b097d37bebcc92d52f39362619295c498331b1c1169784980f3624cca8c07183130c602980570ae9301e5e18def1862173c9608c069bdf2f0c2e985e7258237ba60ccd89332a2f0cccb8c190ba63882ccbc5cb0bca30c2be0c7352f8166565a097e7832a16fc9c24ddf89fe53ea6c4cd891bbd5f46308919e9bbf627c6ef97d12fce178c71057e79bbe30c4be8c5d10b9230626efd7d12756301c2e68ddeafa34eac6f74d898b7e125cbe893ab1b115f462df84971b321724c4f8d8e892f0654bf387350e825f42245c4970916230ac15c08b3055664e05a80b90d860262cb5c5fb03d95bae5d499631819393e02b96ea994703dc5f6d8f508052f5e5f683e707ca2f5a5f6cca307d22fb2613d96b184e174c727596b8b8a171c6205949864a6522c3ec26326495756c3e86992ba90806282847d32d60802b46c1732d196646091819cb31f4dbc88d5977845665da16fc6db05bd66361dc827f07be662e36f871a917f0f6445f598981aa50a4a50598783564112c21c3d719ed4d1e9b0934711b5610622f8448afb31d643cc869d09066102bc9c799308616a2bc5c6bb2f251436285850d09fe1a44bec43758eea0dd2b08c6290efa110c3758c8d0e86198cab99610aa3311fc06784c8a6ab0bf467653398c461acc9aa93da8fa31f441cf47af8c52189c33a471b8f5e4ce438d9518a6734ce438a87aeabcf0f6caf354cb8d5a1e7a9e8c6630cba103cbc542df87ae37d411f93d105bd386e19094cb076e1d4470d53a785064e9acc2c271046955b6ab683ab075a1cbc39a832d0d261a6c14997b12bee102401a598386560a441d85981884214d2cbfc48108254e9e37893a6b2fb1b2495e5823812e00d272dc799304538d6cb18e5b0af238d2cbdc1ed013a07c2cbcc759008a010c1b154bf8eb20c94c3d94be827b1d641af813d06c965de1179974afb3120cbec5975a612198cca8865ca70718549444841a01e072487648218ed64e0c9f1400984be0c0442088210fae002411153b7809a4eda20bc4170c655f46be887bcb2e713ec0c1859a918b0ee4462989da7464f6ac0fc623313a231cc0f55b38ed210cc36c95b2a5db1da4976589d8f266272cb8c213052965be1fe835c9bd717446f55427a84e551acb6c7c1165165ae3758443191a07842644d859a960d0c6c2596986862c82cb3c23f243152aea559366b2cb177c60658b38dbe62ca6c6cd8d0686353acb1c57f17956586368957c8a2f145cc5a594187d20f94552475f887a12fa3acd9410ebe1d645e5550586862cb23afc7590ebe2dda3acd5050eb216ec3af8b4a8eb354143ac875f1701657ea4f8abeb2bb1d94c5a94f72a3554163ac96faa993174ca64532b87724caa654cca307b632a21cec3e107391ec657a936716551a0e3d987b10d065412cadc5f72969650e47f94c8a99b1e3c36e84751186218c47f94cd073165063af994116fd57161e095c4b2836504ca159598da21ecabc9c27f07725e4ac1fd83f0df1655e08696d582c65b52caac5f332a711f42d4595188c609c433c55d78dd6575aca7c5d31845653621e8574b297516434d87bcb2930f041d559478ab2162aca2c6dd0bb61eb228bc8ff11fa4f344528516b2871d645e259418b7a2d62a85c7652a1662d2c9fc6d30daa330a28bc7650a2d64f637784beb2771184224593988fa17cc2d059378da255f49c55935862a6242c99d4e32a7964c604e81a4b25f179c9b956cf88da5b3ac96c7d70fda645ac95c47d2a9964a62e5876f2715649e3b287acaa5b1b24a9659258516606ac91c17d010e118423584c0b24300ac01781a2b23f034c2fd847d25aa10f496b53b784b24edaaa9c8031052554ac8bc08b017d0ade15b9748b2230f2cc60590f82ee4be2c82c32d0761640e9718646b1ff5cdc0ce58f9816e5ebc14983aeb1db184492858cdb19a23c2a33c28d28cd639e27f82e8b1cb) (q (ReplayFast.packedGroup 6 0x3ae4ba78f3901e24e3c2278430953b0dc412e838915230cc453fd6351e7d281e13a870d0ce527860b1812a937f66f414b80ae9157022c314862b2d165b2c79c849909425c8c79b44318862500c79b482984ba0dc412048218d2a1a7c41082f915160bd2410ce811e4a139404580e1034e16643f68829002618a431682551de62084751811302160dcc75c8e930482097412c8f0f115e3b8a410ce811e4a139404580e1034e16643f488130fda20a408480a900a6208475c93fd021a010c749482180a63c940d387310d2a078c0ea8f3d0f7a3b3416888210086668c74948218c5218b412a8ef30026069cb10882107b62b82410c241193a01842e2820289cb18a431682cf05ba13922ccc6290c5a02fcb4f82cf09cb095477942db81c603bc73e42d18c5218b42cc88ab13c2208416889bf04a2674403b8a0709c90b4645582cf05a20b6ccd883b3192920864f088ab05a2166416d8b2f2c0a208434a869f0e7e08f41b9836d05f2671c74e89e383c20ec24f0c8ab05a20b6ccd88b2f2c0a208434a869f072631744f0823d06da0bc41fb8f0893c3166416d99b105a20e4c4109605165e31744df8a8b0d2a22ac34f82f507aa100c78481db06de3a7a4dfc8ab0d2a1a7c5ec82f0915718b416d862705a208e459796050c5209544df8edb11560e4c1eb99d51c2526fe31682db0c4e0b4411c8b2f2c0a20841b68edd153a18a44df8599165e581434f873f338608fc1d88a911d8d22ae314862d04aa0b6c31382d104721664597960510421a7c39f8eed1db60dbc74d805311560ec4b058ec71d1a0cec4f048ab9c2629fc1108c7085a30b6c597960510421cfc314862d298e278c12a8e13179a32acc728eed06de3a6c16888ab1db60cdc5ecc3f71ddd2f36b028b2f13c60f5c16d873f298e384ccd88cf9076e189c53f93db11e222944818cf694ff36841eb8ce893c70b6c61c44e5ac0a0b6c2728b2f104253f468345998c4e581459789e314fe0b6c4108bcd17ca2fec5ec84e50b32581416d8b2f13c62f345fd8bd91873139434a869f0d1e30e25e6d605165e278c16d86950d3e1a3c1ec83e3195613945e68c39860e5b7c1634bcdac0a0b6c4f18b2f07b2341ccec99c694ff36841ec8c3893c72cbcb02869f0e7e189c1d483c314fe0f8c5e689e317692f3631682db0c4e08e4597960510422f34ce28a9db3aa32624f1d605165e29fc1f1869f0e7e0ec416d88210d2a33bc1b78a9d33b6278c64c99dd1d5a2a2ca8682f4953b2cbcb02836d06de29fc1f1869f0e7e0ec431682db0c4e0ea41e1823907022a6c54e8cf71926088474c8edb2a1a2a2cce94cef90423c6a5e6c6950d3e6744a384a7f8c5a0b6c313873f0d3e0ea41e18239165e20845f28c390b332f341108edd07023102272c6950d3e18a4971951305e10b6e314862d27f2095441099b1165e581434f862728b2139453f836f06da3a6c45582d119d233e416d93f90c5218b412a869f2c0a51645978a7f06da0dbc74d84e511560b446798eee85b71cfc395835925590b467758e6933622cbcb0288210e621cf439f86270e560f5c1f182d105b60b646d58da117f639ec0f081e703b63ad4bc98efd080636541d985989157087ccd88b2f2c0a189c31499bd062a33bc1eb8dab167e36846d2874f115529fe31493f90c5a09544108eed0d3e5814a2c8b2f33862be2272c62927f218b412a882109ca3bb44df873f32f21cac1b19605165e0dcc74e8115268a02241af869f28b263941ec83cd33863134acd99c504b2189c33786f707ee3c04739977129d239fa272c8212c0a2cbcacd99c5007a1cac39f835f06c61a7ca2c86290c5a4fe412a99790d2a189c1b7836d04c23a6c02994af022a05bc0a981a7268a19bc37b984314fe0e1477d846f336654d42ac99bf0f5e3bcc77a8efd2a323bac03e84e509da3be2272c04f08a203cc24684e494ff18a4313866f165e58141b6816d2cc20fe43858eeb1d8a3be430e845b14fe59f2c21d8431b51566e41096050c5218b49fc825533ba2cba9fccb2f2c0a208434a869f0e7e18a4316872b059e566c9fc82f105ea094497199d104ae0d7c1b183cd33ae53a478399c51d8239e4046829d2b6d566e410830707ee566a99fc6fb267e532aa7ecf1b2c5a0dbca7e59c798e2189c6d088210c5a08e4ce38d06ab371a5434f873f0e56566c1af99bd05e166c6b288b2f2c0a2084313862933621f0c1e7866f2b36677678d836d1dfd671676e8ee906da674476d59b18c5a594431382390c521f0c33799b11dd15816597960507ee6712545c6290c5a099c1284a07940e015434a869f1516281e39f8a06b3b765e44f059d9870236a2cebc0430c5a18ac04e81170069674e34a869f05e96716ce286950d3e674c17859c5b38a2be2ceacce904423132ce9cf3533a318a431699cf84d60942b02d6051e39673607199cb817e67263f4979f902607eab02d605338a1cfcbcf8af9282a5f7e58a8d3797920edc5a34c958e7e3174a0a8abe98bb31746d58c951a6d5e7e31386290f8619bc79a5605b38a33ce39f8cf3168e505457c4cf399e65814347872b257a2f22b02c3b915b533ce314872b10421cfc1af92e32c0a2be2677d6510c4e18a417d8307062a33a467c8cf30d6633bcbef979eb38f088476e45998b324ce2ce2d9c50c5218b41678255047e3bc2ce2c6291779) (ReplayFast.packedGroup 6 0xce47718f1f057608e2044c0071d46042c0018f3907f63c3c0b280ed00261d2c09540138216012c79c83fb1e1e059401d86290c561fcc3fc87ff271e113cb3284531e6e112429c814706e26744779400780063ce41fd8f0f02ca00ec029808902221fe418180071d0201243e9881f07163b8c19d968902563ae408480130446105c73a829d0fa9105e316862b0082608a1c5c0031e720c0c01d808907f63c3c0b280071d0201243e987df02221fe402986270c5a18ac0228a7f066204ac084800d021a00d475c80970715001e08887f900a60fec7878165000e3b8c022950d1d720434548812a800f04443fc84171e06000c79c83030112014c1fd8f0f02ca00ec19d968902563ae400380132a1a1f4c020881f1cea0a74111441780a60fec787816502520ac4771833b2d1204ac75c81090fee5432181c0f301e22164781411180063ce44118111048703cc07382431e063a04779826784ce0b9c9ad41118076000c79c808907f63c3c0b2938f009a3bcc1fd8f0f0c4e04441b38ee30676244a088c1290e7e18a439592e306c50226227845b08a620a479d400380063ae408683fb1e1e0594044833102561fec42d81290e7e1cac1b1862925c63bccb338f248113000c75c810d07f63c3c20b8165007618ac044812b0ff21fd4421881502223b342cc8f0301de07ec0d381af035206ac79e8ea31d0212cca95975901f6035c79b82cf0052013c181814f27864e3c37b961b08a9044620081111dc6000c75c810d07f63c3c0b2808902561fe43f18f0309ca39d414e810e89cb5d6c0888ee300063ae408683fb1e1e0594044812b0ff2208c14b8e291de6674479f411180063ae408683fb1e1e0594044812b0ff6216c094862705620d9c7818ef310aa4bda087c08d01d602ba044c3fb0ce63c3a001c3fb1e1e043c766800306720fe478f400387f604a439f872b01120d8c3ed8f0f0222000c57d41119dc639d434f868f1e060b1c14e8ac0811329fc0878ecd0fb639d442283fb1e1e05944568e8102223c942728088822322b474083fb0e7e04a43958361021e3b3478789bf1d46267408894ee937f040c0b8820a933b072479248ad87f61cfc094872b06c201140878ecd1e1e0594028974f013a075ca8693451e7a3a8c084824102561fcc3ff8111028d1f6e0878ecd02060fec094873f0e561f6c1b192ef06c1211607584011e051f6e0878ecd020604a439e872b0a6a5c1c5819651162616e4584410f87f63c3c0b28129021e03bc07480e31e0639d474082b100820adc028974f2a1a3a2c79e8ea3048206d468a474b866219ce19d8a7f1dc5105e313862904ae098c79f8f030e1e11b4339410f87f63c3c0b2810f03f62114792438b9cea3cfc05782973309044631386290c5a4b8c77983711d4604740a780813355043e1fd8f0f1cd618841128ee314fe0cc41fd8f0f0252188473582251dc60ac47818263102e215c40a87f502ca00ec095812f07160e240038111021e1dac3a587d711a6160446f8780844b205c42b8815103e1fd40b2803b04c20cecb50812b07160e2400380130222043c3b5874b0fae088c11287db0d6e22b420b4845837606dc79e974f1d0120f608080fb1cea3a044df808b015d1fde03a81e1029d0fee3fb899d103e00ec50393f71de6090c1fd8f0307fe3b340b18f2504b60134169883d108926fe313862d052e0a74a888ee287f72a2c1fd8e81153a39d4045899d103e4fdc7798243009a281c79c87df0076058c4df8ee32de209643eb88170fda2f340db8f24979b030426681fc953b0fcc31686271c3e3b8c9fb8ef3133a207c3fa8f1f067a598c14b95fd012e3ae4086812b02c62a2a4f0c10d13c10fee4ce881f27ee3bcc12187f500a22f3477183fb1d9a058c54e8041012a4d1408484311e3e2f6619e812a953b4fdc779899d103e090c5e68ee31cea2a741f98f1e979b0144139899d0fbe189c31680452c3e08d470f8331052e39d4a9b965b02b63ae4a868ea2953b0a84b3142439e72189c31680f301ce03b47818e811cea10c470f82431e3e3b8c14b9662940f113c503499da7ee2672545c3fb1d99281e3138629140d26764ce8f24940f5a9cb32499d9de6267416983fd1e052676779883f07fa3c0c12d87f71e7203cc181883d8c4e18a437b88218cde3cfa3fbc62925d63cfa3eacf030b331f5479f42418a7218a4315853f0a8a3cecc9d8f3681133a040d388210fee645a001ce9315163bcc39f86290e560df400182b1047e3b8c1b1833b1619000e001816910b1000e0448ea300062162044c0530482010c08a934510aa20f4a5780890b323a04071885988023b322ccc09503b639d40748ecc811352bc0d38053008604549a2808904ba01342cc80cd03b626749c88ecc8b333c9411e804d0d2a1a7c74082f90b322674a49424186fa0ac4120885586da3c9241ec6270c52113c5038f3e905366d479b42b18e7e1cac15883612a250906749816504ba3b8c106833b0482209c42a83888fab189c314966084870254afe400380060dc412e804d07122a747719657041a0cdc1208f1f104e20b441e824301c603a40778e811cea3c0c218c0950165090e3ea844f1e7e189c314866f337e1bdc1818f0280070dc412e804d0e621cfc39b86290e56215442c87ff104e20a412180030026051c0a18539036a06c40d48f3d1d02))))) (q (q (q (ReplayFast.packedGroup 6 0x20f44498053022a3b0401a80951d0e1fac0fe82cf1c3e3c1c393964891273b04387c0cd000618a4756870f277614e495f484381de03a473845198a323d3a41ec16b02d23c5a0fec049019a000c31481ab0fd607f4167881310321fa4a808499263a20f49c7803d1dce5a6c772483d84ae4d6c9e747eb83564ef4b3947db81e23a12387cec11e9e3ab4c0a84299eae59bc7a340cd8006210c3f3842901ee0144023873f0c5218b4315872b0fd60fe444999b308ce1004043870f07fe1f6c1b08035107a033412a827891271fac07b820b07f21cc434a873d0c52076c0ef856f0f7a4afc16887d50e7e1a7c1d4888d971e216658f8343166d20f634f86270d1e18b411b8239290620f416444298fce10a4743485786de549a42acb13161216bc583484587f20b22421c0030c4e18acad18ed884ef09dc986483d8c5a18ac0288095006a1f6e39e873f03b6075c09344298fb610a2414c6ab30111f6e00186270c561f6c213862909324c742348f4f093a3d1a410c6270c560fea40fcafb06862bf2407c92512960d0c48e480d8d6e0ee49f248038932173c2ee47db8316000a214c42900061f6c3f3c7e700051f6e3ed8f468853000c21487e703163d3a3fbc15b31751f9e313862b2b451c3e3f5820a89c7189c314870f278110a6217845300061fdc21484e28e2f340c68d83b918a519d639e86270c561cac2158675084d10a634e842f0d2a02ec26584c30006189c3158429084e2d242348519892239e2214c69d085e1a5405d84cb09861cf407e84290b4e2d8c5a480b90b6a59445b744298d3a10bc34a80bb098624b439e872b2e125874b288b6f085214c45af85b916c910a600187170851138e34e86950176132c26186270c563abc271892d2c3a0fec744873d0e5614c4769851916bd138e07386270c5639bc213808b092202c423387e71da6224c30b84e28fef1cf434e81810b4e10bc34a80bb0996130c5b187f70b5a1a7421786950176132c2618b488fef1cf434e81810b4e10bc34a80bb0996130c313862b0fee1244213807f08d22d8c2da8b6f2ca202e473c47f78e7a1a740c085a7085e1a5405d84cb0986114c073869f0e7e138c44687e92d365ba43fb83b3075e2ccc0c18b628fef3c741fc8ec88fdf1a54347970a8fd7189c3158083084d1f6e313862b28f91f5675587d50a7a14fc75247d59e861514754441780a6047420b474b82fa082a38bc6270c56109c39e872b0ceb119c29843fb88ce109a111d4af0ae1062e313862b2c61051e0ea820a80271c44aac400387f62ea40c58ecd0026088c0018e9300861a7439e862d0c56252c2d38619022e051c96a8f3b1d025a1c55c81b11d450fee0018e9303163b341fd8223002617c433a8f3b32c63cec0018e9300861a7439e862d0c561cac2d3852d0c32294496a467580861a7439e817b0b1e01c4b1085a687f719d479b822300063a4c1fd805133ae4e6a33ac22300262a4c2318f3e87f7062c7668e810446004c0018e930d2a1a7439e872b085e0fec2f684c32f463a8c0d886731e7614b430c96ea8ce705ecb5e43fb885e0fec00980031d2618243398f390cea52bc751467587f60b440c58ecd002616fc398873d0c4e04fc0d885710aee2acccae8f3f0e162ada339c18b1d9a127430d8b648317088c313862903164dd4a4186751e7d062e2c980130c5218ac0d385f503be07640ee85f1089a3a0475c8f251d463cdc047811307f23c7c1ca818b101a203c40187ef02c25a6c79d97751e710fee31486271e7e1f04337422384460fea2ccc1152689088e11187c3093d139630d8b50893f5de438b8baa88ab55c426143fb8c4e18a4410438b872a0dcc58b4303822a66b2158c70b0cdd088e5ca822304872e7c120c5bb169d088e34796512ece2b3c3138b970c5a2c1c11c82211dc50446347872b07f24af2009c69d0e7a3cf42d080131d7216540888b95169e182c30799bb0b763cec76681032d261f0c5cf4111aae2004c75c80031d261cc434a869d0e7a3a041118499098a1324080845f011214e41208ea3022215bc747817b04163b32120c73d0e563a44cda852c84473a0479e80031d261cf439582231d2214b4120849f09423ce479b846b3369090679e80131d72165434e873d0b422d8a111c0131d723cf474081c50b2a1a7439e85a10e6218a43158ea3048204446108c150c1a15bc2ba8f3908d6111a088c1f300271a7439e85a11e7a000c74987310d2a045c0a380131cea587404b805300ae30c40d18ea309924da41208dc914bd004e0018e93028e02a4009869d1d023cf434a8f39098a66ec306849f1b5d004e0018e93028e3a040708f3d0026040c0828ecd1e0606e430788ab0fd61fa43ef8813107a07f40b48f0e8027000c749811102f64be4198846b0d3a051c74080e101163cf4021869509ea13b424c84c900ae66d475181cb01821fb43f488571026088c76683ff27623c3c0098f2502be599c77942238c1e05740fe41119e7a000c74987310e7a1cac79d852d0222182c748856f170d051e02899d6822314e429e8f37011318a43159840800f03dc1054003800e000a009c6950d3e18a431696392906075c17a8254800f0fec787812904c6098478182b11dc5000e0018f3907f63c3c0b280071d46042c0448e75022204ac3fc80131046090a088c3fb1e1e189c31683310676) (ReplayFast.packedGroup 6 0x10d43d3882d10862a12416c4350f4e20b44218a74905b10d43d3882d1087105c40587c4905b10d4515882d14561e9c54186d10d5e136c37c87c5118e20249588a71107b1714c5a482d8b761f0c543482b8b9e5e12413c5cf10471b7466448218f0215dc297481d8e8e0cf419d9426903701d4021804700f214bcac6853490170114023875b0fcf1afc3264435886a1f9c4a9480989fe010c02388078eae14d2402c0750086011c03c852f2582163a400c29f23911f7603a8043008e01e439487dc8ff725bc2d789728fcf01d4021804700f21fecc3c87e70f3a24ca3fdc58f0a5d1eae39787aa8fd70f0c20d47e78f7e25323eec7330ef6163c29947db838a06f487747d5a02207047f047c7a2c60cf48c547ab8e8214d233ac7290e6614d228cd13329ca43a21f9c3d107e510d628c867508691ea60b490aa8e4f034ca98976c8ceb24bc33a8a7b0f7e16e454b470f943258344fe4675925e2f2c28c892f0b721efc500960d143918c615089848c43285c20b8a1c8b3327e420b8a008a3314644a9454b8d661aec4c94519a93e1efc03a80790b2201dc1c88043008e24bc93085190a8728044ee8381152d14662dc970289c717cc06b4435940a297454d960d144110ae2158a6d0b9e28e2218ca290b8a289a215c5c50bb628f220dc3073009105e3aa95d287e70a0c364965e87d7015402886a50d320be21cbc3970bbe179c51d439792d2176c4b8438b81f2622216dc45d0a950ade04f86a684cf4c84a61824c83ff53cc3ac8354830f06a40ae964082c3380c0fd412b8a4214a43a14091b33a2dda02fc05f030a2d0202fc091168e2d0c3ac8afd0e8a017c0488b471676058459b812b166617149608b3880bf017ca854161967605842be8b4282c302445a38b3b0b9606145a08b4332ba058459e418582f21f0c5a2417981262cea0b0c161167504ae5a1812b167602445a385cf0eb22bf43a287652f0a23f4452805f0f0905863aa875b02c104ae0958b4282c32d142dc8b3482572ceccb1812b1669051619d90b681232cec048812b8eae02ce5a280938b762cc2048cb35167616e43df8b4481131dd4aa1405f87022c5a02ec0950169016e0bb820a80b303a416d80592caa02cc73c405985b603c402d8003082a1a7c39f86270c5218b439580411c3e01643ed84311dce014404a82671e424d1477c81091e9e01740488ebb075e02242cc805f06ca3a5479587fb067a0e540d6885b26362f6cb3381e71e2a55847a440918c5a189c70f8ee72c3a3a54b3182972e91022607880591d4e0b6c3ed82671df210c4790869f0e7e3aec1d7838b1e55017607880590c5a0b6c3138e1f1dce1f6c1338ef9041a01440208095268a0424218805b103a208c3fc805f1d4e0174795405f9e4201042cc8bd91d29017602d805d01be0dccab1405985b602cc0718e8700b212bc02f405985b6016415b80512c3a105c0c080b30c5a189c70f80e300b63ab4774842b1d2e3c8c7a381b50a8a0cf468a405f8c5218acb91405985b6025406f805901b20b3c044805100824d140848267016618b43138e1f00b601747568eff1dd23cd42cc8e97028a04ac3f988272dde0ff4cee4059811201440208095268a042416d8267016618b43138e1f00b2016c02f805d000600fc39886950c42126425984af1eb23d1c7568eff1d823ba473684050b3206bc1068e970f7a3cd416887a90f56051409587f30ff221e440487c7104610d4049809125ca59fc2a185d7118618c40c383970fb9051674b862d0c4e387c774833d2c5a0fcc79140b388da138a044c089034e06a40da951f09663af2044c2db012a014402093450212099c02d805f01be000c04480d9093212cc25780b31dfa3bd420285450a320512059c73d0e7e04fc093810905b6016c06f80b32c7a050c3ea83712dda09cc78c85451e2102ce16d805f100a1ffc43e881301663d1430781fe816704fc0018405086a15143ea8f5908d6138a044c62d05b6189c70f809500a201049a2873d0e7e04fc093826700ba0b3c0448807016620b475a8eb30cea5bba044c10905b6099c028805b01be58f40a18539011206141b983711e4e3c2c0b0827302f24ecc797418582123bc477a836f02c23bb477d82732dd902ce16d82cf012a02cc0288041268a0424133862d0c4e387c02f805d0006201c40087ff101621cc40983eb0cea3bc4777839503fe061c0c285ad0b56004420d467586e60dc47858d7b1e690fae436882d0cea0fac77096ef1de119d677796ef1dbd0fae1ca83ea8b0b20ac0a14519900a21f421a42db908655c416d442b9d823a1cba78f58819b1f7c3fa977d0161000e0018821019910a608681ab2cf10ac6229938e8317189c31482b0819b000c0c580cc83fb097c1318ee92c9a3c6a066c0030c4e18ac21384691eae033438780030c4e18ac213844f0856143cb1b816b03fa161444b881701e208120fec0cd02d61c3c00186270c5607f4213845d08d2113c33a96370c5214e47a384290a325e8c5aa81a70866206a387c0030c4e18ac21384691e9d07f60668003031607f4ab887da83fb000c33a81fd2ca658720fec7e71d821c9cb26800303161f9c066963703f91666029859883fb000c0c59421019a011c316862b1eae1c3c0b58053022a07f401a80951d0d1c9e001818b0fce50840669637008e189c314862d0c56)) (q (ReplayFast.packedGroup 6 0xbfe29e80370082011417f851b145a26944e2898b0fd60f7c38d47eb944a202c51586b3006e269402080452efe1c6e4668a088cbb010402288cc8a7f0a1cb2f451b85fe0114023865d0a7e131c28ac0370af614541d983cd0a36152c4c193e70d070a04cc54515808201144678515130d197617f851513f90bfe29e82ff0cba28b2332c3df0e351976512880b006e15ec32e841b9362268c4cf874f083519764058a2b101a282217fc2ff145e2714324d2c70863339447842ff8a7a19244e289ed258e23ac95883bb0d7600dc51789a514521d9436f93df316620acb5d8a0912ce288c17f84308c931d1c3a889da8b63272c40589d48b03172c3d6457b808601143ac83c1259914fe361898a8a7b16f449345158eb2010c02080450a2a0d0c28d92cd1312233c50c451b879a0f044c44515808201145df8999079a233a21ad2d32562174c1f0868288574204865861d219d106e3b8932a88331b4437d43f380961fda17fc4ff2b7500de21a842b07e6251c3a38419006e0bfc4f68343141e527c4e592c7077608841c0831f31990bfe17f851b07e50bfe21a894706860bfca4f892085ff0fcc4a384350eca00dc311878f08320bfc2de89c486f31d641fa987a85ff4b1c1dd8381063e618201bc419086a0fcc4a387470eca10ac3c78075008e01dc29e88f1114a00dc1c882ff14a627e44ea8381077614543c242ff85fe251c402843485ff00dc29e88eb256223c4452884f083610d41f989470e8e10ac022804705fe192c32487290e5a1cbc34686bf06f214fc4e089c313b22714b0b83e70b622574c3589d08a7f14f447888a5086a0fcc4a387470eca14fc3c283810a3514fe1f98419077601dc03a8037072214f44788435128e1d1c3b2878f008e145428dc5bd13cd14564248381063e14541a0851b1e190de63b289ed14aa272c52b865d07020c7cc5a823d0f0a16fc1bc8577027e14fc2b78a4a85ff00dc29e88f1114a10d41f989470e8e1d94215878105fe15ec4f6890313950bfe29e88f1114a0fcc4a38747086a1d943c085770f0623ac95888f31162106c20c86bb00ea007417f838113ca27ec4f8828d0dda19943be89fd0da21becc5a97a705f616fcb6d82f5262615b44f1932285ff14f447888a507e6251c3a384350eca1e042bb803711d64ac447988b10836106435d801d1382275c4e189cf0dda199414689d90da21becc5a96172f4e0bec2df83e72db60bd44ae93130ada0784a7040378a7a23c445288f311620fcc20c86bb086a251c3a3876508560114023807700f20cc43ac949f0e1e131c32586bf0cee1e0c3c0837d0aee65e439a8741006e283c50c8a090af61b4437c8a11099e21b4505403782da00dc1a189ed120a27f42c086d10df60bfcb0a470f94a627e4b068a168a7b0fcc20c86bb128e1d1c215853c88370fcc20c86bb086a251c3a3876508561e3c02180450c4a106c47f88fd11f622ec45287cb258e1e7c1d988db0f061e041be835d1382272c1b598be88370fcc20c86bb128e1d1c215841b0a7b1e7c1dc853d293e4f7229ec3f3128e1d1c20c86bb0f3e01d4039807700f2666220dc435128e4e7c215841b0b9e293a20dc8f1114a23cc45d843507e6251c9b0939f0b7e01cc03b807500f2193c97087470eca006c3c1878111a2236c2bb842f0a7a0db44f889e90ada1c9c0a74419928e10ac21a8419131a1fac507834313d9106620c87eb121110664a3843508320ecc20d882088330fcc4a387470082011420c898905064f4c1838a19058e532c36388f31412606450b4419886a0fcc4a387470eca1e3c02080450686261c14193d308360c1c4fe83cd058e532c4e086c711e623c419089f9279a60f21f9c81d0e1e10641f9898a9043216c4c4470f8e1e207620c8a308e1f1064387841714551c3e2158a2f103a208451289c50e9210d43b286b7082e010c020804500ee01e43e1835d0e1e19e41be86d12b1e56b414d829d1f791c3e3e1949f0e1d2086215892f103a08841988a2f085601d403b839100ea010c02280790b22658c84691dd0672475240eca2f086a0f14404c921100b0d0c48c4419929a20744a383f3100a106403a8043008a011c03b8809130e58344c4949f078a0e444c28381214e474419e924e901324644028419082e10d4020804700ee01e4b068809293e1f0c1e78a190cf22082404c8052c1a106420b843500ea0104023807700f20e4440489c3078a1f0c33c89d910431b44bfb8fc7053e49da404c045008e0e04404481d929a105c49e480984424742402c42b086a29644f68343141e527c4e584350686283c20b8a530fd6562c4c64593903a42b2215c927127210ac21a88430eca20b44108593100a20ac51c88090b76291a410c4350f4e4f4c1f987c4900b10ac421882d086a20144c789f30686284ca4f958b13a108062f682012591164e3a48043008e23f44528820885720b44218749086a1d942c985ad10e615dc43c842b147a5704bc2487980ea01e441688430b5a21cc2c784fd0aee1ad43a484350eca18bc03b878111ca23749e688bb256218d42da8a7d0eae21e453b862929ae1df433c89f527a60d0c4c88a1504424ed44e94879886a4e7c46888db0b7e177c217823d0e4e25ca439c043008e14ba436c0750036110cc83943a90b70d0c4c34843975228bc42185bb152d210e3ab881a905b) (q (ReplayFast.packedGroup 6 0x62741cc40418a86248400c801f006e01d4039804300820074022804700ee01e42c9854b28d62a241e684ef049a27e41ae88cf05f60f5c1be978d1506227c36a86371501152e2c9806900320114023854b0af6131c4c983b913f237d49d488f5150a551c034457b8af624222cccdf527464ad22bdc54b00d20ee42c98599119218843328df5275223d43cf87470af62a12332c9f90d7e27f2310c6d531551666034885f0f9637d43cf874713fd164e00c8759006e011402389b1098e192ca3586a90d7e26944c1848900d20ee401b89b5133e007c4de807700f2164c47988eb11624b4c47b895b135a19dca24984d134d164e03483b9006e4ad44db454b80d2006402280470d52131c2a5457b808a011c00c84c70d7e01a43a38bbe8a8715ec00c453f9fae424416e909c89df13bc00c4515a0260b548bd44ef879a601220bd03124760b74900401b817a0f748234019803614fc516801b145e006400d85150d5a28c200cc0190036166451494491196229448189e680330064511801b8032145400d8a470b7628f200dc01b006e14544dc85bb1359006e00d853f1281006e00d80698a2a253200dc4cf0d5e01cc03c853f003213bc2cc8043008a011c3a8801b0f3e01a424a91eb067a430a034c043008201147b4833d1f29006e26786af0dc2573200cc417006e006c00c89b68037006c00c86650a860bec2cc851505fa2a5c35680691436622c4be406980d2266200dc6210bfe006433286ef0b321ab400d8037136e27fc38d8a1a803716643a8878d006e4da4c2e84970ec61de45338a73151a26dc4ff84fb0c4a0c7c11f88d3116e226a00cc6650a861bbc2c9801b003217fc9b484970a2a1f742d9401b85f6145401b89b905fa01a44cd40198b2616642a182fb006e01d400d801912b601a4447898302a226ac1dd92c711e221242cc874d006e01d402080770722267c18f838102820cfc14e8f728033199400c803700e603542c9854305f60bf403489590b3200dc03a801d00ee09341c8898707021a0a034c041008a01a22c9c515129a19942c985990a8600dc03a807300ee01e41c896330d5a1c3c1c08077006e0074126801900e6035438d89650d070f8c341470f806e267c4f2988b12c1164e33285990a7e01d40218045008e01dc03c83910c426164c2687290ec61f7433b864b0a7a1c3c2c983810b7227b22c9c6ad0e9a164cac747758d5a1c6e1eb977e8ccb199429f8bbf0b3201d403b8079111e27f41c88a6514f2163c1c0857d24b51a0e81a82d52409199629f8037136a19944bc83e313f9199629f888f14ca150c01b89b505a62efc2cc8075003a01dc03c9859049a27f41c887dd14f2163c1c08e0f241119761c08bbe8a87197444785430fba4eac29e807500f2163c332465db0b261dc447854300ea01e42c787fb0cba1994530465d80ea01e42c7801b02a600dc2cc866514f626b44fa83810cb9199602180470b7216bc2978a4c8c6306dc0e490e48a8714542a185150c4214fc54a851512fe00dc4dc8075003618c42fc8a6902a2280432ec3e3028243fc1fe910a8c631bbc31846378eea5eaa318c515006e26e43de955f152e1f745478a0114fa4f5c52d46218a7e145454a8037137216642ff955f14022a5c2a18a8f0e9a5faa2d8c33b22c116664e9851513ba16ec4e2453f8f82105a29eca4f14f5146e355981e85bf0a0416f45158f7e105a244c037050209fc4c14417803e254a0a2c14524ae0cf4856401f928e145428d84170a7a197401b807500e60104022807709120e4400f831b0b620f1429f8a831326275417e8381244647041508f9e8a7f14f432e87490a7e166417e97831309166603b80750722010402289d9132e08841c091cd053e3e4229fc53d0cba4d9c47e88a507ca1d94ac389d90702507a00fc489068619741f2851b003e1b241e898052cbe0bec14386372b0e1882244c51b10120f1424486c90a7d1226404851b003e197436f85150eca01dc29e8079082e19e41e2848900e600dc18d86650b32010402287490d56472cad68fad24660cdc31846658a7a27f2244c53d13fa146c17d84890cba0bf44c346378a7a250228ac51b0a7a197436f801f008601141e785150af60d741be89470eca16c44fe8599130e1d2435582fd2b5916c629e865d003e0f941a18a19131262a43104581892248f229ec7c30a37007c4a64515808601141e9996f300912261e89804828b0cdc0a2441b876e0bfe1ef868280d30f0c161401f803e1bdc3ce98e0803f007c03482fe854f1dbc2c040698b7629e200fc2ff0d7214f401b851b003e1c6c034862f101616c452c89a9131a0eec3b286df28a20f944f640698cba146c484801f0a7a01a42d892c711d64ac49b389f880d301d4039807700f2666413e86df05fe1e3c03a807300ee01e49ed933911e64f3403484890c6e2442034d3db11d64ac49b388f310660bfc13e86b9054e08844e0401f8a3600dc00f857b00d2106c4c140698a360bfc00f857b0d721b7c0348993142e09f41dc866480d3007c2bd85150e9e4f7c490401f80d2006c00c801f101663a228dc2970a36011ca3585148a370104022851b0766233a28dc53d0e36197436f851b05fe1ae4a2887650ee227fa38dc74f0ea216c232ec0371219146e01b851b07be243228dc0370082011428d88cd1345146e1f2865d13c9) (ReplayFast.packedGroup 6 0xd2043c019010d249e3cd8799033d160649384950b01249e7d3848d1f45248612d82632031246614f829b1eb9244e14f829b1f29002614e8008921b32a41f283df1a7d1216052848491bb1cf468c80028f9b240c3e688dc92131e5cc41490585ee5a4a0a1c15f028523e607c8ca291ef1adc70642b1809e0ac2404c37310111a0e0be8682819b03a406641878226061a0ffc17b03fd23d624884e491b71d04be048d5807a4eda469c7492b65210e5e58d8c90371a8c42147398146206a2a1c5fb0a85144e39c851282e31e6ca33414782e2051a401c7a7100523360b896e691831a649e8437587ae0dd245cc10d2cd901a623f806887170b9c1c5425984b25bba456c5f53255141e28398da91571b44c9f489781c2645a449c75928e922163ac93b486bf1d641af43658eb20d921b0c75906c11d863ac876090fb075caf64879862a0f0cbc848738eb25782436c7592855216e3b38e3e868b1d341a248438d2650d2390c74d0e4120ce3ac97a0905f1df4aeb482d8ea64f52410c7492b691f363a695a48e3f1d24ac747198eca5e3a058c74d2f05007601f96a880170a0c9d24005891e002c3f080b1000a004400e42b181e20ac21ccc3bb1629083e3e5885f0642560433e8398804724ec011892b0b6e24c2011c05100ae083c1cb84c10e32181423e858d00460084b66819b0926253a38cc20f2582127649a849d127516362dd892a893b16b44954493878a4aba21bd8b527d25dca1cbc68d0d22130a107c957120e083c4954245836e0724875420f927624b42e786dd072e1e3c02b8055004e014403884cd08ea109c24e93f3209e412c80f8e832092221444486090926101422888c111fe14e410792dd29924e7c21b882f048912762668053093a447c24a96531ef1127626681c92ca63efc24a9282872f24ac49d85bb0c4e24ec1cb8051093a1d64c688a491302173c2c683251466133423a949f13760fa405e904f111618243b18e5a8b1b1274c688a1f14060d0c54c449d929624ec1cb806d004612744b48a4913921d5438f87190afa658c51b858d14691c662e989eb0e9a1d9438c471f8e9a174c3b2857713d61c66a68859b8702527224ec765127620ac47e88a5093a26044af87550e9a166c2bb87188b37257c3a6893b105623f44528765072e166c38cc7850702258a2cdc06d004615f4cb1896d12d616362829644893b24ec41588fd114a12744ef89031405127649d85cf2b861274304886d07f2208224ec82b11fa22943b2849d26522734994890313dd12760368023004e014c2c6849d0b35163641589010f9a23fc44485cf0dba01b4011802700a616342bb859b826e51fa2c6c053138e13349f9861f036206dc88b449d8aee1d343b295c131250e5e3038957072e20b44ba8a6f147e11e4419882110864dcc47e88fb114a4d4c2c6805700a606c4891849d224d1636537897500ae0154028805320463fc40d4859b0e321c7c27d8a630ada15dc5d4858d13ed210e0288053036e06cc7f8483392ea015c02a805108024a1c17783e9135d20b6416839700ae0154028883310b621b44108401250e0bbc421486d80a2014c30d904f0362449a42dc9710b5e2602419ca3b0b5e2922416c3970f8620b44b48a3b1066216cae183b3078a14dc506485b948a1d945219915148120ce4b483e713d520b63e1805700aa0144416882108020fe4ae182ef250e2f5c41588ff116220cc421c3e707d22682419c97b19b625da416c05100a6186c82791270362241a410c05700a246dc808849d2361207630b91b6903700641489728901b0ab415e880b897a12e4353480985a6096caa943638eb20d8a402c55929111fee3fd9963175215e460d47fb981a302c2be8c0e8fef2fd45f985bb17f1159e0b9814f02aa159cab947eba59612f4b92410f853e043a3eec499100617742e18c2a8e1f0064b6745958b2a12445a746b3893e2eac5ca96cd2dfd1a0e9ba858e825705ec09581fe8853038c214422582ca03a411293168ccb2f145ac85b5173918de12f82d32ddd18cebad80b505720262317c79b064a577a2c9c07f00fa19da2bdc7690da610cc32888b90945152e06986f32859150e00c86f30efa110c331954d2a32092c9b193ff029a15d2009c46b002514f622b92948a2705ec29081fe89ef1aac3b4857d29d913be3b484898afa546a1bcc6d33015034604e88f880f32f2403bc5bb175901d618394c305de4c7cb9f4073805a00c40d14069851e0344053404789b6133c6c34045851a0bc2021c6c905860b2410982368083401c8b882d522f900de1b7966a803b00fc247845700cd006600c801d063a0de4cbc401f8d1a1a6c165401d803a01a401b83b3008216f400f89e68083011c02180190eb261ec3a08535125d00de00e804100d24f6c47592d3003201a43ac8037103614f42dc89ed1bea26a200ec04100d200749ed80690a8600643ac8043008e0eccc3d87410a6a4f7200ec0190a86279450d876b003a0df403480410e9e1acc311878d0eb2010c02388f311e24f3445288d509ee18cc3c385130aee14cc507401d803a150c490401d80320114021835d079a0ecc034804109120074039401fac1a251a00ec019008a010c1ae83b300ee00dc00e824d00d201043a7862f003e01e403a89bd133e26dc3e089b50cf2227c9ed98c3136501d61eb891880e7)))) (q (q (ReplayFast.packedGroup 6 0x58345c18bad12a225544ab82fb0d7a09fc19383290e820c744e088c910be20c41cf82a505460604056821f07fa0d7409a830d089e14cc275845f145a25b40348a3a8a674664bb49250818b1f0c5e389570e821cfc39a873b0e5e100caa4837d06920d1c1c786cd119622943c187890e9215dc5da85330d8a4cdcbda8421272a1bb4062896a8d9b1f0c5e18bad147e0ca4192873f0e7651244d886f916e22ef436680d313d6639cc6296d702a607a203bc325144629141ed807694a701d416180f52a51294621f974a948b29145968325164616ec5114a4f9646290c5964a4596461f0c1e7891d147e0c9c19483250e8229144bb8b19149716b44fb4a4596522cbc59587650b7e62d447e88a514962c7c2448a4494972cbc5958b290b7e62d447f88b10bf62c6c66d8a45ab862c9251fca3f148a292c1f08a4d87b22cba525cabd07b62a92522ca3f1496291452687bf157529361ec87bf1659292e55883d91645292652483dd07b22b7a524caa107ae2a92522ca3f148a291e2dd8aa8948b0f64521c5bb163129062d78b20947f0c945538b1707ce2d1c059c7bf01662cea51ec1a332fe00d251dc413006928e61a492e6946f1e6431487790bee609251ac2830c4e1b1c3534a33a58e23cc9e694d294631aeccc64a2f84fe0ee4ade401980a20062516c4652ab128ae39787410a59059e0b3816b02da41d2514c69d0d2a130a513c09d01460bd232ec65d16511f6e0d587da93af02049a64671961a2c143388b08884b1bcc21249d593aa275a512c21904a1288e58c8b5d07b62cc2510c3d7165d287e8d484951f112876806917505aa460a50dd12d06de49aa50cd14920d60cec89e4a17810a13d250ad1e31f7e0a7491a4a13810604dc4d74a05940a31b22ebcb870bae2e52508c7710eda1dbc6a849d793ae31c2502cc6307ae31224fac1251409060e5588b3b03062e524f3c9e713ea30d471285d91c81283e32095a6941b28345078a11067612448654a1189224992507c49123e528367b58fb306763e624efc05504d6021a212c0d3283100c601897d7084a277a505c215047128260928a078e862816a2b81a2940709fcc6f4a018daa1b4c3678cbe93eb27d470a8c2093eb177cc4748019f76200414d82a11f5520064008f98933b42fc93991e7133a27d2445c0bd111527fe67184cf197927f626d84cd16d527ee5d38b51099e2d924fcc3e515c127de5d08b3907b62c824fac33d158127ce56983b5161527c603f8085063527a659483e513d127be0238d811b31011e0238d7f09aa35f24f4c9e917a927b614e8fb89233246480a829d1ebd27ae069961293d32ca41f383d90f0e36924f3c9e70ba617342e38e1c93cf279c61585c1183d279e2e585c51829275e62283e518bd27564ea89d693cb00fc01e80391f25278e4f18d9d1ad60f5c67349e393c632941f28d3a93c70f7c1ed8c9e93bf085432649dda31a459c19d907893b700cc14a4031806200cc1974803900617142e98c0293b3430419d925e93af31a41eb8c4c93ab0f7c1ed8c4293a71d6419283c92e3527468ec924d067642ba4e7c32704692736240898a8ca31d0c2968415000514ee3b4932f114a5314328853b0f01272e196818d075527263a48877114a18d43c1821f06fa0d7a4e3d0b50676477a4e2cbad1786136c5ae49c387021dac3c249c18d5e136c38049bf8daa1be24dec6c9078a325a4dcc7bf178d1e1e4dc87bf078a570c3c3952d176a2b6c5e3958b165d1e1e1e297430f7e2e0c3df83c50f86570c4dc8adb137a505439792bd0d521e1a4ded5c3176a2f0c55f86b72f991e1e5da8bc7165e08841c0876b32c61e1a4ddd5912e2526e63df971d162926de3df8b5c936b5f9447f49b3810651da4d8c6af09b650ba4d7cdfb0a6126b636b86d1296126ae089815d072a4e4c0fd49a9853a5972000c29b01ca097c16c83010002590a2cbc2830b2d269e074818684e709cc13782c2934b0434ab549a386be0c9c126486f90125a72101c425084e1d6c298414386de080c701814290bb1d942e287ac841f0edc10747ed8da221742c2d79511fd003eb5c848f10dd003612d95530fda02fc006800f0b0926861ef94e6933f117c257972c933b3f0c15091e693370f3c58740c9819208240f8499984ca60ca12cc7570a65005e026801704b11e1e3a495b90f0d265e1048207010d264e3c898549323108409980348f9304dc0178232827300c40198413125e04e23b9c371030d1b6636b885c8c6f0cb449943c78d8e0a1c1e397ef04625f8a2eac03d009a1f2431b4549837e057c1b781432cd24bda251c37129dd11e6077818688671dcc21986d90baa11e427d85490945006600c93b2931f0064763498d803255b24c5c0192fb1262600c8e4e930f0064c934985803237ba4c1c019323d260600c992292ff0064a5d497d8032615a4bdc0192bd125e600c92d492ef0064bcd4975803232e24b9c0192b5d25c600c97d292df00649a8496d80325c9a4b5c0192c9d25a600c972a834300640d0496780324e1a4b2c0192c41258e00c92a892c30064a30495f8032517a4aec0192b51256e00c926c92b30064a00495380324ffa186c0190619253600c8dcc928f00649fe494180324eba49ec019276124e600c92aa926700649b1493180324d3a497c01926d523be00c88ee925b006497d40358032) (q (ReplayFast.packedGroup 6 0x41424a8d07d1f12404c4a890ea992b4c04b994c9392aa26e40db81b31fbd31c683482b120cd31a69139103094647f226ec4112e65135e27084dd09ae36ba076c0ed01d203c47d340ed9f0203b48c140e792664b5a070cc6901ce03825fec4db09aa2ff2624cc492019039e07680e71eb503867c480e1201931a607480f101c63d8262ed527244e0dbc91a4c4da1d6072c8db4c49848a467a622d0371fda00dc8204c439ed2022cce54c39836206d48174c358c1e492a618cfed1122413a615c16902ba416a60fc61b0c1e491260dd50329fe40aa60ac16331a607ea545c61924852a0e5458a831fa1303e80290e50396461a605c631036243fa380d18921462a147d64429a312428c8188429228d1bfe237858e8cf71c0433d86fe98073e8491c909d230243fc91a80ed11212fe63568747267d2fce9ed874f278d2f9683e906103623f6a234c7332b8a65dc49744098e6a11a4c1d896b08121084a20866297b718ec3654bd980a2027c109892e97af41f483481ad21752f56147940505e527fe37b95f313fe32c25e6c0e52019117602b845d010d2d7e0148152891f242434a87bc803b41947b690c502ba123c43792e300392c368668fcb22524a340d98a84953b4334951889122512a6e7bc90f31352436254cc61b0c324a8254bc0ef01e646e2437d0cd2106419484b90c101e621ba00ec0ef20ca423c86290c702ba097c00e40639f1e03ac0314a95b0c6204a549c60f1f9d018e8b790f11f1e097c14e806307e51046a238445082214d2548d4b501b12a3e3e2888f0b1d25460458950951b06e40d8912c90df06cc43740c1b39203020b5c15d02d6418a545c1b1036e4172544c1b31fe52a1e0d881b722392a160b198d333452a0e0d98fd895030b4c16c8fd494ff183c8654a7d9366053a53dc1652ad204ba53cd08307e643c253bc5cb0b822e8253ac4610aba29ce0ba858e90f71e542d9449b893621ea538c5c50b9e36146f44a6f90022752536c5c71bd529ae3cb87990c09003e202800e94d31d641a7874294cf299c534825b241529a69148a6784ba098c9004a65a2f609748ca4a6386720cf48e74a61822e5b5a52fc98908de513a52ec1e30ad50e260ad836f006e59a41c44a5ba94200d252cd99d32ca37fa52bc32d11b529564818d3112064ca468f4a4b977e136c26a8db4948b1df42b849c1b2b262d45eb498da65a568249ac3ab075a24d439a869b307524d69c092d1131918dea0a81712bf218da3e6c6250f9912263df8b9d17422c843b88393172a0f143e18b9b148a23fc47e88bb114a2704583949f15c223845cc8935170a1224ba24935926a52fa522c935325220acbbd9367170a2d8c5578abf14774cd4a0a85430a960c2c95949c1af125d124dcd0d7226606c47fd495592aa070c0d681bf1fc1255628c81ab03523faa006c2d500191f6e3ea87db035206bc7f847d592aa1f6c3ea49559fea434c0e59138811b02340458ff492a364cc0574925a2424434830911f1ef243640b284952d1d22a628e849516950d2e1a18bc284831f0c59441858f7e2f0a062c0c50f8606141208b2906862efa120c1850f860d2c10f80771152570c12048a9818a06141a188a911fe2ea45ac890f91625682454c185018a01dcb0b95e71655225e2e28b8484832ca45928b2b2c2e1d243559584830b06143df8b2e830b26e40c286c50d921cd43e1868d32ea1aa4062960d069e1efc3a0872f17862e0c4e28bb5177a14d43a486cf082a26ea0c2c34b2e3d03161928241168a03143e18b40818b0c9459d8b1704822d1403b83270e821efc5a38185018909061928951167503163b8982711525dec57085cb154e090459b4077864e0ca41928741147e01dc4928b17018a2b841f28b470f7e2d1448788971671243e2d78b3a818b01dc1928b3b00ee0c944878b37018a2d044aa8b450f7e2d1c0c2992892ab01dc4a8c3250125243e192807716862cec1928077018a2d0451f9851168e0c9c3a08241030a62d2120d851168e24942e785c516662ce44c194fa830b23fc45895a11661031603b8325030901de51f873500ee0314cad87bf048229ac5d542418e6a28fc03b80c532b60904299d50f172909062d78240818b01dc51f87bf018a0c9c19487410d9a0f5c4878533112f17dc4bb46cd94862c8a299d5db15d910ce3378463263a5ef21cfc5ab16410e162d78b9087072c6c5918b29163e2c8459384d508650c765758aed0b5a2b8a062cb2d07ae2bda03bca4507b601dc1d9834d079a0f3c56d8bc90d762f1cb06874717061e7c47888a5178e1dac5e487470e821cbc9bc8780815b119427a407780ee29141ed8bad147e0c943a0872f144601e42d692bd13ee1a44b7c4077948a0f6c1eb8af900ee2b6cbe486c30d921f1203bc325144629141ed8bc72c1a2e0c3b58a3f07ae2be43c981a7052e09fc35e807717921f0c4e280c52fba0c741c183fd0f860a5c57c8957064e0e140564383864a288c5d68a3f09d6639c52540ad8d7a0a5c4a8895515f228fc0d380ad073e0e0a1c2c30b089e0c3409a835d2b8608d21c1c533231e40347c48383070a64b2299d769206e3ebc44b82a10fd2474c409834f334642a21cfc2fb17860e2c0698b710da633b423a88c726ae3c4c1b68ef6815b0a5c0568faf1f120db40718f9d07163d8218ec2972fba1f0c4e28bc3178e) (ReplayFast.packedGroup 6 0x180c0d3939104c214f46218d0722511fce878849110e11f36237938c8bd71d6caaf86750a6a1ef427e868d2aba191201dc6c52f6100e601d803f00723d9a2f4c75b2f7a08b429a95c5125d0fc6b6c953b19c903b661581fb10262284435861b17522814076886f05fa305467083f1143617ac3e685e881db428c3f9910681d703b407547df8a7a4a742289296880b06cc0d8904081eb361c01e881510321f7c3fa80f5080a31c47b489a9211533a683e919f231e45a4875913504c633a2202c26304be421a0adc15b20b2057c83a40678096469c8d791a91f12463c8758405092a098c0af8066934f0dbc4d34d179a2e06b40d490fe9a2f45040d990d497ff2ff45ff4d099a0e3054886833b21e5310e7ed8c4305b242ea65cd17d23024394802907306de0724a93404b809e012c89042cd8c065a0cb66401d9c1e5ccc00e812d0fea205416647c78dee345c26a8d088e03018c6fd80ed007a1c0470787c704c632e2707d0cd161a499c19d91f48f8f1f1c40c82cc8f8f1bdc30d82b11a2e431c3e391ee8e031c0491d81b3220d383623786792e82020410644dda88a1372701cd1f036e06e49454a8d951a380c82b451b983e146a53cc0eb260629e206fc6f70cde037a701c1bb036a44726ffc41500065aaca254cbd84ae094c5334cb19962420a438c54510e1037e65e9229197a037a6fdc15d02d244426f7c6f70c5219bc76c4debaaf63f2a5f2d53d2d4243ca076c0ef01d903ae07680f301d63e22057c0e117ca02bc8fa4de1a10632c48dc4ddda4ce43347a68fcb044a47d2380c7012452472c19d90a2807b00ec01e80391ec930fe61186ab10422fcc61f4063a2de46548c490830676018a6e6c6f70cde4c3c64cd18919de03ac64c8f88815b02b48c44dc9805a5fe26c0c88f01a6361268fc60f209d2f3e37b866f1a3e35fc860906d215a2f3c8324c1f8c36183c95147e18fc206a40d7912c8fc3437c0da915e8fb74c0c8c491ad1f1e43c454b87e080c31f6c6c040059856491c0028061183d36d626084611a7d36be60091b89807027426248919122300a6d5d55f0eb614ac326955d0d1a51ca056c6f7261e33bc26b80ac9123469407792932182224488e4da184de0e424d5d0131b4243c2106c4612795044e8ae912920a249f44d5928c802f44ec8bd9013234a45bc87891ad2366044c04782dd041a0dcc01e8405002d369689481b3251936860e491a48a7b114c29e4c23984630b26cec1b720a1366630d8ddc99271cac46e47cd89f61f32626c1b3035a4362619cc3324b2445c1b89212986f356c2d78d6c986730cc886836d21f530ce1b78373240d30a61b7837322e1308e61b85af18452f765d48bdd17d63d546164bcf86de061a3fbc7f7184230a46268bce98432ffc6198c20989b0f5c5f3451999261462619c5b5186530c65f28c4d183630c40d881b9224d3136626900c97eb41a4a9390d897a734c43ea451b97fe2fd45e98c050a3630b2614c5ad0b7630a26c6c60f1e95361e0ae816922191dce92c9151222e1dcc9094c01808e27fc5fe8c0117fe146c602462b8c564f626c2c9f113ae163a6c0ca8d200135fecd088150fea54f4a9790de81eb54bca9e90d8812b03d404a8a909a6334c40d481af224d019602580649afb44bc80288a3230d35ee981930f14f1354633b866f04e2613a122cfed048a445a69fc6ef098a1126260847b089134c68ad81b521b11f4e02587d298bb31748814d1f81de03c49234c1b81de306a4dcd55f0de250624aac8d71371146628c89551fea07248694c9981e6326268dc36d21c52f365e68c1a9a332ea460b8769175220846164d15a1aa06bc88248d7835206cc0da91548fe754f408587f32cf21ffc07888d7248215149224d07aa7a1fcc3fa87ff102a07ec07880e31889340e447877b2abe340a4dcc955137206dc7ef4c2b82c630aa0a4c15d029207ea681d31d0ae90436086967899f3439c82c90e921c2438c1b6833b14f533ce875952720f933be67391b899d30dbc4d24bcd81e62f3265ec25f04c632fc8eb47e1a61e1f840af91948fc3143c0258011807e1f5c3f084952d6600440334261997a491a002ccbd21460fcc0028f7081bf32fc130400587e6001488040ad81be03ac0568f8899cf29e422991b2983f307c8564ce58c5a1d0a65fc2572c1e299a65ec457247d098613091ca9803300426d8c2c9973097c8eb4c1f81e243f4085861b2cf206cc9124429983e10a2057c33b015d310e0708fdb17ca310a652c33b09451f4e027804d21f1019602680491fc90186032806101e2098487a91ed1f36405c30d957b03625cc23e3c33b13b244440d996c689a71f1c19c833b22c90dfe1bf84df09a6329419d8fb522221f4c81c4ca59f36405c87a87d3836260aa1bfc7d306fe4444a9e90390fea20540d896e286ff09841bf90f5194a405a3e9c03b07e61f4c19d8fe91ee65bcc0248de08fa70fcc01d8f6f1fc6124402480cd0fa532c6878953d0ff21f8c80996f31f1d32ae81a81b31fd132a63999690837b06f48a081c921a906f60e181bd21fd32960d895269817302c7f381b32051297652e85708f53059c3d44ca3a1b606cc8a94c9981e2462264bd14724660e5491d4c69a17606cc83049ab811e26aa12ec25d2d09056e0b2816302b6439a097cc69214102be0b4812f0ff21f8c7e580af0116))) (q (ReplayFast.packedGroup 6 0x2d41fb894c8037005c17b87bb0f2e324c00d82c12e71056e615815a80370f4400d428983d217dcbd440af8f2e0494b9b96d70bee066a050c1752ae9023637b89fb13fa13545a4401b802e1eec3dc86f707f20fd41fb83c3011a02bc00d94450142180cb8696cd088a1a446db84832e66510c41285e88143005c00d94450b1e02043dc87bb0dee0fe41fa83f7011a02bc649879703d20a243ad86c708225ccc331844d055a209435380a10bd111363638597058d0a260f481a7288a1bdc17b99a501d6143c70694432cee1f6c6bf8a4f218241941b790ac8037005c3dc87bb0dee0fe41fa83f7011a02bc17b99a501d60f0c1e683b30a1e557415e82890c060b34b8684ff2d9a002c28c801b0d2211343ad822d135e4d742c781590a36151c6bf886e8a8f2a845538ab505be2a9228dca671931113628c8bcf1b5d0a2600b86f72aba1ee43dd83f907ea0fdc04680af19261e5c0f485f705121d6c20386c70c8e1084156981d0d4d0a2615e86f72aba0bdccd283cd0a1e1e5c14493a706ce1c02225c4670c550af6230844a85131bdcaae8c9305ee669406c96810512028435382bd0a3502be1e183cd19260bdc3cb86f72e9a002c057944507f617dcbff844528861d6c3639737146d0fee3cb8073088a510c3ad86c7302502be17b974d19261bdccd287972aba151c0cf97ff0b3e113400d82ad28dd006e28782971a26006c1fd803d00ce499c05788579ea23772033c0eb00ce460a2a3cc930f2e17dc0398547055a0af43fbc4850d4d151e039844d0dee557417b99a50a37143c380408d802e1bdc1fb83f507f20f3417b99a50a1e15dc0ba8a752d46341c37f858f2e6636dc22784672d9a101c3018789034e079c005800f81d6003c046851b22ba2f7c866451b8f8e27fc16c89d8811b40045ef8fdc801f3e3c8dc808d001d005e1e880168a0744ec8dc9013114646fa214c17b28210aee0ba858f0a0626ba127d55f0de262f2023c61b14fd005e1d986f705ee0f341fc83f507ee0f0caaf955d008e0b0415d95292d7e6694214852702f604dcb05858f005e07b404284612a3e002c28c824f002e307c61044298dee0bdccd280a32ae2557c37b851903da5afcaae8577085210542928647184634644d48c3f0d562fcc60f93ed21e2151c60e44298a32002c0f6850f0f4e101c2148a9700362a746d740a385ee05d42c784670cea02540f7963f02a1011e37b955f2aba0f0c1fc83cd05ee011c293817b0ce604dc97c960b080e00a4b5f81ed01ae002c28c851b0f15011e37b955f2aba0f0c1fb83f507f20f3417b850f01462fac02387330a02147ca5a87bd089a101c06f868d0d365a4c16380eb1a0e07b464c8a9d01b6006a023c6f7079a0fe41fa83f70786028cb5f8beb1926557caae82f70a1e1e5c4d785350b1e13cc040817501d622440f68bef055a0af442b822d0fee1edc353825127f64e9c5f38519008e27fc1eb8dd48fef07b444894b501b614643fb4bef8dee13cc075955f10ae1b1cbda485783da1bdc2798427005a035c005885697d71bdcaaf955d05ee143c394875b296a1ef4346869b2d260b1c0758d0730ce036c42bc85700362a72051c3c307ee0fe41e682f71c52028c4d78beb0b1e1cd4091806d02ea52d4c33898681470bdc39984ff2d4a52d43de819f01461a34c338d07058d2fae37b83cd07f20fd41fb83c31c52324caaf955d05ee143c3cb89af0a6a1d0c2c784f308961edc0408175112238fc36397b52e6e4b8c9d3986701b202b45f3804713fe0f5c1ee8c1f17d52f9e6188c3317d62fbc2dd8be69c7f38fc3488db72b32578cb6b4e3f8b4201cc2134e2985ee1ca439694b50f7a1a3434d8699058e16846839867033d1e2e80991bf2d8244ea3c4c58116b22d545a68b5311a62d2238ac7890e2a1e2a712d6c503e1215e8d290f1232a26ac42b90829c3f1aac3a495b92a353006bdb865704321d0a205c4850816300270ece0d300538563ad99809a671d6ccc08034986f30dc6b24d0d9a1a4a32689c75b2ac929ee8e192230676426a1f9ca6707e6299c6198a7a89af1d6c2f5853509fe180a1f9c7c709ae08ec1f94d0da4ce0dbc8944d0b9a16344c26d8d329a1734346854df181b6035c9d3802b04a1343626d85b51a4d342e6898d0b0b5e343264dcc9b09b6327a4ecc9d923d137565fe8bea86e742c4a939114857f4424926837324050abe15f82ae9b6f1a44c1c4c018a0214d2315c51f0c56109a1f9c145211e0fcc87a4a7b94f64334933956724f9006e6ea86f718021f1c4f789ff0036622c6f884db1b6d29ee850922d244e0ce453d4a4b94962ea2709d23d248240ac9228fa709425c026bec035125e104a68fc16302d242b2683c1750dfe163c04284672eaa3396b6c875b046d003e8d98f8f001e46b205fc0bf05aa0b649094ce1a51a0b4c90f449ba35a3e3c8df91b3092a126a269c4d320de41d419b907697bf668498c952e809f2f7c02790b10676476a638c1752d89305683e9175231e467c1b68a7a8853491c2148d7c9143228483e45b1a0e616c48be4be39a3e038c60a8a7e97bf013c19c83372115286e0a291e0940b4284913833b238919fe35686b10cfd26a65ef8be30ece30fa450d18f067645a2438d235230606b48a1453d94f6499a027d1d321520cf49284049809e0134024901c84c330ac07580390986) (q (ReplayFast.packedGroup 6 0xd7470697330ea61b543678af0888b4d2cbc393eb033e0a1ca639459065a1cbc3a087ab142624cc998842687f7324c37b89050f7e002c2f985ff0f720ad43778797079a0fdc1e1819f07f612ec40684452aba3874333844d0cc5111628797331a260c0c6e68e0f1a162764203c1ad0366437a1fdc00b0bfe17cc1e1819f056a1efc1f8c51906050e0e48a8a2886934c5411b4303955e2ac42d78aba856b1bbc20086830bfe554417b8071010a38844c086910d4a55c442240a3858618fc08d405dad460c0c4a3401b89fe5e64c8540178dee028a005c797002e002c3dc805d0d8e044c00d82b302fe05f420142b38dfe163c233840682271d6c31385270236193200dc00b0f76017436386270f2e1bdc00b83072ea610043ad82f7334a1ee428782b50c06135cb5794471832006cafb955c80371b1c31382970f2e191c15482b30b3e038428c808d0226006a15ac4010f761ee42fb8349295a0ad21a4c6c70c4e1e5c183975308021d6c23786ff2aba01b40ba81e907f60494b9b95f905590ad62fb86c70eb6189c3dd8797080e191c21082a91a0e1214144405d80161bdc00b82f7334a1eec3dc87971c1a017429485210a4e05ec106858f2e66021415a83830692100c34185f703be11121a4c353069204ac347869f05890e0e09b83f10052128215ac6f70016383402e817b041a5ccc17b99a50aee100418382b525965e8c315808d1b4a26aa15ac00b0dee0c1c1fe840100ba05ec706820d2e660bdccd285770bee0ad4281813307061fce0bd81528a0704dcb05802901b207a215ac17b0dee3834106973305ee66942bb96a30705017600b82b500ba51143f9405d856a1bdc0058e0d05ee66943dd805d0d0655442fb81df010a1116a6182530a05017615e82b50dee002c706801705ee6694287840302fe163c042844f08ce005402e84450c0613fc4d787590721111604287b90f2e54a40f48403192611141c8486f9c3e1da43b38b8a8fb72e8c5d985af172d140e046831d19c2491a222c7592ae90ad6649800b0dee005cc6082f7334a1eec3cb83fd060e111496597530bee0ad41ae808d009e2152222c00b0dee005cc60830706220ff420082fb1c1a1eec28192d10fb65114a218a75088a07a4b8686028fb715dc50087db03d2146431547db85ee014c0ba808708ce1eac1b08d070ea71f6c35586fb119621dc452886f0e921d4c588486f8c6a05145848b1125da2c123edcb0b2d32286a2cbc0e1011a45748668bdf2371140e18383110dee383428194452886227c22280330499140eb518c930dee383417b99a50a1e1e5c28186030b3e0aa42cb82ab85560ae43534597852e038400d808d1c1d140eb5186f71c1a0bdccd285770bee1bdc1c1c383011a3432051c08d18660e0a005c7970dee028c29485270016189c36384072bea193423786770ef2046a005c017014614a4cbe852102f65b0c3cb85770fb60bdc33986ff0b1e01c404294450a061a0c1ff800b0b2e5afc02e867332fa15dc161863f10dd002e0bd96c30b1e0214a2280710ce665f43cb8577001607cc12992f9022e5964bcb946312ee068c04b82c310df087c08d876310de228e70f866490df30dc68687fd9b6237b46d884cf1b95140e281859703da37c22cbc09d01b24e9c9718a528a071e9c2cb96bf03d2140c0308c23183e2ea46178c1711a6301231fc68f0d3e0b2208dc17b023618fc09547db814605ecb6187a70aee100417b86730dfe163c0389445060e5fcc06d85970a32140c60f8c2f185a305c60288d31751165e97c811703e2518c4c340a3802e028c3ad86c70fb61ff4a2287790dd2163c20894b50102198c2cb953905891ff63ed86f7002e028caae840708ce1fceaa899190b1d1f6e37b80170146570c363875b05ee66941fe8311060e557caae97b5295a08b4683935d0e030234086cc33149d028e37b82f7002e028c08694452886163c208844501021d640168033046e128605a82c2821b028c37b82f7334a143caae82bd021a05fc0be8175094255c407587011b99128625095290f4e1f6a380c08d1539043605180170b1e119c33a87012ae2043200ac0eb011a46e47e590cd253a4a5c0b18015092a1ff2380c58f08ce19d43d586f701460bdccd28017021a54a4380868307fe0d840f987bd1a0e5cfa380c6f705ee54a4aae87a70e021f6e0f5850300c2307c558470183de5222086c51b0f79028eaaf87012d7e100437b82f7334a005c287955d057a028c2c7817f02ea0434ab8808d0b2a3f2c0748a9c821b0bec3d381eb0a061284159835d060e255450087da81471bdcaae87012d7e100417b99a50a1e119c33a80a3012a02342ca92a31f9643348ae8c1f035e03a408640a3802e0bdc37b83fd08ce1eac1b08675057a5574380840105f666943d384a1296a280405181ef0a0614643edcc1f17b91c06aaf840105f61bdc17b99a50a1e0a5caae82bd0e021054233858f02ea54a43ed809d2cea4e9c06c47db81c2006c60f8ba917462e9436797e08e0319d4a9484a1013a2a42250c0e1011a4a8c8dc8fcb219a4a748288c1f02c606e4250982a8c572ad45598aad1556234c55c4595a27646fc7c78595237117a6348948a8a8f46fc7c791b90fe646ca28dc68d31310ab64978d32803732c44a840178f2e005c3dc82f7003614a40bd858f010a0f3409b80290236) (ReplayFast.packedGroup 6 0xffc1fc84670f560d82007c00f02f60ae41c8800f2c1614a40bd81370dfe19cc031802905ee035c34192f905ca5afc3c580e1021214642a38dfb183e44a4946814324cd0b960bd92f90f2e1ee4301939b0851018e031800f2c1605ec97c81ed001e05ec15c92f900c65afc37b89050a4214a409b811925e200bcb05857707fe051e128801680c71bdc482800f0a5205ec3cb87b90dfe10a402ac08d1e9d003e15c96dd001e557c37b955d028e018c17b890500161efc2018d8526f60fbc172808d0f120154a03824e87df557c683808d24fa013c38b867115fd0b9637b81f107161c020a3c063001e0ae417b86f7120a002c0be95510d060ffc20086ff1312119c0d382e5028e076c68389b92d7e023418e8e13009e0bf456042e5aaa25114233844f0572143c37b85eb0cea52d412983f284c30bf4561424f951a26aa031c2f707f2003c15c86f7120a143c00587bf07ea0fdc1ea955f2aba0af4031948901d6557c13094071372094c533808d153a3262031c39305ee143c17283a718e2069c07587a730ce056c44882cf049e0fbc435881303f6018a130d37f3306023406d851904c10b969bf81ef03da03640ba8b5e859b36948dc4055880614649ce838b005630ccbaf804f15f5003e00787bf0f761ee437b89050016102c04682cd0c72100c6c2805505ca013c57f8b090b762c4a172cc9305721e5c9e4944d2a8a135a02ac2f72e9a5a8c0468c930f2e1bdc2bb85f700aa01ccb6482e50f56215402788e90cc6005a172c7970a4a27d4aa24055a82a57e44e5828d03221cbc3a087ab05f2284c6ff805505590b36205808d05ee1bdc482850f05ca05d437f87f7059a165c8dc8d9d25191fde17281750dfe102c37b89050a1e069c0f3859685cb003c20587bf05ee1bdc482863905ca0b3428c87899576291c55842e58f761ee437b8905001617dc17281e88c730ae417b850f02fe0ff437f858f1312103e227846700290b9664987970dee15dc2018d850716005ca228663113e23042088e1d0c720b92205c7bb05720bdc37b89050aee1004aa8868307fe23340ef94450bee0e8ea0c8253002d09861268c331549003e1fa83f900161efc1ea82f7001e5d3416681e704c21eaca7083b105260362130c7b90bee324c3dd82b90dee241400587970aee511caa2828907461a9c5ed973300cb289400b400f99260fdc1fa83f900161efc1ea87bb0f721bdc4828797001e0e9c1d2954500ca180c26b859f2895019601c83d5074e5a8c64982b90a1e1e5c37b81a70bee0644032875b0d96383411d86a70fee0234207885700cd019601c83d5074e0bd4b51815b01d6143c37b886f0a6a102c36585012d92019404680671a12310c85040658c7a54e465f8de100ca0982007c3f707ea0fe400587bf07aa1eec15c86f7120a143c3cb8577330608cc4a687ab29c20ec434986a510de5b343ad86031c1a069c0f4817514ea163cb99844f001e1e224a6d98319261eec3dc879708ce55142c783a3065a01b40ba8dff03d20ab43018483014d21be46e87ab0a6a140427f86030fee660c1d898d7052624ba3fbc3a70fed20364068360908b57e44e58a5a901b273c1ae47eb893e090c5ca47d592d60d823a9d0f1237e070489d4665a5c628941af463f94f60cf419c91c08a8f2ff45ff84cf180900361b8800c8a0705eca9944e1a10635ec28e91ac8943119cbea44858de21bbcc33400b8016162a22ad7991b91018603087d4817f022c05f444d9a2a06d40d49144888b511464a43fba61e29e21b9c6f714960b2e70f87fc85730214aad42b592da10a2093c12702550ace3cb86290ef24bc4093c34d0851028e3d5836280171bdc00586ef024e028cab882f7120a378c05a41278146002c15a86ef0f2e049c294852102f65b0cc9c82f70ce6163c2308e2109821a4434e82b30bd2601c183811b254e1cd40f6946514c10ace00586ef0146049c0bd858f1c421a74348867308c21304a22808505ee5b0c15a8797079a4be409b802f03da09449d392a6824f0bdc051800b056a143c37b8905024e6304b4887290e6a1ccc3bc867528ca26bcc9c955d257e163c69f993d02fe05d4348847f0bd20d84be480d525be069c15986650572307c160cb0917560edc59d42b98572186c6198372856729942a391b909c2339a096cbc516860edc58841278dee241417b8c930146002c15a86ef0a1e1e5c1d982b30e521cd439987790cea26bcaae83f5257e163c69f993d010201b40ac81750d221a94b5597b5045a5ecc971893301d6093c5338109024e4a9c0c681a70f7e33bc0fd88150fea04b40238ba905732d445d58b3b15da166459142b381465a44005420d8dde55e4c9e40a380161bbc37b80a3041a1cac34e891511ba19cc22a420d856a1bbc3cb957105ee241405a847f0132130c16082b932320832051c7bf001617cc2ff87b9056a1e5c159852902f6163c04282cb01460fd41fd42cb82f6083437f86f7120a0bdc1fb830710360b2c06a8029026e5d1c222812b147e3f1494688f5234911161818ed91e6a06b476042cb87060e5c08d82ca87f7100c1e6894d08510ace3df800b0be615dc1fd817f07ea0ff437f82b3041a0b0cb99821f0fb621bc33243fb801617fc402800b0dde17fc2f9844525a2324c3df82b50f2e1bdc1fd840306060bec1838519097212ec3f582a90d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c359411b8012019c290852902f6011c377811725f2046c9f59787269606741928933013a4bc4c9d84c2828f0e0c26182b50255050e44284288237019c0cf410daf0e4fac0ce8933180503b637787971b6a4a9c06a8691005a3884c9d820c81a32a9c54f8aa331422aca064c09d07065cda057d4eb11ba0492056c40722ae06a488e40a3a33e43ac0df9134814343c48d281bf227501868c081bf225d011e00486ef0bfe0184638858b01920ae4023817b022e163c97c898900ce3884a8c86a528b2068a023c0610016002463885ff0192162cb8386ef0f7a1ccc39486f72abe557415c87bf135e55442c781f102b205fc0698d810806094c27a8a670bfe07c4069955f0dde1ef433a92bf0e661ca44d780d100ce143c0d384990f4e03ac44880a107261e4c0d183d502120cc464c96d501da011c6198b228143224407587d314ce32640fd881310d60fb4619861b126e581c5a8406789fe64e2030c0090bfe002c03095eb05ee0ae4a74898103dd018ea7486ef098a11fc05b4061801217fc377806103da162c3de96030e520aea030c0090bfe1bbc005857702fa1bfc2c58ddf08020fe41ff96910f7e557c39487350e661d8c15c97752aa236d41d584671c42076c348940d0a6a0184acb821f11461f6a030c1370f9204243ed806100c6019c26d928d22ba47d4933927d22520cdc2a44067b23a2d6a031cb09175628cc5684061992e16045984017af324d2a006c15f00190026004858a802b447490c837124bd003e19298f88013002400582f7017100260048683001e1e5c37b8905002a14840bd81332f46005c3df858f00e2028403087350e621edc0318987011a1e246989135233e071c8db406387521a4c0314061814200540bd858f288a01c437f82f700125e8c00781330d061d643cb8577296a019cca580db0c56261c03040a1802a05ec2c794450dfe0024bd186f7120a1a0c00787590f2e15dc3dc80670c5602341664063abf20eac4bb98fe802f002400a97a3001e04cc0bd85270a421bdc48286830eb2143c3cb835105660af43df83c1057255742c7807100c6049c3dc8987002e5afc3f08c1f0306151c8ae4063ac721c0200bd1b9237e43c48d9854509350056004800f00160054a2280630f7e163c0bf88932abe1bdc00b406583524542031c00f00120054a2286f700161efc1e0955f002f180c27f95c50ef218a43ac84112e1a14d4b998bdb0141005603286f72aba0af448280090d06003c28787ab002e0d840bf83fd0b1e113c00a401787ea0024032800f0eb214d427f94890dee0ae4482857700c6005a032c2b905ee1bdc48280090d06003c005851f08ce4c1c2c7948900da05fc3df8065101a224c1ae8361011a1e2470a86430e6a0ca405094b5130e036c5e940a18eb21eec30180af13165b32032c00f0572119c2c7817f00c61efc00494890dee557415e89050d060cc428783f714ce02343c480ad186614f46344063a5c628941b14009801e018c099817b0a4e1bdc482850f05ee0ae437f858f1312113c00483ff06a60ff4b0080eb011a012c8fa91b9248e44a494b8fcb04be01760ae80108013018c00487bf02f6163c03882f70572262437f800f0266149c29086f7120a002c2bb805d08063614a4f80652d8665ec0f881ed296a0e2c0d187632b2e050c10f80a080cb1bdc005806300120174201817b05ee0ae44c486ff2e66003c09989050eb21e5c2bb87b90bee028c1af87f300c9028ecde811a80cf149c313811b0a55017603180090f7e05ec2c7807105ee0ae44c486ff2e66149c29086f7120a003c3ac800b0aee0174b61806701460d7c1938a25130a005a051c6f70d9605ecb6182f705722624b9985270f2e15dc10f92e3296e18b408d876301430dcc0864067ae661bdc2bb8dab02860ada02ec40100c605ec17b82b913121bfcb9986f7120a15dc3dd88cd0bee077c1d1400980c605ec2c7844f00e20bdc15c89890dfe5ccc00781330a4e148437b8905034e1d64198850f0aee0ecc1a6835907f20d444f2864b0f7e0fdc1e0805d01d65b0ccbd848503da619c3de8a3d059e0a2c3b1821d047a00246fd806703f620546f5929680cf1bdc52587fd0c36546c47288df11761f2cc1893db1cad00260758067232a43c41b9815f1f1e00248c4405d801e1d64031817b0dfe0d4417b834d0b1e01c415c89892e6604cc29086f7120a1e5c2bb87b90bee1d0c316805d028d018e0d380a30142018a0a1c75905ca192a031c6f72abe557415e800f00c62414198850f011a050c03b836102fe0ff4207858e85cb503411786910b52104c4bc40a18dee028caaf800f07ee0fd403182f7120a1d642bb8c9301421cd439987b706c626bc971858f02ea619c17886a511da005a050c7590f2e1ef405084848147003c03182b905ee1bdc48281a70662143c3cb87b90146324c046814300ee0d84aa2817f07fa163c4c4844f288a60342878014851316b459c4143a176467c5428fbe81471eec3dc800f00c61bdc48287590016324c3df83f507ee0f041448e0d014602bc0a140a397b618f405142898eb213742fb879719261d64050808d05720cc42878289161a0fea15bd2e3002d0a26649857700ca55120a1d55d0dfe38340ba8c930f761d643cb81e9028614d42638bd9280a11a20a1c1e90f761ee43cb82892a8a0adc2044063aaa2) (ReplayFast.packedGroup 6 0xdc2c999cf0cee1f3412b84f501be034c066416185fa2752066c0eb02b60334229838881bf1494046849e806f53a40d3803701a60a5465e969501d622446778c1f13c500de0ad86f7009603ac448837f0a4a058401b404b81f6669200ac049013a079400a877b30b252d4a3480d8802b1bdc1ea804903c2075c281815b03ca01440d394690f8a1e543d183c507a20f3ca748015031e1414960930b12ca25dccd398670d4a1a6425080eb05e200e410c82472bfe092c72d97b50576156c06f84e10fbe02340259390802b02740f081d703ca1bdc03981a3005e02dc00a846f2ec60204b0d867700a71df40924015a9d203ac02980d329ae0954bf884e1183e005205bd4692d2501261fc804880a71494896926b25260dbc591839f1639012637b804902f64be42818759069a13f40bd80bf071617f4247404980a6063c0c980490b0e143c96086f70be24c2c34e86990d4a1a44bcc98850a0a069cc4f93c5017e5f1417a83d50f8a396c01a898b003654b4b5b82190c8e02dc331867704ae1bdc275808d0562113c112d0bb1e523cb47df9259044a478a227c9e314462f8c3078a0c8093014c0c9818f28d254a42f897992fe200e496086f709d64c2c34e81a7313e4f1405f97c503e20f5472d8035029608642c8976314ce113c046804880a7014c3d087ea80a7014c64984fd017e1fac2c08795079e2822230c461088d014e29593c5017e014c2fd84c0817f155c2af81f080a7014c3d085b280a714ac05f80530296154c2a49763011a21ec9468f4f0e8601dc4fa40bfa8d214ac0d386f703e217f43e287950f460f141e883cf00e65c1cbf880bf08de5d8cb0d8081262251343268678817f056c07684e1281602349238c43017e147494b4049809203b48dc8d1f272114ae37b852b09fa324cb7285fb111e07c41ea87c5023a157c2c08795079e281a2c0c79b297915263cd85488a5714ac2fd846b03e2052c2c84549874a263c3a145459f0a0a748b3453d8a7a173c2e28cba8a7b33742e18cc28a4b149429e8b710b8a2d8a29ec5c30b9e2e82295c6f7334d14965d68b650bb62e520c3cbdf030e4182290caed15d616ac573451f8c0a182423e96cc89bb1bccc51974a89b3628c4b942b191423052066c03d03f620543fa8819102e1f4c9c884dd0a3e0ac426c80cd212a42e4404905e819b1fd4a9e80cd1eed137626e84448a3f056485d8f6921160a744ea44dd83f6206440a9391056213647d280cd213d128e1458c0105e10bae17592fe88a733e4229917320f22774251918c88a7056c6148cf32a4e41c4837907b08a617521c4d0e522fa41cc8c085b10711135e48684d71b520f5c6bc44d7921a33da01bd26b21a200dc89644c7a36e4fb43e344b7901e255a24fd265243a432c8f98ca5224d126e70b95071c923952242cb09141a2d42234d33b265a1062226c3cf2c1607b2222cc5d21411046346869305e1103e63982fd195d085e10b8a1e881744e48c991a3210245e48b6836d134910268db8bdf22b5101e2038bad14ee2e4a203c5d714ee225a1fdcb2106862ce21f9d97d29d103161ae80c506c10fc607180e91ebd0fbe14d829f1efd0fb6a9c8255064e0d7a11dc26d04750f563d087c4874f3e248d4970120190e8e7c79013057a54821c5c7c5079e4be41c1d60b03d10dfe9878cee817f056c0fd88130ffe1fa46218d09188a4c2405f8fca8017460c00590a086e7040cb494359aafe1bf21a8c6ab0d622b4a181c9cb329204da11dc80d04750b9e01580b4802b278c00a8b2285cb4b44a2e83ac859b03eca1442bda35a12547c742bb88de5ef433742b788de221a15ac4ff0b510ace3f0875284a3303c61c97ed2209090e22697f4842f12442468f8681e303c453d41df92d60d920c1cf7903623d820acd53d17ca44320a3c32b006904bea1484c28237085c12640f18c7e426419b908481db306c5e640af8de2036a045d65312825f72031cab1155e16b45544047a0fa3e2445491a8803b022c060400b97be450a004ca05025d001637b82f72d26011c2c586830f7e0024005800502f65e8c08d86ff00ce02bc031801c815f00140bd858f00e200242c5806705ee0ae44c4811b0a521efc37787970f72060c0a34005808e002437b8005015e03b415c82f70dde582423e9429097e3884a5a877932764bd407897fe81db0ae417b858b033e5e1c649955f01da0944078d37b051a0fdcbe540af8012162c00280af019313fcca940af8f7e002c02386830012001403186f72abe5574a44801d860602b42ca4005808e162c34187bf0012002c3cb85f30f72077c002978727d6067c17b970729ba0ae428786f719260c0c00e815902fe100c449831b04662154a0a863709a6013c39787ab0d9603c40578a830c760dfa00ec2b905ee163c4c484670f560ea4a0a881a800b011c00485f30b16077cbc3819f001653743dc86830572143c3df87970dee0fd41fb83a5078208cc0028c931c1a55143ad864d015e584c1818abf0192007460540c99972007617e8ad92b122b42002c00b008e00242f9858b03be5e1c15c819f078208cc17b97070d060fdc07594dd0f720fd40ad83a7074a143c3df86ef0f2e1bdc64995450a561b2c06486a71016067422284b70212373400e8004841b12ec173866283bf011ca4480090be6011c34187bf07e2060e25c815f893e)) (q (ReplayFast.packedGroup 6 0x1ef42ac8063009648c4a2c819e809718a437b86270cde14640258054807b324c1fc86290dee189c33787c5079e0f14b0592f9007a0452029c00907f2002c2bb85b30f7e0f3c1e282d1033e102402982190ba62962029c6290dee189c3379947007b02b46f7400b807a4b04282879900121bdc1fc83f5313e1f141ea87a307a20f3c1e2970d008e143c2c38589013e019491897af0a6a002c21380b701420274a03819b00a6164a050c02324621bdc083808713be199c17786f5011a5cdc0cd802f023a028205bd89f004648c496086f7266e0234aff80b7013a504ca03819b31ee01f401797be816f14143cc8107010e08a4050811d0ab225da050cc310aae643498840658a1e4b04282879900121bdcb6685a30d32120c2ac8557262213acc228519024e035c046807d17ae21c4a26815919d21fe43f18a9b0366019204fc009007a1bdcc4f87c5078a027a005c6f70015011eb86989f2582141437b946929e6027c05094072e0e5fc40239763301e0aec040864d289a52e2023c6f7334e024404680471c06651c5418a87030622a482440a1a8d2168cb8c99472d06146204fd89f022900f60c380090dee1f141e2819f07ea0f3c1e887a30f2a0f541f983f9016e0ecc229850f0b0e13f42c4849f092e02841598535104a00f404f877d267a323204fc66f0cee1114bdb8257090a102c30d848e807b1bdc2ac8555262214640ad94e9101603ac01e809f04364d7c3e9832f0cee042412b82b1138a113c59d85371729113e26d84df1b32288ca92907885630ac46268772814302842274497892e2eb42ef8b9481431564050449f801202dc1fc83f30dee1f141ea87a307a20f3c1e2845309fa067c1fa87950c0e149422782b30a6a209404684c7091f456c0d6928a889f113c9498bad07c22cea229c19f0f2a1bdc0488453092e123c2379763301e02040ba86770a321bac9af95ff013e193440580cc891f123c22744978b8e174c5d0448fb28e028605680a088a70244a3486f70c0e1494227846f2ec602040ba86770a32035c06d828f05da55ba227d293237e06b430d915a889b2ea45e58c0c888b164c05c440995722abc5588abd15461b443b2885d0e9a5702159c527024e1df415d411595722af45538343154902de00486f705660fcc05b8409089a1df42c484fd07f21f141ea8795022a1114275444d88d6164c27a42b38dee0acc204c88f09d50ace15983f300120fe437b87c507aa0f140cf86f70f8a1e542358409089a155c2ad855f0a3212d42559578889b1624222d33d0a3212cc25796968813162437b804b0a32157c99e42b387e600241fc846b0dee1644cd38175111e1f141e2819f0a3212cc15943f38012018a1f6c7dd0bba200c60443a593064b221cfc75707e50e2ea4283ec8713058c3d4437f8d621882175c6ad2891027e04f82ea82d7058c0b5434d8e66144a180c5f7092d0a9623d850684c317ecb0842538ece21ca112c77d12f908667988ebd035a3b520f5d0291fce06fc7fc416182c206bc0dd8eb682c33ccc0d68ebe829361c43188fe70366401208ac581033d044e2ee880314d902564d58a87151100c691c97fd230100261fa800880174b0427540098016002437b811307f200c43e286f10dde592c04a411380160fe400483d129d20252005c009001604540b085290dee044c01887c50d2e1a543db812682270fe43d187950a4e14a42c386f70292044c09386291bde35447a788f51cf1058600497e90b66002c1e794f28293155c22641158016002437b846b2e6a5a4c275806b01f617ec0f5855f022a15744a38e910a52049c07ac6970d421322018c1a30f89002e1fc80f50bf600240188149192613f428797e9034e1bdc1d9821901a6223c0f683d50f8a157c0a685350f2a0f141e883cf2a8a5adc37b831d0016271406f86b105fa188413e88c9118e20c495882a526ce124458c40df95ae2b141a18ac2801703ac005816101bd08662fd84c10aba07aa07ac3f9001200c40a497e9034e023407a81878f7e1faa07ac0eb09fa143c37b83d50f8a149429a83d1079e03d420490ca81eb03ac00585550ab203d450795ff06fe30cc0c38bf481eb056c67480f503f5068e3bd984a8293161c37b837309ea03ec04a403187f200c2095c10309e500c600497e9006207b40a5999f2ec6024460f8594819b119cb7a4031819a0024bf481a70bfa17ec2d986f700960f542ac85550aae153c3ca87a3078a0f441e7808d00621d0c0018e7711523a52018c08d0dee012c29c812b08de00c4c07412b81d604acc298a0b124a138406f814906de499a095d40b266e119ca47944c81bf08948cf40cd801202560f4855903dd01260be859100e202144c040379752210c705401581ca030c3f883008013069c37b804903ca078404e801509fa161c01b87970ef66164a5a955f0f7a627c04a8d032d2e012c06c868d0d361a54223807d0b2600cc0398253281a0e94442823702560b1c0044037802a161c2c484fd0a1e01240f081d703ca01440d386f707aa1f143ca87a3078a0f441e794e925f2324c29a8037031e4b04985801b12ee012c3528699019a19042518c0100130234619800904c22b7a066c647112257fc04682f1186611144ea82fd15bd00de2c492f9192653a437b87c50f2a161c287809d03c2075c0f281a7034600bc092877d0ab6) (q (ReplayFast.packedGroup 6 0x467a2f5c621053e17aa310cfc90c363e2a301c5d70c062a2c30b91828c07244c30e83ee8bd72a2c8c24591953246e430b91bc8a9f0f9c5fb452b8c32153a242c52b090a16442eec507234114ae2df8a110a5623fc47e88b1114a19ec5df8a551651175e2eb8fa90542471a2ebc29f05363e5a2eac6cf137503be2ea80ef01c640b22ead18501ca403a2a7c1b3036e3fba2a2c59118f21fec2a7814907d2141c2a245c78c16183c8d0454f8a9e15fc2bc8ccc8a9f331c2be8cc48a5726b43d94453ac264abc3e24383936663d450b839085e727c4aac4277a32e1864938418f831e16c413b84530f860bcc1c144e7957a0f8c5974453831e24e413b84af12ba13642d887c308a60e0a26cd415061e527c39796270805114e55f84a10b762aa45ac8b4d07d215f41424383978a2f245c88abb0afa5c5414242778706063c49c84532e9e148c2d88609095a13a427386e50f86136413b84a08a470a3443242778e0e2afc36f89390b3e16fc27f81970f321a9caf7837d04ee046c2988c7d0cc61d1450887ad11fa22942dd8b5929662d3226cc7c309d2139c27f8939032e16c45e28bc917222aec2be95ef04ee2cb429881590eb22c4a1c1c7c32ded063e0c787c305e60fca1a2c46508be104a179d6fb2d690a16944861b2341092e12582f2823709a408d42738772037a0c7c273031e1f0c14283f2852b0ee41dd8afc850b12ac2dd8b3107722b1a097c42705b601fc097418f8e2209cc27f87c30f32063c29596cd2d7e53ec34886a50d320a5438584d908060bc4b97899f06fa08f4232940d28a614bc3948129289e0e0c3ac82850b76017c5638b5916a62bfc19083448707153c2eb429589fe063c29594fb2d9a120c2c0869104e60a543ad94530a621194276807d070627344c8877f045e61a21c1c7c90e16191a14ac4ff29f65b34241973d090258c4a29852f0eb20e0a0c7c2730f861e640c084530b3e0a5437385230c12064c0c781c5051600d42e384a107e616ec06f8b3116a6288c46243f3968a0fcc5e2454f97662f146f98bba8a4713fc3cc98e709ce5ffca3d81170e0e62ba229c4ff2f321684385848308fa1604b9084652c62080c3ad953f0a9e4be214ac4ff0f32167c291875928a614c4232813508a618240c984030e161c1c0e288af052a191c019963088a713a422984028a47167c27f87990a4618242c081932e424be4232820313b60712291c4ff31ce139cbff840325ce51ea142c5bb050a34041dd8c6a850b0edc1dc8c5084e70c54142827286b71d94ac18782850b1b0c3cc86990902552c2f499932e7601ec43a954128a614bc394875906b604da139c5d509fe1b0c18a85130c121e64b668193031e100c291827309565b340c087990d020a142dd8b5d16622b8cb7e8b18850b0c5420187c3050a17aa291cc190b8e00d2142c7990d021f0c660837d2d9a060427f86c3062a144c2df828528a614c451c85230ec61eb447e88a50bba1c54a0f857d1c4d17766d38cf52dfa35da142c37d0e8a1d6409682850bb917ae03c8dda8bbb33043b2949d0f590a162be8b9084e707141429517119e09cc45796e08a271e642d084af0d32144a2eac3150d8613fc3cc98e70dca14acbff98af022e14bc298875b0ba9175e7338e371cbe39946fb857d11a51756ad196310e25171e3ad842128a506363d28191031a4abc36087570c020794b8e95f9006a24bc9cc8531072e26cc97c45b1832a24e22d4d2af0d8213ac348868d073e588cb14459ba34618649474597853a45922cac609022e0b6cb86819b2c6202741cb45919c6a37f42be85791c2113262d385a308fa1822263c6b92d7509dea0b930d04ee221413498ef0efd12be26484c6894712bc2514581810656aa2a7c22f1321152613694b6895712ac30c861b24f114ae27f851f0b45144eb9d85e88a0f186482181b12231138608b98ae898f131c40e91ba89bf1e649c444c98c16183c30691b4898f186430d929e896b1d3c66444af8c16183c8cd44aba336185c8cc44a3a33a186493f4127824e366a20dcbab16a22c2459d8bad15da1ae420d44a180f22d7224fcbbf161e2b545e1848f83d62d020e2c703038912166208bfb17e2583460942b185622f1a1a5c34b177d114e1c6808686972d041a58b28889f2bfc2d68b06888b2d64205c5ad17390fee1fd8b9c881339546cb83431ac90fcea828bc8824f049c72e43d593fa2d5a197cbad05a32c8c1a18b3a85770aec16982d91fed0aee7fd82d5227d0ace540909305aa3f62158cb83168e583459742298b562e6a10dc003092a123473b4219843238042d68dba843316ac2db8dc683d7174c1f0959d2586537a0e2c7070d4d06f635d871a830f1b94264418382f6119c293859082c311acb97415b800611447a341598eca1d342cd977a824f0d0c6b4409f8d3a25949a140578ba6027a028c05100ae1302084cdf51651041e6c88cd71bea357a075c545230102de96189a0814300acc63409f8b8a3092032c6dd0d7a09fcace94cd27521c74a04400987ee002202ac1c52015014e0de81ea80972ea45e58db8808f2dc45b68b3306862c6a01ecfe105aa438a005c1611dae3ac40e38eca8013002c00184150d3a1cf4347872b00121bdc1fc803d27365c443e29651079e0f149188535008d00f600483f900161cc434a869f00a61624649803d111e) (ReplayFast.packedGroup 6 0xabe10c82778afe097e2be8b72808705ccae1879504de097c02197550469097e157975a81df18643e195c301de0b0c2a7816b8ac22b5a077c61901de100c0b987c3020258ac387852f2eb630446de85211102105c6de88811822148430c816b0a5609da0b5c1a7182236f4290888105660aec2959957067a4792039c02f0c0a069c30084990966135c25484b1080607a40b58073031a545416181fb04be3e048b082a122fd097e1f785971f0507ee56b857d159906368c2919b04be4682039c619005e135c30084a90962181420184b303d205ac1c18073245d05aeae1879504de05ac02195e5046a5c74c904043ab8636f4021416b812e040415792e881871814ae198c1031a648411a4073805e1804259861901de181426b81e90932069c3e180730cee05ac0fd88130fd20e0c13b80c3207d0e0e01786010966181426b81e90f86186403982190b7e570c1c182c30bae158656a8adb32ba2b4a1c1c1e908061f0c1c145458cfa657434b40738c0212cc24c8605034e1f0cae198c108a60634a8a80732c62151200ac25f0c2e403400a916884bf403c8b5801585b2097c14d801487ab186c0b5861903f60f54826415d82d2057488740c385b2030a2a2c54513aa153e2eb91dd13da48ba2a2cfc120865c04942452b85b20b4c810438382025c1c6de83828a2b01dc1b040c18c361864826915924c6038c047816901810aae15594e88a2744e40df90ee8a0f1904321861b0c2e403c16a917689e31c44b0c44e783c6181226bc02f0fd512b69248619230d0be67b18f7b05f2038caab979e893f186c30c91f0890b3e3430c8fcc87ab0b6454a42f99f623f041b78f7a831f3e2ca90900e805f00bc31c83351272063c17c84af0b7e0a141a582b114462634350435793e62cf219ac6872d990be633a84eb1366169c2d2987f0966158415ec519022909ee5a28b13076a2b62106cb411782046e1dc8ad481a302341ea402f81a2065c0cc8639005e570c10683fd2e3a57e497395e5006a142c9b6811b09565ebc3018acb0b6e2b1a08dc5b1032e0664afc80352f321824b8e92e70a164db449895c3095a616c20940d1805e18e4ae1820d031e034425784ab07fa0a1408d97672f5e09ec2fa81e505f2584c06f84d70bd615f442c427b890a0454158813d87ce0f8458b411b895e16fc25595c32bca19f434b86a111fa229408d97af0c05046e5668ad709de2b4a068c02f0c72570c106818f0f3219d4be780d12f32128c47685a12c620ff439687410e660ba495e868d070604f41588a2332ea037c97582bd186a0a7c54940d1af9e570cb46974f01a25d9c275834b07fa17d4b0981150476141c0a482770b2a0a7c7c240d1ae9e5a342ce97cf25ce4db4ae195e506fa0ff431885bf0996570c24f835101a2584c95e874500be046c13d8adb178e19f458a8721176909ee1f0950b157103462a2827b0bba034213dd6710a56210208dc2770c7619f2017c6392b8608340c7997d0d9254b46de872d0e5e0ff428994c70b3e017c0178285023617d40f282f904f65304bc082ee85f31bd45e1427b87be2ba45738af515ba2bcc5728aef066a4d0208dc6091c4619c2017c20d0c720ff4364997d0e5a144c6de95c3031e00bc2fa954f008655540418390805f083431c83fd0d9265f439685132e9e1cbca63805f2d1a167c394952d0302063c3cc86090c96388c25698af0d4e19c4017827b06960ac408a811b2bee1b44278850702924bac28a8ade85d3171c2cd423b9492139a106c18f0c72570c11d84af0b3e100c17485b10332065cafc8609006a12bc17c94150de61cd4315820d14a10be61c984e705090ba60c7863904760ba4201835705f60a1425785bf2b860be42a785f506961b2c37acb71176a2e4c27b8bc68a9f16fc2a786cb29f22e0a365c6d10d4223fc51188b118ed19f65a38adb076a2c5217cc285095e570c95784850d1a1a4c0f285f505f24c241a5867d05f612bc2df8a23008e33b436988c725621a845978bb5178e3d5458a4357ab8627c41ab85908d2f1c945a0467d80ee0d7a333c6170c323e222cacac715a62b6cc7d8ad6890b1674ae192af0eae4db42ca945285d308ec25785bf0c72570c0c0818f32fa54b43978403298e0bec18382e90bea199c02388ab09aa1212174c671050908ee0c78675080608ec17482f309d617d406992d708be5562174c23b0c72063ccbe872d05d213aa242c66700be0ac435088ff11621bf433e86ab09e22c9211dc6390806063c33a8485047606640cb95f9006a142c1a295588477570c17d84cb2ffe1a5c33b823b06ba127c1a881150562174c36889b50d411acec9486a10ba62ab2350d8b532522e3a242c6392b86100cbae810505f6063c33a84cb32fa54b46de83070e521cb439797470b42531c32592f30cb64dbc02f8a4909091a5eae187572c62514a24fc49f156d139e570994109cd1a0656283db158519065458641230519ee3b78771163d18c62fa84ea8a9f153c3184677936654ca1cccbc907322b6a33ac47d09d519c602f967107ba0f8457c466780be2ca45e196fd15e5192e25886088c872874545861924360b5482646418c2e461231fc5bb16ad18f65878bc1076e2d0231dd96132b118e60c787c48c6f01fcbfd46319652528c61e454f96520f6c2a7462d8c324492315c66f0b210a1614286170c32)))) (q (q (ReplayFast.packedGroup 6 0xaa63578378842f1cc410b425d84ba0aa2179c6f100890aa615487c305e50aa62c582f905522ea45d58bad06361fac6ef8b6516a21b74263431b97520aec19742f997521fac0ca832e85e7162c5d485770f8a2eb417983c500e50bce5d395c3174604bccae85bf0eb90b761e287a485774b44ca4806282871e6c0a140b787be02dc46c42b58e6a55d2124c2492add0abe1e5997c8557271c92a42a981da377c203421d9c4a07ba072c2910656087204dd529016a026c15a400d81ca003212fc2d905ba47fa12ec00502d71f045d3409782d6025c8d1422b827644cc0e690d2842f1cac39f873d0ca1038e041807b09e5028e07180a283f74e04cc441bf86720db412e4037806e44dc8d081bf21d907964498dc90fa9078e313875b0249070651a82832c4906a613195b6831f19b43358086805f00bc8d0802f226e070c807410f9172538c087418d8d221a64389416b812e144a0aec15d035a661a0aed155036e3ffa04bc09711ae43740dd90d6827707040e390e881c7038c0d681a9222d038e8a881b321b1025e0d681a9223500dea4c8ca2805f00bc8a981ab208500be0d681b71ff90006000873f0e561cf439b87310ca21a3c95e97048003000401780970276101c3ae80e30b6200da09dc001012e00bc09d815d0f0e2ea43e195c3025d05765d487870eca2f2c3e195c3127206640cb97990eba00d463d8e071c0a0cacc5a87491a9e542c43683811a3904ee5d487c32b8600dc3ae8bad025f2e1c5d18ba716a21fb45ca4097812e00040978bab127214ca097c097005e1fac0cc81972f3257e401a406380c62eaa085d045223606c48d140ed81da2eb2077c96f06c103b65c385e116c9038e5d48e0b089a2f2c2f28df8805f0004017809701221e1c5d487c32b8616fc95786a9174e2e8c061c7490da262d4a8588ff06fa22c4993840280870c1c06a402f8fd60004017893900e500be04b802f0b621faa017c02f012e16fc02198ad0c0a16743e280012e0a13645d58bad170e2b445588b2316a22afc11d878d0ede050436f94cf04fa23fc750848b1ee90306384840280871facb82859d00861d6401780010a62514c09a80c31282108c232841d0182064c4bc896b04560ff41af40c18b3a1d64298945301860c1c2cf8609025e1bac06040c385860d4c20140438fd6010c017800101860c1c20d40c38b3e1e64161851b01860a0c51a82c906ce1042061c2c3043e0004201837d16762eac5d68b0915da0f7c70d402f8fd600bcbd740c1975a2c8c57694ab174900be0179463012f0004039c32f175100be01797ae80c72c241dd8ad0805f00bc021c5b10c120a1c26f87c4805f55c400087c5275a106a00ec579171d000600e8001095e128c26b87c32b8600bc04b840700e66304957804309d60304348852f2eba5564179845f2a9a5e8c03187e1237d025e25787c32b8616a4203807384320abc0618229333616ac28b8b96803b000426b802f003a12bc3e195c3012e101c039867704320abc94c90cf0a3a030e5be8b7932ba2e0a039c4a3080e025c25787c32b866304957852f145603043488693022e01ca060c485095a0a7c0fd816a812f12bc3e195c308ca010c216407389d6556417983a908be4b5c069993080871194ae192af09d613d416d96ab0d1a55da00ec0012a2a12ba00ac25f16fd000626b87c32b861e5401785bf0c0a1804000804309560ff4142801d03ca079c25e84b905561e94222809700e6185c2be80152269025e30d861922b2449493189a70c4100760218001050a0ff40178601093218140d385bf09ae1f0cae1801d03d21e9404b92af072e0b6cb01852e812f12ac06082af00e50076017860503c6000402183fd0c0212640d384d72b86025c06182db01c2007407183a6818712ac24c83972ece4abc09d80c3055e46d47c58491031d025e000809701fe02d200ec61b0c32361c00e904c81c7085c30b818e8187186c30c904d224a498c86480e302160ce4b6a4043800204140178601096612c425484990c0a069c2df84d70f86570c3ca80c3008607a4076818d02ba0abc077418d8f860ff4154415d87fa18643d295c32eba1f0c0ae818d059e0aa410c8e91018a0aec8a6903f07e2023c1c499ca857715141ab42a9945a14bc515835f2c1506363e182f282bb0c1ccbe98c10a42017c15883df2521010e017860503c6135c3ca95c30f8600bc3028601000212c4bae84b30932069c0768043145a0e8a077d00f1f165c0451691aa808718641fe804281db041431940c384da0aa4cd493090636084cbb6404382ba0be4074815d20aa007600e82f8800300bc26b8043000100561ca8b36800319042558605034e16fc3e195c30002139c0f387a501da0a14b01801500e6185c157900d08a60b6418e40158c361864826915921920b6404781633395000632084ab0c0218142df87c32b8600040f284bb01a61e94142801500e6185c89a90eb235e0e542a08b3680e744dc1ca8b43167a2d1ccae8b40802b186c30c9159224a0e5423c89f9168d000630281e9050a100c07686410956180424c8605034e1f0cae1800104de22bc06183d5055e403c16c85910a42654426e4001802a186c30c83d5093e413497383310001010e0178601096612c425484990c0a069c2df84d72b86100c039960309ce010c077818d055e14bc9b6840d2c61) (ReplayFast.packedGroup 6 0x24221a6c003069907fe00181fe8c4f000c4bf460980065cda301c0032e491806001981a85db000c17645eb80065d4a2f0c003110902660018098824b000c092435580060d521a3c003068d158e00185628bbb000ca6d45d7800655ca2e3c003262116a600192fc8b4b000c982457f80061a9a287c0030e850da63b38368842f085c5bf44f98eb208bc3f344e584b64c9224cc6ad0d722d5a24ad9691739123658c834316b10f6e1ed89f888a31d943b88b2a8843108411a43a1805a00cc24088ee858f0f044494295836e442a138c6bb0d722b1a12bc295158a0edc560424babf21262115c3e71939086e5f483e517a1085e58e8343166907f65a183db1655062e19c90bc8277025c09d822b11ae435a0aec1bb0455015602a815d038e06ec0e78ff482bb01540ae91390386404202ac18b03fa015489941fd835e06e47fd418b82ba468a0beca4d168d057e36886dd16d5009e016802682b76374419413b835e04ea09cc3230741012e041804a8223173427c40ff8dda092a02ec17f151d01663d389e8804f009c09c404b810a297a008c3c32f91000e00181110022012c001817d27c21a7439e85a88097016402587ef0005016600181110006004434e873d0fd65be42d086830bde1f12025c011000666dc34e873d0e9604442d4401385a22ea2008c737042e000c0889704800700442bf806b0042000c05a8e79092a24aa008c5a50096143c649801101fe3b6402c86730006057c73c849512522d443078f59002624542ac8f0702b63ab40fe805c82bf5874bad939b2ca21faa07fc18b002316940258c9300223b642d299b904e2000c768848d33821a7c34780ff1d860b1c5634011800600447a7848d09c90046cdc82570c4e18a423796a7192605eccdb89df00b2143c00180ff02be186c6c68ef91e2a39dc48a804d02d21144008415f84362d4207fd9b70c52189c337869d2c3a03fc05c965102bd012e2d2858b28d25244cdc8ed900963d3cbb59693258216c63e185b28097000c246861b009516962d28737042e3b642d880908b4b062c39b82172c5e012c10d9705336e169207fd39b0d2a1cf4c43952901fe66dc43a41a1820a11ac0d044518006114422b8f408b6318647ab45a9adf21faa2d2d6510171167e64d8ca08b3b162c000459b833e548c98a4597a59614622cac91913a915fe038806f0f5d0d8ea5783628af301c403584ec8ac31b9ca0c455b896613aa2a3ca6b0a8d15462a8948716510ad63ac82b489c31a6c351869309c1154659495dd17ed152e28d82c30bd24cc411b45478c0a4d9430440619a2e0184872454589664fd22a0c0a50b3e0672254c4a9038914ae8c6837122e514a68238a8723490e46041808507210f762a383dd13fd148632e8be0882f1d5c20b99948a3b002400245178886291224cc845032200d2222c4990889144e27e9697131215ba26bc52902850afe26b82bf22260dc490644e78e5e13f4704931285c31b7c17044dd9f8248dc14e91e489b3185c30d919089af0afc1b7836d21ed133627e853484cf09a4133409f813e64941d2445b8eca1dc422d449985a61262006d24d001a48aa23cd20d24560b5481d43ebaa1211e41f544c785ce50e225ed5eb108a0eb421e9530897700d44a9994c89731ca4396856e88b71db46b844598eb60b6a20bcc9326210e262ad855082cf059c22c92a082cf116c25c41658712059c0b2433b809e0aac308833b082d05968c8816502d241fa25cc457253512c6a9c931f2665116622c9296895b2ea469a8cfd06863412251cd1b21cd12469289115245a124481e449f94c6422419b90a4801b40ec889800d2419126616c901a889b59442264491801a483a245c4fd1c126122242c45b0fb111e630986112331119622f84f2867742cc19d91dc88a752444c4444d850e1b2428d85e90d4d11168fd9026885b05dca08441b9b8a13346f34417b1da494a206c45f2e690fc62be89c287df065419a43eba4f618748ce43d58e9a270a1d3c78f0dbe09f49ac43a3832a61fa1c1c43f2f850de64f8888686d738cc1c08d5686d31b4cc1f43678dda0bd21abc31317d90d061be940e851709fc1408c4a84970a2c125432f92f223ba18fc7470f0105ae3b298268253060405d813f03e5032617d9836811303243df80c90f82032418f8b8702d62cec5d48bab0e8e0c045ca84fb0f220244c268ba52bb21cd45918ba7298e2b44094949f15da5fac0448369106d05ae3df816b175661345d286cf0d5a2c8c19187930bfe2ea404887470a76232cc1b86f905f6132cc52806715da2e5427d8088863f03243e080c90f7e0c7c5c38ba717561ab45d28b650da6238c99788cb13f61be218fc0c90f7e2eac064955f0bee14ca17cc87f306d0976470887f06fd04a606495d90d5a2ea43a3878d04ba018c3cf88f311e222ec42488a505f204a46978d210d9e60c4c14836b0a750be645888bb1ace318cc18837f047a152c64f412997520c7c1c08341025231f215dc3010fd504bea2c8961110903b643f86f8819303b43e180c881db03245d68073065e31d40978ba8819303b40398d89019103b65ca950f175503265d5853317562c2417c807305764b4456886bb0ea22eb45c3876f01da17d4064809081db03b44118b64867b1d5ca29431d8906120418e432f832a0b7218ec3eb00690c6e0ca95eb12f5)) (q (ReplayFast.packedGroup 6 0x153a063c5ff309a1bbc44787c104c60ab41718425018e285a171c5ff111e613415680d30f820b7e20089b304390ab6069937d314a112420080830439098ec2c8733309a0aec13186b10d0e0bf41568b3f05c60be46d385af3272364a156c68704c6613444782ad05be38cc1bc8d5685bf0bf41dc839f1c5a0b7c6aa42ad84c61a1c17e888f000a17fcc2687c1055a0e5c1dc839f080a0b7c9d58e4a880b2cac1cfc3b905fa1b545fc4397978a2cb41bcc687309a17fc15e8bba855b0bf414b85c10b5e0de41eb928f247215f420092df1cc608fc15643799aee15f492483792549098e131868686830f34a56946b281e0e3495d4263b0b26134131834106e635ca1a0cb2b111e616439a837318ce355c1a0839711c90d06976874d19fe0f341a04397916226c46a443418afa13bc38a83411ad90dce39985af32722c82171cd410b5e64e469c4263b0b21d8cc2682bb04c60b8c59f88e1265e22ec46588e51362360c356831f0c2e03b2171c2630bfe0af4c268bbb05bb16ec5aa412986460f5c14088b7117a217c3e78853116a0b8c094837a857b0c8c1eb82810daa4ee4470823f0302547445e813f0f9e5ddc0f942ada2e6485c309921484c7223c00285ff309a0aec5dc8ad716862f1411f877507ae2c441e6838b242e182c90a401db2c60072122c6d308ea133c25242238bce1b7405e86b882c302f4370949b09ca0b8a056cc4f077233fa053c56d097213f4c7e943e81333124202824480d31bcc999405ba95e10a42b7403788be5552011c2630df5002604c8068800f1f0c3ab800928f2001c01187bf0c0e0b741fc94af0792045428c80370966185c0514009800e1efc16e8009177e54b44cd8bc3174e2adc2478ad4800f008c3df86070eae4af4360805b0aaa161c05680a706e6001a056c757257a1b041cf8222814f1d5c95e86c100b6570c01187bf0c0e161c2c482d10f2a171c2ab855909ea1a4c34882dd055a058405380ad09fa14d4152896b0c750ab61e495c30eae4af436085870b120b4427a82bd05590b469af94d70c6e277a15ec757257a1b04ae180ad8cde1d5c3ca844b022a01dc05691a4855b162427e87570f2a14d4152863b12d60c9c03b811500d261d4051866f0c364692003c757257a1a3434884c30b12001a02dc757257a1b04348868d2b86008c3df860705ba13f4a1f947905b652bc28b82ad09860af407b805a857b570c337859107910ab625989b327c20af20d5d181205206ac8a04223ac520e5a0a1c1430445008e27e87570f2a4b24b5f85a70bde120c01182d1082e13344d796ab0a6e0cb419582ac8a6f13f4b5f85ef05a24db419a8009086b1f0c1a542d1a5925afc2f7833507f252bc1e282d1022a011c3e184eb0869008e2bc8022886b0d2c26a80a287931efc5d6801305a202241e486870f7e14dc21a87c3174e2eb4591936711fe22ec5d488e12bf261d45d2443596ca1cf43df8bad07921a1c591936711fe22c45a89355137a2b421e4c2d101121efc5d685371276150c5d2876d0d3a2e9c39b8b65079225d45ca994511fe22c44fd95c3086a2e8a39bc2d101121efc5d68537127628ec009469d8a6e1b0495780908a871cf4168893b0112150c5b287bf175a1cdc2928ba9316a1a7447f473785a2022429b85f10eba024229bc3c507931efc03942d187921efc5d48bad05a22ac40488b950e6e125c29b8ba9175a1d943ab893b12be1f0c9c08ba7138223fc47e93cd114a570cadf8ba28a6f2eb41d985370e7d1cde3df8ab1033e125c5d68ba9078a570c5a887c317462e9c368858531691cc61f38b228e031c042af948887930244a9687bf15a22ac4048873711da11f45b2875d17522eb42f3978511f6217c1e487308e7f0f1459d43c981221cdc3ae83c900e51cde39b873d8f862e9a39bc5bf1562024427f875717522b443df8bad0eca62d447f88fd11f64f34452885f2b7e2e8cae183cf0e630f1458498b116751cae2f780048e4b022455844f580d601c427a802283830b0c28d85e9038111b623689de87db04740ea946c81bf037c56d411382260fb2390c61d24d11c7630a861324c503b636a80ed11c11c5e0db82d933991c4e72c857d177d1c3e0a083768e03175c9e142f985f2238237ad381282a0c1c513999085471aec33b883505451b9e7c68f7d035a3f0a365c5fd01111ae62528889328510d63558c3a85e708f417d82f287c3174c1f083b7086a083c47588fb25891a9e9cf8bb68d4353dc994469f86862bea34ec2a916a11a5e5dc8b272c1a2dea34ac68f16291a2e311868a8d1f0e045974687aba22be45708adf06862bd220dc41b09b613546d64683975a16b45d046778d761e7a338c67b17261da45e3427b87722bda12bc25704f519b604b943d00a919ae427837682bb04ec57c8a21168d04ee1ed8b1707be2b7a04bc09702ba04ea2d4c6c30b5108ae499875f0069086e10d83e904551946b01836086ef1dac1bb448d891a2cc20b9c173272e0eaa325c4fd30910e86bff83a08c870fa444544a98de60112001c0030951151e001854689c3000c27042b580060ad21c4c0030711135e00184d6885b000c216463b800650420a1c003028504be001812e8c73000c5344633800664920e2c0030389137e00184de8c63000cc574429800610a2315c00317a9159e001856682e3000c0b846298006) (q (ReplayFast.packedGroup 6 0x468a10ec21d2322463c308919285f34ddc285839705f20d6223dc5cb25da53dc9cf445f823a00d222cd60d3059032e22180ca822b04543c4444b860e01d4ab881c0816f0ed405b411588962af408a868707a62a8c55c8aa50162116208ac45f0896045222fc45f153e0f2e1e5828d060e4b3cab8807488bf0f4c5518c7515722accac58aa488b31f0c55b43d388b22a7c1e986c908962af43e18ab71572045463a949f050e2acc11d94d888b3112c55e87c3156e2ae43588765022a527c343823b05fa11a2225c7bf0f1104262c584ae8043008408441078042041a02ec02100b911260108a3a8457008411543a180420e82125c021049503be01080ee834300840d0443d8042167204fc021013d10a601084ba865f008419744178042265a097c021025d063e010818e83cb00840f2400180420002202c0210fa9077e01081de874b00846be40e78042039a1cfc02113990e5e010850c86fb00844c2437980420e921bac0210c4d0dce010896e86b300844b443418042259a186c02112c50bfe010896085f300844ae42e380424e5216fc02112b50b360108958857f00844a942ad80420c32151c02112810a2e010893c8503008449c427d804224ca13dc021126100d60108034810f0084043426b8c32185c80642638cce1882130c261185214aa130c4a321d1087638e872124c90846108928f0c3a4a2a108c6132705082e5208b2c837b272446541878efe17820a3c1b52015030e368835880e3172cc9486a680df26d4b0b406d800e147a012d8b50eca1a82010c147129e00843df84b6804300844838025032a1272035c6ab018500960a3894f12960f143c3806d00d601bc03899490f864e044888943123a02c434340218042250c0a387c3129d00860d3806d00d6082c0a3894f0042242c358878712960f1449d85d30186570c49f4021878a008414394630d9231d401241478b1a24ea094c6bb05fe1a1a08dcc7d28f214bc22c856a82134b240cc819708fa17b43cc86e50d7e15fc0b88739052210f411582cd030d041e0918147033503d63b295c12c2d032ea6b846f26be09ac3be86eb3076041c6468175010e03d426097a5019620ba07ac107191a05d4a6b97630efa1bacc1d846f26be09ac04384e900325354abc80f50eb611ec23f87010a1e175c02e803506560982083d4d709fa5d8c27e85090e5a535c9af877d0dd660ec1008107097e665c3488933042219342d89810820f535c38589b281a70e2c15f40c79e0a5eb2028c7bf00a101763ac896b0a1d014644780890bfe613444787c10576031c06982ad00a20b7c5a08bbf0c7a2c3c343838106ea2eda028c0d30f82031c15d805107660fe41e68107165217fc3e08bbf0e8e1e34447984d055a61643b1805d167e31bc65386250db61aec13e8677047e23cc45d88c30caa11cc217993c80bb0a2c34385991bae08fc1eb86db00b9041e2ff83f90766223cc2680d3055a031cc2c87630f820aec6788da32ec235d473082810db608fc02ecdf51132218c09f88392eee07c2028c5ff111e613406982ad018e1f0415d838b00a2017467897611aea398411f820d24190176028984d0bfe223c06982ad07161f0406398590ec61ccc39a82bb00ba041c59f8d8f194e08fc10e820d2421041e08d81070212332a08dcceb19220f5c1dc926f0c1a49ca084c32305162efc3a3878d020e312c13d86bb0cee1f444788181294e654c27d8cd6820f0f5c11f811b241901765df87470f1a1bbc69e8ca11aa635bc632828b0db615f431286bb077219dc47988f11176230c45284730f0a1314c9e837d085e4afc1af8655043e3514a7482a305a63eda028d84d0bfe223c06982ad07161f04c2c873506820144c2685ff0f8219bc44780d3055a031c15d8cf12ec235d4cb38e6080a30aec2ff87c1111e61340638bbf01a60ab4c2c8735068204a41c581bd309a17fc44780d3055a0e2cbcb87c130b21cd4028858b05720bdc6da80cf00ba0d8409981350a4e24cc4c48d7c80bb1bbc1fe805d1c4255c42f440d38212034c1e6826281a71f0406382bb1682031c06982e30f822efcc26888f05be041c6658e2b1a460e041db837485c71f045e041078f82031c5df857d05be0b8c3e080c701a6616439982bb10c216bcc9c8d2b076e041a171c8a507aa2c3a16fc7c1018e2ca2131c10901a61f040638bbf30b21cd4c26888f05760d041c582df04c604a40dec373309a1f04337888f037a332c71583d732cd06f6c2687c1177e15f4ae883d7242a08fc5db4129967e363c69e8ca71b3e1b6c11f857d2861042606985ff0f82031c5df98590e6a613444782bb037a04a41c5826305be042459f8d8f1a7a329c11f857d043a4882084cbbf05c631941dc810885c70b8c6418ccb1c560ee41eb948085c72efc2be82f907ae49c417183b919210be65df8c4b04f60422171d21524e208fc1dc8c4a85bf11ac339805d06c1098e3e0984d111e0aec67897611aea38c4730823f0e26241490a412981a617fc3e080c7177e61643b1984d111e0aec1d9826319e2368c6ba8e311cc208fc36d8129335d098e5a08ad502131d1c33b88eb25a60424343421d980e17046c841bd81a61f0406382bb0d0e2b545948b0f168206f45e040d38bfe1f04063984d111e034c16f80d318222efc21297c701020ae4971821d07f25d6c56a8b8d0afa) (ReplayFast.packedGroup 6 0x465b682370022011a037c3df05fa01ba008c23716e21d940f9821b16de023435780111592001c0618687293e2c0463a8b1b2b162d9a061c2fd0dfa030c46385bf25620c6c1144011846e2dc410d8b6f011a1b240038c7525b200445b3823b2c8d08de10d87bf16dd07ce10d8b6f0da207ca114d8b30229086e2dd8b6483e71efc5b841ed9752173c5b641bdafce1eb20b6c3c91755050e36795ac823716ec5ae4113970e22345c9805b16990436a4f80a78f360f0c225408b9396092a035cb4d00d62b3404585b72a5a2dca035c08b0d6623fc45886d10f4e31dc17e806b0d0d022e5c885bb169901ae58f806b0796527c63a8b8f159a2c14ac58b8880d722345c9405b8f7e16ec5c8405989fa029cb05811a80af0f0c37a403f8bb265ca011c26b209a186c807400f83e607b407b80d8800f1e1c003802316ea0244007803f0432171435586d110ba657447f88b10c2e1be201fc3c5000e008cae18b788047001c04885ab0911003e00387c316fa001c04887c30451001e02c80570f0e001c0458c750912003c5d48bb10d56008c26d8b5880471b442d68dbf1bb255f436c400f8f0e1b4400387bf00b2279c63a98b511fe22c4007991106a21be2007c3c52bf21e1c00387bf00b218144f387c318ea022c337879d137a4a04c5a88fd114a23fc45887650da20e4c1a8841901e6008c569829b053e47e47e7800f0471008e45888bb279a1d24a1b941f2a3623dc31a803f08ae008c0b68337077a23544349831132a1f5a02cc007011631d43e187870112016402d8b9d011201ac5c24071837a5682035c5cb00e215f447f995d1162043202dcbbf176e3864722874908f5016600380890f86629c3c3800701121714045845b18ea1f0c9c588ff00b222ec4588ba9028656846e94059800e022c63a87bf0efe016424d8113079101661e289cb049614042f087870eae1e541e485c500d6657421b842d0aee105412c40078f8631d4045866f078a1d5c3c384fd08b6001c4de89cb0496016c10d823707921714124883d32ba10dc47f8577082a22ec45882a527e2568466d8db300b2121c65642498e922edc36b939f06b623fc47e88bb114a23443298781085e15dc1248299282a4e0439a8a5c85334f343118cb51942312c35a8c5506da264c14c92748493188ca558c651a8a1adc23b83a6846f08dc6ac8c891c76562c69394ab31a908de5cd89cb0496116c1a882371b863574c7d95a107ca232c66a8877293e128a11bc749093a08dc12482a5082a17544108611086d092620d8d4b01da32ea11bc44916c5086e02d8007137a022c63a83c50f861e1c56983c90436391423f8d5b1c86097424e8cd30892379210dc7c30f0e171408985ad1ba1016e63a8ba900b6001c4de8c750f862efc1a887870da22ea4045845b078a086c2e287ad11fe22ec458814284373584725849d295637a42248cd8800f022c3c3845b18ea1f0c3df80570da2001c5d48c270f5a23fc45d88b100b6050e3558ba90da2116cad086f90832351c6ec8a4b05f652ac44d8cb7047a12a202dce470b5a374a003c78700ae1b44045845b18ea001c02d87ad11fe23f445d88a5022639446b288e11206337ca4f8d2c82271e1c22d86d10f5a23f445288ff116256846a18dcf2956240c659949f1a1d04366e095a11c71016e11b805a800f015c00384fd078a1f0c3c387bf043616fc0898237028650549c086f30e6a0cb40868a7d0add086e02b8787000e1d5c21b8415287d050e3c3821b081d0166a4f9381321e01aa02bc08b0f0e1f0c5df8bb71652015c36b81430e920164a55835b19ae1974a4f8d2a80b3022c3c3845b0f86050c02b8bb718ea19bc1e28059293e57e44de8239177e1d2436b8b2906b6148432e83e71a22316c93a91e90d6a11dc14c987280b31f0c3c386d7165201643da88ff11764f8c67185ad1969050e3e18c751c8a37442d68e5280af08dc02b8e3c80b7653c71c4007800e0f1439a92af0d260ea2003c7950eae161c27e8c750a1e0cb402d88db000e050c9a58427100d050e27e814280b71e543ab84fd0bc2155402d8c7505b613f440342378b8a177c558408b98ea0f143ab87c30f7e1e5415784fd0c5e1df4287832d0492022c0428081061657ec13a82d10c76110416d93f10aaa092c089823b2525022e12487950eae0abc27e877d0a1e0cb419583c518ea1f0c045824b088208dc52e85870b125354156824d0cc108de9c098f30759022e63a82af04921e543ab84fd0efa143c19687c30116124c364852d0efa0b6c259857113ae053a045c7950eae0abc27e877d0a1e0cac3178c75046e09241e287c30f7e161c2c484d7055a022c16882a30c0e044c11d899c84930f1463a82af255e1e543ab84fd0efa143c196832b0c5e0f143e1868d0d26284c25b80810c761eac16d82492bed12de3be86792952196c1268971144e4e02259c2db2fb6513a157d71d0eae0abc3c3867b18ea1f0c3df83c9080e1224259938b314d12ce47f93cd0b5a113c5a994d3158d121e470837f18c1103eb0b88ff279a1d9431186ab0e92561cb2397730c6a0bec10f9349081e136c2438cd125723222251cc8b1a52534c721449d89aa1db42e79936891f05041c0910c803b06641ac40158122007400a4483ac2e4d845dc42318eb252b411897b504ea0b0a23fc6af0d5637021cbd28b0c36))))) (q (q (q (ReplayFast.packedGroup 6 0xd840bf836504de021c08081a10eb21e6cccf96b10b1e171c1c482450f864c5435282930522009c1ac87ea804f031c2094019804e11ac19287590f3605ec05280870032667c0818673030604cc2e3816d0712577c0ce83af002e1f0c3f5801d09f258ec19b419d8d4a0a4c14883a4814b0c940bd87590f360294352829305220b34ccf81330a4e0e92052c325075e045c013879b071a0d7c0e28227014a09ec0ce40bf84d209941af4027864a1d643cd9315294a022c35280bf02f61f9401382cd87125af205fc46b064a1d641b0836502fe09bc04380190206163c05f82cc873b05ec00041ed83da0d2a0bec05b16b904f609e817c872f617c56c406d80da5afa02ec5e107420172129c3611126203409186bf04a50db628a82a885db0a3c31582ed05e90d46afc854a867f0a1c1d688b304890cde1278114848b0a1cc488337048a1f1219bc51b30de519208cc11907550286afc80a0861b295c1d442f9872e1834307919e85c716242c3828a85b7084ccb88035080a045cca4426184c2186c619421184224684be891a285ab0d2c26d82d1891a2d72160c30d0bc103ae075861909b90ad611d8284855f1adc25a42ad856a0a6657f8299160e16d415640cb8886032cba842a985320aa457e82af055b001c58942a9855a2c5434f8b108533004c1548b1305320ab458a801305824b0458285cb162215f423e98b532ba23ec585885f2b860ecc1e283d115fa2b0413f82d12d9a639c0c0839d02290b461568b150026172c0128b0285830abc58983c916220abc5898b01056a1f0c1568b15105623fc4588b0f19b631d458542b5855a207c58a42af8552004a156c0130f7e2c4c154c5bb15fd0a7630d801285331f0c587428196b6016c5e04275a42e48e416a904484e7142c209426b8e820be212cc3d1319d094e49386308497529449a418f8eb6063a124c7492f39007613d801c8013182400442458f36113203fc73b0569012e03f804a837f032cae3404d809a06fa11cc5fb097902b611c879d015a0eec1db8c5e8473319c6a083b519fd02b60568cfa846f2c5c59683b9158508a658b8afb076e2cb20c7c423031e625210dc303032a001a0fec3ed03f9041ea3292d12be2041a0fec3ab065a51b20fac49f13a107ce1f98273308d07b602d848c83a3053c0aa8509023e18a20dcc46f13bd06d60bf858e82db157c2ee40c780661082058c27505c5029e05380b1036a06e47ba95711fd502c608595711f85029e8d190e91f0a072cab8900a80f301ec336406789fa15bc2ba8587088d004e0f9801300e6019c048407380c601ca009c013174e016c5a8406380c62b44a31806315a2004c5d3809116460f2458480a70d0e01e45d68b5100b6019c3f5407980262e9c0588ba880c72c8c5d4816d00c61a1ca4f86491611018e5918ba902da004c5d3809104ba2e9403180c700f22d42063c779025d018e0b68013174e2ea417e86d5052e0f240318bf8802762e40e88731175207443d380131612031cc9794df26c22d9424b85e5174a08045c340c791fa22944818b228027004c59d816d0782527c34381ed0a6602440b687a7018d07b60e887a716464d9c19280911752069c0b68ba503da094c5ca8ba3078e13fcc1a8ad10efe53d40108b6480270e4c00941d183a207ce5ca81edaa1e05b20e8d8b915621c94c42801280f31e7403c85b5172a16f45bb80c796461dc45d480130e8e0f04a4f862f05021a1c5c3872503024d9c0e888fd03ea2294a2a80008157229443b87592b7e1d044e4405b81561bdc3e2801183da1bdc275805b018e02ac008808d03fa574410d82a902da229c2df81f3000a2e442be84f70b5a187c5d98b9f03ea1d6c27f85f7050a14c408a81b32c06449210dc5bb011a00442df80c7015611d43658115043613fc2f78005170e15ec5d282a910a2239447992b5076608a4a23852d14561d64a0a82c084531de43788663047a2c8c48188bf1612527c59d421b81561faa0fec05b03fa16ec2df80110da6023435786cb022a02f41228883118e1be20fec05b015607f408a86cb0bee16b45cf41fd80b616fc00880bd048a220c46380110da6023435786f883e717bc3f5405b80b602acc4f87ea80b71bdc275801108ea023400281ed2abe07cc02d8b8683e707cc2e485e30e4907ce2bd929f0afa2e920f6c0ab178a16ec5d440c78156031c5c085bb0121031e05585bd2df605b2055c7bf00cb01945e381ed0155030e2db8b7e81572f1c3ce816d121e23fc228938a80cb0194ae1808d002201943ce816d015663040618bb5131a20aa061c4750da61abcbca88ff10561e1c56d8b4704fe1e4c34540ab8b6e1b4c5c18b790b0a20aa032c3cf07a20f143df83b3002202ac5a18ad716222f1c0f681fd00c902ae1e486f709d60f3c1e883c50f7e0ecc00886d3011a1abc06185b701561be446488c710be4ac44158b4715b62c545c1827f06426084b5f40ab87921efc1e283d1079e16dc23a86d30d5e16fc0f98b4715b62e0c3c9827f09fe621c1fc83f507ee02ac06386fc81572c5456d8b470da608a414e821b0156212c1c38f13316d08a634a8fae81572b6c5a383b308ea1b4c055829d0436212c4238889316e4b4c25287230e2e3b3a10dcb47162a0c843a683b30d2a0cfa0f9c6af32c220aa061c3b30022149434185ad089e2b3c59c89f700c9) (ReplayFast.packedGroup 6 0x68c343868d0d36012400780b503020b2415d828109321d4412b879f11d64b4cc468b4100222cc2024c77b0f7e17f4aaf8051002a00b40339704804b0ffc1fc80150802081c10481a70eb200943cb85fd00a261443e0955f0f7e068c3bd994b07161a3434d804909fa144c03396971a0615bcafa802d086615dc13c821f01b20e2c27580b50592012c525805f01a61dac165820c80bf08dc2cf84450019012e6198237092101263ac835506c21d042ba84530add009602587c300ea5c7401281ed0561009601285f100ea0ffc1fc92c900925dbc1b0402580965c743e1834b00965c7403a809104320ac410b81330049012600a82090e6a1d0419383290ade017c02440338066323a03ac3f900961f0c1ff8015040e0824062821b069601d405c807f0bf607b40be407f81be1f0c00982d5018a13f43ca84012ece570c03f96970bba18e42068077142901fe06f834b2b2e1df4984866f0822057434382fd247501d66de804b809617c43f5405f819e10a2025c7eb031214141ff83f9002a064c025841700be0d84202873509024fbc2b7405f8096105c3ac8015040e0824bb785870ada1174a29404b87fe0fe402f804b06bd017e193837c8097089c1be40339752318c1a18c6c802b0fe402f804b03b6100401982ef002a07540ee8207002601d4aea810280eb057418d82390a49017e0ed8401006600540ee80c705de1a1a025c1db080200cc177801503ba012c06386868097081c0a9808903b6100401982ef0d0e00540ea81dd040e0fe44e5813102b900ce1fc81d503ba1004104804b2a7200cc02f955f290a09541c582e733060aa4b0587bf0586095c155405f8066012c00a81d503ba1004103820900be09540ae83ad13961a6c149822502a5017ea9c82e733060b0c53740338096076c0ea81dd040e082402f803303724b6c32c865708da277c26097572b92149202fc01302621a1a019c04b2a7207540ee8401040e082401982c305ce017c12a4033809600540ed81d503ba100410382090065017e02f8153080e04842d1405fa9ae06242924033aa72017c134892d11020934075803300563a440ef405faa72017c748835d05521a1c07882d900ea095403f8525063604ec158407fb0ea054c203812129f501d6a9c82e73306165202fd53900be377c03a82a92c16101c34380f129ae08e416c825513aa0b9c48c407580fe535c1c5405faa7201d402f89a280eb0aa4b0585250d0e03c418d809b05b2165202fd949017e278c1b98a71011e14f41eb8d950b86362a025c01503b607540ee8401040e0824025808713be24b4123826500be0534c2880ef01ce099403a938101fe14940808077017d0406154960b0201039e0a686f301ce0bd42ae8569051e0b7a080c0f105560a6c8fc40ef863a4d0a02fc1db00ea07549c0801503ba100410380892c06054c03f802902420aa4b69805f00a21f043df858f0256095c19d405f8226022407f8801080e172c2e481008097076c03a84012c2607549c0801503ba081c04289b907fe03bc154960b0026017c02584070226054c2e585c902420406a7d8b70809702144dc804b084a5064c71852480970d9c351804a80bf57fc50c82ab072a095c02f92bc81ff1a0456d40ef810a26e403f80ef0f8a1e54332804bac261bb407f877d08760bb402582bf0ad503be04286690ac103aea4297570b0e13f4c78408f94e2358c2e18d4c802b0fe40ed81d503ba10041ff8015011e03acb0180ef020103ae9a1850502021a9434c839f05ea54e4acb408f811e03aa080c2a92c1605fc0fa80752a7103ae1fc820702020ffc1fc81dd040e03ac92e9273021e0aa403fc07f0ca1043e19883392c1642fa075c013080e0144075408f802a08f41fc81db03aa07742008207041204d404780752a720b0c2639292811f0824103840103ba07540ed83f9002a05b48229155011e0ffc92e9239021e02e47e1417f8552582caff81f4821f49cc14f81a9021e037c16790bf2abe0e2cb05416db2924b4418184b105ca267209ac013027e040c29282390269040ec2881030d0d04d600981330a4a2d1c5d08bc7165e0ac43b5832306f613f442881bf11762ef4c18834b0f860fcc2da8b5c802b004c1fc81db03aa077409f8401040e0bbc343827502620054292840726be08e40998b47177a2cbc191951c826717141fd4015840e07740ea83f90026076c20082ef0d0e09d409883ff2d7e0c6c0098e9101de0aa400a92c9008e173c1584015802a162c92d818b24e104c69d081038f820144075955f0202068c34d83ad0206170c58d8b6b16d22ccc15e8b6c82072ce45ce8b2117360af45cc410182a6272c08940eb8b9217045b140a586f227ac3194019899610ac30a861120fd000e3e08003064a527c381870b0032040c1ff9463262a5294449835f0d4a0a4cbb782db05fe04bca9c83450efe197c21f84ec80331f0400180190001009e013803480071f0498a8711000602943ac828d050e0a4c00c93e102021f0c07594792e0903aeaca83530476004c075839682034f84af740c784be408c169902e814b0c942b980818f861faa013c0c7296d000e1c7870b00320c943cd889306be05bc09a81310b02535c0138213038a000c253856c804f1c1c385870301021e6c13e83750b5252dcb68856d2ea217b4a9189d30b65006623583250032)) (q (ReplayFast.packedGroup 6 0x56c0e8877b111e01ec05787bc8017002c02a81a72ae201e437380c5008652943ac8331012e52bc09e91a322aa42fc07489e102c61fd440a82050e020ba203cc0c50086069c04b8079018e056c9648496818b031406581bb038e44c2065d197035e452a063c0c700f301540d3809700f20eb49c09495111e037203cc055034e034406586f100f2036a065c7bd0ef6032a068c88f0197044c2e680128087001c0058055034e55c404b80d1019623e4cc480db0086095a065c00b00aa55c406580d1800e4e0412b83070381032e02a81a7012e04fc003868704760aa447c99892fbe08a40968377277e05aa062c0c524e5031e02a81a7018e03e496581fb061e0122063c055034e025c0058403284600a408f80d7075623e407d813d0eb21c041088012818b453c0d6919c8087223c0ad81572b9e0d5c01480430805030e15b980d080502fe009861b022a06cc31640b9800e01cc1f980b78b760b4205ac177073902ae0039912814b001c2d9409f8e0a1c24304409b91fa06c4335408f800e0e145c240899692016c5b5408789d612ba040c26d2a7501fe2fd822a80db01b45df4077b13e042203ac5bb16b101c62fb84e2807700ec873900703924632037c767028501b602d8b5880d7100419f40698eb2620201fc32307b200fa033c20f109a0dda01fc4fb0d0a00fc27d889c80cb111423c405f8de24cca02cc1b7035a3fe2018c03100b2073c0dd900480b340bc0db9186809750941928362807732ac0d8829480131f14003c7c3009600ec0048b5700b21a1c36f876500be2b1c17e837f0d62231c23492b107be0fa45988115037a001a02fc00916ae1b241e88059001200ec3d3804b05a22c641438c7507b653645a94059801200ec246804b00b20ab401d80090eca31d45a98b1904b21f0c1c08ac716ae088438f4059a93e00ec24680098f8600243ab805900d2004a02cc0090eae1d543ac804b00761e9c02f80728013016463a800900761e9c3e1804880131f0c004801300ce01b4312803b0096639c2fa8065040201da032c013111a162c13b85cb1ea50026009806700b21b1401d804b0f2a01d403886bd00ca639c23e85f50f8601bc035807f0d0e1bcc3198009115a0e0c197407f807622342e5804b0eca02dcbb382a880df1e9c100809f135a1a1c10b834b05aa216c0378b3e80cb01c4025803b00261e9c03287c30d7a1e3c5a0815f16d609fc23a92b7105501c6038801280ef1a5c59f407580261f0c036c06d00e300ec2db821700761e9ca9680de80db004c01d81150ba6012c03682ad03d62d044c698b480db634402c406b8b6e2cd2033c0130076012c144834300ea2c8202cc06700b2004c3e1803b0f4e0194025815f16d62ebc5a0882b0b6e188c47f8b7d316e54b456a406780761e9c02c80650f862ebc025803b0f4e01945b5971d055a004c41585b711fe2df49e6952d29a62b5202cc0672e3a0f3c009803b009601c402c86af0eca01b2033c04b0026019c156806b00ee00ec02583c50f86001c1f7875d022a17b45c6857d02b22ca203bc06b00e300ec3d3843480d7012c01d801300ce1d943d386d109b601acc7d88292b42105446588c7114a4ac4a8d885d0aee0cf400389f680d7012c01d801300ce016402582ad00760f1400383ef0eba04542f6806b0afa056459240678076012c03383cf0f861d9404880690d5e16dc5bc806db1f601dc03840698b6e2df2033c03b0f4e012c048805f00ce001c21a40678076024402582ad00be3934cb18067022a05641204067809600ec048805f0f4e17d418d843480bf0ab42db8b792b42232c45297891639016659e8343164900ee3df80670096016415687870f7e017c4db80650dee1d5c03486c52a5a004c26d807f0d064abc27f98e72582180431983f5022a5c340368b9300765eec270820314e624142478b2e80ff1efca968adb00be1a1c17e86d5009601641568787168e26dc63b88c910be0574ace40758b5a004a034c7870f7e2d1c0258059055a01a4a968ada80d32ed419083b50d1e20b2033c7870561017e3e1818480b31efc3e18bc3079e570c3df80130f0e2d1c4db80650d5e0f3c0258bb50b6e2e0c2d68ba12a5a639c3ae83350bda2b6c1e981810ce209fc055886102722cba025c7bf178e012c5d48ad72a5a2dfc2db8b588097012c3e18bbf004a1efc5ac92c100c9012e5c7804b0f862efc5d499291202204447d885f11fa225447f88b10b962cac36880250f7e04541f3814102222dfc0368b590302019463b8a0303a60bec17e8b43017601a4343404b804a1f0c5df8ba90f7e2d6403298e7018500965ac840b1751003e0688012801b003c00685f10bf601643f54015969e016c5cd400d802a0034065800f004a017c1d1804b0fd5017e343801302ba0b442dd83f30f860b541a586af00be232c463932f2562120c5e398eb165d017e4df834a804b00540658401014a1094c52808501025cd2006c00f004a0aa41fc800d00be0046025801080bf004c02480470f860c241f982570ea209c42508451104d0036007800d00b31f0c024804bb10a001a024c1ed02fa0d2a006c00f004a0ffc1fc80150802081c10481a70f8a0044b8287eb09fa0164b5f809b0b425ab42c381d70bd2063412b815d13be0032008d8850fd5003e01282a907f2005420082090bfa0144c2887c10f7e) (q (ReplayFast.packedGroup 6 0x2b414240d5813e1f041718027062a0c3c200868700e60ff4af780d5022a12ac09c83e90509035603980d50be2065406740d580e612ac142813907b6050a067c3eb042202b633e83db0159027e20087c1013e0002027d5ef09a6186c027409f804a027c01383152bf25d7c154831708025b74af784d3053a013a04fc025013e045c08c409f804e1f0405a8136804f0c5418b83fd0e1a1c2406780250f3657e4ca48893064a027c08b802706bd033e009870d0e220b8c2008590816705ec4c4409d8726057a049c32506bd02360fa835d055102261a2961880bb0794b87805c805300a406a405b83c2016a03fc8f901b101a637280cf00fd0126b5d8b2a806712b40198ba9061e063c4f18049279210241c098ca80cf100419f81d925a1016e04e9370804b0094089404997521a1c09380331a7628c46b5403f8802165a012c025027e004c01280b6805f001c00940258026009407f8a43004b00bc034811502821ddc02b83d90a7201b4002879300260124012874700ce15f401f978b0552446456783cd02b501260348115002617340a0805707b214e402485f3331e047a024c06d00b62d64036805b00d2045401780130282015c1ec8539000a1d1c033857d00925e2c1549271079a2b1a017c069022a050402b83d90a7201b4002810f002617342be9119251e055c9b794f102aa00a48a9802f00f601c4095406f8dee054a036c06d0f82035a036c0130f8218fa034c7c100a2022400980690c7e01a4028806f011a004ca19806c811b0b74009406f802601a4aaf85f73236014402d8b4f002616bc034c0510f82054a02bc013012603e2024c0b300b62c6437b804901e62cc41dc8ac700de015c15483b3026213fc00984eb011a01a42fb837d0b421a44c80406980ae0aa41d9811500d2044c002815b028215f489240b3817202cc36680f28167014408a805705520ecc4478013022600140ad81410afa44641ec80b281e703e407f86f702a604fc028811507b2015c15483b300a2045407f888f002603ec002815b292d01be03780f901de583407f406f81e611640378b4a81e703cc598405780ae0edc0bc40f38b7a2cd2037c5bb0025015e02b80eb027e01bc0818013019316b4073406f8ef21bdcc3b815280af0cc407a83310c9e01bc02b812d02761d34bdc823d274e1a1c11f815880df1d341db806f002604ccc1488e511620bac59985af27562ce2037c3b71246247c356833102761d3409680f301ea5ee403782d305f61a1c14180c882670cc407ac38102b103ce356878d0ece1b3c3a69617268e11a4acf871901ea04cc47e825b0c2e03cc1c383330a761212099c78d0e9a585c38c80f511fa144419994c481935ee4c14950b047a239417888bb11621bcc1b48b3280af03ac0c2817f01f2060c08a80c90d0e527c02b82a901d2179ca85838101fd015e0bf80f90306015c23e949f0de605c415486a90266239448180fe826722ec4589831306e08f417d804480af04543b286d10206177c3d688ff117622c4c18823d00ae1a1c064d4ab01fd015e3798057008a04cc064418382fe03e43b286d1031603ecc42810301fe060ca5582a90d0e0e041ad95b12f7216fc2ed842f047a1c9c074418b8f4e11ec039418581d61d3415481838f4e03fc09f94ab32bd05fe1a180fe82ef2b3cc848100826b043c03a8ba882431ec45e3411f8be632a4caa41098036652a076c01b29690316a129905284501668f281b722d500760d58059225e06ac02c81c32009006e009801d0036050a00ec301022a006c07680c506022cac561801d0ec604241e080ff15f64b1c47888a5063d031600d80c50afa2caa084c0c50b9a1cd4a0a877b0f724a3c1d59495225606cc0e491bb10fa414a076c735298d00763bd800532da006e06887790ef61ccc39487b90f8203b49b780170262065c00e83410b4257e4a2c86910cea0fe4257807707ea48c4aae89af0036640c13040ed8f724e1409840dd801e0262068c3010261031e9f781b4818b1dec39a80c5018e531c63f40cb81ba504c1d8407d80fa0c2cc1740c5818a1de43bd87630e6a531c3e080c7158632146408c830e8e1ab40658c47282a527c1d98c5708621e7a065c6ad11c203b445d88e50c2e0c7a063c77b171e1de43bd8b8b0ef62c7c06287c1018e1dec343825d1719031e3a3877b0e6a5054a4f83b30cee2c7c14c88f1070261b2062c77b0e6a0424a6380c502ee031c3a6813501a21f0406540d18ef21dec068812102121d8c36786b12fd65ee4ad682f3023d05de3bd8735298e03143bc80d102420424a4f811f0f820974065416d8026046c069416b8c7e035a0a3c1cb028d037614680dc82c7067c2cd8117058d001e003839682bf001c0f940ad800e02b20acc0070451054e00382808287001c105413f800e0fca09dc00704ad04e60038398826b001c1b54127800e049a099c0070cfd04c600387ea825b001c69b412b800e6002090c0071aad047e0038cce821f001c5e24109800e38ca081c007173d04060038ad881ff001c59640fb800e2e4207cc007168903be0038b8081d7001c5dd40e9800e2dba073c00716b5035e0038bc081a7001c5e440d1800e38ba065c0071c61031e0038d24818b001c64340af800e2eca03cc0070ec101568b791f50c3a47da021c32d0069002e0628055012e069c021800b0eb2) (ReplayFast.packedGroup 6 0x2f458d400d800a0fdc0278401059e4b441d583ad13ae0cb434d814f001a045200cc0190229005e00283f700361e6c00b832d31b20eac0f180a4802f00141fb83fd009e0074167801713e204c4a63872f0d8e4b441438085010657e43cd93ab033209ec08385a50062107c37496d90866017200bc00507ee0ff4027801d004e57e409893ab033209ec278803500524cc43dd8016805300149d5804f059e5d1c20089d7029e00a2018c57f0c9a191c3748593016100a606e8114804f57e496883ab075a092cbaf872f0d26221c323401d80360424ca482c102c5006604a8528801b1e6c1d685190d26180a002c02d001a006400282fd005d00661fc806725a222cca41808a801b00b4002801b003a009cb4887bd0d36003400c802907520ec428e811d005a0bf4561814f0026038c10883e3022900a600d955f2d221e6c39798dd0e020744a5784e701c612bc0484019a98e0f0c00c98dc804f009c0168005003a0bf43cd80290806159c397817280530f0c017400d805a001408482fd001a00ba00ec01d022a009e016800506020284006809e803b00b40028135003a146417e801b004e5a44084802900620fd401d8ac307c60e040858c590ba2314a018c1092abe100c1c8941d049d00a61e18068804f009c01794630786100c1ab839109e60372013c5f3026100760d3802d000a0bf4167801b003a151401392d10146004c26d8ac6804f504c2f994eb0246531c0bb401d834e025cb489412800b0b3c016807f034e0074014802702920184a0985f9000a0302013c1a7059e0fe41ff802701ee6622013c1a729060b3cafc824d00a601940188073004e224c1544027b21e009cbb7407386620ce4c8780868063489487e81c9204900a603f81a700520fe4a4183ff021257e419f80730466643c07882a88053007403f81a7059e006c12182512b96504a00ec07f034e0b3c056801d034e00a4018401d80fe069c05682cf100a00a400e936f272e223c00980e30c81030600985450c8102b61fc81fc805300a444780cb01b61cbc03d81d0805305540ab807b005101fe0688114801b004c02882cf005a531c1e192d100ce0cac006819108060d5c002807f04ce0e44279850681430c0401380a4813f0bf40bb408d8bce190a045d46306a1021e159853e80f307340a340678786019a03bc3c1000501762408272809b05a4c3e4039877204a201bd8510d0d00b60b58012804f006c097400d801a009a015c759001a17c43cc989b06f222b41938562804f17f400c401fb1ba4dbca7040198ef61ef434d868d111e1e5c00c801f004e192c01b84af0025009e27e80c10b12100c16283471b41007e00f9469111e669404880770149007e045888f0032024400f9849006e12ba00fc7410a121414a32981680331dec3de888f2abe146c00f8019005a00ac01c8091010e1dec3de86f10a36009c3a094650a0a223c045831330ca154c0f8819e804f557c447877b0f7a146c00f8019005a00ac01c80272abe223c01684610ef61ef434d803f009e0c32013c0910ef6223c013403986221dec3cb84fd0182612498e844708c633943ac85dd069e122a00cc77b0f7a146c188801f0d36022c04f80a100ba006427e856f023a066cafc834880330174aaf80a10cde1e5c045877b111e1ef4378851b07fa027c1899865003e2664188809100f20494061850f0ade6124a9d94af08ca4c74a318165003203841f58211043a059c01c804d0aa202341ee921e80bb02843cb808b0ef61ef428d83fd013e0c4400f8699018201e409280c30a1e0854056877b00f21e5c287953b011605ec02e40c38e821414a3281a4818316242c382a28143557c045877b111e1ef428d809f003e1a643468231045a0afc05080c3015a020c0ba85751a06111c322872f28ca1152056c2bf06220c4c151898927de117c2ba40a1857e0c4c1fe877b0f7a1a34447808b2abe15bcc24811d08ca4c7401a8439110e0a8ca06816f01220fac10e82a90672006621580192192184c83e409f809e146a046c9ef243d022e01f80738036506a034d46306ae54a4122404f809e0344004404f801200fe012989f0261009e0058401095e15ac082846480130024005c401061e009c3e0800b07ee024421e8711007e1b942fd84af05f20334152808b02b900fe38887c1004e10041fb843d0122002c18a830f007e12bc17c97f331920ff438687091d220a2c1b6815d08ce013cafc8548807f1f04013840107ee10f400585f1014900ce07d814101fd002e388800b004e02441878401050a1f0411d400b87ee009c2c5800b014a155c2ac87c1022a0c3c0138315062e1e642f681ff007e0ff4050870504a608ecbaf808c8017009c04883f7022a0c5418b84010016140c05083fd0e0a094c154975f009d009e1fb83fd004e027c3e082e3061e1004af782b500e5009e06a809f0f820b8c0138315061e100406c80330516052ccb5967b075a0ff4af780ad00e500ce013839101aa036404f8401006665acb3d83ad061e0c54013808306321f0417195ef01ad00ce06c809f004e0c3c200814d03ce0e44af780c10e0a00cc3cd95f900d217aa019c401004e0e44af78083013e1f041718315061e0c64067803281b3035404f87c105c6009c18a830f063210040f481ef0296159414583912bde1c34238841d0116035e01980ad8956)))) (q (q (ReplayFast.packedGroup 5 0x63d41fe80c507fe50a412280370089005e0068017050e02ac0138130802f0034055804f050e008c00b80fd00a5005e143946305520034028810d0d0e007ca9c804f004655c402a800b04760454009804100b2005c802900920060ce47e9960b007a0dc452180fe802f1a1ca3182a9052e07dc0268381128a04845e3894916da23fc228883900b6239c0b0823f09a22ee4046801708e600ea026c0ff1636246c48b8b2b165e003c22894c911fe23f441c88a5009a0b8402dc6890c36088a026c04d0b061e0202cd4630552004c0068051022a013c143810d04761a1c005801f2a72008cab8805500820e4c14b9025200e4064819892103f20c1441f8867077e518c00782d700ea16ec1ad8b5c808302f458d8b7116da0e04a64809b00810156a3198f5009e0a1c0118053aa524b42028c00d009e518c143806725a20d5c05595290045013e1e683c30035011605480a6806f01e40dd81cf1fc1006e01b806d006e0aa400d811500ae010c00983e10235010e036813e806f04c401b8025258201ba01bc0250262004c02b82a9003604541f08037008617b40be40438552006c08a8057026200dc1db86ad0ea200941908189030204f41cd4037b13e009200dc0250552015c05c85fd00da00dcbb28013313e006c356871b1481006e08780ff057a03aa001c0030016527c00d8187071609ac11780e4800b1bdc002402d80ee00b2001c003005900ee2d4802c80430084016400b801600b2018c547005900a6291802c804f137c0164023b26a00b200fc87900590076c77802c8037564c01640198dca00b200bc6e300590056361802c801f1d1c3a88b10801b1f04002c005001e4e04a4f80ed0262066400a97170019005647c8070801b527c00795f9001a043414686f12702006c098987700fa08cca0a8199002a61e4c6e80ed005a1cac1968541022a004c3a0805f2bfa022401782630956008c04c82a10c2e0162007c0ed293e1bc4006802d07ee0fe428e83f50786018c02f8045055257fc0078a272e9e005c02d94eb050a02fc08b88a10c2e13640a1836f21d9005e076974f0552006cc3b9879032e01c4142807b02a204dc05f88a10c2e135426c90ed06de2c6a007c0ed001a045400d83f700be0fe409898772baa007c2ad800f01450036180800c802b0cac021400d80a2004c00a85af02a500163438005059e006c1fb840107fa57e4027801d002e0034ba38131275606640cb827b006a142c04480270f7a557c34d83a9010219bc1548013003252bc9e1814500a9009e00283f72bf20034098827b032e066401a850b2756022402782cf2e8e1004016872b022a004c142802307c6) (q (ReplayFast.packedGroup 4 0x9c00680230766006c01287a70056001c1dd82a900060b1c0499309000202d437f82f705720d34059801d030d00ae01383b300360094afc95f131b200d4240850b0046006c3d380c70001003600d800c804f006c0118027002619ec00781150ba61aec01287a7000a00ac154949f07821a1c00186df312e0abc5d8402b8046003c08a80130ba6009c35d87511076290a007c01b004a0024009800f159a00ac1dd82a91b12023a015c01b004a00240078acd0d762e3c3a380050016008c33d80130f4e209c5b083a3266a101cc4b8686801f006c012800500160024011801300560a9c9a086df0d0e527c99a82a9001e2db456492c711e22c6c45283f0805723ec3e5801b004a009c96382a91b1204c2013c01b004a0024017401baef2009c008802700461e9c00d8057092a00dc04e80df002600e435d802b008e1b742e78a2f009100de2f8801b000a002c00a804f28b60df2013c013148604540138057001200dc154949f0d0e16e4b5a862f004616ec098802f16aa4b04a7a8b48806f008c08a85d329a223ec3e592c730bd009e01187a7072602da011c00500da05b2002c0ab000a00fa00fc0c90205005e15483bb005d003601280098012013c00b85bf00d5002600f800d009e0024201401f80a2043408a92d1009e005c2df9463050e) (ReplayFast.packedGroup 3 0x44407f400f826214e4004800b09fe13240c08001021e04c400280130afa14e400480d3001604542e994df1202204447e8895109e11f400c8765000603fc019870f0a9a074c154842f017600b4261400d87ce03fa005c009000204fc000810f0002002c00880fa8017000407f80130afa002c47e88a507aa0aa46c4801e8017001400580010012034c41582a701d21b7c99a8686801300140364007800a01b40008009027d000e0028043000304c400980270766003c00d802500461e9c002800b0002000c00a828700620cfa001c00f0002520c00d8005004e0ecc01280230f4e0ffc00b8003012657e411a4001800a))) (q (ReplayFast.packedGroup 2 0x1c07485e70dba1ed447f88890d0e523407340078002043c09880030016045400480d3000e040400280130ba6537c47f88fd279a22ec452800f01f600842f68201259202bc07586b70e92234412494d3085e18d42bb82a90ada087c025400f80020024069800b022a004c2e9810f29be23f444a800f01de) (q (ReplayFast.packedGroup 1 0x34009800f00020024069810f0eca002c08a800701d2179c36e87b511fe22240018005005202ec9f980e6801f004c004800101a6043c3b2800b022a) (ReplayFast.packedGroup 0 0x20024069800b022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34068 : (runProg 6 (evenMask 217) (s34068,get4 s34068 0) p34068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h52 h64 h78 h91 h95 h96 h102 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R Z6930 u52 52),(R u1 Z4 1)⟩,⟨(R (R Z782 u14 14) u32 32),(R Z4362 u91 91),(R Z7576 u52 52),(R (R Z782 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z4996 u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2448 u112 112),(R Z5765 u124 124),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3651,Z7079,(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z4674,(R Z7766 u52 52),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z5160,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),Z6070,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,Z7230,(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z4788 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2117 121),(R Z5328 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6450,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4116,(R Z7425 u95 95),Z599⟩,⟨Z1398,(R (R Z4866 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2256,(R Z5528 u102 102),Z2256,Z2256⟩,⟨(R (R Z3073 u52 52) u64 64),Z6781,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,Z6966,(R u65 Z24 65)⟩,⟨Z882,Z4418,Z7624,Z882⟩,⟨Z1746,(R Z5029 u112 112),Z1746,Z1746⟩,⟨Z2507,(R Z5798 u112 112),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z214 65),Z3750,Z7112,(R u65 Z214 65)⟩,⟨Z1093,(R (R Z4734 u14 14) u78 78),(R Z7835 u52 52),Z1093⟩,⟨Z1995,(R Z5218 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2749 117),(R Z6197 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3994 u14 14) u78 78),Z7272,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z5383 u112 112),Z2166,Z2166⟩,⟨(R u57 Z2922 57),Z6546,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4196 u91 91),(R Z7456 u95 95),(R Z649 u78 78)⟩,⟨Z1473,(R (R Z4882 u14 14) u78 78),Z1473,Z1473⟩,⟨(R Z2342 u110 110),Z5576,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3197 128),(R Z6820 u95 95),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R Z7003 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z938,Z4532,Z7667,Z938⟩,⟨Z1805,(R Z5055 u124 124),Z1805,Z1805⟩,⟨Z2602,(R Z5822 u112 112),Z2602,Z2602⟩⟩,⟨⟨Z303,Z3803,(R (R Z7143 u52 52) u95 95),Z303⟩,⟨Z1122,(R (R Z4752 u14 14) u78 78),Z1122,Z1122⟩,⟨Z2025,Z5266,Z2025,Z2025⟩,⟨(R u117 Z2781 117),(R Z6286 u52 52),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z512,(R (R Z4034 u14 14) u78 78),(R Z7334 u95 95),Z512⟩,⟨Z1311,(R (R Z4822 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2198,(R Z5429 u91 91),Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z6630,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z718,(R Z4254 u91 91),Z7501,Z718⟩,⟨(R u96 Z1527 96),(R (R Z4899 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2402,(R Z5681 u102 102),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6851 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,Z7047,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z4594 u112 112),Z7707,(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R (R Z5090 u91 91) u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z5864,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3860,Z7188,(R u4 Z335 4)⟩,⟨Z1153,(R (R Z4770 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2050,(R Z5293 u112 112),Z2050,Z2050⟩,⟨(R u53 Z2822 53),(R Z6366 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4062 u91 91),Z7399,(R u4 Z555 4)⟩,⟨Z1337,(R (R Z4850 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2228,(R (R Z5485 u91 91) u124 124),Z2228,Z2228⟩,⟨(R Z2998 u124 124),Z6725,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z742,Z4310,(R Z7529 u52 52),Z742⟩,⟨Z1569,Z4948,Z1569,Z1569⟩,⟨Z2418,Z5724,Z2418,Z2418⟩,⟨Z3375,Z6902,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,Z6936,(R u1 Z10 1)⟩,⟨(R u96 Z792 96),(R Z4374 u102 102),Z7583,(R u96 Z792 96)⟩,⟨(R u65 Z1689 65),Z5011,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u112 112),(R Z5772 u112 112),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z175,Z3684,(R Z7086 u95 95),Z175⟩,⟨(R u117 Z1059 117),Z4690,(R Z7782 u95 95),(R u117 Z1059 117)⟩,⟨Z1931,(R Z5165 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z6110,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,(R (R Z3978 u14 14) u78 78),Z7238,Z387⟩,⟨Z1212,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R Z5352 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2900 128),Z6494,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z623 u14 14),Z4134,(R Z7432 u52 52),(R Z623 u14 14)⟩,⟨(R Z1415 u32 32),(R (R Z4870 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2272,Z5538,Z2272,Z2272⟩,⟨(R (R Z3077 u52 52) u64 64),Z6787,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z6973 u95 95),(R u65 Z28 65)⟩,⟨Z894,(R (R Z4486 u102 102) u112 112),(R Z7641 u52 52),Z894⟩,⟨Z1762,Z5034,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5806,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3762,Z7122,Z228⟩,⟨Z1103,(R (R (R Z4739 u14 14) u78 78) u102 102),Z1103,Z1103⟩,⟨Z2005,(R Z5232 u124 124),Z2005,Z2005⟩,⟨Z2753,Z6214,Z2753,Z2753⟩⟩,⟨⟨Z440,(R (R (R Z4003 u14 14) u78 78) u102 102),(R Z7281 u52 52),Z440⟩,⟨(R u121 Z1271 121),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,Z5392,Z2178,Z2178⟩,⟨(R u121 Z2930 121),(R Z6577 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4214,Z7462,Z706⟩,⟨(R Z1495 u95 95),(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2347,(R Z5585 u124 124),Z2347,Z2347⟩,⟨Z3230,Z6824,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,Z7010,(R u4 (R u1 Z89 1) 4)⟩,⟨Z950,Z4548,Z7679,Z950⟩,⟨Z1815,(R Z5066 u112 112),Z1815,Z1815⟩,⟨Z2609,Z5827,Z2609,Z2609⟩⟩,⟨⟨Z316,Z3827,Z7158,Z316⟩,⟨Z1126,(R (R Z4757 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2029,Z5277,Z2029,Z2029⟩,⟨(R u117 Z2788 117),(R Z6314 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z518,(R (R (R Z4039 u14 14) u78 78) u124 124),Z7350,Z518⟩,⟨Z1317,(R (R (R Z4838 u14 14) u78 78) u102 102),Z1317,Z1317⟩,⟨Z2210,(R (R Z5452 u91 91) u102 102),Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z6654,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z722,Z4272,Z7509,Z722⟩,⟨Z1533,(R (R Z4903 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2406,(R Z5685 u102 102),Z2406,Z2406⟩,⟨Z3325,Z6869,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3601,Z7062,(R u68 Z159 68)⟩,⟨(R u68 Z1004 68),Z4614,Z7724,(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z5101 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z5903,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R Z7193 u95 95),(R u4 Z345 4)⟩,⟨Z1165,(R (R Z4775 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2066,Z5302,Z2066,Z2066⟩,⟨(R u117 Z2843 117),(R Z6394 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4080,Z7405,(R u4 Z563 4)⟩,⟨Z1342,(R (R Z4854 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2235,(R (R Z5492 u91 91) u112 112),Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z6742,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z752 u95 95),(R Z4326 u91 91),(R (R Z7537 u52 52) u95 95),(R Z752 u95 95)⟩,⟨Z1573,(R Z4958 u91 91),Z1573,Z1573⟩,⟨Z2425,(R Z5729 u124 124),Z2425,Z2425⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,Z6943,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4386,Z7594,(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5019,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z5787 u124 124),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z192 1),Z3691,Z7095,(R u1 Z192 1)⟩,⟨(R u117 Z1067 117),Z4706,(R (R Z7789 u52 52) u95 95),(R u117 Z1067 117)⟩,⟨(R u46 Z1939 46),Z5183,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2740 117),Z6130,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3986 u14 14) u78 78),(R Z7246 u52 52),(R u1 Z396 1)⟩,⟨(R u96 Z1219 96),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 Z2137 46),(R Z5359 u102 102),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u128 Z2905 128),Z6506,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z639,(R Z4162 u112 112),Z7439,Z639⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4874 u14 14) u78 78),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5562,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6795,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R Z6980 u52 52),(R u65 Z32 65)⟩,⟨Z908,(R Z4506 u102 102),Z7649,Z908⟩,⟨Z1773,(R Z5038 u112 112),Z1773,Z1773⟩,⟨Z2580,Z5812,Z2580,Z2580⟩⟩,⟨⟨(R Z250 u14 14),Z3778,Z7131,(R Z250 u14 14)⟩,⟨Z1113,(R (R (R Z4744 u14 14) u78 78) u112 112),Z1113,Z1113⟩,⟨Z2011,(R (R Z5251 u102 102) u112 112),Z2011,Z2011⟩,⟨(R u53 Z2757 53),Z6236,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z469,(R (R Z4012 u14 14) u78 78),Z7297,Z469⟩,⟨Z1288,(R (R (R Z4814 u14 14) u78 78) u102 102),Z1288,Z1288⟩,⟨(R Z2185 u110 110),(R Z5399 u112 112),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2936 121),(R Z6590 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z710,Z4230,Z7471,Z710⟩,⟨(R Z1499 u95 95),(R (R (R Z4891 u14 14) u78 78) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2353 46),(R Z5657 u102 102),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3234 u64 64),Z6834,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,(R Z7025 u52 52),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),(R Z4564 u112 112),Z7691,(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5076 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2634 u52 52),(R Z5838 u112 112),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z323,Z3833,(R Z7170 u52 52),Z323⟩,⟨Z1131,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1131,Z1131⟩,⟨Z2035,(R Z5285 u112 112),Z2035,Z2035⟩,⟨(R u53 Z2808 53),Z6326,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z541,(R (R Z4045 u14 14) u78 78),(R Z7364 u95 95),Z541⟩,⟨Z1326,(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),Z1326,Z1326⟩,⟨Z2217,(R Z5476 u91 91),Z2217,Z2217⟩,⟨(R u57 Z2953 57),(R Z6667 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z728,Z4282,Z7514,Z728⟩,⟨(R u96 Z1541 96),Z4929,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2410,(R Z5694 u102 102),Z2410,Z2410⟩,⟨Z3341,Z6884,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,Z7069,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4626,(R Z7736 u95 95),(R u68 Z1012 68)⟩,⟨Z1865,Z5114,Z1865,Z1865⟩,⟨(R Z2714 u124 124),Z5982,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R Z7200 u52 52),(R u4 Z352 4)⟩,⟨(R Z1177 u95 95),(R (R Z4779 u14 14) u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5308,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u117 Z2847 117),(R Z6414 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4092,Z7412,(R u68 Z577 68)⟩,⟨Z1349,(R (R Z4858 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2239,(R (R Z5500 u91 91) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3012 57),Z6752,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z756 u95 95),(R Z4334 u91 91),Z7552,(R Z756 u95 95)⟩,⟨(R Z1578 u32 32),(R Z4965 u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2440,(R Z5736 u112 112),Z2440,Z2440⟩,⟨Z3388,Z6914,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z6960,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4406,(R (R Z7603 u52 52) u95 95),(R u65 Z851 65)⟩,⟨Z1729,Z5025,Z1729,Z1729⟩,⟨(R u46 Z2467 46),Z5792,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7107,(R u65 Z207 65)⟩,⟨Z1081,(R Z4724 u124 124),Z7809,Z1081⟩,⟨Z1977,Z5207,Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6178,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z7260 u95 95),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u46 Z2149 46),Z5369,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2917 57),Z6522,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,(R Z4178 u124 124),Z7447,Z645⟩,⟨Z1469,(R (R Z4878 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2310,(R Z5568 u112 112),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6803,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z6990 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨Z915,Z4522,(R Z7657 u95 95),Z915⟩,⟨Z1793,Z5046,Z1793,Z1793⟩,⟨Z2597,(R Z5817 u112 112),Z2597,Z2597⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3787,(R Z7138 u95 95),(R (R Z280 u78 78) u102 102)⟩,⟨Z1118,(R (R (R Z4748 u14 14) u78 78) u124 124),Z1118,Z1118⟩,⟨Z2018,Z5259,Z2018,Z2018⟩,⟨(R u53 Z2761 53),Z6262,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4022 u14 14) u78 78) u112 112),Z7304,(R Z488 u78 78)⟩,⟨Z1300,(R (R Z4818 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2189,(R Z5423 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6606,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z714,Z4246,(R Z7477 u52 52),Z714⟩,⟨Z1509,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1509,Z1509⟩,⟨(R u46 Z2360 46),(R (R Z5665 u102 102) u112 112),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u128 Z3243 128),Z6843,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,Z7038,(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R Z4578 u124 124),(R Z7699 u95 95),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5081 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z5848 u112 112),Z2649,Z2649⟩⟩,⟨⟨Z330,Z3841,Z7182,Z330⟩,⟨Z1137,(R (R Z4766 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2042,(R Z5289 u124 124),Z2042,Z2042⟩,⟨(R u53 Z2818 53),(R Z6342 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,Z4050,Z7383,Z546⟩,⟨Z1331,(R (R (R (R Z4846 u14 14) u78 78) u102 102) u124 124),Z1331,Z1331⟩,⟨Z2222,(R (R Z5481 u91 91) u112 112),Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R Z6702 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z735,Z4298,(R Z7522 u95 95),Z735⟩,⟨Z1565,Z4936,Z1565,Z1565⟩,⟨Z2414,(R (R Z5699 u102 102) u124 124),Z2414,Z2414⟩,⟨Z3355,(R Z6892 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,(R Z7073 u95 95),(R u68 Z167 68)⟩,⟨Z1018,(R Z4658 u112 112),Z7754,Z1018⟩,⟨(R u53 Z1885 53),Z5148,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2718 u124 124),(R Z6022 u52 52),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3881,Z7220,(R u68 Z366 68)⟩,⟨(R Z1181 u95 95),(R (R Z4783 u14 14) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2086 57),Z5312,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6426,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4106,Z7420,(R u68 Z586 68)⟩,⟨Z1365,(R (R Z4862 u14 14) u78 78),Z1365,Z1365⟩,⟨Z2243,(R (R Z5507 u91 91) u124 124),Z2243,Z2243⟩,⟨(R u121 Z3036 121),Z6758,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z767,(R Z4346 u91 91),(R Z7564 u52 52),Z767⟩,⟨(R u128 (R u96 Z1648 96) 128),Z4977,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2444,(R Z5754 u112 112),Z2444,Z2444⟩,⟨Z3417,Z6920,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z6933,(R u1 Z6 1)⟩,⟨(R Z783 u32 32),(R Z4364 u91 91),Z7578,(R Z783 u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5004,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2449 u112 112),Z5766,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3680,(R Z7080 u52 52),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4678,(R Z7770 u95 95),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),Z5161,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),Z6077,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,Z7232,(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),(R (R Z4789 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2119 121),Z5329,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z2893 128),Z6462,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z615,Z4122,Z7428,Z615⟩,⟨Z1403,(R (R Z4867 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2259,(R Z5530 u102 102),Z2259,Z2259⟩,⟨(R (R Z3074 u52 52) u64 64),Z6783,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,Z6968,(R u65 Z25 65)⟩,⟨Z885,(R Z4470 u102 102),Z7633,Z885⟩,⟨Z1752,Z5030,Z1752,Z1752⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5800 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3754,(R Z7116 u52 52),(R u65 Z218 65)⟩,⟨Z1098,(R (R Z4735 u14 14) u78 78),(R Z7840 u52 52),Z1098⟩,⟨Z1998,(R (R Z5219 u91 91) u124 124),Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z6202,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3995 u14 14) u78 78),Z7275,(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5386,Z2171,Z2171⟩,⟨(R u57 Z2927 57),(R Z6562 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4198,(R Z7458 u95 95),(R Z650 u78 78)⟩,⟨Z1478,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1478,Z1478⟩,⟨(R Z2344 u110 110),Z5582,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3199 128),Z6821,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3548,(R Z7004 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,Z4540,Z7673,Z942⟩,⟨Z1808,(R Z5058 u91 91),Z1808,Z1808⟩,⟨Z2605,Z5823,Z2605,Z2605⟩⟩,⟨⟨Z306,Z3806,Z7146,Z306⟩,⟨Z1123,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1123,Z1123⟩,⟨Z2026,Z5267,Z2026,Z2026⟩,⟨(R u117 Z2783 117),Z6294,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z514,(R (R Z4036 u14 14) u78 78),Z7337,Z514⟩,⟨Z1312,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1312,Z1312⟩,⟨Z2200,(R (R Z5448 u91 91) u102 102),Z2200,Z2200⟩,⟨(R u121 Z2945 121),Z6634,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z719,Z4258,Z7502,Z719⟩,⟨(R u96 Z1528 96),(R (R Z4900 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2403,(R Z5682 u102 102),Z2403,Z2403⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6853 u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,Z7048,(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z4596 u112 112),Z7718,(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R (R Z5095 u91 91) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z5866 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3861,Z7189,(R u4 Z339 4)⟩,⟨Z1155,(R (R (R Z4772 u14 14) u78 78) u102 102),Z1155,Z1155⟩,⟨Z2052,(R Z5294 u112 112),Z2052,Z2052⟩,⟨(R u117 Z2833 117),Z6370,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4064 u91 91),Z7400,(R u4 Z557 4)⟩,⟨Z1338,(R (R Z4851 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2230,(R Z5487 u91 91),Z2230,Z2230⟩,⟨Z2999,Z6726,Z2999,Z2999⟩⟩,⟨⟨Z744,Z4312,(R Z7533 u95 95),Z744⟩,⟨Z1570,(R Z4949 u124 124),Z1570,Z1570⟩,⟨Z2419,(R Z5725 u112 112),Z2419,Z2419⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R Z6937 u95 95),(R u1 Z11 1)⟩,⟨(R (R Z806 u78 78) u112 112),Z4378,(R Z7586 u52 52),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1692 65),Z5012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2455 46),(R Z5773 u112 112),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3686,Z7089,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),Z4692,(R Z7784 u95 95),(R u117 Z1062 117)⟩,⟨(R u46 Z1933 46),Z5167,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2736 53),Z6114,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3980 u14 14) u78 78),(R Z7239 u95 95),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R (R Z4793 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),(R Z5355 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2902 128),(R Z6498 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z625,(R Z4142 u102 102),Z7434,Z625⟩,⟨(R Z1420 u32 32),(R (R Z4871 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5541,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R Z3078 u52 52) u64 64),Z6788,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,Z6976,(R u65 Z29 65)⟩,⟨Z895,(R Z4490 u102 102),(R Z7643 u95 95),Z895⟩,⟨(R Z1763 u102 102),Z5035,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5807,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z238,Z3763,Z7123,Z238⟩,⟨Z1105,(R (R Z4740 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2007,Z5234,Z2007,Z2007⟩,⟨(R u53 Z2754 53),Z6222,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4004 u14 14) u78 78) u102 102),Z7284,(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2182,Z5393,Z2182,Z2182⟩,⟨(R u121 Z2932 121),(R Z6578 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z4218,Z7463,Z707⟩,⟨(R Z1496 u95 95),(R (R (R Z4887 u14 14) u78 78) u112 112),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 Z2349 46),Z5586,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3231,Z6826,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,Z7016,(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,Z4554,(R Z7685 u52 52),Z956⟩,⟨Z1816,Z5069,Z1816,Z1816⟩,⟨Z2610,(R Z5829 u124 124),Z2610,Z2610⟩⟩,⟨⟨Z317,Z3828,Z7160,Z317⟩,⟨Z1127,(R (R Z4758 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2030,Z5281,Z2030,Z2030⟩,⟨(R Z2805 u102 102),(R Z6316 u95 95),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z526,(R (R (R Z4040 u14 14) u78 78) u124 124),(R Z7353 u95 95),Z526⟩,⟨Z1319,(R (R (R Z4839 u14 14) u78 78) u102 102),Z1319,Z1319⟩,⟨Z2212,(R Z5456 u91 91),Z2212,Z2212⟩,⟨(R u57 Z2949 57),Z6662,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z723,Z4274,(R Z7510 u52 52),Z723⟩,⟨Z1535,(R Z4914 u112 112),Z1535,Z1535⟩,⟨Z2407,(R (R Z5687 u102 102) u112 112),Z2407,Z2407⟩,⟨Z3331,(R Z6872 u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3606,Z7065,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),Z4616,(R Z7730 u52 52),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z5103 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,Z5923,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3873,Z7196,(R u4 Z346 4)⟩,⟨Z1167,(R (R Z4776 u14 14) u78 78),Z1167,Z1167⟩,⟨(R (R Z2077 u102 102) u112 112),Z5303,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u117 Z2844 117),Z6402,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4084,Z7406,(R u4 Z564 4)⟩,⟨Z1343,(R (R Z4855 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2236,(R (R Z5493 u91 91) u112 112),Z2236,Z2236⟩,⟨(R u57 Z3003 57),Z6745,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z753,(R Z4328 u91 91),Z7540,Z753⟩,⟨(R Z1574 u32 32),(R (R Z4959 u91 91) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2426,Z5731,Z2426,Z2426⟩,⟨Z3384,(R Z6908 u95 95),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z6944 u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4390,(R Z7599 u95 95),(R u65 Z843 65)⟩,⟨Z1706,Z5020,Z1706,Z1706⟩,⟨Z2461,Z5788,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z193 1),Z3696,(R Z7098 u95 95),(R u1 Z193 1)⟩,⟨(R u117 Z1069 117),Z4708,(R (R Z7794 u52 52) u95 95),(R u117 Z1069 117)⟩,⟨(R u46 Z1941 46),(R Z5191 u124 124),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u117 Z2741 117),Z6138,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3987 u14 14) u78 78),(R Z7248 u95 95),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2138,(R Z5361 u102 102),Z2138,Z2138⟩,⟨Z2908,Z6509,Z2908,Z2908⟩⟩,⟨⟨Z640,Z4166,Z7441,Z640⟩,⟨Z1447,(R (R Z4875 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2295,(R Z5563 u124 124),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6798,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,Z6982,(R u65 Z33 65)⟩,⟨Z911,(R Z4508 u102 102),(R Z7650 u52 52),Z911⟩,⟨Z1782,(R Z5040 u112 112),Z1782,Z1782⟩,⟨(R Z2581 u52 52),(R Z5814 u124 124),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z275 u78 78),Z3780,Z7132,(R Z275 u78 78)⟩,⟨Z1114,(R (R Z4745 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2012,(R Z5252 u102 102),Z2012,Z2012⟩,⟨(R u53 Z2758 53),Z6238,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z476,(R (R Z4018 u14 14) u78 78),(R Z7298 u95 95),Z476⟩,⟨Z1289,(R (R Z4815 u14 14) u78 78),Z1289,Z1289⟩,⟨Z2186,(R Z5401 u112 112),Z2186,Z2186⟩,⟨(R u121 Z2937 121),(R Z6592 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z711,Z4234,(R Z7472 u52 52),Z711⟩,⟨Z1500,(R (R Z4892 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u46 Z2354 46),(R Z5658 u102 102),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3235 u64 64),Z6836,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3579,Z7028,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u91 91),Z4566,Z7692,(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z5077,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2635 u52 52),(R Z5839 u112 112),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z327,Z3835,Z7173,Z327⟩,⟨Z1134,(R (R Z4762 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2036,Z5286,Z2036,Z2036⟩,⟨(R u53 Z2809 53),Z6330,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4046 u14 14) u78 78),(R Z7365 u95 95),(R Z543 u91 91)⟩,⟨Z1328,(R (R (R Z4843 u14 14) u78 78) u102 102),Z1328,Z1328⟩,⟨Z2219,(R Z5477 u91 91),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6677,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z731,(R Z4286 u112 112),Z7516,Z731⟩,⟨Z1544,(R Z4930 u112 112),Z1544,Z1544⟩,⟨Z2411,(R (R Z5695 u102 102) u124 124),Z2411,Z2411⟩,⟨Z3351,Z6886,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,Z7070,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z4638 u124 124),(R Z7738 u95 95),(R u68 Z1013 68)⟩,⟨Z1871,(R Z5130 u102 102),Z1871,Z1871⟩,⟨Z2715,Z5986,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z353 4),Z3877,Z7209,(R u4 Z353 4)⟩,⟨Z1178,(R (R Z4780 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z2081 u112 112),Z5309,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u117 Z2848 117),Z6418,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4094 u112 112),(R Z7414 u95 95),(R u68 Z580 68)⟩,⟨Z1358,(R (R Z4859 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2240,(R Z5501 u91 91),Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z6753,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z757 u95 95),(R Z4338 u91 91),Z7554,(R Z757 u95 95)⟩,⟨(R u96 Z1643 96),(R Z4967 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2441,(R Z5737 u112 112),Z2441,Z2441⟩,⟨Z3412,(R Z6915 u52 52),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,Z6961,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4410 u124 124),Z7618,(R u65 Z854 65)⟩,⟨Z1734,(R Z5026 u124 124),Z1734,Z1734⟩,⟨(R u46 Z2469 46),Z5794,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3735,Z7108,(R u65 Z208 65)⟩,⟨Z1087,(R Z4726 u124 124),(R Z7810 u52 52),Z1087⟩,⟨Z1982,(R (R Z5210 u91 91) u102 102),Z1982,Z1982⟩,⟨(R u117 Z2745 117),Z6182,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z7262 u95 95),(R u65 Z422 65)⟩,⟨Z1231,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1231,Z1231⟩,⟨Z2151,Z5371,Z2151,Z2151⟩,⟨(R u57 Z2918 57),(R Z6526 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4182,Z7448,(R Z646 u78 78)⟩,⟨Z1470,(R (R Z4879 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2321,(R Z5570 u112 112),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6804 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3543,(R Z6992 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z916,Z4524,(R (R Z7658 u52 52) u95 95),Z916⟩,⟨Z1799,Z5052,Z1799,Z1799⟩,⟨Z2598,(R Z5818 u112 112),Z2598,Z2598⟩⟩,⟨⟨Z281,Z3789,(R Z7139 u95 95),Z281⟩,⟨Z1119,(R (R Z4749 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2021,Z5260,Z2021,Z2021⟩,⟨(R u53 Z2762 53),Z6270,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z7305 u52 52),(R Z491 u78 78)⟩,⟨Z1302,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1302,Z1302⟩,⟨Z2191,(R (R Z5424 u91 91) u112 112),Z2191,Z2191⟩,⟨(R u121 Z2941 121),Z6610,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z715,Z4248,Z7480,Z715⟩,⟨Z1518,(R (R Z4896 u14 14) u78 78),Z1518,Z1518⟩,⟨(R u46 Z2362 46),(R (R Z5669 u102 102) u124 124),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u128 Z3245 128),Z6845,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3586,Z7042,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z4582,(R Z7700 u95 95),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z5084,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,(R (R Z5851 u112 112) u124 124),Z2660,Z2660⟩⟩,⟨⟨Z332,Z3854,Z7183,Z332⟩,⟨Z1138,(R (R Z4767 u14 14) u78 78),Z1138,Z1138⟩,⟨Z2044,Z5290,Z2044,Z2044⟩,⟨(R u53 Z2819 53),Z6350,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4054,Z7385,(R u4 Z548 4)⟩,⟨Z1334,(R (R (R Z4847 u14 14) u78 78) u102 102),Z1334,Z1334⟩,⟨Z2223,(R Z5482 u91 91),Z2223,Z2223⟩,⟨(R u121 Z2980 121),Z6716,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z736,(R Z4302 u124 124),Z7525,Z736⟩,⟨Z1566,Z4938,Z1566,Z1566⟩,⟨Z2415,(R Z5707 u102 102),Z2415,Z2415⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,Z7075,(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4662 u112 112) u124 124),Z7756,Z1023⟩,⟨(R u117 Z1909 117),(R Z5150 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z6050,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,Z7221,(R u68 Z367 68)⟩,⟨Z1182,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5313 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6430,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4108,(R Z7421 u52 52),(R u68 Z587 68)⟩,⟨Z1367,(R (R Z4863 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2245,(R Z5508 u91 91),Z2245,Z2245⟩,⟨(R u121 Z3037 121),Z6759,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4350 u91 91),Z7568,(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),Z4978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2445,Z5759,Z2445,Z2445⟩,⟨Z3418,(R Z6923 u95 95),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,Z6934,(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4366 u91 91),(R Z7579 u95 95),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5005 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u112 112),(R Z5768 u112 112),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3682,Z7083,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4682 u124 124),(R Z7771 u95 95),(R u117 Z1056 117)⟩,⟨(R Z1919 u102 102),(R Z5162 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2731 53),Z6078,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3915 u91 91),Z7235,(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R (R Z4790 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5333 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2894 128),Z6469,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z620 u14 14),Z4126,Z7429,(R Z620 u14 14)⟩,⟨Z1404,(R (R Z4868 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2264,Z5534,Z2264,Z2264⟩,⟨(R Z3075 u64 64),(R Z6784 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z6971,(R u65 Z26 65)⟩,⟨Z888,(R Z4474 u102 102),(R Z7634 u95 95),Z888⟩,⟨(R Z1760 u102 102),Z5032,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5801 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R Z7119 u95 95),(R u65 Z219 65)⟩,⟨Z1100,(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z7846 u52 52),Z1100⟩,⟨Z2001,(R Z5228 u112 112),Z2001,Z2001⟩,⟨(R u117 Z2751 117),Z6206,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3996 u14 14) u78 78),Z7278,(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,Z5388,Z2176,Z2176⟩,⟨(R u57 Z2928 57),(R Z6570 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z651,(R Z4206 u102 102),(R (R Z7459 u52 52) u95 95),Z651⟩,⟨Z1479,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1479,Z1479⟩,⟨(R Z2345 u110 110),Z5583,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3209 u110 110),Z6822,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R Z7006 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z943,(R Z4544 u124 124),Z7675,Z943⟩,⟨Z1813,Z5059,Z1813,Z1813⟩,⟨Z2607,Z5824,Z2607,Z2607⟩⟩,⟨⟨Z310,Z3823,(R Z7150 u52 52),Z310⟩,⟨Z1124,(R (R Z4754 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2027,Z5268,Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z6298,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z515,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7340,Z515⟩,⟨Z1313,(R (R Z4824 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2207,(R (R Z5450 u91 91) u102 102),Z2207,Z2207⟩,⟨Z2946,Z6642,Z2946,Z2946⟩⟩,⟨⟨Z720,(R Z4266 u102 102),Z7506,Z720⟩,⟨(R u96 Z1530 96),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2404,(R Z5683 u102 102),Z2404,Z2404⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z6854 u52 52) u95 95),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,(R Z7051 u52 52),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),Z4606,Z7720,(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5098 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z5868,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z340 4),Z3862,Z7190,(R u4 Z340 4)⟩,⟨Z1158,(R (R Z4773 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2053,(R Z5296 u112 112),Z2053,Z2053⟩,⟨(R u117 Z2835 117),Z6374,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4066,Z7401,(R u4 Z560 4)⟩,⟨Z1339,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2233,(R (R Z5488 u91 91) u112 112),Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z746,(R Z4314 u91 91),(R Z7534 u95 95),Z746⟩,⟨Z1571,Z4951,Z1571,Z1571⟩,⟨Z2420,Z5726,Z2420,Z2420⟩,⟨Z3378,Z6904,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z6940,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4380,(R Z7588 u95 95),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5014 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2456 46),Z5781,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3689,Z7090,(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z4698 u124 124),(R (R Z7785 u52 52) u95 95),(R u117 Z1064 117)⟩,⟨(R u46 Z1935 46),(R Z5176 u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2737 117),Z6118,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3982 u14 14) u78 78),Z7242,(R u1 Z392 1)⟩,⟨(R u96 Z1216 96),(R (R Z4794 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),(R (R Z5356 u102 102) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2903 128),Z6501,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z637,Z4150,(R Z7435 u95 95),Z637⟩,⟨(R u96 Z1431 96),(R (R Z4872 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5544 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6790,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z6977,(R u65 Z30 65)⟩,⟨Z897,(R Z4498 u102 102),Z7646,Z897⟩,⟨(R Z1764 u102 102),(R Z5036 u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5808 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z244,Z3775,(R Z7126 u52 52),Z244⟩,⟨Z1107,(R (R Z4742 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2008,(R Z5247 u102 102),Z2008,Z2008⟩,⟨(R u53 Z2755 53),(R Z6226 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4008 u14 14) u78 78),(R Z7290 u52 52),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),(R Z5397 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2933 121),(R Z6579 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z708,(R Z4226 u112 112),(R Z7466 u52 52),Z708⟩,⟨(R Z1497 u95 95),(R (R (R Z4888 u14 14) u78 78) u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2350 46),(R Z5655 u102 102),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3232 u64 64),(R Z6827 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7022,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u91 91),Z4558,(R Z7688 u95 95),(R Z964 u91 91)⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨Z2611,Z5830,Z2611,Z2611⟩⟩,⟨⟨Z321,Z3829,(R Z7161 u52 52),Z321⟩,⟨Z1128,(R (R Z4759 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2032,(R Z5282 u124 124),Z2032,Z2032⟩,⟨Z2806,Z6318,Z2806,Z2806⟩⟩,⟨⟨Z532,(R (R Z4042 u14 14) u78 78),Z7357,Z532⟩,⟨Z1320,(R (R (R Z4840 u14 14) u78 78) u102 102),Z1320,Z1320⟩,⟨Z2214,(R Z5463 u91 91),Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R Z6665 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,Z4276,Z7512,Z724⟩,⟨(R u96 Z1537 96),Z4920,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2408,(R (R Z5691 u102 102) u112 112),Z2408,Z2408⟩,⟨Z3337,Z6875,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3611,(R Z7066 u52 52),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z4622 u112 112),(R Z7733 u95 95),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R Z5108 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,(R Z5947 u52 52),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z347 4),Z3874,Z7197,(R u4 Z347 4)⟩,⟨Z1174,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1174,Z1174⟩,⟨(R (R Z2078 u102 102) u112 112),Z5305,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u117 Z2845 117),Z6406,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4088,Z7408,(R u4 Z566 4)⟩,⟨Z1346,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1346,Z1346⟩,⟨Z2237,(R Z5497 u91 91),Z2237,Z2237⟩,⟨(R u57 Z3010 57),(R Z6746 u52 52),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4330 u91 91),(R Z7544 u52 52),(R Z754 u95 95)⟩,⟨(R Z1576 u32 32),(R (R Z4963 u91 91) u124 124),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2438,(R Z5732 u112 112),Z2438,Z2438⟩,⟨Z3385,Z6911,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,Z6949,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4394 u112 112),(R Z7600 u95 95),(R u65 Z845 65)⟩,⟨Z1712,Z5021,Z1712,Z1712⟩,⟨Z2463,(R Z5789 u112 112),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z202 65),Z3719,Z7100,(R u65 Z202 65)⟩,⟨Z1070,Z4714,(R Z7801 u52 52),Z1070⟩,⟨(R u46 Z1942 46),Z5192,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2742 117),Z6146,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3988 u14 14) u78 78),Z7251,(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),(R (R Z4798 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2140,Z5363,Z2140,Z2140⟩,⟨(R u57 Z2914 57),Z6510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z641,Z4171,(R Z7442 u52 52),Z641⟩,⟨Z1450,(R (R (R Z4876 u14 14) u78 78) u112 112),Z1450,Z1450⟩,⟨(R u46 Z2299 46),Z5565,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6800,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R Z6983 u95 95),(R u65 Z34 65)⟩,⟨Z913,Z4516,(R Z7654 u95 95),Z913⟩,⟨Z1787,(R Z5041 u112 112),Z1787,Z1787⟩,⟨(R Z2582 u52 52),(R Z5815 u124 124),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3784,Z7134,(R (R Z276 u78 78) u102 102)⟩,⟨Z1115,(R (R Z4746 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2013,(R Z5254 u102 102),Z2013,Z2013⟩,⟨(R u53 Z2759 53),Z6242,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z482,(R (R Z4020 u14 14) u78 78),Z7301,Z482⟩,⟨Z1290,(R (R Z4816 u14 14) u78 78),Z1290,Z1290⟩,⟨(R Z2187 u110 110),(R Z5402 u112 112),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2938 121),(R (R Z6594 u52 52) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z712,Z4238,Z7474,Z712⟩,⟨Z1505,(R (R Z4893 u14 14) u78 78),Z1505,Z1505⟩,⟨(R u46 Z2356 46),(R (R Z5660 u102 102) u124 124),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3237,(R Z6837 u52 52),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3581,(R Z7029 u52 52),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u91 91),Z4570,Z7694,(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z5078,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R Z5842 u112 112),Z2639,Z2639⟩⟩,⟨⟨Z328,Z3837,Z7176,Z328⟩,⟨Z1135,(R (R Z4764 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2038,Z5287,Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6338,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4047 u14 14) u78 78),(R Z7367 u95 95),(R Z544 u91 91)⟩,⟨Z1329,(R (R (R Z4844 u14 14) u78 78) u102 102),Z1329,Z1329⟩,⟨Z2220,(R (R Z5478 u91 91) u124 124),Z2220,Z2220⟩,⟨(R u121 Z2977 121),Z6678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z732,Z4290,Z7517,Z732⟩,⟨(R Z1551 u78 78),Z4933,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2412,(R Z5696 u102 102),Z2412,Z2412⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3635,Z7071,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4650 u112 112),(R (R Z7739 u52 52) u95 95),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R (R Z5131 u102 102) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),Z5998,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R Z7213 u52 52),(R u68 Z361 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z4781 u14 14) u78 78) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5310 u124 124),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2857,Z6422,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z581 68),(R Z4096 u112 112),Z7417,(R u68 Z581 68)⟩,⟨Z1363,(R (R Z4860 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2241,(R Z5504 u91 91),Z2241,Z2241⟩,⟨(R u57 Z3014 57),(R Z6755 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z758,(R (R Z4342 u91 91) u112 112),(R Z7555 u52 52),Z758⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z4972 u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2442,Z5748,Z2442,Z2442⟩,⟨Z3413,Z6917,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6964,(R u65 Z22 65)⟩,⟨Z859,Z4414,Z7620,Z859⟩,⟨Z1740,Z5027,Z1740,Z1740⟩,⟨Z2472,Z5795,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R Z7109 u95 95),(R u65 Z212 65)⟩,⟨Z1088,(R Z4728 u124 124),(R Z7821 u52 52),Z1088⟩,⟨Z1984,(R Z5214 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R (R Z7263 u52 52) u95 95),(R u65 Z424 65)⟩,⟨Z1235,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨(R u46 Z2154 46),(R Z5375 u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2920 57),(R Z6534 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4193 u91 91),Z7450,(R Z647 u78 78)⟩,⟨Z1471,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1471,Z1471⟩,⟨Z2334,(R Z5571 u112 112),Z2334,Z2334⟩,⟨Z3158,Z6812,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3545,Z6995,(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z4526 u112 112),Z7661,Z917⟩,⟨Z1802,Z5053,Z1802,Z1802⟩,⟨Z2599,(R Z5819 u112 112),Z2599,Z2599⟩⟩,⟨⟨Z301,Z3792,(R Z7140 u95 95),Z301⟩,⟨Z1120,(R (R Z4750 u14 14) u78 78),Z1120,Z1120⟩,⟨Z2023,(R Z5261 u112 112),Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z6282,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4026 u14 14) u78 78),Z7317,(R Z492 u78 78)⟩,⟨Z1305,(R (R Z4820 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2194,(R Z5427 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z6618,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z716,Z4250,(R Z7481 u52 52),Z716⟩,⟨(R Z1522 u32 32),(R (R Z4897 u14 14) u78 78),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u46 Z2365 46),(R Z5670 u102 102),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3263 u95 95),(R Z6846 u52 52),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,(R Z7044 u95 95),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4586,(R Z7702 u95 95),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5087,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R Z5852 u112 112),Z2661,Z2661⟩⟩,⟨⟨Z333,Z3858,Z7185,Z333⟩,⟨Z1146,(R (R Z4768 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2046,Z5291,Z2046,Z2046⟩,⟨(R u53 Z2820 53),Z6358,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4058,(R Z7386 u52 52),(R u4 Z551 4)⟩,⟨Z1335,(R (R (R Z4848 u14 14) u78 78) u102 102),Z1335,Z1335⟩,⟨Z2224,(R Z5483 u91 91),Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6717,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z738,Z4306,Z7526,Z738⟩,⟨Z1567,(R Z4945 u112 112),Z1567,Z1567⟩,⟨Z2416,(R Z5718 u112 112),Z2416,Z2416⟩,⟨Z3359,(R Z6899 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3645,Z7076,(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4666 u112 112),(R Z7757 u52 52),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),(R Z5154 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2725 53),Z6054,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,Z7227,(R u68 Z371 68)⟩,⟨Z1186,(R (R Z4785 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u121 Z2112 121),(R (R Z5320 u91 91) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2883 u64 64),Z6438,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4110 u124 124),Z7423,(R u68 Z590 68)⟩,⟨Z1394,(R (R Z4864 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2248,(R Z5521 u102 102),Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z6776,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4354 u91 91),Z7572,(R Z780 u14 14)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z4991 u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2446,Z5760,Z2446,Z2446⟩,⟨Z3420,Z6927,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3428,Z6935,(R u1 Z9 1)⟩,⟨(R u96 Z790 96),(R Z4368 u91 91),Z7582,(R u96 Z790 96)⟩,⟨(R u1 Z1668 1),Z5008,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2451 u112 112),(R Z5770 u112 112),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3683,Z7084,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z4686,(R Z7779 u95 95),(R u117 Z1058 117)⟩,⟨Z1925,Z5163,Z1925,Z1925⟩,⟨(R u53 Z2732 53),(R Z6094 u52 52),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,(R (R Z3976 u14 14) u78 78),(R Z7236 u52 52),Z384⟩,⟨(R u96 Z1210 96),(R (R Z4791 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2123 121),Z5339,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2899 128),(R Z6486 u52 52),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4130 u91 91),Z7431,(R Z622 u14 14)⟩,⟨Z1410,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1410,Z1410⟩,⟨Z2270,(R Z5535 u112 112),Z2270,Z2270⟩,⟨(R Z3076 u52 52),Z6785,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,Z6972,(R u65 Z27 65)⟩,⟨Z892,(R Z4482 u102 102),Z7637,Z892⟩,⟨(R Z1761 u102 102),(R Z5033 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5805,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3761,Z7120,Z225⟩,⟨Z1101,(R (R Z4737 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2004,Z5231,Z2004,Z2004⟩,⟨(R u117 Z2752 117),Z6210,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,(R (R (R Z4002 u14 14) u78 78) u102 102),Z7280,Z436⟩,⟨(R u121 Z1270 121),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z5390 u112 112),Z2177,Z2177⟩,⟨(R u57 Z2929 57),(R Z6574 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4210,Z7461,Z705⟩,⟨Z1481,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1481,Z1481⟩,⟨(R Z2346 u110 110),(R Z5584 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R (R Z7007 u52 52) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z944,Z4546,(R Z7676 u52 52),Z944⟩,⟨Z1814,Z5064,Z1814,Z1814⟩,⟨Z2608,(R Z5825 u124 124),Z2608,Z2608⟩⟩,⟨⟨Z315,Z3826,(R Z7156 u52 52),Z315⟩,⟨Z1125,(R (R (R Z4756 u14 14) u78 78) u102 102),Z1125,Z1125⟩,⟨Z2028,(R Z5274 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2786 117),Z6302,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,(R (R (R Z4038 u14 14) u78 78) u124 124),(R Z7341 u52 52),Z517⟩,⟨Z1316,(R (R Z4825 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2208,(R (R (R Z5451 u91 91) u102 102) u124 124),Z2208,Z2208⟩,⟨(R u57 Z2947 57),(R Z6646 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z721,(R Z4268 u102 102),Z7507,Z721⟩,⟨Z1531,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1531,Z1531⟩,⟨Z2405,(R (R Z5684 u102 102) u124 124),Z2405,Z2405⟩,⟨Z3317,(R Z6861 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3599,Z7061,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z4610 u124 124),(R Z7721 u52 52),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5100 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,(R Z5872 u124 124),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3866,Z7191,(R u4 Z341 4)⟩,⟨Z1161,(R (R Z4774 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2062,(R Z5297 u112 112),Z2062,Z2062⟩,⟨(R u117 Z2836 117),Z6378,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4074 u102 102),(R Z7402 u95 95),(R u4 Z561 4)⟩,⟨Z1340,(R (R Z4853 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2234,(R (R Z5489 u91 91) u112 112),Z2234,Z2234⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z749,(R (R Z4322 u91 91) u102 102),(R Z7536 u95 95),Z749⟩,⟨Z1572,(R (R Z4954 u91 91) u102 102),Z1572,Z1572⟩,⟨Z2421,Z5728,Z2421,Z2421⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z6941,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4382,Z7591,(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5018 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2458 46),(R Z5783 u124 124),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3690,(R Z7093 u52 52),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z4702,(R Z7788 u95 95),(R u117 Z1065 117)⟩,⟨Z1937,(R Z5177 u112 112),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6126,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3984 u14 14) u78 78),Z7243,(R u1 Z395 1)⟩,⟨(R u96 Z1217 96),(R (R Z4795 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2136,(R Z5357 u102 102),Z2136,Z2136⟩,⟨Z2904,Z6502,Z2904,Z2904⟩⟩,⟨⟨Z638,Z4158,Z7438,Z638⟩,⟨(R u96 Z1432 96),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5555,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6791 u52 52),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z6979,(R u65 Z31 65)⟩,⟨Z899,(R (R Z4502 u102 102) u124 124),Z7647,Z899⟩,⟨Z1765,(R Z5037 u112 112),Z1765,Z1765⟩,⟨Z2560,Z5809,Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3776,(R Z7128 u95 95),(R Z249 u14 14)⟩,⟨Z1108,(R (R Z4743 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2010,(R Z5250 u102 102),Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z6234,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4010 u14 14) u78 78),Z7295,(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),(R (R (R Z4812 u14 14) u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2184 u110 110),(R Z5398 u112 112),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2934 121),(R Z6582 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z709,(R Z4228 u112 112),Z7468,Z709⟩,⟨Z1498,(R (R Z4890 u14 14) u78 78),Z1498,Z1498⟩,⟨(R u46 Z2351 46),(R (R Z5656 u102 102) u112 112),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3233 u64 64),Z6833,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z7024,(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4562 u112 112),Z7689,Z966⟩,⟨Z1818,(R Z5073 u91 91),Z1818,Z1818⟩,⟨Z2613,(R Z5836 u124 124),Z2613,Z2613⟩⟩,⟨⟨Z322,Z3830,Z7164,Z322⟩,⟨Z1129,(R (R Z4760 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2033,Z5283,Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z6325,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4044 u14 14) u78 78),Z7359,(R Z540 u91 91)⟩,⟨Z1322,(R (R (R Z4841 u14 14) u78 78) u102 102),Z1322,Z1322⟩,⟨Z2216,(R (R Z5466 u91 91) u112 112),Z2216,Z2216⟩,⟨(R u57 Z2951 57),(R Z6666 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z725,Z4278,(R Z7513 u95 95),Z725⟩,⟨(R u96 Z1539 96),(R Z4925 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2409,(R Z5693 u102 102),Z2409,Z2409⟩,⟨Z3339,(R Z6881 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,Z7068,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z4624 u112 112),(R Z7735 u95 95),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z5111,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u124 124),Z5970,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,Z7199,(R u4 Z351 4)⟩,⟨(R Z1176 u95 95),(R (R Z4778 u14 14) u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2079 u102 102),Z5306,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2846 117),Z6410,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4090,(R Z7409 u52 52),(R u68 Z574 68)⟩,⟨Z1347,(R (R Z4857 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2238,(R Z5499 u91 91),Z2238,Z2238⟩,⟨(R u57 Z3011 57),Z6750,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z755 u95 95),(R Z4332 u91 91),(R Z7550 u52 52),(R Z755 u95 95)⟩,⟨(R Z1577 u32 32),(R Z4964 u91 91),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2439,(R Z5734 u112 112),Z2439,Z2439⟩,⟨Z3386,Z6912,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R Z6957 u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4398,(R Z7602 u95 95),(R u65 Z849 65)⟩,⟨Z1726,(R Z5022 u112 112),Z1726,Z1726⟩,⟨(R u46 Z2465 46),Z5790,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R Z7105 u52 52),(R u65 Z206 65)⟩,⟨Z1076,(R Z4722 u124 124),(R Z7806 u52 52),Z1076⟩,⟨(R u46 Z1944 46),(R Z5201 u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2743 117),(R Z6162 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z7259 u95 95),(R u65 Z418 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u46 Z2147 46),(R Z5366 u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2916 57),Z6514,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4174,(R Z7444 u95 95),Z644⟩,⟨Z1459,(R (R Z4877 u14 14) u78 78),Z1459,Z1459⟩,⟨(R u46 Z2302 46),(R Z5566 u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6801,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z6986,Z35⟩,⟨Z914,Z4520,(R Z7655 u95 95),Z914⟩,⟨Z1789,Z5045,Z1789,Z1789⟩,⟨Z2585,Z5816,Z2585,Z2585⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3786,(R Z7135 u52 52),(R (R Z279 u78 78) u102 102)⟩,⟨Z1116,(R (R Z4747 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2014,(R (R Z5255 u102 102) u124 124),Z2014,Z2014⟩,⟨(R u53 Z2760 53),(R Z6260 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4021 u14 14) u78 78) u112 112),Z7302,(R Z487 u78 78)⟩,⟨Z1299,(R (R Z4817 u14 14) u78 78),Z1299,Z1299⟩,⟨(R Z2188 u110 110),Z5417,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2939 121),Z6602,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R Z4242 u124 124),Z7476,Z713⟩,⟨Z1507,(R (R Z4894 u14 14) u78 78),Z1507,Z1507⟩,⟨(R u46 Z2359 46),(R Z5661 u102 102),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u128 Z3242 128),(R Z6839 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3583,(R Z7034 u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,Z4574,(R Z7695 u52 52),Z970⟩,⟨(R u4 Z1831 4),Z5079,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z5845 u112 112),Z2648,Z2648⟩⟩,⟨⟨Z329,Z3839,(R Z7179 u95 95),Z329⟩,⟨Z1136,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1136,Z1136⟩,⟨Z2040,Z5288,Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z6340,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4048 u14 14) u78 78),(R (R Z7368 u52 52) u95 95),(R Z545 u91 91)⟩,⟨Z1330,(R (R (R Z4845 u14 14) u78 78) u102 102),Z1330,Z1330⟩,⟨Z2221,(R Z5479 u91 91),Z2221,Z2221⟩,⟨(R u121 Z2978 121),(R Z6682 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4294,(R Z7520 u52 52),Z733⟩,⟨Z1564,(R Z4934 u124 124),Z1564,Z1564⟩,⟨Z2413,(R Z5698 u102 102),Z2413,Z2413⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,Z7072,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4654 u112 112),(R Z7746 u52 52),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R Z5136 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),Z6006,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,Z7217,(R u68 Z365 68)⟩,⟨(R Z1180 u95 95),(R (R Z4782 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2083,(R Z5311 u124 124),Z2083,Z2083⟩,⟨Z2859,Z6425,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),Z4100,Z7418,(R u68 Z583 68)⟩,⟨Z1364,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1364,Z1364⟩,⟨Z2242,(R (R Z5506 u91 91) u124 124),Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6757,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z765,(R (R Z4344 u91 91) u112 112),(R Z7559 u52 52),Z765⟩,⟨(R u128 (R u96 Z1647 96) 128),Z4975,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2443,Z5752,Z2443,Z2443⟩,⟨Z3415,Z6919,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6965,(R u65 Z23 65)⟩,⟨Z864,Z4416,(R Z7621 u52 52),Z864⟩,⟨Z1741,Z5028,Z1741,Z1741⟩,⟨(R Z2479 u64 64),(R Z5796 u112 112),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3741,Z7111,(R u65 Z213 65)⟩,⟨Z1090,(R (R Z4733 u14 14) u78 78),Z7834,Z1090⟩,⟨Z1986,(R (R Z5215 u91 91) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2748 117),Z6194,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3993 u14 14) u78 78),Z7266,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z5378,Z2164,Z2164⟩,⟨(R u57 Z2921 57),Z6538,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4194 u91 91),(R Z7455 u95 95),(R Z648 u78 78)⟩,⟨Z1472,(R (R Z4881 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2336,Z5573,Z2336,Z2336⟩,⟨(R Z3180 u64 64),Z6818,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,Z6996,(R u4 (R u1 Z39 1) 4)⟩,⟨Z935,(R Z4528 u112 112),(R Z7665 u52 52),Z935⟩,⟨Z1803,(R Z5054 u124 124),Z1803,Z1803⟩,⟨Z2601,(R Z5821 u112 112),Z2601,Z2601⟩⟩,⟨⟨Z302,Z3801,(R Z7142 u95 95),Z302⟩,⟨Z1121,(R (R Z4751 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2024,Z5263,Z2024,Z2024⟩,⟨(R u117 Z2780 117),Z6284,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R (R Z4028 u14 14) u78 78),(R Z7323 u95 95),Z493⟩,⟨Z1310,(R (R Z4821 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2196,(R (R Z5428 u91 91) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z6622 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z717,Z4252,(R Z7486 u52 52),Z717⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z4898 u14 14) u78 78) u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2401,(R (R Z5677 u102 102) u124 124),Z2401,Z2401⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6850 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,Z7046,(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4592,(R (R Z7703 u52 52) u95 95),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5088 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,Z5862,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3859,(R Z7186 u52 52),Z334⟩,⟨Z1151,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨Z2047,(R Z5292 u112 112),Z2047,Z2047⟩,⟨(R u53 Z2821 53),Z6362,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4060,(R Z7395 u52 52),(R u4 Z554 4)⟩,⟨Z1336,(R (R Z4849 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2225,(R Z5484 u91 91),Z2225,Z2225⟩,⟨(R u121 Z2982 121),Z6721,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z740,Z4308,Z7528,Z740⟩,⟨Z1568,Z4947,Z1568,Z1568⟩,⟨Z2417,Z5721,Z2417,Z2417⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3647,Z7077,(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R Z4671 u112 112),Z7760,(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z5158 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z6058,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R Z7229 u95 95),(R u68 Z372 68)⟩,⟨Z1198,(R (R (R Z4787 u14 14) u78 78) u102 102),Z1198,Z1198⟩,⟨(R u121 Z2115 121),(R Z5325 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6442 u52 52),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4114,Z7424,(R u68 Z592 68)⟩,⟨Z1396,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1396,Z1396⟩,⟨Z2254,(R (R Z5525 u102 102) u112 112),Z2254,Z2254⟩,⟨(R (R Z3050 u91 91) u124 124),Z6779,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4358 u91 91) u124 124),Z7575,(R (R Z781 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z4995 u102 102) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2447,(R Z5761 u112 112),Z2447,Z2447⟩,⟨Z3422,Z6929,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34068 ok34068)
