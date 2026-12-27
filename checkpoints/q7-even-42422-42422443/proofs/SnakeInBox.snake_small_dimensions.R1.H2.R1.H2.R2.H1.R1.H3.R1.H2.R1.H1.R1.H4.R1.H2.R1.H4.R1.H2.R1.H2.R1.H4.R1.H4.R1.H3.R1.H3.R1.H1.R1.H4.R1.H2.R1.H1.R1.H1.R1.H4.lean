import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263642062906) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 837765196658720814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 5903633721598635327502) (lf 7047028805) (lf 7047028805)) (node (lf 2023603) (lf 122060556189758) (lf 2023603) (lf 2023603))) (node (node (lf 1812062219) (lf 113254932398108) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 918836585008037946) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 7969714097152671875092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3277079)) (node (node (lf 1204243) (lf 1035941170838618140) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 119854284357716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8191327264458147414166) (lf 999913476552523798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457359)) (node (node (lf 50031738740763) (lf 6443139102) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 120960775381080) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 7969849211738563002400) (lf 131407277777063) (lf 131407277777063)) (lf 3441023))) (node (node (node (lf 1335435) (lf 6443139077) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 981880384734838830) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 7969687072256372719630) (lf 6107537483) (lf 6107537483)) (lf 66528440295481)) (node (node (lf 81000834017446539126980612) (lf 981879282806915100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 8043744288718243676218) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912791199944) (lf 990895282047123476) (lf 114912791199944) (lf 114912791199944)) (lf 3309861)) (node (node (lf 46732801187861) (lf 119853210615836) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096216887446) (lf 117656200675414) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103972048137830297449857048) (lf 999887088541499418) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3391835)) (node (node (lf 33537050976269) (lf 126451354222622) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548465) (lf 5682272791614206427148) (lf 1548465) (lf 1548465)) (node (lf 15638257865) (lf 7674692301558441803812) (lf 15638257865) (lf 15638257865)) (lf 8926265372))) (node (node (node (lf 188423) (lf 117656804900950) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 918833286473154612) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 7674638246268285353998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 14093884496544902529086)) (node (node (lf 81605370651179753903570950) (lf 918833285130780700) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11216124826914660876304) (lf 102262635364410) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 6493947550754970746902) (lf 48933972369477) (lf 48933972369477)) (lf 3309873)) (node (node (lf 10256777031044749778950) (lf 918829986595848222) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1515673) (lf 8456700000) (lf 1515673) (lf 1515673)) (node (lf 122610245001371) (lf 990895282449776666) (lf 122610245001371) (lf 122610245001371)) (lf 3457383)) (node (node (lf 10551816850933027127310) (lf 918828890037256236) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 46734412161093) (lf 990879888347234316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194637) (lf 7969840213335401267248) (lf 7584194637) (lf 7584194637)) (lf 113258757996574))) (node (node (node (lf 1187975) (lf 126451891093509) (lf 1187975) (lf 1187975)) (node (lf 59926403915789) (lf 963869284760207412) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609573945547) (lf 6789077440436839301140) (lf 122609573945547) (lf 122609573945547)) (lf 3326221)) (node (node (lf 2214731789) (lf 1035930175722176540) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 112157703012428) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 8560009908611962896406) (lf 122610110882003) (lf 122610110882003)) (lf 3547567)) (node (node (lf 5973155865) (lf 102262098051102) (lf 5973155865) (lf 5973155865)) (node (lf 855786745484361882) (lf 846773495223779376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401054597152) (lf 1044957169676255258) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473779)) (node (node (lf 88253503491431971867082756) (lf 94566456492076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 7969849200743446724620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040714415) (lf 990910677626060856) (lf 16040714415) (lf 16040714415)) (lf 1035923580867362862)))) (node (node (node (node (lf 286731) (lf 1035940071326973957) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 918829989951537198) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 7231799294908138962958) (lf 13490512069) (lf 13490512069)) (node (lf 8121131061) (lf 999917877820325958) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624254603) (lf 6442696732) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 927843783457488954) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 7674584206371291693076) (lf 53331750412365) (lf 53331750412365)) (lf 3391773)) (node (node (lf 10134659219) (lf 117653516222492) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 8053850196) (lf 12819308711) (lf 12819308711)) (node (lf 9076798001593970114710) (lf 1044956069896192022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391829)) (node (node (lf 119857170497674) (lf 8456405022) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216607263) (lf 6936615359831718608908) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407143297191) (lf 990899680899006496) (lf 131407143297191) (lf 131407143297191)) (lf 9060728837))) (node (node (node (lf 1597603) (lf 126452897726548) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1035923579323858990) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 6493974567954688507918) (lf 14698520779) (lf 14698520779)) (lf 13872496543863466164280)) (node (node (lf 774698310208405636) (lf 94566053412892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 963872583295090746) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791167120) (lf 7969849205141493235732) (lf 114912791167120) (lf 114912791167120)) (lf 3260711)) (node (node (lf 99516071190675) (lf 126450683084828) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974287171734) (lf 119854284406874) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311374549144) (lf 990883187821690906) (lf 119311374549144) (lf 119311374549144)) (lf 3539291)) (node (node (lf 10478020865789331144716) (lf 8456699934) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1515681) (lf 6493947545257412608012) (lf 1515681) (lf 1515681)) (node (lf 909411) (lf 6936768496512700645414) (lf 909411) (lf 909411)) (lf 126450682527751))) (node (node (node (lf 1237127) (lf 1035947770123173978) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 927840484922605620) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 990896381156114446) (lf 112713566560397) (lf 112713566560397)) (lf 3514795)) (node (node (lf 113811198713999) (lf 981883680853491740) (lf 113811198713999) (lf 113811198713999)) (node (lf 797232803100295312) (lf 927853681880711244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327403610133) (lf 7674539171474529533974) (lf 64327403610133) (lf 64327403610133)) (lf 3178809)) (node (node (lf 14429642899) (lf 95665967710238) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 846753702403866636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990912328639266970) (lf 7969849208440028119066) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391851)) (node (node (lf 10625473221738958618640) (lf 94564443127852) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953868503918762827780) (lf 6936768482219049484300) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7584211047) (lf 7674701315354766327856) (lf 7584211047) (lf 7584211047)) (lf 9060483102))) (node (node (node (lf 1253509) (lf 9060679792) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1035926877187604532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606508239) (lf 6789095454835348815892) (lf 131406606508239) (lf 131406606508239)) (lf 3260687)) (node (node (lf 5436088337) (lf 927853678659469340) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 112158642667596) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 7010555464011580047382) (lf 122610110881943) (lf 122610110881943)) (lf 3260741)) (node (node (lf 14563877015) (lf 112155823800350) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 120958627897400) (lf 33539064438813) (lf 33539064438813)) (node (lf 15637979301) (lf 7010555469509138186272) (lf 15637979301) (lf 15637979301)) (lf 3375481)) (node (node (lf 99517413499043) (lf 94566456688684) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 990906276626694156) (lf 127008023044291) (lf 127008023044291)) (node (lf 13577312605488510992432) (lf 7969930291925018607676) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666572230702)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963883579015348302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 95665028497454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 999881590177972238) (lf 14027399365) (lf 14027399365)) (node (lf 8121147495) (lf 999917878491414608) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476885643) (lf 8455962652) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 927843786276061242) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 990888684977258516) (lf 53331750395921) (lf 53331750395921)) (lf 3522847)) (node (node (lf 10403111059) (lf 7516880924) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 8456634452) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769431) (lf 6789122479731647971354) (lf 66526963769431) (lf 66526963769431)) (lf 3539285)) (node (node (lf 18143888236557) (lf 117656200593438) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 5903624713299868942348) (lf 12819325103) (lf 12819325103)) (node (lf 1108013067185733798) (lf 999913477223612448) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 102263641554972))) (node (node (node (lf 303109) (lf 117654187327493) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 837768492375031860) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 7674566188674247294990) (lf 13893197963) (lf 13893197963)) (lf 1007707)) (node (node (lf 918828891648401540) (lf 95663149137948) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 981886981804605498) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 7969930269934786052116) (lf 6107603027) (lf 6107603027)) (lf 3391789)) (node (node (lf 98966046916740) (lf 126451354222620) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119897) (lf 119854821408858) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558312547387064394) (lf 999895884634652698) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3440993)) (node (node (lf 18144022421519) (lf 810742498443296812) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277955) (lf 7969687071156861091852) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 990906278371524646) (lf 811083) (lf 811083)) (lf 9060614172))) (node (node (node (lf 204805) (lf 119855828156506) (lf 204805) (lf 204805)) (node (lf 12550758563) (lf 927840487741177908) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 999907978457432078) (lf 121510062301325) (lf 121510062301325)) (lf 3227913)) (node (node (lf 7600842263877932630150) (lf 98964099989532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 112158239785036) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 6493974572352735019030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326265)) (node (node (lf 2214797335) (lf 98963563118622) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 972858890016981012) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245099727) (lf 999907979262738458) (lf 122610245099727) (lf 122610245099727)) (lf 3408241)) (node (node (lf 10805772432) (lf 963864884700430380) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 6936804511016068513804) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 990910677089189936) (lf 8523735143) (lf 8523735143)) (lf 9060679710))) (node (node (node (lf 1384601) (lf 9060728944) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 1035926878395613236) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439694991) (lf 990876590349172756) (lf 122609439694991) (lf 122609439694991)) (lf 3195157)) (node (node (lf 11879456911) (lf 1035940071326973980) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 113257751642190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 7674701301061115166742) (lf 122609976631495) (lf 122609976631495)) (lf 3211591)) (node (node (lf 12416458905) (lf 112157702848542) (lf 12416458905) (lf 12416458905)) (node (lf 1548475) (lf 936852083230507068) (lf 1548475) (lf 1548475)) (node (lf 1605796) (lf 7969822190140798730272) (lf 1605796) (lf 1605796)) (lf 3473785)) (node (node (lf 11611218085) (lf 810743598894448686) (lf 11611218085) (lf 11611218085)) (node (lf 8486466154191170060422) (lf 5534689832924518449166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 999917877149237308) (lf 974947) (lf 974947)) (lf 98965106982964)))) (node (node (node (node (lf 1204359) (lf 113258758275150) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 963865985822670894) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 7010456380421731205134) (lf 15638077641) (lf 15638077641)) (node (lf 7986798679) (lf 127558248792168) (lf 7986798679) (lf 7986798679))) (node (node (lf 24740957921293) (lf 918828887084204060) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 1035930175722389562) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 990893083023835156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277089)) (node (node (lf 14161240211) (lf 1035945568885194780) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 981902374967394390) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865689) (lf 7305631313796454940698) (lf 66526426865689) (lf 66526426865689)) (lf 3211609)) (node (node (lf 33537051025421) (lf 119855223881758) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 7674512144379207122956) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 1044956070567280672) (lf 66528037642313) (lf 66528037642313)) (lf 9060384796))) (node (node (node (lf 1351813) (lf 1035945571099918422) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 837768495193604148) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 8560009904213916385294) (lf 1679437) (lf 1679437)) (lf 1720444884832141422)) (node (node (lf 43433863553039) (lf 95665028186140) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672361) (lf 102263037886522) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 122060555845652) (lf 14430134419) (lf 14430134419)) (lf 3522861)) (node (node (lf 47830836371475) (lf 8456634396) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511308765289616048152) (lf 126451891093600) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 999900282681229338) (lf 122610379350227) (lf 122610379350227)) (lf 3539297)) (node (node (lf 34636696870935) (lf 837764095133827116) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161600707) (lf 6493974566855176880140) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 7010609521500759752752) (lf 1958091) (lf 1958091)) (lf 98959536406535))) (node (node (node (lf 335897) (lf 9060679776) (lf 335897) (lf 335897)) (node (lf 24741897609229) (lf 98964100251700) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 122060555796494) (lf 990906280989769868) (lf 990906280989769868)) (lf 3178765)) (node (node (lf 1140973581) (lf 102260219002908) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 963882478497087564) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 7305631311597431685142) (lf 48934106488855) (lf 48934106488855)) (lf 3473723)) (node (node (lf 3825410069) (lf 102260219002910) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221098) (lf 972865487086747680) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 990910675612794906) (lf 53332287299617) (lf 53332287299617)) (lf 3539313)) (node (node (lf 12013838499) (lf 981879285223211052) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 7969840193544191967244) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735087) (lf 7674692312553558081592) (lf 8523735087) (lf 8523735087)) (lf 1035922479140667397))) (node (node (node (lf 1138699) (lf 95660598870044) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 98964503199796) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131406606491791) (lf 6789122476433113088020) (lf 131406606491791) (lf 131406606491791)) (lf 3326229)) (node (node (lf 14026940557) (lf 113255335444508) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 117655261069396) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 990899680227917846) (lf 122609976533143) (lf 122609976533143)) (lf 3440973)) (node (node (lf 1269787) (lf 113256140750878) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1044938474623098940) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798886) (lf 7969840204539308245024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 56628003282983) (lf 837765194645454894) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 7010429358823966933006) (lf 5973286983) (lf 5973286983)) (node (lf 811059) (lf 990906279982137406) (lf 811059) (lf 811059)) (lf 102263641866298))))) (node (node (node (node (node (lf 90119) (lf 112159246417996) (lf 90119) (lf 90119)) (node (lf 10847144907794660253702) (lf 7600977388355065577518) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 6493929531958414721038) (lf 5973352521) (lf 5973352521)) (node (lf 1728691) (lf 1044957172092174398) (lf 1728691) (lf 1728691))) (node (node (lf 9597722763) (lf 5637390364) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 918836586081779770) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 990879888884105236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3293463)) (node (node (lf 1543675923) (lf 113257214492700) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163456660) (lf 119854821228628) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798002144061571222) (lf 990910675344359446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244369)) (node (node (lf 120409073868947) (lf 126450682986526) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576082975) (lf 5903597691702104670220) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805324288199) (lf 990896382364074016) (lf 135805324288199) (lf 135805324288199)) (lf 3473791))) (node (node (node (lf 1597579) (lf 6443139079) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 95665028595758) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 990876589946519566) (lf 6107553867) (lf 6107553867)) (lf 66528440164409)) (node (node (lf 81000834017453136398098436) (lf 94564442800156) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 963872581281824826) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 999902481301864468) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162407)) (node (node (lf 83417800140907063963435012) (lf 119854284357660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287270054) (lf 117655798153302) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564376776) (lf 8560009910810986151962) (lf 14564376776) (lf 14564376776)) (lf 3440987)) (node (node (lf 10477894764999764770828) (lf 126452293746718) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1548449) (lf 5903633720499123699724) (lf 1548449) (lf 1548449)) (node (lf 128108541313192) (lf 990906278237306916) (lf 128108541313192) (lf 128108541313192)) (lf 6442680327))) (node (node (node (lf 319495) (lf 119855693693018) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 918833287546896436) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 999902480899211278) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3162371)) (node (node (lf 81605370723245044590043142) (lf 927840484519739420) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702701) (lf 102263038017594) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 7010456384819777716246) (lf 48933972369429) (lf 48933972369429)) (lf 3424565)) (node (node (lf 10268893331) (lf 95663149137950) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 126451891175526) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 999902481704517658) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309929)) (node (node (lf 1318945) (lf 918828890439909420) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 999887087601975308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194605) (lf 990895283926171696) (lf 7584194605) (lf 7584194605)) (lf 9060384798))) (node (node (node (lf 1253511) (lf 126452293746693) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 981883681256456244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 999881590580625428) (lf 114912858300559) (lf 114912858300559)) (lf 3162383)) (node (node (lf 3288473613) (lf 102262098051100) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 112158239883340) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 999889287296352278) (lf 119311441748119) (lf 119311441748119)) (lf 3178821)) (node (node (lf 10268893333) (lf 102262634922014) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 972874283179769904) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 990882088712699936) (lf 843875) (lf 843875)) (lf 3506547)) (node (node (lf 10773096719422698307588) (lf 1035922480751755308) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768159698950) (lf 990896381021896716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407076245678) (lf 7231979464182001549372) (lf 131407076245678) (lf 131407076245678)) (lf 95665028186117)))) (node (node (node (node (lf 548875) (lf 1035940073541779532) (lf 548875) (lf 548875)) (node (lf 127005338427555) (lf 927837187193028654) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 7305586271203111387150) (lf 14027399367) (lf 14027399367)) (node (lf 7852433461) (lf 8560262136579375169606) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403045515) (lf 126450682544156) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 927843784262795322) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 7010510426915794632724) (lf 62127843434573) (lf 62127843434573)) (lf 3440925)) (node (node (lf 10403094675) (lf 119852807913500) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 8456503380) (lf 12819308695) (lf 12819308695)) (node (lf 1777753) (lf 1044957169407819798) (lf 1777753) (lf 1777753)) (lf 3424597)) (node (node (lf 119859250946194) (lf 117654187327518) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564859) (lf 7010402336126691033100) (lf 1564859) (lf 1564859)) (node (lf 135805189808295) (lf 990900780410650656) (lf 135805189808295) (lf 135805189808295)) (lf 9059942428))) (node (node (node (lf 7158066364012550996100) (lf 9060614228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 95665565597742) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 7010483402019495477262) (lf 13758980235) (lf 13758980235)) (lf 13872496543863466033208)) (node (node (lf 918813498284261508) (lf 94566456066076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 981886979791339578) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912656949392) (lf 990896381558767636) (lf 114912656949392) (lf 114912656949392)) (lf 3309863)) (node (node (lf 810731505810817156) (lf 7516979228) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989973884518550) (lf 119854821277786) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 6936768489915630878746) (lf 119311374549144) (lf 119311374549144)) (lf 3318163)) (node (node (lf 18144022454295) (lf 6641611587432091074604) (lf 18144022454295) (lf 18144022454295)) (node (lf 1450145) (lf 6789095450437302304780) (lf 1450145) (lf 1450145)) (node (lf 1007727) (lf 7674638259462424887334) (lf 1007727) (lf 1007727)) (lf 126452897726492))) (node (node (node (lf 1368199) (lf 119855693824090) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 927840485727911988) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 999903580410855438) (lf 121509793849485) (lf 121509793849485)) (lf 3383707)) (node (node (lf 113811198697611) (lf 98962489376796) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 963882476215369804) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 990876590483390486) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227961)) (node (node (lf 963853893275631750) (lf 918833285130780702) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 846754801915494414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999919527894007962) (lf 990896381961420826) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457387)) (node (node (lf 87046200935750735069642768) (lf 94565516869676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931139) (lf 7674638245168773726220) (lf 13758931139) (lf 13758931139)) (node (lf 8523751535) (lf 999903582692556848) (lf 8523751535) (lf 8523751535)) (lf 126450682544133))) (node (node (node (lf 1253521) (lf 8456634373) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 98963563479092) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945487) (lf 6936669407425293664276) (lf 122609573945487) (lf 122609573945487)) (lf 3293455)) (node (node (lf 5436219409) (lf 112155823800348) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 112158642733132) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 999895884366217238) (lf 135804250415303) (lf 135804250415303)) (lf 3293509)) (node (node (lf 10805780629) (lf 963882476215304222) (lf 10805780629) (lf 10805780629)) (node (lf 33538661785629) (lf 855787289937690684) (lf 33538661785629) (lf 33538661785629)) (node (lf 1900740) (lf 7674638256163890004000) (lf 1900740) (lf 1900740)) (lf 3408249)) (node (node (lf 11611185315) (lf 6862999539014284247086) (lf 11611185315) (lf 11611185315)) (node (lf 127008023109831) (lf 990910674673270796) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510795824) (lf 990906279847919676) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666572345390)))) (node (node (node (node (lf 1138821) (lf 113258758144078) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 95665565368366) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 5903651735997144842254) (lf 14564270277) (lf 14564270277)) (node (lf 8121147479) (lf 122060556337232) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 783720896249823260) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 963872580610719802) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 6936804515414115024916) (lf 62128917192777) (lf 62128917192777)) (lf 3178785)) (node (node (lf 12013723795) (lf 8053751836) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 8456699988) (lf 16577405079) (lf 16577405079)) (node (lf 53332287332425) (lf 6936696432321592819738) (lf 53332287332425) (lf 53332287332425)) (lf 3359063)) (node (node (lf 33537319477275) (lf 119853210615838) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564861) (lf 6051198665889813790732) (lf 1564861) (lf 1564861)) (node (lf 1108016365720617126) (lf 990910676015448096) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 112159246352412))) (node (node (node (lf 565253) (lf 117654187327495) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 837768493180338228) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 7969714093854136991758) (lf 14698504387) (lf 14698504387)) (lf 1007675)) (node (node (lf 1171471) (lf 981880382318559260) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1035930175722487866) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 990906277163565076) (lf 6107619411) (lf 6107619411)) (lf 3440941)) (node (node (lf 98966248267908) (lf 126451891093532) (lf 98966248267908) (lf 98966248267908)) (node (lf 1405154423310975000) (lf 119855224062042) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1558312547387064346) (lf 6936804518712649908250) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3473761)) (node (node (lf 34636831121431) (lf 810742499382820908) (lf 34636831121431) (lf 34636831121431)) (node (lf 13624713411) (lf 990876589812301836) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 990910676418101286) (lf 811051) (lf 811051)) (lf 9060679708))) (node (node (node (lf 335877) (lf 126450683084805) (lf 335877) (lf 335877)) (node (lf 12550758539) (lf 981883680853753908) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 990906276760911886) (lf 121509793800333) (lf 121509793800333)) (lf 3260681)) (node (node (lf 927837190414786694) (lf 98964502642716) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 112158642438220) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 6789122477532624715798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359035)) (node (node (lf 3825410071) (lf 98964099989534) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559979) (lf 846759199962005526) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967062742) (lf 7969930273233320935450) (lf 14967062742) (lf 14967062742)) (lf 3441009)) (node (node (lf 2617548835) (lf 963864885774172204) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 990893082486964236) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927759) (lf 122060556075056) (lf 7449927759) (lf 7449927759)) (lf 8926511134))) (node (node (node (lf 1646745) (lf 8456699909) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 1035926878798266420) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491847) (lf 999883789603913748) (lf 131406606491847) (lf 131406606491847)) (lf 3227925)) (node (node (lf 14026940559) (lf 112157702848540) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 113258154295374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 990896381692985366) (lf 122609976631447) (lf 122609976631447)) (lf 3260743)) (node (node (lf 14563942553) (lf 112158239719454) (lf 14563942553) (lf 14563942553)) (node (lf 103916399665325) (lf 972880880249536572) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 990893083829141536) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 12148121765) (lf 7600896323561772761134) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 5682263785514463297550) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 122060556173372) (lf 974931) (lf 974931)) (lf 1035926877187244037)))) (node (node (node (node (lf 1335431) (lf 113258758340686) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 981880382721572910) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 7231817309306648477710) (lf 15638143177) (lf 15638143177)) (lf 16577781975)) (node (node (lf 42334217805837) (lf 927836086473162780) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 102262098264122) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461164236816) (lf 7010609506107596963860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 117655261069340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 1035945568885276758) (lf 16577454247) (lf 16577454247)) (node (lf 103971162662587912732344344) (lf 7674566195271317061658) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277145)) (node (node (lf 18143888187405) (lf 7516979230) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564833) (lf 990873291277369356) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 6936768495413189017636) (lf 66528037642281) (lf 66528037642281)) (lf 117656804573212))) (node (node (node (lf 1613957) (lf 117655261069319) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 7600977391653600460852) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7305658328797149446158) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902529086)) (node (node (lf 25840603750411) (lf 95665565057052) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695672337) (lf 1035930176393625658) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1044956069761974292) (lf 14698569923) (lf 14698569923)) (lf 3457327)) (node (node (lf 10256524826167014998022) (lf 8456699932) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515701) (lf 126452293746784) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 7010609509406131847194) (lf 122610379350219) (lf 122610379350219)) (lf 3359079)) (node (node (lf 34636696870927) (lf 837764096207568940) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161633475) (lf 6936696424625011425292) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 7231970450385677025328) (lf 1958059) (lf 1958059)) (lf 98965106622494))) (node (node (node (lf 598041) (lf 8926511200) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 98964502904884) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1044956069359321102) (lf 1695823) (lf 1695823)) (lf 3195149)) (node (node (lf 2214731791) (lf 963872580610506780) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 963882478899740748) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 7674566193072293806102) (lf 47834326425623) (lf 47834326425623)) (lf 3506491)) (node (node (lf 5972893717) (lf 981886979388424222) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221082) (lf 846766896543399972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556769360) (lf 999917874867535898) (lf 193520556769360) (lf 193520556769360)) (lf 3359091)) (node (node (lf 11476983971) (lf 1035922479141093420) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 990895281510252556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 7969840217733447778360) (lf 7449731119) (lf 7449731119)) (lf 94565516541959))) (node (node (node (lf 1006739467) (lf 98959536406556) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 7600977394952135344186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125297862) (lf 6936696429023057936404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162391)) (node (node (lf 11879587985) (lf 963883575726948380) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 117655797940308) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 990900779739562006) (lf 135804653068439) (lf 135804653068439)) (lf 3457357)) (node (node (lf 32437673631771) (lf 113257214492702) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548469) (lf 972881979761164350) (lf 1548469) (lf 1548469)) (node (lf 108203214782563297027211302) (lf 990895282852429856) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359103)) (node (node (lf 56628003266595) (lf 8486340039101441851438) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 7231790287708884205582) (lf 7047028807) (lf 7047028807)) (node (lf 679987) (lf 999913479236878398) (lf 679987) (lf 679987)) (lf 102262098051077))))) (node (node (node (node (node (lf 548871) (lf 963882479503720524) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 918829987938271278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 6936651389728249266190) (lf 7047094345) (lf 7047094345)) (node (lf 16510501042) (lf 990906280519008326) (lf 16510501042) (lf 16510501042))) (node (node (lf 10403029131) (lf 117653515780124) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 918836586618650682) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 999887088138846228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326231)) (node (node (lf 1812111379) (lf 113257751363612) (lf 1812111379) (lf 1812111379)) (node (lf 12819308723) (lf 119855223881812) (lf 12819308723) (lf 12819308723)) (node (lf 9076770979996205891734) (lf 999917874599100438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3342673)) (node (node (lf 120409073868939) (lf 7516880926) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705583) (lf 6124958620587021942796) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 999903581618815008) (lf 135805324288167) (lf 135805324288167)) (lf 3506559))) (node (node (node (lf 1335443) (lf 9060483156) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 95665565466670) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 999883789201260558) (lf 13893214411) (lf 13893214411)) (lf 66527500640313)) (node (node (lf 112711552835723) (lf 1035922479140667420) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 963872582355566650) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 8560136008302017871892) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211559)) (node (node (lf 83418980732527781374738436) (lf 119854821228572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974287270038) (lf 117656200872022) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311374549144) (lf 999889287564787738) (lf 119311374549144) (lf 119311374549144)) (lf 3473755)) (node (node (lf 10478020867438799962132) (lf 8053981214) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416589985) (lf 999881590043754508) (lf 12416589985) (lf 12416589985)) (node (lf 893003) (lf 990910676283883556) (lf 893003) (lf 893003)) (lf 9060483100))) (node (node (node (lf 581639) (lf 119855827910746) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 918833288083767348) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 7674701296663068655630) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3195139)) (node (node (lf 96216999387275) (lf 98961684070428) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 102263038083130) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 7231817313704694988822) (lf 46734814781461) (lf 46734814781461)) (lf 3473717)) (node (node (lf 118207768879251) (lf 95663954444318) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 126452293828710) (lf 34638710399003) (lf 34638710399003)) (node (lf 999920078253867162) (lf 8560136011600552755226) (lf 999920078253867162) (lf 999920078253867162)) (lf 3342697)) (node (node (lf 53328528793629) (lf 963864884029325356) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953832472922519257092) (lf 7674584201973245181964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315497005) (lf 999902483180912688) (lf 7315497005) (lf 7315497005)) (lf 117656804573214))) (node (node (node (lf 1384583) (lf 126452897923174) (lf 1384583) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 981883682867068980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609573945543) (lf 5903651739295679725588) (lf 122609573945543) (lf 122609573945543)) (lf 3211535)) (node (node (lf 5435957261) (lf 102262634922012) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 112158642536524) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 999890386807996438) (lf 122610110881991) (lf 122610110881991)) (lf 3195205)) (node (node (lf 10805780631) (lf 102263037575198) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 846777891659677752) (lf 33539064504365) (lf 33539064504365)) (node (lf 811075) (lf 990883188224344096) (lf 811075) (lf 811075)) (lf 3539315)) (node (node (lf 10773132748219717271556) (lf 94566053969964) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151171) (lf 999903580276637708) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454063665) (lf 7969849227131725791292) (lf 62129454063665) (lf 62129454063665)) (lf 95666438012974)))) (node (node (node (node (lf 286739) (lf 112159246762060) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 963865983540953134) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 7674521152677973508110) (lf 14564270279) (lf 14564270279)) (node (lf 2023543) (lf 122060556255302) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 7516438556) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 927843785336537146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 6936768486617095995412) (lf 62128917192783) (lf 62128917192783)) (lf 3490077)) (node (node (lf 12013707411) (lf 6443139100) (lf 12013707411) (lf 12013707411)) (node (lf 16577454265) (lf 126451354222676) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348821) (lf 6125039693076896153626) (lf 53332287348821) (lf 53332287348821)) (lf 3473749)) (node (node (lf 119859250946186) (lf 117655261069342) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819325103) (lf 999877191997177868) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365787996358) (lf 999907979665391648) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 98959536390149))) (node (node (node (lf 106501) (lf 9060679764) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 95665968250926) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 7231844330904412749838) (lf 13893198019) (lf 13893198019)) (lf 13872496542763149099064)) (node (node (lf 7527046280383705464964) (lf 837765192095219740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 981886980865081402) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 999903580813508628) (lf 1728595) (lf 1728595)) (lf 3326247)) (node (node (lf 83572884127876) (lf 8053850140) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 119855223930970) (lf 1515577) (lf 1515577)) (node (lf 14564262040) (lf 7674638252865355120666) (lf 14564262040) (lf 14564262040)) (lf 3375457)) (node (node (lf 18144022454287) (lf 783720899605282860) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295642878112) (lf 6936669403027247153164) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 909387) (lf 8560081975002093977638) (lf 909387) (lf 909387)) (lf 7516422149))) (node (node (node (lf 1630343) (lf 119855828041818) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 927840486801653812) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 990899679691046926) (lf 121510062301381) (lf 121510062301381)) (lf 3178761)) (node (node (lf 783705509597364358) (lf 1035926877187244060) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 112156629172300) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 999883789738131478) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277113)) (node (node (lf 1253401) (lf 98961684070430) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 846758100450377748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 999903581216161818) (lf 14832853197) (lf 14832853197)) (lf 3285391)) (node (node (lf 10625756950164884619280) (lf 94566456393772) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758963909) (lf 7969786150348663422988) (lf 13758963909) (lf 13758963909)) (node (lf 7584211023) (lf 7969930285327948841008) (lf 7584211023) (lf 7584211023)) (lf 126452897726494))) (node (node (node (lf 1384593) (lf 8926511216) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 98964100350004) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 7010456383720266088468) (lf 131405666967695) (lf 131405666967695)) (lf 3326223)) (node (node (lf 9731956877) (lf 963882476215304220) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 113257751511118) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 7969840199041750106134) (lf 119311441649815) (lf 119311441649815)) (lf 3342661)) (node (node (lf 12416393365) (lf 981896874993221662) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 882808887701962812) (lf 12685107381) (lf 12685107381)) (node (lf 1900708) (lf 990888685782564896) (lf 1900708) (lf 1900708)) (lf 3424633)) (node (node (lf 12148056227) (lf 810743596881182766) (lf 12148056227) (lf 12148056227)) (node (lf 7896134315035445444742) (lf 122060555780108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 958547) (lf 999913479102660668) (lf 958547) (lf 958547)) (lf 918833285130780677)))) (node (node (node (node (lf 1204357) (lf 1035941170838618117) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 95665968021550) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 6125012664882062114830) (lf 15638012101) (lf 15638012101)) (node (lf 8523800679) (lf 122060556402776) (lf 8523800679) (lf 8523800679))) (node (node (lf 7453250302387237781643) (lf 810742494416699420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 981886979388637242) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 7674674278363839266836) (lf 62128917192721) (lf 62128917192721)) (lf 3211553)) (node (node (lf 14161207443) (lf 8456405020) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 981902372954128470) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769429) (lf 7010483408616565243930) (lf 66526963769429) (lf 66526963769429)) (lf 3424599)) (node (node (lf 15944730714125) (lf 119854284357662) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 6789068428839538032652) (lf 12819308705) (lf 12819308705)) (node (lf 1908841) (lf 999917875270189088) (lf 1908841) (lf 1908841)) (lf 113258757996572))) (node (node (node (lf 1155205) (lf 117656804655190) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 837768494254080052) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 990879888481452046) (lf 14698504331) (lf 14698504331)) (lf 1810621)) (node (node (lf 25840603766799) (lf 95663954444316) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365801) (lf 102262098362426) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 999913476418306068) (lf 14698602707) (lf 14698602707)) (lf 3457325)) (node (node (lf 1237015) (lf 126452293746716) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 119855224127578) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547386998810) (lf 7674674281662374150170) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3490145)) (node (node (lf 34636831121423) (lf 7600896322462261133356) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161584323) (lf 999883789067042828) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 6936804530807277813808) (lf 614443) (lf 614443)) (lf 9060728860))) (node (node (node (lf 335889) (lf 126452897726560) (lf 335889) (lf 335889)) (node (lf 6862972516324592599178) (lf 98962489638964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769924) (lf 990910674807488526) (lf 990906280989769924) (lf 990906280989769924)) (lf 3293449)) (node (node (lf 927837190347636870) (lf 918836583665713180) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 963882476886474828) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 7010483406417541988374) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3391803)) (node (node (lf 5972893719) (lf 98964502642718) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 846761398985261082) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967062734) (lf 990906277566218266) (lf 14967062734) (lf 14967062734)) (lf 3457393)) (node (node (lf 11208532131) (lf 963864886713696300) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 7010609501709550452748) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 1044956071641022512) (lf 7449927727) (lf 7449927727)) (lf 9060728862))) (node (node (node (lf 1646761) (lf 9060728952) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 98964100481076) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 8559982885914686996500) (lf 122609439662223) (lf 122609439662223)) (lf 3277077)) (node (node (lf 10805715085) (lf 112158239719452) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 117654187327572) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 999903580947726358) (lf 118211661586583) (lf 118211661586583)) (lf 3293511)) (node (node (lf 14564139161) (lf 112158642372638) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 120958896332860) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 7010609512704666730528) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 837765193840148526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 5903624714399380570126) (lf 4899528773) (lf 4899528773)) (node (lf 974899) (lf 990900782423916606) (lf 974899) (lf 974899)) (lf 98963563118597)))) (node (node (node (node (lf 1597575) (lf 113258758389838) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 981880383795314734) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 7305604285601620901902) (lf 1663051) (lf 1663051)) (lf 2023655)) (node (node (lf 80999653353768227677749252) (lf 94563637493788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 102262635135034) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858317001) (lf 7674692292762348781588) (lf 114912858317001) (lf 114912858317001)) (lf 3195173)) (node (node (lf 1220629) (lf 117655797940252) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 117655261151318) (lf 16577454231) (lf 16577454231)) (node (lf 103972048106303450790821912) (lf 7969714100451206758426) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3342681)) (node (node (lf 33537319477269) (lf 8053850142) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090977) (lf 999880490532110348) (lf 12685090977) (lf 12685090977)) (node (lf 13282160193960348811304) (lf 7674674287159932289060) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 119855827861532))) (node (node (node (lf 1105927) (lf 117655797940229) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 918833285667848244) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 6936768483318561112078) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1720444884832141374)) (node (node (lf 43433863667727) (lf 95665967710236) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 1035930176930496570) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 5903651740395191353366) (lf 14698569875) (lf 14698569875)) (lf 3178801)) (node (node (lf 84023517438318590189256710) (lf 94564442800158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 8053981280) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350171) (lf 7674692296060883664922) (lf 122610379350171) (lf 122610379350171)) (lf 3408231)) (node (node (lf 34636696838159) (lf 837764097147093036) (lf 34636696838159) (lf 34636696838159)) (node (lf 945866985711370435) (lf 7674566187574735667212) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1663147) (lf 7305757426680649449520) (lf 1663147) (lf 1663147)) (lf 102263641554974))) (node (node (node (lf 598057) (lf 9060728928) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 963869282746941492) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 5682272796012252938260) (lf 44535523106831) (lf 44535523106831)) (lf 3244301)) (node (node (lf 3288473615) (lf 981886979388424220) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 981896877409255500) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788998) (lf 990879889018322966) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522875)) (node (node (lf 3825475609) (lf 102261024309278) (lf 3825475609) (lf 3825475609)) (node (lf 855787295844155546) (lf 846767996055027750) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556769312) (lf 122060555894810) (lf 193520556769312) (lf 193520556769312)) (lf 3391859)) (node (node (lf 1351717) (lf 94565516967980) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 999902480764993548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 7969930289725995352120) (lf 16040911055) (lf 16040911055)) (lf 95666572099630))) (node (node (node (lf 1812045835) (lf 102258473943068) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580074636) (lf 918836584202731578) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8191291231262545068174) (lf 7231844334202947633172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3211543)) (node (node (lf 14027071633) (lf 981897974504865820) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571364) (lf 117656200593492) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804116066455) (lf 999907978994302998) (lf 135804116066455) (lf 135804116066455)) (lf 3490125)) (node (node (lf 50029859676187) (lf 117653516222494) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548461) (lf 120960238510160) (lf 1548461) (lf 1548461)) (node (lf 135805726957799) (lf 999902482107170848) (lf 135805726957799) (lf 135805726957799)) (lf 3383707)) (node (node (lf 10846892702916925472774) (lf 837765195719196718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 999880490666328078) (lf 5436416069) (lf 5436416069)) (node (lf 111830139851395718072385586) (lf 990910678028714046) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102262098051079))))) (node (node (node (node (node (lf 155659) (lf 112159246516300) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 918829989548884014) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 7010438366023221690382) (lf 7047159881) (lf 7047159881)) (node (lf 8121131093) (lf 999913479773749318) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476770955) (lf 119852807471132) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 918836587021303866) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 8560009907512451268628) (lf 1712209) (lf 1712209)) (lf 3375389)) (node (node (lf 1812127763) (lf 113258154016796) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 7516979284) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061472918) (lf 122060555862038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375445)) (node (node (lf 102264984453258) (lf 8053751838) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705567) (lf 6493893502061884063756) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608413863) (lf 8560145022098342395936) (lf 128108608413863) (lf 128108608413863)) (lf 3539327))) (node (node (node (lf 1597587) (lf 126450682986501) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 95665968119854) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 6125039686479826386958) (lf 13758980291) (lf 13758980291)) (lf 13872496543863466164312)) (node (node (lf 112711552868493) (lf 94565516541980) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 963872582892437562) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791199888) (lf 7231979442191768993812) (lf 114912791199888) (lf 114912791199888)) (lf 3227943)) (node (node (lf 83418980840614172431630340) (lf 119855223881756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675349635222) (lf 1035947767908532314) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564376728) (lf 7010510430214329516058) (lf 14564376728) (lf 14564376728)) (lf 3490139)) (node (node (lf 10478020867438799962124) (lf 8456634398) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1515697) (lf 5903651734897633214476) (lf 1515697) (lf 1515697)) (node (lf 892971) (lf 6789194543922755797030) (lf 892971) (lf 892971)) (lf 126450682527749))) (node (node (node (lf 1171591) (lf 1035947767908483077) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 918833288486420532) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 7969849201842958352398) (lf 114912724082829) (lf 114912724082829)) (lf 3416479)) (node (node (lf 113809185431691) (lf 963869282075574300) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 927853681478058060) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 7305604289999667413014) (lf 48933972254741) (lf 48933972254741)) (lf 3522869)) (node (node (lf 14429659287) (lf 95665028186142) (lf 14429659287) (lf 14429659287)) (node (lf 34638576115739) (lf 8456700016) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253801626) (lf 7674701303260138422298) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359083)) (node (node (lf 53328528777241) (lf 981879282807242796) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868501719538221060) (lf 7010510422517748121612) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1957999) (lf 8560136023695180660784) (lf 1957999) (lf 1957999)) (lf 119855827861534))) (node (node (node (lf 1646727) (lf 8926462064) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 981883683269722164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858267791) (lf 6493947549655459119124) (lf 114912858267791) (lf 114912858267791)) (lf 3244303)) (node (node (lf 3288604689) (lf 102263037575196) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 112158240014412) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653084887) (lf 6936768487716607623190) (lf 135804653084887) (lf 135804653084887)) (lf 3227973)) (node (node (lf 12416393367) (lf 927853678659469342) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 855785090914435128) (lf 33539064504349) (lf 33539064504349)) (node (lf 811043) (lf 6936768493214165762080) (lf 811043) (lf 811043)) (lf 3252619)) (node (node (lf 10773132750418941878276) (lf 94566456623148) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 127007486173379) (lf 7969930265536739541004) (lf 127007486173379) (lf 127007486173379)) (node (lf 13577312605488510992464) (lf 999903583497863228) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95665028186119)))) (node (node (node (node (lf 548899) (lf 113258758045774) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 95663954755630) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 990874390923231246) (lf 15638012103) (lf 15638012103)) (node (lf 8523817079) (lf 990910679236673616) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624270987) (lf 8053309468) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 927843785873408058) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 7674638249566820237332) (lf 62128917192781) (lf 62128917192781)) (lf 3522845)) (node (node (lf 14161191059) (lf 126450682986524) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 8053981268) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882133) (lf 6493974574551758274586) (lf 66526426882133) (lf 66526426882133)) (lf 3490133)) (node (node (lf 18143888236565) (lf 117655797940254) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 5682263784414951669772) (lf 1564847) (lf 1564847)) (node (lf 1108016365787996326) (lf 990906277968871456) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 98959536390151))) (node (node (node (lf 172037) (lf 9060728916) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 95665968316462) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 7305631307199385174030) (lf 14698537163) (lf 14698537163)) (lf 1040507)) (node (node (lf 918828891447050372) (lf 918829986595848220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 981886981401952314) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 7305793440084505690132) (lf 5839167571) (lf 5839167571)) (lf 3375405)) (node (node (lf 810731505810817156) (lf 8456503324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 1035947769519194202) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 990888685379911706) (lf 1794139) (lf 1794139)) (lf 3408225)) (node (node (lf 34636831121435) (lf 810742497369554988) (lf 34636831121435) (lf 34636831121435)) (node (lf 4765294659) (lf 7674539165976971395084) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 8560118003799113007142) (lf 909355) (lf 909355)) (lf 7516422151))) (node (node (node (lf 204807) (lf 119855828107354) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 927840487338524724) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 990900779202691086) (lf 114912724033677) (lf 114912724033677)) (lf 3211529)) (node (node (lf 927820697673220230) (lf 98963563118620) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959840787) (lf 112157702914124) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623764) (lf 6125039690877872898070) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309881)) (node (node (lf 1677910037) (lf 98962489376798) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 855765299705135124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832845004) (lf 999906879751094298) (lf 14832845004) (lf 14832845004)) (lf 3375473)) (node (node (lf 10625756950164750401552) (lf 8043744281021662281772) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 918844288368394372) (lf 990888684440387596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584210991) (lf 990906279042613296) (lf 7584210991) (lf 7584210991)) (lf 9060614174))) (node (node (node (lf 1646737) (lf 8456634375) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 98964503003188) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 7674539170375017906196) (lf 113813078204559) (lf 113813078204559)) (lf 3178773)) (node (node (lf 10805715087) (lf 112156629106716) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 113258154164302) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 999902481436082198) (lf 135804250415255) (lf 135804250415255)) (lf 3162439)) (node (node (lf 14563877013) (lf 112156629106718) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 891816086956720188) (lf 12685107373) (lf 12685107373)) (node (lf 15570862244) (lf 6936804522011184791584) (lf 15570862244) (lf 15570862244)) (lf 3449251)) (node (node (lf 99517413531813) (lf 810743598491795502) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 1044956069225103372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958515) (lf 990910677894496316) (lf 958515) (lf 958515)) (lf 927840488345157684)))) (node (node (node (node (lf 1138823) (lf 113258624057422) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 963865984212058158) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 6493947546356924235790) (lf 14564335817) (lf 14564335817)) (node (lf 8523800663) (lf 1044956074325377112) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 837764092583575580) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 102261024522298) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 7969822183543728963604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244321)) (node (node (lf 12013756563) (lf 117654187327516) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 981902374027870294) (lf 12013854871) (lf 12013854871)) (node (lf 66526426865737) (lf 7231844337501482516506) (lf 66526426865737) (lf 66526426865737)) (lf 3490135)) (node (node (lf 33537051025429) (lf 119854821228574) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 6936642381429482881036) (lf 1564857) (lf 1564857)) (node (lf 66528037642343) (lf 122060555943968) (lf 66528037642343) (lf 66528037642343)) (lf 5637373959))) (node (node (node (lf 1220741) (lf 1035945568885194757) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 837768494790950964) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 999887087736193038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1802428)) (node (node (lf 43432789811215) (lf 1035923578652311580) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688749) (lf 102262635233338) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 990910675210141716) (lf 14430134467) (lf 14430134467)) (lf 3506477)) (node (node (lf 47830836387863) (lf 8053981212) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405189058262794264) (lf 126451354222688) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388194831515674) (lf 990893083426488346) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 17044242358287) (lf 837764094328520748) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 8559982881516640485388) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 8560118009296671146032) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 95666571690014))) (node (node (node (lf 598033) (lf 8926462048) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 98963563380788) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 999917874062229518) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326217)) (node (node (lf 1187857) (lf 927843783054671900) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 963882477960216652) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 7231844335302459260950) (lf 1761367) (lf 1761367)) (lf 3440955)) (node (node (lf 2214797333) (lf 918836583665713182) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 846764697520144416) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967029966) (lf 999913476820959258) (lf 14967029966) (lf 14967029966)) (lf 3482023)) (node (node (lf 11476967587) (lf 981879283209945132) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 7674692288364302270476) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735119) (lf 7010609525898806263864) (lf 8523735119) (lf 8523735119)) (lf 94567060471852))) (node (node (node (lf 7379454317793767374980) (lf 94560953024540) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846773498580123812) (lf 98964503134260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405532684431) (lf 6493974571253223391252) (lf 131405532684431) (lf 131405532684431)) (lf 3293461)) (node (node (lf 11879456909) (lf 112158642372636) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 1035945568885194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 8560145016600784257046) (lf 135804653068487) (lf 135804653068487)) (lf 3342663)) (node (node (lf 7969822190145161576596) (lf 981897974504865822) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 122058407960636) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 7674692299359418548256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 1368103) (lf 7896044228741662457902) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 6124985643284297842702) (lf 5436416071) (lf 5436416071)) (node (lf 811091) (lf 999907981678657598) (lf 811091) (lf 811091)) (lf 98965107179572)))) (node (node (node (node (lf 1204363) (lf 117656804573268) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 981880384332185646) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 7674539167076483022862) (lf 5302231115) (lf 5302231115)) (lf 2023639)) (node (node (lf 81000833945388945089052676) (lf 963864884028997660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 102263037788218) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858316945) (lf 7969840197942238478356) (lf 114912858316945) (lf 114912858316945)) (lf 3260709)) (node (node (lf 46731190542357) (lf 117656200593436) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577257623) (lf 117655798022230) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 990879889286758426) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3359067)) (node (node (lf 33537319477261) (lf 8456503326) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548473) (lf 8559955859918876213260) (lf 1548473) (lf 1548473)) (node (lf 13282196222757367775272) (lf 7010609514903689986084) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 6442680325))) (node (node (node (lf 122887) (lf 117656804851798) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 8043699249423435006004) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 7010555459613533536270) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1720444884832075838)) (node (node (lf 81604190059559036492267526) (lf 837768490630152220) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124826914795094032) (lf 1035930177333149754) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 981902380672499858) (lf 6125012669280108625942) (lf 981902380672499858) (lf 981902380672499858)) (lf 3244337)) (node (node (lf 10256777027746147745798) (lf 94566456066078) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515689) (lf 8456634464) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 7969840201240773361690) (lf 121510733439131) (lf 121510733439131)) (lf 3424615)) (node (node (lf 10551816850933027127318) (lf 918828887621337132) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1613893) (lf 7969714092754625363980) (lf 1613893) (lf 1613893)) (node (lf 15973564586) (lf 7674692308155511570480) (lf 15973564586) (lf 15973564586)) (lf 112159246352414))) (node (node (node (lf 79791760605869320014184452) (lf 126451354222597) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 963869284357554228) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551622) (lf 5903633724897170210836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3260685)) (node (node (lf 5435957263) (lf 102261024309276) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1035940071327137868) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 999887088273063958) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3350935)) (node (node (lf 5972959257) (lf 1035930175722176542) (lf 5972959257) (lf 5972959257)) (node (lf 846779546229620890) (lf 846773493613166640) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556703776) (lf 1044956070164627482) (lf 193520556703776) (lf 193520556703776)) (lf 3424627)) (node (node (lf 29140078338083) (lf 94566053838892) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 8560136003903971360780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 990906279579484216) (lf 16040911023) (lf 16040911023)) (lf 1035923578652311557))) (node (node (node (lf 5033271307) (lf 112155286552604) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 8043699252721969889338) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 7674566191972782178324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3227927)) (node (node (lf 14027202705) (lf 113256140750876) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571348) (lf 119853210615892) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798002144061571270) (lf 990906277297782806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440975)) (node (node (lf 50031738724379) (lf 119852807913502) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 120960238706768) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 8560136014899087638560) (lf 131407277777095) (lf 131407277777095)) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 837765196256067630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 5682272792713718054926) (lf 5973286981) (lf 5973286981)) (node (lf 2023635) (lf 999917877283455038) (lf 2023635) (lf 2023635)) (lf 102263641997370))))))
set_option maxRecDepth 524288 in
private def p25751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a37ec7370df91a3639b868c8b6f1d5c2db47458eae1d52385c76f0ed91b0e3b786c28ddb1dbc38546df8dbe1bb23a1c6df0e891c7636f871c8e0b1b7c38246f78dbe1bda395c72b0e851b0639586c08d571cac35546a18e561a82008c77700211b963bb86e48c871dd432146a38eea1a8a2fec7650bf91d6e3b185fc8caf1d842fe46558eb617f202fc65700bd193e32a805e8c9b193c02f46458c9a017a008c64500211b7636e86e11e1f1e1c74446498c5e19221a4c63306910d463198350869718cc1a5434f8c660d3a29ac6310a6914c631885308a6718c429945378c6214da1dbc04d076d0a4e02382929d73011c75c4e6f809239ba14dc22b05353c362eb8e90825700dc0954211809608421f8c04d07e10fbe02683ee87db01341f64f0b8a9a18da057c035015d02ae01a80aa826300dc098412d806e04b2068c04701a1035602380d49ca300dc728414b8092052a069c04701a5033602380cc819f011c06740ad806a02b2058c035016104be01b812e826700dc09941f5807207d21e7c03b079d190e32180109e1303340468f07811e16fa782c53d03153c0e1f883b90c093c0612982510c0a3bfe25b84b9005514860ad80330a4110de1dd8437003e12fa77ec5d10af10ede1db83ee8527023c067429185260a441914efb808e012c1554641809a14022eac5d50c2a190277ccbe31956066c6c14ef7831e066c5d94cd79972066c5f64c2d985a335c0db8d169deb347c66e81b718693bce00b801903111ad63ab86b49de3108c71147018eae1c025ddceef177606546894eef831e066c5d64521898e1482776c6af04c53bae25686049ca7394c2fe4ee39dc6017a774c05f1dc6028a39fc38f05591bfe39f876f0dfd19463b3865100bd3b36766805e9dcf059c03b4297852e084233dc7750cf51d763bc875d0bf93b9626c88109daf072c76b867e8a43148409287198e3219c63bb86708a430ffc2904ee38cb6193a770c697039d3b7e081813c9dbb1b2c35f4edb8092012c195475f8ede1d7c2fe4ed98d26198e3ba86629daf1d9c34b465b8eee196a76ac17301f601da769c0fd00ed3b461df84ca9d9f1c1c26746c58e821b12329c05f0ca61c6a766c6510ece1c0a0c6c0f300ed062e0c6801f03153b2e0a9816109bd3b2619583230222059c0a54ec7838a157a213c2e105be109a762c6dd0dc21ca238fc55f0c8f191c38f47158ede1c52761c0ff00ed3b0637086dc8e831d5c3a0463b8c5e18ec2fa83489d7f12cc2994ebd896614c275dc6150ba218e275cc0f1019d3a561268e948aef0f642bb4eb7849a0e341b88e309c93171404d8e489cff0b6473f4eb5884a1152759c41500ed3ac634c8eaf8ca6017a365c7670d951b3e39586ce9d5b12cc26f474b8b9618e22dbc74b0b6d3a7630182df05c23a742a54eab884e16fa754c77d0e3d18fe317863e9d4f01bc03981d09c030e6c700473587d6139a324c5d70c7d149e32487348a47143426f45078a4601cc29345018a0e17fc2804ea5886210b40154ea38c5e18542e8863a8af7158c2bd4ea18bba0fac30d85929d3f10947304747845e08a42b6464b8c961d1c2db4be581362f92393c6490e4d1c863bc87209d3b10cc0154e3785b238da213c42b084e00aa74dc639094f129c3904e999d0e1e0274bc5f30c713a561c58e9385b20d82748c6170c711bee3ab86fa9d1f170c245841f01361102746ce210e9d3a2e2e58e898c5e18ea743c76f0e7d3a1611e82b705153a0e3c086388e931d242db4e818b6e1c943ab874a9cff16ec71b4e7d895e137231cc62f0c711aee3ab86ba9cf718bc1208385051e190435d87570f0539e619b805f0d9a194e3a686529cef0b74302811506490a6e02585810536084273ac4b50a8939ce087810d0c09014e02a805300fa0272738c2d306b139be30f814a9c3b0b4419244e78c3a3872270c4e109ce1812736c03702da01da735c5890b7d39a60ea82ff03e9399e02683b7084a0fb2732c04b048609141084e6383b60952730c2470b7d397e2ee84250b7d3976025822d00ed04ae085812a9cb7088c19944f189ee13c43024e59881611942544e57809a103c03b469d82160be409543a584ee02a601a80a8873b1ddc34e4395872a0e941ce8db88ddf1dd43774e55883201da729c75f0ede1b5a728c1090261393e31783871c7e2d143204e4d80d614924d0c4af0a1a13723bdc77b1341389625a8e250a9610cc1f746d38efa1b4a725ce390ab5191e3be872c894f191c3bf44a1894201bc2534e498912107c2204e1f9c3e152a36ac62f0daa1b6c32386490efe1c9c31c85ad0a6924c62e289309c8f0df413c4e458c3e1812721c4290a91390631785d7084618e42f985309c7f18bc1c3817b06d208fc1a64e3d83020d4271dc2d90c0938e6710872c9c6f0e2c1ac477b8ef62d0a71ac4b50aa210bc2a14e33896a1544217854a9c630b641ac4b458efe28a63bc86d49263026c134477b968a24c455d83710ef60e041c48a291c5f0b64716c24d06b11dee5a2860f0c5e1dea715c4890ab524c65a2860f0c5e0e1c3bdc63d0ef6192c39689309c5310542d14b0d8302090429985fb06a124c658689311c4f14540e2855c9c4b10bc25a854a8e931de43a44e238c6212c42984e218efa1dea0d3c09b034d387e25d84bd005538762ef820f0b25386e20f83d908bd) (q (ReplayFast.packedGroup 6 0x406e2ba81ff07c21bdc3565019805a039432244eb8b0613ac1f8501782e203bc7595015883212aa809c19b02494046082818f0249403e17c812ea01b017402c845d037a0f6c0a0900b8dee1a12241c4c7075e0f0a23ec47d09054026022804119f9401e07f84aaa00b1144255400d827600340fe50038b721162800c6df0cf13ffe35181fc9ffb01d403684a89ff70fec32844478c3a177c107858e8653111c2df4321865218041904ff982b6040c26c813e9fef119c0684ff5822e18127f9c5dd0c3a163a7f8c10302493fbe16886049fdb13ac2944feb89ae14927f4c10b02593f9e1898fe5860e18127f1c3170c093f8622683ce9fbf04140ca81249fbb02140554fdb8122062234dc1e504021a8c34d4fd98cde1a8c1004fd78cf604fa7eac07b0182027c7e9c65b0cc93f4616e802a9f6b3ed43334fcf8d56080a7e6c08301da033a31dce210da618ea7e5c6331f8e3f262db86d90f0618ea7e3c5f10bf23f167448b4506913f0e0438fc181f202aa7dfcea51f313ef60d881511f72041c333867f02793ace01d8eb28beb17d41a44fbb820e04ea6b5c0dd01b635aa7dcc08101813ede07480df18513ed633f813a97f700bc0198bfa9f6718742c94fb183a608026e8cd6d1ba215646e74faf9f5a29e43058b129f5b181c3048a5a9f573bfc2814e25881238927d4c70b0f0107860e981e09f4f18fc7d2ce390abd1d963b2853d1f293e8e16c8e449f4305bc0994f9f80de07427cec50d02423e6e25784ce9f1303d4058484b8bba08342c947658eca213442586351f12154a7ccc5dd0b7d3e5e2ec8e88985706dc6154f8985b2187c1c58f889f2b0dc47c9c2d907160d6a7c8c50d0ab93e3e32f86749f1b183c31e4f8b9f162be428a8b229f1714442868b0e9f133c041ac4f83841e0caa7aec11102953d6611e8f58951b2a342448a828fcb07741df85708ecb1f943b24e2d8e521c9c76087851f011d967ae8f891c5a14cc29a85f30bf612c42da86d515360e1c3b24e2d8e521c9c7548e2d1d821e143968f81156a2a6c7138ac09dd701ac0964e2d8e4e1e143948ec11f02238a3f2c3710a5e154c3f282d90716187c1ad81791dd614ca3f2c52f0aa60dc439387850fc921b62ee861b07d616323f2c2d90716187c76d83591c5a3c04433886d0fca183c7c14f89967e2c445a3893909623e1e28a8f089f0b048449c4f83871218f27c0c3870c7e18f42d785f506a13dee1c48f7a9eff0cec7bec2d105fd3dee2ec863e9d9b0dbc7664f79865a0c927bbc2db04213dd61c182410ec93dce12182789ee3090c1564f6f8566070c1d64f6d848616fa7b5c181069d29360be8a43896214ca365ca430912293235fc6bf0d960ce27b4c27b08a615c27b3c4cf1ecb1c243bf4f638c36181279dc5dd1e753d862d885309ce30e3473844df8a1e137a7afc1f30ad93d760c0817d11c53d6e2ca858e9ce309347384f59817a176c1464eb19d6207227abc6510ccd3d56038852c8a4712bc2914f538b7a09e27a8c06d00e207427a7c06b09553d360bd834a9e9707cc2b8437586ea18da7a4c23f1e8f0b341a74f45847e0d327a1c5e10b7d3d0630b850d0c7a38e42ae4ecd848e0d62172c6ed0e161d7c26782e50c55126620282271d9a126279fc08d01a93cf604380a89e770fac23d4e7186da39c279cc3b5079d3cde1c68e2c9e6b2d1431e4f338a221572798ce210a6216b431c4f2f8b2a0f442c64f2d8e4e14ca795c5df0b1907660ec81f49e530ec41f640c5849e03141564f278dca0f12792c7270f0a3aea791c3c30dbe017a790c5770c4e1c4e38987689e3f1d743bf4f1d849a0ac278dc08b01991b0611c85a2857f193c36082be9d7b3af45864f1983e60bf2784c1c502fa3c2278bc0110cc93c5609f867b0c893c4e04580ce9e230b341a841a7838a069a784c5331dfb191c2ae476389121d8a777c5150ab53ba607e81d09dbf13942954ec9884214c273cc2231cf13afe16382c500ed3af62658e858dda1c8a73dc6070a2a189a734c64f0d820b0271ec24106a1388e11b85a2816b02d4711447d8b7211f2712c3b107e1388e32186449c37143c3134b0d8842388a3bec02d1dd11de61c18b0c8eef011c78447759db63b223b7c0391cd115de30c85768edb176473d4767809a38923b2c6331c791d8e2e98e1a8ec3158c77e45d58c5e17523abc19d1ddd1d560208ede852f012c14b474d8c5e3afa39dc6311d791cde2e78e848d3b05b434e434d8c660d32091c02f0245078e01881e283cb00c40f241e1806207821e2c03307890f0e01983c2878f00cc1e340a1805a028204ec02d0139027e016809e814700b4051413f808204fa09ec0410279050602081408277010409d4127805e049a05fc03f017d030601f80c0818700fc06141ff808607fa100c043040107f602181fc840b010c10243c980660f220f3c03103cd080e0218202824b00bc09243dd808a0f721efc04507bd0f6e02283da87c701141f143e1808a0f8231ec62f0c7915e62b185788d631de435846898ef21a22384c7790e1119563be86548e271df439d46f38efa1c4a374c74d0dd11aa63a686a88d3f1d3434f465f8e9a197a334c74d0cd11b9e3a686f28dc31d9c37346a78ece1a9a33fc7670cfd19ce3b386728d8f1b8436346b98dc21ae2348c6e10d211a3e370868e8e2f1cdc38b470f8e6e) (ReplayFast.packedGroup 6 0xc060298d9b042a36a4188830080a7449c67380590202009c029861d0622187c6d4821b1b8e44a46e083951b7a136409f867d0ce21b9489982e305f2323481391358ad236ea899c05d0ad236ec1d783c7098e44be83e8c8c872b103c1f8405385ba0e540298604a1430ea46b341cf88ea033a029cdc7043636a41848db9224e339c08784b90232323469581b900a6141c6e0405380b2449c6738101027619f4338801f00a60b8c81381231b76063c6b391311b85014e02c912719ce040409d867b0d2619f432d80550426007c01281f504ae15ac6e180531ace063c0e590a10ab22f246df8dc508a210440e74053a262014c8975131832a44be8958bc8a25b2f246e1912b81ea404622980aa872b0b748938ce700ba0164080801f1ce632341ca85690c0a36ec25c81191a5606e409d867d0ce21b948948dc1098e40447ef83c91ace448e8918bc8a25305d487fc41b0a510e567398c8d05ba449c673805900aa040430281191a560e546b3818f21fe422a893d1271b6a0c4c8195127843236a418f9032a24b006400a84111da5448e21c912181ea02aa88ecda9061e36d2882c0cf18793bb621c843b0bb702ac5e441cf82b6009c88d8101024a19c434a86750cbe19bc02a81cf0cc601545b08b5f0ab236fc8828dc704424474251907701e62f2461e807b223e027404f80c1017e171420f85db047a192c776511d8cf6198c080845b08d6119461e8dbd223e3ee486a911ca20b405407c80f309422f2461e9105223f06c40d6911d99ce0444695511b898e44661e78dbaa22f0ec420483cea22b113c251511381ca10ec04f51118c4a4432887c07d013d44361d48db4a2170fdc1ed4ed782a206ac76b813ca21308e403b51078d9e1a0a882c45b08d630f4881c07b01b20302880d033029543fe0d581af19ce43f61858db8a1f70c5418e8604a1f306c487bd03118790c3604180ed01550c1618683050c0943d611a8e568fa71f543e98076a187042c8614ffb808a3fea879c015003201da009c013002e01da878ce73025943be035806f0a593fae020814f0c8a19ec7f5813ea1db105c23284e507d943ae22983ce9e4701141d78f22a1d30ec471283ed21cf17742c7501182ae4042872c087011216fa871c41702d213a42925069845241a2870c45d0181437e0368075015a008c1e750a7805e429a86ec02f02b6100c85340a180f610ec05050db82d23d7286cc0ed015100d601a80f500ed118e231846d0b7d435e1fa83af07b60f0c37286f088df0dfc31b429f88de11dc2df4295852a0a7c2df448387e601bc3718483087202aa86ac4d90279434e08282ed0245434603880730b0e168a867c40f0b0e0eda866c64f21971b3c19950c98d560802863c4f3022a052a149c4710525431610f8332a18705bc09650c188ea0fb2726c06f1c9942fe10a81d303c942f611c82330ad942ee23a8f12839b039c0e650b9811a0a5406850b7881211d47944e5581fe395285ac2990422008406850b380660ffc75750b188223f82857c081017d1d5e3ab8b8f03262e5a856c89110fa0e1443c50ab85d6056409150a9829e040c09d50a79d5e19d409250a581da020c066508ba1160722851c039006a09ea850c0e100fa027284fc16f0a59427617f83252137058c084812ca13311440555097802e0184055509581060342849c175081a14b2848c16b02651b6e0d2868d8d1a1b6a847c10b0261423606c8eaea1171a4c33d813aa113007c055508782a204f2842c6e90d01420e00f812e9d0b3a14267508188d63f3283fc4b30a6541f60b68132a0f7104407c844f095541e63bf8a290695401607c9004839b19440e6507781f2128a83ac4230a6941ce20c80ff0951194e2e5860f1d11146e329851aa0e3193c3678e5aa0df0fe41d784c707be1474373871a8da3167c3a186d1066d41b60b4906b89da103429444fd89ea13f430241cd8d2e07327f1ce6f1fc541a60ea81f4a0cf03dc05442df85be09441ac50658ae208d42b54a03891e12345015063879615c2830c5151d1b183c746855ca0bf30dc66f81bd1b0941760778f1a8a97180c2a54e1f8b7a09441298e1ea0b710a42a150598ed218aa81ed03d117115de2b185769e4305940a546478c8e3bba32bc6570bcd3a762e685630b2e3c822a5c54b086a3a72829c3eb0c3613fa770c6511dc140f645d88b506e222f430785cb0c721e14293903d115e123c829855aa07b40f431b435d810a0d7271bc3711c6d415e123836f1c6d41560f9837905f9414e28a88b0a0a30b4430f8324a07b183c45a903d0a9a22c4459851509621d2c3c086ed0e16132c827c627209b0efc2ca856a86030b5c7398300a0973a242d78348a0931b0c385875f05e2411e261862a8caf1c2c3a945b78b6e195a822cfa91d11410e398855aa083172c2e0848f0bcd40fe11f8348a07b40f445d4893847e224a81ec607116140ee30e86048eb309dc13d82c701551ae635c87589d1b38e431c4b379d1a18e23bdc77b166d40e6012801f028a3eaa81bce73203d40d61f883ed1cce3e62819c11502261812818c08301da02a40558fcd019a40be212902d8bc23db2336c6f70cd940ae2ef82a8a05305a4276814aa04f131c812c103024d112e22585bea0470b7c128835ea043048c19986cf0ced40061fa83af024a40041e1501f82d604b280ec57503fd))) (q (ReplayFast.packedGroup 6 0x7c01390eb1b76079c6de910d015601ac296510d87ea10e42288f2301d236fa0f3c14f020214b485781750cfa36d433882ed024d026664686e72002339c09f8d9b013243cc0f391058a5a37020f3c0fd1b7e035c0a78041005e014c08084031d5e19d409382ed22190266646813f0dce400467391051792370c0a780411b3600bc029810100d605cc0b88dc11b6a0bb409386750d3e02640f340b787f202da04cc05301323abc85984031b7636fc885c44d095544160a78d9b00a6040400f8019006a03d4054817302e20e9412b8dc11b6a0bb4093866f0cea19ec34f81e11b5239942c38ff91b79400600c81111a56063c0ca8d671792059401a46e780de0fcc2078419083610546de8dbf1b8236ec0ad8129039e339a094c41b1b8210546dd840f1b7a0ebc20c8dbf07e601bc00f84d902521bbc885845b08ba44120e7c02f00a6007c0888d2b032a2f2481880ab187a10e489c413f991a00bc029801f003204fc67381111a561b9c0e78d6702ca449c89a9001032a2f246e1803501ea40c405584512262103c61e84391b7e36ec6de913981be3c8a89ac1650ad236ec263912f1b814006646813f19ce449c87681cf1ace059437380530202007c00c80150ad2429c6dd80d700ee395c20c8dbd1b7e400407284390bb5449e0ad815921ef37046da903309de44a2876c027008a010c6de8da90292103c2c383f0839f44d409f8ce70032005487681cf1b7e10640a18076a02743dc5e441cfa1da1b9c09f8ce7022234ac64681cf1b8205a420d9012839f03a40c7815700a6040400f84c7214e011401f8dbd187a073c6e250ed991a04fc67381111a56063c0ab86e700a60404013806f00d6035c8098dc1098e429c022803f1b7a30f46e284f92181404e09f8ce7201b14a42748dc48dcf04fc67383f30dce36f42b48dbb07fe37040b482a389da149209fc027054636f42b48dbb027e0ffc1fe8dc11b7e0f068768dc480af01ec0cd80570cb619c404f83c120253fde0b980fd21e504fe1518dbd0ad236ec2078c8d029e010401780530032009409f8ff700d6035c32286510cf6197480690351ace00d407e80ef179236fc61e80a104ae45040fa4ff7829e01040178053002a395c85786811fee3aba857c1731ace40d62078101004e37142729027a18230f488f813a9fef05cc6b3840f01d2036c6df8c3d08ce12a209fc2a31b7a15a46dd840f191a00946e0902703ea42bc263840f029e010401780530202007c013912707921b8c372867b0c9a3fdc13780ab206a135c09f4ff7979209e407280d9048636fc7fb8c3ca24f007c21c80ab179210ec80a8dbea15f131c0a78041005e014c080801901ae191402f90a70cf61b7c1e49127215e359a893c06b006a03f45e4843b1b7d42be0cd8bc9210b43e409d5027991a0a8c6de85691b76131c0a78041005e014c00f801505c60b5c0f9902705fe19d43748eaf0792035c21c8e57015a05c45e480e11acd41be0728dbe816f136402080530202007c33786750dde19ec75783db21aa035c22d80b722090a8e15186e787ea44d2151cc8d029e00bc1518dc10ad236ec3738506a07711446e146e7875e106c02080530202006400a84d7027e19f434086e50dce3abc1ed80d708b601dc0b98d6701c203a45e48dbf078a10e483b500d88360104029810102ea43cc89480d709ae3c52241d00b07bd0a8e84291348253053c0208053003e106420a8dbf1b7640642418bc880a701748938ce700a636d41138dc70252103c20d84151b7a37046dd82a30637421464642a3a24e339c0298db5044e371c094840f1b7a106c6e084d9082a36ec1d784191b7e01bc10c8da900ba0164080801f1ce60c6c09f8db90d0240343738c3d07b6116c067412980a636d41138dc7043e366c10c8da9224e339c02e805900aa084c0808025004e0a8c085810f1ce634ac2c2903b04fe187c18d83f11b7215a46de81b91b760ebc09d867d0d021b9433483c5215e10e461e82a1061a2f2413c843b03ea36fc09480f321e50a8e0298db5044e371c10f8d9b043236a41098025191a15a46dd906f04220b7489c82a30c0a187c28342a384fe014c6da82191b52449c673805900aa04042ff81191cee34ac1518c3d036e3ed4857513980a636d401282dd044e371c8938ce700ba007c00c8015004e37048428dbd072a3bfc30f84f10a05421626383af1ff242141e3506f80a636d410f8d9b044e371c2b48dbb191a08646d4912719ce01642b985871b7a44fc6e0913909b20cbc837513f80a636d410f8d9b044e371c2b48dbb043236a42c38dbd075e450c2c285730a0e014c6da82271b8e087c6cd8025042607d410c8da9224e339c02e80590202007c00c801509ae3bfc1ef913f0c0a1bdc13c81170d0a34ac09e81ab1ace45160b98034a287014c8a0c2d705fd40ee012821105ba40ea89fce650b0a0b74302513d8b02168a89cc3af00ba016481384c70cea1ba41e34301803e02a2110c5591b7e3714205846507d9014e0298d9b042a08846d48dc70602161c20786c08603014c6cd82211b8e0c040ba912f883614b2180cdbd1b8204048938ce700b2136409f867d0dca196c0298d9b042a36a418882211b8e0b7418091391b760ebc897805d2277131c1e3513980aa009c20a83cf087239cc3028c8d023234ac6e1913788a62f24899c195221d) (q (ReplayFast.packedGroup 6 0x28c6e08c8d098e010403f8dc7080e04fc01780530793193437283c88efb03a43be471d81ca037c80940b799ce010403f8dc701463704203813f191a007c00c8015004a02dc26b8b611ace1c7430f8faa96c300bc029801f004e063c0cd8fc11a562f246e18dbf221a079c3bec5590a351c7605b84d719ce010403f8dc701463704203813f191a00bc0298101003200543be813d0d061a0434286cf1d5e1c7406b807702e236d4312851d02420ce23becce7191a370c3be8d2b032a06dc809477d99ce045c7828f37073636e40de905d187902de67380270efa02dc6e290c1187a06dc6958dc30a7a154a3bec027008201fc6e380a31b82101c09f8c8d005e014c3408eaf1b8a05d61f68465218236fc06f8c3c816f339c09f877c814701fc6e381751b7e10145b08d6701d2028c6de840d027e32340178053004e02dc1f6845b1faa339c0888d2b1f8630f401f911f1eae3ee27eac0e91b7a00bc0298101004e0104322867b204e37127e1c4751b8905d60518dbd081a01fc00f802702ea03cc23383ef088e03420bacb61014636f409f807f02ea371a101c3cf0872113c7ea8bc882eb359c61e80db223e00fc013801f191a3f0420680531b8605d42008fe11b7505d60178eb08147028c6df817519ce438c6e24175803e32345b08d67014636fc7e08417027e01fc6e380530202006400a80251dc63f0c06b80e101b601dc5e4813b187a05d4341867d1b6a1aac338812305c60bb46cd81f504de118c84a827f1fd60a941014feb882e0ca42514fc396c2359c0518dbf1dc6323403f8dc707f6011409f91389f83066c5e48dc31f3f03e484c4ee3803e447c6e28c3d08d603cc06742039b5215d4101477d820204ea051c04500a601fc6e383fb027e32340178b611ace03a475786751ff619740138ee300e601ac0ba8db51f3e36ec7e0877d01453f060cd8fc081472d846b380e9027e32340808025004e048c17182ed1b3607d412b80a31f832f248758dc29f3f3234017804500fe371c1fd8053027e03a432686e5003e3e7a771cc8d005e011403f8dc707f6014c09f8b611ace03a432686e5003e3b8c87984131b763e7e1d78eed07893b8e0378ee3072a339a771c07f1b8e0fec6468b611ace03a4017805302023faa5b0c13f00fe371c0298019002a05cc1738dbf080a2d8467380411dbe36f4771803500ee2f2406b80ef203230f4331845d00f603040de839b1b713b8e0b98f9e9dbf371420681731dbd2d860b98b6120d636f25b0c1111a5601fc6e382e71b7e05cc09f8c8d005e014c00c8015004e16dc6dd8413200200d403b8bc901ae01f47fd865d013e1df621c83ce8b6f01140888d2b080a00bc02984ef1792065403e80e51dc6444a277c173099303d40e842e7882e3fda09fcc8d02b236d40ab90a081330c3c6d4407f991a006403f809902ae056c6b38fc31b81026603f8099027e366c64682e71b82106c29680191f8605a40ba8ce71b6a0bb408081230cde19ec8428d6685cf01fc04c8c8d0202009c13081250cea1ba4173843921f236ec1ff83c885cf323404c84ef00fe009c130908900a6040406b80f921ba36fa130c4c71b76370c20a90ea816f13946e2407f991a01fc0a7815b02b243dc673407f979201fc04c8c8d0202006400a8125016e035c07080e501b2359c6df8c3d08323fdc03b8dc102ca0b9c1308dbc85cf339c337867b1ff1098600f825988ce033a05bcbc900fe02640808c8d09de04fc6cd8053004e429c1f980b7087209641ff911884b3323409f8d9b01322f2403f80b7087213bc0808053214e0fcc092866f0cf6009c6e0911907e6009c1fa83fd1b7a36fc2758ff72066359c81a8ce6816f13bc0808053214e0fcc09286770d9e19d432f8019002a009c04f800b00fa01ec6958c3d0222046408b8ce70c0a02dc6e084eb1b7a0fdc6df80f300ee05d46da811f85da431205bc10100a6429c1f98125005e009c86e80b71b7e36f4233858307dd01fe2778099027e366c646802f00a6040400c802716c22d7c08f8dc102b6131c26484c31b76370c20a83cf087211346df80e508063abc32686510efa19d432d870304c20964091809f05da0b9c03e807b00fe36d46958c3d0232045c80b86051ace18342ac85b70936173424b44ef808243b4673411f813204fc6cd8c8d023e370a1cad03309de14a208fc41b023e339c0b4900c823f053c20d802f020245046b380e1023e048c1768db5025305d4296411f8082106c02980270cde19d433d8eaf0a5a42bc6de83f507ee36ec7f08dbe813304fc6cd8c8d0132047c0908fc1227e2f240ca8d2b1b86044408c811719ce04a41ca8dc1228305cc2964395825201040178053004e131c88d8dbb089a36fc07284030c0a3abc3268681073a42fc6d485850c3e3fe41ca8dbca27f007c00c80f501563f0c6e084c71b7643e62298dc29f87106c8a24fc1823e00bc0298101003e009c6b3818f033634ac5e48dc3022244346738041025243e40f38dc121d636ec3738dbf07fa3abc340908709ae141a373c0f908a23f0c1d241e7898e446c2298dba813304fc6cd8c8d003e1b9c8008ce70132359c0c7819b1a562f246e190f903ce3704886913f08060ffc6df8dbb089a3f0289fc14f008244e6017913580a60404893ceaf0d0204ea886c0d701d23f742288dbe83cf359c0a7802f00a6) (ReplayFast.packedGroup 6 0x146b38151021634ac0d5804100a6040401380e103220c6c0e590b30d0204f486a84d7044236f200ac019002a05bc20b807686370b9c6dd80330006042467380051ace054402080530d2e1a6432890b307e637040b790f285cf00d46df81df804e05168588dc2806b00146b380030212339c0858d2b021e04340298101003e009c03f8035179205140198dbb03be03b477641df800600146b380e90212339c0a8810b1a5606ac0808c3d03be36f47da812283bf05140198dbb004e10241e78145006636ec08080530006042c695810919ce00146b38027021a043c03f803521f22f220a2c02700060434087807f000a359c074810919ce05440858d2b0356010489a413f881a01da091c08121c101fe1f9813e806b00b407481510356010489340058006043c0868019004e05ac0028dbf00fe43cc01a8bc9024604fe202840307ee371c6e08dbd09d61812091c10b1a56042467380ef187a06dc03e802d01ae010402981231b7a4384333865102aa427c6e04123821634ac0848ce7036e00b402080530202009c76f8dc102aa1914331867b01473ee409e845b09ae0fb203fc06f0006002e0b581d0800b000c0b5810919ce014c00c801505ce03f46e0807702aa10642058dc71b7a136400286c921220b8c8888339067636d2002c0030212339c0808fd68007014c080801f00320054646802f00fe371c09f80a31b82101c00581111a56147c0a28165000636fc07e912500ee36ec20584c71b7a011479190a7087206542ed4003801605140b280a31b82323400184c71b760014022803f1b7a30f420480ef21e5001600f8c8d0016044469581450146370400184c71b76370c898851f00fe371c203813f005e014c013864d0cb6001403780f522362f2404cc439221d00166468101003e002c0888d2b028a028c6e08003098e36ec6e19131027e01fc6e3840700a6147c0178eaf0cea048c171864d0cb61914351866302ca006400a802500ee40442048bc91b7a01f404e825703ea366c17681df1b6a43f40028c3d019a09fc80e8098800b06ec8704003828a147c00581111a5601fc6e380a31b82101c09f8c8d005e014c00f8003200206540378bc91b8644848189011087230f46dd803f0791000e005814502ca147c03f8dc701463704203813f191a014c080801f003200548538125008a00fc00180050cea36f461e865f0dd203bc03b84091b76444c89183c2828b147c00581111a5601fc6e380a31b82101c09f8c8d00a604046b3818f028a36fc2ac831b1b76131c29090a70c4a010c88e431b822234ac0c7840700a6040418d90a7008a00fc6de8c3d1b8a13e485b431b8ab20444695818f080e00bc029831b081236f40228ee08637370c2ac81111a56063c203802f00a6009c88d81e708722f2403e809f0cba19847fd87051b7a125c22d83ed09f237120a2cc8d001604446958d67031e147c03f8dc701463704203813f005e014c08080270efa2f2403e87970822051432690a70cb60c6c88d4145803200540138045007e36f461e846701e60fb40a280768f2f147c03f8dc701463704203813f191a014c0808dbb098e1e5c853477d991a002c0888d2b1ace063c28f807f1b8e028c6e08407027e014c080801f01f21df46dd84c7214e011401f8dbd04b230f23bec0f91fc11c7607480db01c236fc61e90811791147e06b800b0032005428f807702ca359c07480db01c236fc61e8719979242046e2451f8a3e01cc00f87191792035c6e29081187a036c38dc1d11acd1c6606b80d9187a033c338c46b1b89147e38e8dbe8937131c6dd8dc30812445c0f3844d20de2f2205bcdc509f205d2005c07f1b8e028c6e08407027e32340298101004e339c02080b7001636ec26390a70936135c26c8dc51b7a05d60ba840b1b7e039406f8bc9187a11d47e6449b824a3f5c337400b816e339c020807f1b8e028c6e08407027e3234017805302021c643388d67001604943be866f1b7e19ec77187548017101c24d87190082002c5b0449b8e3201040178053020210446df80e91e29002e6e18407005e014c013911b03ce10e42268bc91b7e03842ac90191ff63abc377865d0e061c6c04f849b0a3e002c2cb83de96c3370c20387190082014c08080271b7a102488b81e7089a2f245b08dbe8e33010401780530202009c26b84d91b8a36f420483ed02ea116c2328651214e36fc381850d223610e424b4671803e44b43388dbd081202dc673804100fe371c0518dc1080e04fc646802f00a6040401387191b6a05c487980d701de19348538c3d0cb636e238ccdbd0812101c0298101004e189428e911b0e3236fc7eac44d1b851c660208b608a3b049438c851c8ce302dc673804100fe371c0518dc1080e04fc64680530202007c0138fd51ff219f433d8671024a370c8088bc9203236fc208844d22353fae37b805e9fc3007c7e14fd5880e00bc0298101004e01bc06b80f501de3fec8538bc9187a19746dcd11b00f60c6e21c809e816f339c020807f1b8e028c6e08407027e32340178053020202dc6de84d9063636ec6dc80d71e290c6e0518dc100fe371c203831a9b7336e46df84112216370a7e1c44f015536e600f8db91eaf2f24776d0111b8536e603f8dc7014637040208407027e014c0808b619fae406205bcce7003e02dc037840b081236fc6dd8eed0e3a)))) (q (q (ReplayFast.packedGroup 6 0x371401a8125214e19dc38e86cf1ace0cfc6da8337204244441768dc7046a366a01ac01519ce04246468111006a34aa007c005004e003c001807509ae0fc4103800300ea009c00284d707e21874101400f804e0054673800300ea001426b83f10ae605d40848c8d00a604041178235047236a46cd8db503a60bb47ec8126800b05d400a8ce702123234017800300a6040401380051b7a01fc0568dc7045e08d411c8da91b3636d402182ed001e049c05b8674801f000c0568dc7045e36a402180051b7a003c6e0807f02ea00546738109191a00bc0888d2b00ea014c013849b04c2446c3268bc90872196c89940ad800a36f403f8175002a339c0848c8d005e0444695800300ea014c0808027015a37040898dbb028a073c11982291b6a36a431280430a3a126c88d864d0872370c32d9136839f044c6dd8145015a37040028dbd00fe05d400a8ce70212323401781111a56000c03a8053004e366c0e7849b223610e46e18453179244cc32e86730ca2434c0218db5045a36a20e7c1131b7605140568dc1000a36f403f8175002a339c0848c8d005e000c0298101004e049428e86750c4a36d41168da9008602de05b8eae828b00546738109191a0444695800300da007c0ca8f56822700546738149015a370400a8ce70212323426383bf0b2a000c57d86251b6a08cc2b740ad800a003c6de407f802a339c001807100ea01fc6e384070546370203fc027002a339c08a811300fe36fc0ba8109191a000c080822f046a08e46d48d9b1b6a0bb40078dc103be049c33a869f217d028e22780ac801f00548368ce6800b0054673800300e201d400283f9072a3702002c175002a339c0848c8d022234ac001806d003e00146d48229045e371c007818f032a359c6e18bc922621b9c6dd8dbf039e131c2db8dc0801f371400a8ce7021232340178053008a05d400180051b5208a46cd822d1b6a044469590d30cea3abc38e8144800b003c6da8005187a05d400a8ce7021232340888d2b0006028c11a8d9b04de434c0ca9031179109be00180a3046a366c0e98005187a01b400f80cd04fe014c7ff866e8147001461e800300da007c06780cd04fe116c0298dc70aea0f847e786f4801f001461e801f000601b4066827f019e116c02982330472366c6e381d32035001600a8ce7021232340888d2b001e116c0028035831e0512002c01519ce0444695804502ea0424646802f0006014c0518d67223e036c328865d0cce0012007c01519ce01140ba8109191a00bc0298035001e0f6c377864501b6051201ac04502ea00546738109191a00bc0888d2b000601b4029801f05ce0f841ed8575075e371c6dd82350472366c6da826f1d5e193c33a86a121a600d40ca8bc884df000c036801f01be036413742e7802a339c0888d2b010201140ba8109191a00bc001806d00a6040400f86f10dde004432283af01be03646dd826f9b7e3f0c5e44175802a339c0848c8d000601c403a815b201a370200ac00300e201d400a84d702ea05541104175802a135c001807500e205d4110c5251b81080e1f690e707e1078608c8ff482eb005426b8041000601d40298101004e13646de8dc507da05d48608465187a36fc20181e11a56042c646802f1d5e1a0409d800300e201b488f871a83c300546e284d91b7a009c001807509ae0fb48608c3d08b605d408081b71f6a3ee20efc00300ea009c263911b1faa36ea00ac015028b359c051cf510005026613785be806b0bb40f082570151005602080530202009c0a880151a56046408b810b191a00bc01a8dbf01d201fc78a4035802a34ac0858c8d02023b8c84380351ffa000a01ac151003e3f043408ee3005e0104001807100ea014c013845b0ce230f406d82031d5e36ec1ff9104802b005461e80351b7e026433880e101462f22087c3290155028e001806d00ea40ec2514099806a36fc0208151020206ac8438681002a30f4001805303be36ec0198eaf07ea36f42338ffc806b01040a881010356421c34080350cfa196c001807500a6009c0748dc3013e36ec8758bc901320f3a04fc03307fa3aba01ac00300da014c00f8027031e06446468bc91b8604340878eed015636ec22880331b7e03a401a4015820206ac843868102a20104001806d00a6007c01380db002a063c0c88c8d1792370c086810f1dda02ac6dd8451006636fc01ac07f1d5d005606d8fbd08b604040d590870d0219a433e865b02a20104001806d00ea014c0138ed71b8a00146de83ed09ca37042ac90b31b7e36ec6e1844d09450016040806d00ea048c6df84a30872027c81d8bc88007014c08080270006042c0848d2b19ce01040028d670356054401a8dbf044230f406d80a31b82005407c8bc9005a0b9c6de831b210e1a0475783f5028a36ea18dc4d71c990b9e01a8dbf0146370401383c081470c6c0028d67044230f406d80351b7e000c0848ce702a2042c69581ab0082014c080802705ce36f46e190b11b7600cc1ff90b30c8a1a0433180a28787116c1f642e7800a359c1108c3d01b6000c0848ce702a2042c69581ab0082014c08090d50d0242cc1738dba863700146b38221187a036c01a8dbf000604246738151021634ac0d5804100a604042058417082236f46e08dbb21aa42cc3404221806a36fc0798719000600d46df80151b820b9c6dd810919ce) (q (ReplayFast.packedGroup 6 0x1e0438a84dd07a20f642738a689fa30b6c7e8501b8c0e24bc44488b5122e3dec257850f20361e02219c5bd086610d4851802a8d6f133c38786b6a13329ac2458a4aa12b02bc62b80890a91421e46f88a311de23fc11f85c51ad1105601d8414a10b143c5ec508193722a0446f809b17b202c40578c571f1201ac00f8d3f1af204b46f1c18f193d130e6f28605059617f426084c31bc6326c88b909b0a0941be25a906b8c3e3fba6b4c5d7083e3f2a674c54f08dd30fe6b48ce9036230fa586ce9b1619419612485bea0bb12b42578e45162938b60c08e2d0a653d863af87211ec117f631785fca0ab1874559504b845208423aac2cb0c6e0d8c1a445fd8eaa17f43af8ec10f02412a3aac5b30ea9412644481811c5a290a823c4a7148540fe3be894ea077104c296503987863fd2762cec5148540d66248cf30362360a813c42508ad408e0d08ba69dfb3bf452150218e8215e2323c48d0c8e3bc2776c7450e653a060c08e80807700ec01c8570882b3bb420a4ed181de1dda316c6070dda1c2c316862b0b2a17cc768856a9f9f12bc7e7501d8852116280dc6ed0995046e0a484b90235405e2878e1b202741342654f018c3e3c02807c17f0a6d16362ee858ca01b10bc2a35003830205ec4934e038bca380a800c19517811aa60c784ce8d03012c026859283fb07f435486809fff01d41084ffb884211027fcc1d5064d15e62e485970c2215e276cc5ad0881072e76c81ca93f700bc01984d28e071c0c37083c48c53165c308862893e727cc4fb886d13f53fde03590889ce739cc09842a389160a8a7fac1e1030d0986130874e9f8704742674b6996d23f0a181c71b06053fc625a86049fdb00a41e58ce69c37181c70d4ed38c0e3b4a7f0c5b5069d3f662f0842f0b7d3f5e30e820f064d383e707843b17d5386e3098e1a8d731ae42f54fd58ada15c411b911709ce38a27e3cc8d1e0e2e5a7adc18f1a6d3ca60bf899885171aec3a2828b0bd207dc7ad4e818962173c12086330b823ca474085f10bf23f1a7e7c50f099d3f1e31987230e521d7c76085b306a13f0e30390489f83104c1e74fbda08e1d7a740c4211d0110562b884150ad93ee60118027030d0ed61da841489bf184c26f4fb79e963d7c20ac415079d3ed621284589f0b026c2e282669d033a047944f8399422f6c0cd8d7a99df06846bd4c4399de06c46214f57832e34421b9c24705a60dcc1af4449889216fa7a6c7450bd53ca625884210a6d3c8e87280aa9b7318746dc4f158cc6176a783c0f701613c0e2e785e89ddb07b40154e2f872238ba76bced71acd3b8e6738da9079d3b7e687819917713b5e5e481911a553b4e309850f0c553af66b68c91031e34ba75cc04d07d200aa74ec0f902253956107902a9c6318747c140938126021422c4e1f84f20c341464e1184f20c347b84dc7a22e37162b58dc3881e36d21ddc3bb097d37067c28a769b7f19cc78980f320050aa61548eb9056136f683485850ad936ee2d1856c9b730f3c6dad0650b4615aa382d0690e0a15b26d4cce700ea10546d447478e8e08426d4c1f50ad9366e2e182669ad71d1c2a5c56d1c5215c205bc607016d0d8670f854b06c1339e2b8906503e9315e04280ae987b059c0a54b61841e187422383230b2a0cb43144afb8852151a425c84b204522b61238e309097008401281888eb30084122875886bb02bc043835c8f2f0b341b38f4c8efb0b341b2903e80af055c02b477982b240823b7c04d1e051d863198778866f058419b406980d240e23aac5a91f8d1c762588ebc8e3708a43b742af80920aba091c0df02451c6606f90e08e0b08bc89e46f1881243a2374c15521a9028606f80a0828b10cc0a246e781e242d236ac41b1fd914862078520815b10ac05645d382da403a2bbc5d30aed1a7e30e884a8d3b037c6b5469981d63eda34bc6150ec119de0a78754852f08ac14b4037806e1a7233ad03d115919ce04190d88ce305ac7f4466f81da425216bc4091e510b5616b82d484f707cc7a5845304f519a60bf85348cbf445c2c645a78cbe19841be8637160e1704566890d0a9a2bfc5848b0b0c1e169c0bf865b14aa0b341b386d5069d198682b8a968cbf27242e18b068cb70b4419d90548c9708c40fa45db880603ac32245b781f202c219bc625066d15ce0e981e28adf03c406890b91e0d149612782a51e0d14862c383ee8a3f03cc2358f128a3b178423f44eb81ee044a24dc0f908a23f721f8c5bb04ed0fb62279116814703e405143c9846e39521e1c093012216fa1e0c0fd09550ece07c8fc285ab0b540154395876242c2173c0f309450abe0b28ed2854f03c43bb42a3883e10f2146c2af0b760a9a137c5cf051909862b185c90c9508b63c3863e8443151c2a484b50aad081e1c480bd17f1079e30f850483bf03bc78941cf8bfe0c920bac33b1c39051601180270976061c2a4412781ea044e04280a8816f18642878e9c815b029403fc2490129014e62b8e1108ba382201ace211e1900560a78ff0801f13e40a54005879e445c1d9847a8007000c03a8071000a135c110800509ae05d400a8ce70212323401781111a56000c03a8053004e00d400781df223614346df84391b86079c5e480e52266197433086510e0a011424b83c31b7900d61fc807f1b79003e0ba801519ce0424646800300a604040078dbd008a) (ReplayFast.packedGroup 6 0x2784590812106d63e541b8850f211e327a1a3cfa315710cbe26986b70c0e0b4419d837b1efe41bc08e830315722a8c257850f09a2133c3c0870f0ca61dcc1c08e1b213a165c82a430387160c0a0e6c73d039a18d435b84d3039a0d8c28b860f065e146456f85070c660d1c4d789d102420b3428787e4868f1adc2e5860f114608fc3078607068d146619786b70a2e172c30781cd06c6134c214854d07260e7c1d08519106226bc4e889d78242275a418c4d30c1e1adc2e585191062228e09082cd20f23a0c268898a9063183c570894e8f47172c3cfc60f0c7114661a1861f096a39dc302854905960b6c0c390791e6a36a41e1808b128a1c14146432f8a2e073426988a3119608fc28c8a1b0a0e245c31a850f095e0b343d1879f0d6e172c30783630c66181c1cf83a107460cba28cc2cd0f461e7c35b85cb0c1e0d8c31984d30c0e10a42a6839f07420e8c28c8507122e12bc287832f9d061c2c3af8b691ef2386c5ac8b63065e16640738ee08a3312d486c4517839a0d0c269892f0a2e146441848339b761d1c03890bd02960c82418c5070c6618d45378b2102420b3428786130fcb2e0432a451994de0484594451786c610a42a68fed07260e841d189e114de08fc09082cd0a2e141c590850f09a21b5c1a781790a9217fc7398cb68a2f217401d861f096a39cc3028549133e0b6c7e8808b010a36a41e18ef90e0a0e0c1468a26839b18cc26986b70c6e15344ed860f14c62b7c28381cd135e27440908367059a43520e6c1cd0702194c3bf8a291c7e40fa0e6c23f06d2172c3078607039a04841a3ca4114ba12bc28787e50c7107361b485070c1e18cc0e6850f16e6379464f8655211e0d1c69f41cd86d2141c2e5860f14ba2b544198831059a3f1404d9079142e073483e909102620eb4012864b1fa9073664f8b971f8e145c28c8f890572073463d4adf8b960d0c30f84b50c0a0b6c7718fb91c6618e43c1877f0df628a456f83871c7e1e5c4d74adf92de24f4747897894c71adc26989db0b96183c31b854d0c66228c46582cd06ca286c2838917215e3a0a50dc8a311960d941a1861f096a181444482db070e3b8c8438fb91c65276e31b854d0c660d0c4f0892f14de0da409082cd1652210e2838b210a1e184c869473d86f60b4419d82fd03ba0bfc84d811d09a61adc303863720de153438988430e7a0da44e884af0a1e134426787810e1e194c3b983811c3605d42cb861d13b51cf61bd82d106760bfc08e82fd03ba1c4c42185cb0c1e1cf44e889d789a23a0a39ec5cb0e260dec168833b05fa077417f811d047e1cf41c086530c761e0435784d112622b5239ec71306f60b4419d82fd03ba0bfc84d811d02ea0c8430e81f70e7a24c43598e8709a215e458d473d8c0e2b5456f84af0a1e15e4384c4cf0e121cf2421c9e116422b941b4823f09a21acc498471386f60b4419d82ff21360474303892f122e183c257850f09a2133c3c0870f0ca61dcc1c0862702ea165c30e892889a72484421884509a62aac71b838b1f2a415c16c830306e23c0484789d714c62c54283812106d6143c64f44d38d6e2cb42e5860f1242134c32d8a6306ce0b3438944d38d6e2cb4307892113ae0da42698a63059a172c389d0791325134e35b85c3165a172c30382d106f63dfc08e909b0e26286c1c282b70ca64174269471386760b4435b8b27071e38c40ba83210c3e07dc58a90a30e26386a870c389129d436671a88ff0bae15244448179070e1b741a75085870e1df24eec61f1ce51ade35b837106fa2cfc55a892b13ba183c570899a8d1b1a340d44b8f8c261952594c9e1125e2b9404d8ab90c3e12d430282dd05b604c47718023015e267c0c3817b171d134628784af0c0e1bb43858b2909a13f16166860f1e691f963c187810d6a1bb449887e509953cd61c285d904823f12594d04d1c352b861c38f351c7d1ade35b8b290c6e153455a892b15c20e2c82b83031f460d744ee8a6b163a141c04d836b21093e8e25a8fa28d6f2cfc59486370a9a18cc1a1860f12562b8435b8a6b02420d9c16690d90c3e12d430282dd0262266c0bd907918d6171c86ec3c3030d41e60bd838720f23a2286ccb1d0a0e435628790d396e6195235bc92b0c0e0b4419d865b1efe41bc17e89dd023a2c740ee8369047e12bc28786b71261195630384af0a1e195476750c5894e14ca586c5d91619134e3c187810e8a1bb42f4904d09a5430625886070a1e3d9c74850bf8ebe1c8c2984b278b2a165c2238b269ca70b4419d8322967707dc1078579167516c63bf8a290ef914de25881210c0e0b340bf836705e214dc2da85b11ca60d3a85cc5bb04f10c0e16c830306da0cec738861d05be0bfc3a3909b06413de63038519066218aa769c5d70c71137e25787150e16137c7bc8ed28af717442bd50b59d52290a7cbc3851f2d424e71782df04210c0e82b82d906da0cec0ba832321360c0a7bcc1351ef141c628190930a111d6e1668241069d1b0e111907085e30b3430387230e521c9c37686c31d82133c178834f0c4616cc3ad44dd8c26143c25787150e1613747978e1aa15f181c257850f0c262dcc3af40bd870602f46234e5584860b0c72a4dbb83ea36a46dd46e784561b9a853c22b0591428e5948579164d426684c8a40a143253c0908888a13f27e41218fd89497090c7ec8a4b1e1a))) (q (ReplayFast.packedGroup 6 0xd941b488ce8e2717847b847118a22156a384c50b20a514261f585088dbb12342ad426b84d616fa16ac2d51e310ab612782ac8d8f0adc7ac44c18c0e1302362c23d056e099235bc1f31e96114c13e465582fe264a2c6c0190b19164e75c85928b6705f482386388b63181c7e7458d80c604ba28cc06b0591145e1f283bc89bf05c40e844d38b62194a261c4b51ec50d46012818685e71b741a842f19f9a147c22c4207a11e04c4170835a816f02dc25882f10986081c1c0838f071625744fc84d31571081e05b84c3040e145c1798f95060605e426f861d0a3229745348f250e99137e26184df0a3304841798f9502f2145c10380b70962181c29987230e4e1bb43c284cf0f46143c58e44df85e63e5416c81790606145c10380b714ba1d3426f87228a2f02dc29782f31c6e3e541b882d90c3e3f6c0a484b9064a0cac19f834120e2424c2aa886d07d644bc28242f389860bc410380b705e61c9c3c287a315690bce258853302fa2572103c2f10a2e081c17945178c3e145c71b825304a2216c42e8eff1c75145e1788ab889a717640be860f218a3a22262c74d094e3a42261c2f1016e237c7ca82d906e23cdc4978179116a183c2ec84c3122e3a6c3a644c385b238dc3d287a11e010c1e2e58e9085e302dc31884c3060e0bc4307853702fe12c4862874b14d50bc60bf84b114de0d9c299817f096218c409082f089870c1c30380b70962232c166892f0c1e24ac2e583478c6218e43c08f610efd0c1e05b852f0686062c1bd82d106760bfc08e83070962130c0bf84c5068e172c71690c11315131629785530a0e2c842878d5a89871c4c495420786f60b4419d82ff2136047417e80b70962181c5908b3f040e143c38443078c3e0b4405b84b1060e0cec1bd909d07020d1c329877f0e424124221c17f0a650d1e716899a860f187c16883430a5e0cec1bd8b3f213a0e3c0c5899f144e24bc0bd865b13c20e641b482b71a550bce4978ab920ae145a103c33b02ea0c8430e81d504522cec10841cd8a9a38d205bc1cd06fa415c26986b70c0e196c31b854d016e237c5198ab90242183c1038aa3095e143c26884cf0f021c3c78687731516189c2ca85970ad62acc88b82a38c3a1632103c1cd06fa415c05b8ab90c1e237c32d8a3302421fe426986370a9a1adc30f84b51ce618144ae82dd05b610cc1a38207065e1e043298ed30712427c5454207896a187c2e5860f1502170428584ff0a0a15441838639151612843c1848b0e8a179c3128c94816f073432d86b70c0e081c15180b705e60e0432987810efe1bb43858a29088613062579016888729743cb898a85e702dc1518507040e183c0e6837d09a618dc2a6865b05e6048452e84af0a1e13041c28de5033a06840cb8d8117c23524042912085e702dc15182070c1e07341be84d30c6e153432d86b70c0e110c257850f09a2133c3c087110e1e194c3638773070a386c2ca856d03ba13041b382cd05e5130652589ec8887183c52e8367059a3cd450b8e550586090c70f8b1b04ee07dc0ee85790d8a0bca05bc2a30a0e081c3078633039a196c35b86071196245c16684af0a1e110c05b83810ca617f42618780816f143c2578633039a134c35b860709820e1445a8e5504863f6449480b711fd1306307865316f63c7a221c50f0caa158c5a889290c3a39ca151c6b7040e172c3078633039a0df426986370a9a196c303861f096a181416582a3098204848508a4102f60e1c83c85c10ca606843c187810efe1bec51483510b6616d43af84c5088513060e6861f09a612d430282db05ba081c307837d0c6e153435b84c107020c543298781065e142c28285030a760d1a260c2a3039a134c1be86370a9a1adc10385cb0c1e1304285832f1d05130630f84b50c0a0b6c16e82cb0cb639cc26083671e6a41e44a28e550586090c6e38e1f062e1412260c4b50fe2253c219817b070e0d1c636853d09fd0a8e0e6861f09a612d430282db05ba0b2c32d8e7306fa18dc2a686b7040e183c31987a51196222421983870ca61e0c3c086fb068e0a8c260838f062a22d42828f350a16130e175862c8983194c3c0870b0cb6232c30f86050596183c1be86070982142c316862705d6165c79a89291caa22d2260c70b0596187c30786330c0e130c28282eb060e2d9c7de42a38596134c25a861f0d6e181c197850b05460c5428243478076445c6e3856b1d7215fc83242a3969e0a8c3af432f8e161bb4303904f09a90a8e47785c1096a32a42608ca7222e13fc2a882a311fd081e31981cd06fa196c269892f14de04841b382cd1086196c1be8a6f06ce18dc30f8e73133e05ec635853d194507360e684d30d6e0cbc1a3860f0b96081c28c873d06e22a8c4eb8a328e7b081c28386370a9a1cf409087e5137227441c58f9505b23cdc287908f135a24f41c48ca88fcb0484283836b0fca143c8408c9f211e3e523f2caa315aa0e2c7ca809b06ba423c5cb473d8a0e28cc4d78a5d14820e2c16c8f370a1e026c1ae89ed21c22f8228cc8df1c6e0b641b88f3704a2339c1df901a840f00ec30f84b51f4639cc30287f911be28cc16d81211b5214641c983a10c6a38d4545895d028a3f44771843504420f0c6df8705040e0a344fc45199372237c519836b0c6e15345408ee30136008c0578b96868f0cbc269892f068e145e2838a6f1572) (q (ReplayFast.packedGroup 6 0x2b9e016803f21192b8e2f28405057d2b860368071210602a204fc0df013d2b7e0d5815121152b060c1890c957f09b479e4483890619da0e9c1d300aa43221edc3af07b507f60fe813a853b03c414e4abd8322443a55dc2391d652ade05b8a54956708e4736466b8d5619aa551c1651eb92a6607e8a7582e6074204ecfd3013929be1718e5094db11442db4a6b88a2153a515c07d01c602723b5c16503a11b263b58626823f056408f429d853a3c6a199c6c9066528968018f291121279600980a893c308bc10849df87260c924d2c48f13c1267687784170951219e4338274926f3704588492d927629e40908b1290d324d449d859712710726070815703360722433c0b71615063620b818c830702dc0c14859805208341f748198c1e181c5138a3320b11d8e513862a8dff3f4472245778ec61bfc2bb48179c26316422e8e0c8ecb12d482d475987260c8239bc5d70f3d1c260d88d8b08ba363a36cc45d181d00e601c90f48d7307ac3ac46af9032205c015468d9e4e1932060cf17018118f630f82db0c09110e14a8776827f013409f435b85a60d6a1b0c63d1662110c560836115ce163e1b88f0a86c3110c560838b06c226942218ac1168e0e2475b8a2a86c324dc2218ac10b1e10e41b08c57015e094c74943618b1e279404d844315820d845f1876513490d862c789e50872110c560863d166221a4433836118ae2f9449b458f8b1e110e5a3868d168e110c3bf8a29134a24dc357863d16621e5c8378a748d5f2c3c5918275126e1abc3c2852714d22692357cb4708861a361c389a48c7b18f45a387270d5e1e141c084428c7b24dc3468ac102fe18f2357c9370d1a2b040bf8b470e521c9c76087851d76110c5a183850c3a28ac107894f1ca6279453a873d1e911a5e1b48f448d1b1a345a384430efe1c8431e837102f23e4a346cb471d6e28ac1c489a48c7b290c587463b86ee18da2c7d057158112ee0d68c4a888718fc31e8ea30c92176430b8b4315e228ac39a8b2287d317042e782b70d723e121b6c2cd02421a341a742759682060e0c18ab706da110c59582750a9a163c5a0892d03062adc4ce8797168a1b6219fce990d2d09d659e8ae30b822d042e5892d03062adc1f489df04ea0cfc1b3865b14d909d62218b2b06fa2c240c18ab70476090451282c31fb209e4576848b04e90cfe496844316562c245a0833f0e1e060c55b8d691f962bb420e902d144a196c53682cd0c16048479a84bb0be6185458f84cf167212d42a8870887d317045a085cb125a060c55b823f06d2026c31d8d690d5e2bb46cd8931056e077451283e914da1bf61bd85e985a217a21f4c183156e2d041c7844316561df476087871d160fa47ec45fd8c2e3a2225dc4af0c2e17f220ac4bb097a1052221c92d161212c40c18ab7067e1c9c221458f8cae29b2222c36702fe3d1a1a6c241069909d619f86fd012e10e421f83bf088a18dc19f86fd012e10fc1df843904ea24b40c18ab70b6e315c2c78d5484eb09d42b844458ad618d42b888570e6e07cc222485781f24052222c92d14da04840c18ab706ce1cdc42b80ab00d604cc64e443f888a169421f4857925a060c55b8023003e3edc0988a6d06ce048464e4737925a060c55b89df01623e242db80af18ae0da40358d77003e34f4096818f19391b660c18ab7070e1b622f4c33b05f9163e0bd899c867f2d040c18ab7067e0db61c3899c867f2d043c286d883073e541c5858f165624b40c1833f14da17a4584908f024232ac29e8cac867f0b6419d836d05f9060e181905703060cfc39b4183a0ae41a416c858f1656060c19183211cde01c439bc1f503ae38da2c7cb410bd21b643bf872102f2163a36cc6490c7e18f475d8aed0bb2185c59c8a250e6a2c7a2f4cb411d6e28941c4899c8b1f290c58443e98b76185459c8617163e183442c88570b1e2894273820f0496093c1f48eb91fa20524195458f8c2a2ce42e5860d070a0adc2c781f70e6e1aec3c1863e8b1f170c729858f14da16543be86d90bd110d65138b410a1a2c9220ac43508521052534c1c51f2125de4bb81c511f9298e223894294bb05ec1a74a4b838a3cca520c44711c128ee13480e304c51a0e865868294673aa479844a79de2129c7694a278a2a02da50dc6171239285e2868f9a869b0e0c1a6469f87d6142479d869f02923a922fac63f0c7a16bc2fa49ed895e143426549db8c5e175c20f8fc893af172c31f426f856e09ba4e8cea90da61d822bdc045008615ea1adc36d06b5257e274850691c32acc55f8a9912be2af455d85cb11c241824d8c7a3135f123c72548e1838a23824d6cea707811a9e20c91088cff12c4267400d8cfe1a9c006499f80f602fa095c16b02550d7e0578c5704a60d7a4cdc01f00d604ba4c9ced90bcd1b663a286d89317066c6774337844e0cda034c06300d1253e1c78e548af718542bd42e58c120b924a2c36706d226ca49eccd71b2d24a620b84a291270904449427b86f209ea465c54d0cad228e376870b0981216e03584a28caf0dec31b45c98b92165c32b48438e4620c628a86070dda1c2c41846578cae39ea418d0131cf50d2612083488a13186c28446b7891e17042f542d58b96179a13dc27b03e61adc1249063074e0b523f2c17b13291e860e2848f0abd1d7e2478a3a8e9b090c708473d8e7a26c41b388a68e7b) (ReplayFast.packedGroup 6 0x14da143c03b083608dc76a42618b0e1dba0fdd0c71fc507e613984ea827310ec41d41379c763fd2076c32b0646045461e40bb8c163e7205ac047009a15dc23e80b50176154c217847f0a3a177407681370fd21dec1c485d50efe28a431b83630f6204e41b887fe827305ec1a641378aee02d405d804d008e11f42a980ed085e11fc2e3851d026e1f7441a86170fae18dc3f883630eda0dc43fc4137826e011c0268577016a11f405d855301da07e475d87850a4e04e4402879314d2200a0fcc0b50aee0134023847d0176154c217847f0bba20e418387850a4e03b409b880b0273123c3cd41378aee0134023847d0176154c21784591e160df459540ed809a011c217847f0bba171c28e8061002e1f243e287b70f9e1f3430b83070f061d1407687bf08b204dc2f78f0b06c63cd43de8377015104de0268047085e11fc3e785dd0f9a0c1c3c185c70e8a03b43df8455077e1e0437689ed0f8503b624785c10bce165c3e840bb8aee38d405d80ed0fa21f1c3df806300ce1f0c2968a270c0e425c707871c81db007405d8067079e03b42bb8e350272018c03080470092074477990970f261e5477a81371aaa10ec5d9413980c601840238049038a07447798ef4826f011c02481ab035a303a076c0bb0aee02d44038047009a04dc2f0851d01da16f41cc8efa826f38d4422804b0fba04dc7508854826f18545868824817715dc0268047084a11fc2ee85c70a3a38d405a80bb109a1f3c3f4877b10560e242ea877f0e4229343d840bb817604dc3e387cd0f8612c430a8ebb0f0220c43e84137817604dc42487e110523dec3bf8721149a1eaa09bc4591d761e043858139053e04dc427413980c60184023804903a23bcc36c8798826f185425885b31c5a018400b80a90c761e4205dc7c9108a1f7442a8825071212c42ea877f0e4214cc0be87a4816b15dc05a8e350e1102d63ac85b90aee02d440684550bba2104432887110ba018c032806710ea38a429585970a22385a05ac5770eb2177443288710bc21fac3c487d510ba123c1308e3510820134025803d008e012467f8db11c0a314c09b813903f607e41ea83d7017602d2130c5770eb221c42e0885d091e177443285e10fd6171c023804d0096214431884211b6238146298575050e09842f34759808e01342bb847f085e1c263ea885d00c60184023804903a23bcc3da86d9838a3bd22bbc577103a1f54031804700ce21d4417852d144e1d6436c870918a91b66026804700921b6467d47c1836a06f466d4759808e01243ac479b808e012467f8c530362157a3cac0470092362462681b119f11d6667f8c530e130134384804d008e01243ca845d0eb233ea3cac04d008e012467f8759837a0e6c43745778eb22ca43e08061009a012c00c801706ea11bc0548187203a08842dc906f1f66018403181d10032019c2ab85451e7204b42b5893d0b2a1e543c987ab0aee1e6a3acc7590fa218dc3ac881b06e220043fb83870c921dfc51487970f651d6640b87ef0c6e1d64513880e8eb31824307804b00922cc43b487589663006400b801b003a38843d186ae8eb31d6431548178f822cc42ab88169663018c026804900ce12d429681e68eb30cb43ac47d786ea11bc3d287f91c9e1f5a596c15f02ba18aa595c061002e02a2594c18310492c9e26c80528f8315543e04b2599fa117468047c1902e011c02487c118b2341c0d881bd1c02365a591c04b008e01241c78321074e0a32590c04d008e364461b845d1b19205e0268047102d2c7e23c84710b7d2c760cb90aa92fb25f451382750a1a263a4bec98112fa14444c34b1b82ce431c7f34b15807639dc7554b0f84be066451546a780761a9a584c1ab02792bc6042853d03112bb630f855509fd2af6037806d0b452a2e1908f77064921be6fa8c4908ba37e242cc417200d20ee0708abc8bdb05bc8784141a20e0502065c1550279025612780cb01291356247848b1515133626a85ed09991f9e01d80491dcd030e06f845d01851f6e2de84568f0f06d40de8cd08eeb3b043c389d68edb0b3479a45f58da638841c385f48dcf1e0c3a282d48b7738ac2c5ce390e6d162674a82d90e6a083c30e87748adf17cc3a544a5836e337a23bcd15185633521f7cc832002347a1eccb9718f6064463543b782ba325a152c3d91cf90a7e30885971cf5027603d80d9013a267a076c04b008e16f42dc82b081ab03c485340c981e61292047c03f1822010c672900907de01bc04782a1054a03241db85be811f00fc60883ef00da01bc0218ce52012023c01f8c1107de010c67280d501e63404036900903b608442c38d0b0ade1f9c1c58f3f0ffa21bc1f5876d0c2e20ea06ac3ef00da010c672900901aa076c076858b0421035601f8c1107de01b4037804319ca4024047c29f10b20844735808f01a903b601f8c1107de03c46758cf501e634040768ba500da010c67290090b7616f40ed82110b0e342c2b787e710de0e140ba87fd1cc21f6c834825d19c50fbe01f8c1100863394804858907de11dc3bb456f8ade179467543ef81a2008c010808d011e39ac7ff83ee8b1300fc608804319ca40241508525053e033a1dbd0cf088e0eda2b7c03f1822010c672900901e208ac14c82c90ade39940218ce5007e30440788299201216243bb44a58816119c252456f85320a7c37385890add))))) (q (q (q (ReplayFast.packedGroup 6 0x37246d5819505120272417c5a9068d20ae20884aa905317043a286fb087a41342f348278c3a3fba353c17101fa1a9a0ebc1d703e9057e0ad815f02c231e2412c01f0199205e2298fdc902b03e420891148e071064254449787fa1c0c24b480da0663c822c5c58b0db912960d684a48a3301c428c480b982e343c0d88cc090130c1c7b28a16900f14347258306900b14344d783068bfb1e5c5a285fc9007185c727480182fe25823ffca2512c91fe61c389508fef34e463982ed1a491fce3a290408fe303c403b46558fe2222432a895c8fe31fc446f817d15551fc60bd818112411fbe21287eb8bba11fa3f4c04900960c823f0c72d0ab91f7e0c08ec51ed51f76025822f00ed1b6e0e2817b0db629723ecc4270efe3aea09bc6fb0e42149c09b47d79c96275a3eac1a1033e32123e6ca230916282a3e5c48f0912240a3e4c92b11de122c47f47bf97ba328c0cd8d7c89ab13545468ab489ab1354540848d14f51eae0bf84c48f4f05fc2844771804600a412a4763999a06c4612471f8a62108429988d502fa255a386c9f507122562345c38313e1189e1c283871285109e514872102fe19a429985b50d150fa62478fa487230d9c3b6438d9b3e375c1768c9a85c3289c4d84251838a418209bc4210b82123c313853480070c0c001813714ce38dc82b825114b6339c1df8a791f5e0fa2158c6070ec50936210848f0499094e5138efc80070e2c001424d82fa071438f8534840f279c4d289c280070dc431b82e3026e153c158813706e2000c171892d12760d8443a82070c6e153c12689e906d6323471782b7145d09361b882df049a18da001c37105be0e34001424d848e3b34723860305c2109c052844b08a600ac2b583bd0afe370a001c39106e218dc09b854f05c63ebc71b90571cfe3e5471785bd19ce05e41df824d07d22c444178915142a000c12943e99f2a05e42588a27099642d4383439186e218dc09b854f05c6214459989271c6e415c73f8e2f0b7a27641298a2100070dac15b8002871b0dc431b81370a9e0b8c158c371074e0b7c71b90571cfe38bc2de8da90c9615b411b8e23059218740308e7704a5093612689cd1156289c29981211d09093625889cc826f0dc431b81370a9a0ac41b8905716162b4c588848f122a273404d836b049a0e4450a838d1fb20d742508bd6872308f41f4424d847609341f48a14826f153415882e306e204dc090839120ae0e2c7ca89c30a7a0dac1038ca287230ac409b839106e20d84433848f1c6e415c717823b13d21c345174391872204da386c36b07d10e4605b8a270562048430581850e620e442ae8455838a269a1c8c2b10c16048451381850e6202dc247855a830b1bb419785f3099d04de2a688f7125e24e449d85c1091e0d3449a8f95030a14fc30e813685630e44158830314b50e461818a7685630ac41818a7885630ac418188d28563415c15888670b82123c1a68a27072226cc539855b0e661cc437d86ed0e1639242608a51007629821c8c2b110ce1704247834d144e0b4c1c8809b08aa1c3439987710ac207144d184c10986264222ac5c10df61d1421f904d13250e4643389cd13ce26cc4f4893f091e17041698a27069a07142b089e30e62130c376870b09822752158c58f0606291a154cf4d0f05022e2ef824d0722083c74a84550552022c158479b80e63d3a3cac61f0c3a38923c4c44f079d043e872810e8d3f00b40718eae8ccf03bc85d46278abe06447fd409d8376027201dc4b50aa200ea24cc0e90c56189c59684988b5316b42d490be8a133cb427f42fd85a20bf20fec02f02ae039c322400d844a2b8a004c217001a199c05f8007001207f20e5c0d903960b7227fc7851f1a275c1b04431a22e15aa106c61d0bba1a0475083eb041a00ec2f784311e7612140798776807721b4750822f041a0fac30e85dd0d021a7c27f8509029205a42e4803b09091dbe15b8f028eb304bc01281f4899b02bc058801f1dd5094e2df8e6104a63fb401541a9810a061a01ac85310c61e2440a80350d0e388439b8860806b06a441b8035104d06a60d488470ede20242a687a7005a00bc25a87591c8500d63c4881510c600cc017850d099a00d438347898352211c3b788090a9a218c019802f1c6a20dc30b88270a1a13343838e210e96217a3b7c861006600b441386c50e1a1bec21f848f10bd1d660bc87cb038a068a362c033005e289c26641a98f4e06a43ac88e110c6218442f87a30f061ad482b87d90b860dac36287f31ce21f7a3acc36906ce1f6432d87f28d1717ec1a741a98352209c3038860835300b4017875903521a2c3768827096227ea3acc17d0f951b1601680310d8906360738516807700ec0c6413f807604fa37fc03b0dfd1a7e01d869e8b2700ec2c9427b807609ea38ec03b1fa11c2601d8f00855f00ec15743c980760f2236cc03b1f7d18ee01d8faa8bdf00ec77f45d580763afa213c03b084d172601d8ea48b7300ec72e45b38076395a015c03b005501de01d80768b130e2c0c3457784be096c5e245758076105c761453782a604ea28ec44f03e2437a28bc10715bd027e01f809e89d7041458e425981e609621edc3f507b50256218809481ab0a6406a4455872216221ebc4b70a2d0b7606c899e82370b7408d408f8082023a1eac2431c3d0dde168909c869b18442e4432b8c62) (q (ReplayFast.packedGroup 6 0x106c897807102d2168c23b85dd1d4219cc83482a11f6a15c458f8004849f2cac56084e081a743bc2aa8b2b083644bc03881690b4611dc06780d3049e1494815477584ea02dc4c044498eea0e8c1be837b06e2062c20d850b225e43bc7d080710b4622242ee8ea107d641a42b8898b07de3cf422480b09317223c448887710f621f426984e7215922262aa8adf125e21be44788910b1622023bac18d07460dec1b88fa1031621bc447888710f6220c448887d0c0e0b3425885cb0c1e0d1a0c6c18d0eea0e8c20b852d133a01c43cd81690726168c750837d06e2397c0c582a108ed1dd60c683a3082e121c285852d21de2674038816f0f36168c21285dd06e209c40c583ef0eea223a0c6c18d0746105c296899d00e205a4436839306fa0dec1b8818b08ee118c0eb854a8eeb2224448860f1c961d2a0c6c3a3082e14b44ce816f02d221b41b8818b031a0fbc83d89a4831b062c4c58d991baa34240c68d5e8147028c2f2877481db180c0764aef988635f21dbc157076d20e60bc88388edf170c3b74a1782a22c224c9c2151f610a8604682a09083053c812478981ea285a2b9c4110f1110b610a857287af10b41eb45cf8fd22c52145c5cf05151e1e2e08992801b03ac00645938c36164a245caef09162b923bacc3f0f0e300c0d98c2886970e1c1a540a381462102138d0e504e10d2e3ba834a807f011401f8c4e9657384c6e985e51c3100162098004958315ac2b684131eaa0762497cac1125d2ca61418bc684e309c405442a18542398a58ecdfb1c06372a586cd0f1a46179468d412582ae0492571cdf31aba064c6cb496f95c625bc641819318e125be571819d12dd2b8e6508d7b031e350256fcd5d1972063c6cb4ac797da35740c88d96956b036c0708b888bab0e643f485d491ff2ad46c7485392f2214c2f288ff156b32cc0cd8be890df21bc5464a81966e17aa1d2c02103b60e9250bd089203d214e50b8d9881b3214c06c47c19bf21f04629427184e216fa429c0e710a5218663a81a1176d1a7634e886090bb0bb440c435f9b9e0d7c06e8c52801303740044845908a2a040d6885c9503307c0d58c0c940b28146648c1f037a351a502ca0515023032502c1bb036e33c2501ca05140635ea1afc35f1b9d11c60c9818f1949110e23884429557088c758483b985a20ec0d681ab1811202e4058aab035a06ac6014aab985206dc668484599b630c40db8d1a87df21141f74a8d9aaa32cc0c78d8e950306e46224a2385320c8217ac2f503b1288666e81bd18690d7e67f8ddf1b62314c004c15300110b4e169835e940b28145ed81911a8128160c98a04942f32ec0cd8bee92f325e46b64a0b9a8a32940ca8bde92f32f3c0cd8c9090df3af42f2886e864741a40ec832292df065c68f492b90e225bc245897890ab010442a49219256248467581ab1a6123fe47f8d8e908b3bdc638819117351d5e63f81a117790f663ab83d9108a408c63247f1833a067c5cc4237846e1fc2502c19f1765280e5e081991a3d27ee66e8d830372347a4f6cc8f032e34b204ec09d191d277e5de81991a35275613685be9317222c2cb888e90eb32740c78d3c8ebb262c43a8c828d9318243ae86c893173e0c0cf819d173521d64c58bc090df36646af818f19751f2e43788748f931f243e5848d11d117262e4847e908f211c13a409d988202745e542ef9dda17aa174c2e905de32741768da085d30bbc17582e919110bbe6ce8c9505de37624d7c045008600fc61d49a58ad6267e20d823490ab011442a487590ea317c0a98c7892df21c44b7475fa13212343af40a38146316a4b3cc53036a37ea4aec02f006200b45c9492b9ac206ac68549218bca2482420cc3919c206f46c34477908211da490cd570356340247fcd6d0bca366241dcc1b0362331211ac5a3046a15c234ec0e70d3911de23b883b182606f465e486190c21a72477c1ab03663532437c15710dd2186075886091bf0e740f24865809608ac03b486390ca218a1dbc15f076d21d60ac8157029e334a3f8c0470fe1219643281ad03562fc2432cc5f036e2fd2420c83b108206d40d98bfe81b3219461480d9177121c6247848d12cd21be0ae815118c11a7634e86991881004e208801290cb038406d8b86802703e4009486397e631940d88c5c8d7f1afc15e47cd94061f34502486181ba30c242fc3f71c151026026840900ed21760d88cc890ab00fc605485381ba038c5c148518362318a427c1b11749028e0d881b519ed004e00980a2905703cc415466d85020a145fb452b873e277a1edc1690a55048e26b845d024619b41ed484d977e066468e4225909a213c11282171b5d213e4268da7043636da426c219044e088c6d6484b827e106c79543e189b21ba480583e09033053c34190a88e1338dc16c87088c9712c440c435786e218dc1ab854d1096415c7ca8e3707163f6c0f0861d1b763d443254357a0ae0e2c1ab4849896214223abc3d9033e1d5a1abc37106ae3e4a423c361091e1234563435786e218dc1ab854e9067186c282464ba17a0eb432582370ad90d5e1b882df19ce3b8c0138da91e723adc71b83570c0a3e8c30e8832908b065c0cc8b9087b32eec1ec4841998634540d88c18907720ec0dd81af0372300241dc477035a06ac60340098506002241cc837094a06ac60848379a42129461b409d9a5a) (ReplayFast.packedGroup 6 0x3d5a5eec71d09e114163018504978f187c545482390460edc5e38e689047359c63d802f1cd120867d08b688e331c6465743e593160f9423e463b8a02013431d451b9996308c69780091a510a1605b8b06818709d405b88211046146a01fca8d007e2cb414280c30ab232dc0c78d588187362c6418d93018600bc78a485d996e37846d2885d1a052d6661a8d6519ba35cc0048d6c903333745ac8d731032320a3afc0f30ebd2d8e5b18bd38b0e2af25e3c02f006631f21dbcbc71a1d057e1db815f17a51fc63f88d7897a335e45e88d3e936b26d43654bd59952065c6a440d1a04e034422b475f88ce1d7a5e9cd7102b205746404b8383d600aa3edcd751a76063c64d407f84f23d4c03f824517061f6a444cd3f17b2065464f47f19bc634fa3abc8890fe21d5a5e8c19117b12f0e634819318f126e60ce82eb1ead26d61b3836b13721cf424689b496f734f464e819517ad222664e8b7b111121d65e18874978f065c63b49df978e277c0c9819f175d2f1e5eb8d3d032222221d2c1d5074921d643a8888958309142f7448b89162b025e1cbc3032606746374bc39a36065c63f4b7b83362f5a238cb7b08e12ade55b82748a37100c28d4bbf9a66324c0c78d6e80d304cc0988fa100d11b2e36590988ebf102c25446cb8ebe1b2a55fc0f7157e112a5decc8d1792065469548899b1e18d46bb42ef8b82123c1774619891a157c397872d0e422222152c61905490bbe177855e8fc328cc3f043e987d20c1a49ece9d12792eee31a8dec900f12344034bb9996e364c0cd8bea976f423c09884bd1c852ea60e390cc86930e141168348974b18d46ae4b9d8e9e38843d14a19962228644e64b9b94663b3a172c2e50f011aa628a84b114861aa48304b9986fa3c2a5cbc7a3026f1e0c3bf81370f0907ae12281eb1ed1266e057899b01612e4e6b98f5b19312e4664c8d7303362f4a5c6cedf0326067c5d4432b8b860adc11e82668497183c195420b8496082a5c5c60f07212e26523865b13852e1e1668b868d930b343644b8782422e3a5c2cea90a652e0e1e5802a97032fb431a8bdc8f5717443d54b7b96f6064c0cb8c8696f731d40ce8d2288e335142388d7e96d30fbc31a83d88d7f088c35f4afb8a9a2bea3eac93d0c6a1efe3df87d5178606745ce4b679a76326c0ca8bd496632f4464981951a6523be59888ef1b092d8e20790d10fb92d666b98c8305da358a5a0c02f005a2e5a438cb4110e12d46039806b09512d3e54e8511152521c6565851515b120de4388836967b3d4c85c8f6d0eed13ae6e68de917ce354c65884eb1bb916e659e85b91b012c3e2088f388b732cf468e81bb186513ae2758f8f161d080e2dc8202841306d40dd8d1e8107020c852820900552cc64778b30968f312c6a681b719e92cfe6ff8d050372356a25dcb3f035e12ea59fcd4d036a3092477cb3f11de33325a1c0ff20292d06288850d15a12cfe0d781ab19e906b60d681ab18092cf659e8d49035a311a59ec1af036a3082428c85117f9213e5e1884f1719288619d82d121360bfa50bca17144240d20f4c33b03d20bf259bcb3716771454286891c966f2cdc48949d581fe275259cc515166f1444484432981f20ca42db4b2d965a31524eacf2313aa0ca679e8328966334840dc8cde8a2f03a428b4b2d98a6156461a49bba1ca02a239ec73d13760dac51a4b2b885210bc25046e78dce275a245c48b09112ca61078320885719b42154a19856e2852509ca130a2a143450c4a13942614445064b159c5e40f2501c96f099a280a589c33b06ed2c2619d83ac855742b41c383890ce9082e10582aa95fb0cbc8214af39bfa37e42ac8d82898b172c2624ac98a2a16ea21ac43515fa14442868b129583122c59f49fb9bde35ec2ac8dea92bf257c6cb485b80e6216a4afce130ab23852494c0f31251214e4fd8c8517860654690448995d21224579466d92be0e1c42942818cda2b04140828517092b065948b8a8cdb19b40ca8ac105020a1460a4ac198320a0c693466d8cda322c1418bf893f727ec6398191173927ee0cd818f17691df61c3877d168a3e32417c4b1105d276e4ed89fa942f285c0d981b11891285e67981b5181d276e4ed81b30356352a4edcccb035e33ca4cfc16f207508b6760822c9317011c026847c92cf061c23b495f92c20e144a348899c423902437ca330e590d46010835090a70e244fe483792e212244bd45f18bae171411f877d13b63b042f88f0e88572b0c4d3838314590f961f2802a81a310ac068448b906e122c2468ac89073365c68381b118b100161d08004906f123c24547c187ee120a3b1c3eb0fdd151613a80b7159914961d783f507bd13862708c2f19b206dc68c44e189c230740d88cc689c306b40d58c0a889320e43b18836800b18d400242938d2a07220a2c107142d028e15b89bc80e312d47214005800a0e8c1c9837d06f60dc40a28e35096a43bc4ce8fa108920a4c7898113203a3f04051912f133e01c42b881d90985028e4ce88530f92363c4b3895f01450a4e87785450442257c149847688933e8471a899d21de142c3ba84490226407449588ff10dd11267d08e35133a051425a85451c8613947e0892b0ad6267c546898a849f1c7419240a381461f020c6c0b704e900161b8839306f60df422483a3031a0012069c2a1064100160c580d3049e))) (q (ReplayFast.packedGroup 6 0x3b441e79117004e04342ab80a702ca1dac7f180d7135e0274423848b09aa1b2c307836706620e445de8b41001a282a04ec22501a613ac5bd809d10c20a0415e8edd066d029e0548bc6804b00fc156800100fe003c1cd86370a7214ec7538f0b0782065c7a885a3015e030c3b580ef004a0a342ef820b018a161408b40258b46034c78580a702be16fc108857d0b0218140ec818d03ae211c24584d50d9600943e641d785d22dec4f68577050226aa0c6c889136a13aa0afc1d70ae21dc41e740c39d4e3d442d183c1032e030a057c0011d4e3d442d1803f001e0e6c31b85390a763c2c1e081971c8e42e47b986b904923b44057861d022f0594819880d1fc6164a06cc5a3015215fc2df40c3815e03bc1908b290b021dda057c0a916c60c82054c8330fd6155a04cc53d0c6d01fe01f853d00020e8c31b40258c460e42007c3a300030ab401f80011f7214f4007875d06fa009480e83511dc5009601f80010a7a0ab4007875d06fa01fc28f8469072610bc86e83c30b7e07840128255051a02a46de8d6a801f000403f81a9004a003c0898e9d0ce6315c03681f50ada36ec0f085830fdd003e01f80010a7a0ca2000c2ad16d200fc03f82ad000211a407c89bb06fa25bc2a68f22800300fc03f82ad0002026421786350a9212f42ff86030ce61544057847f04e214ac035800e815f17fc1c985dd089603b204cc96f0a9a0086057802300423b8a000c03f00fe10bc2a882ad06fa40c481683ad1e1625bc43a869d070214e487d800108fe026488b85708003141c0af83250a06088c12b85c707e211cc2ee8855018615a411a83f30002036413a88670eea2adc05b8a970bfa2bd206cc15f0a06123c43887f101b21fb486640d993720d9c431895680030d8400082848187088c15f84710bca0d8473480c30c4221ac3fd83910fe901fe01f8557096a0ab419385410a7a045c4bc875d17220e4c1be8ef9058226747fe8b510a3e057c06c807f12ba152c17a811109f23f8c27389af06be06345dc85150a2639e21afca190c4e1c3203fd069051a01fa17ac54b0ada20cc30d857f207101fe03f82f50986178a160c45911fe122c26a83870581045e01f83270a7a045c2ab432986fa18da08bc1a9022e009431b837d0226130c0368dba864f00fc2ab82ad16d20ca478584a1064d0ca625a863506fa01c484a4327875a3c2c43a838109161b2c26a88471f1a1dfc5148797058320dc3ba40018d320c9416086bd0cc639a4411802f006600045fd81c50e310c9619283b70326067463343259ace32340c78d2a857f1014201885e855b0ab409980730262009c6dc8e72855b00fc125c54d176d08462178f9884130c041be8f0b02623fdc09941cf839e258a005c0fb001507ee5e8884d033e064c5d841e78422076e30f8326839f05fc4cb419981ea137a01fc03f0aa501fe0eb85be807f00fc03f8197a1de29d2054cf6d20d101fe01f83a907360eac7538f5107461554054807f02ca1dac27d84f9055e03bc08681971d4240cc0fd41978b460c8c2b6410da1723d4c23f40d3832e2cc2053c42b021901fe01f83ab07360ea403f83a30a9e18da03fc0a90aaa062c03f84650c3e1414192407f874601fc30d8ea10bba1a043b180a71cbe076c04685ee80ff42447a8807f01de2c7c59e80d2821b1cf45b3407f8c3e0c943f4811b05b601fc6dd40c38fc60afa054c5551ea240c407a876b03a2018c0548f8901561c4c010801f010e1b645e340a9874618dc2aa80f50ed640c453584530ec602a430181ce815315541eb80f503a2018c3b58f5103ce13dc2398a8b055a091a053c3eb106500fe0c5803f16d2066472888210262043427881e6807f15540c59031007e0e7c83e896f0a9e29ac2298763163626942aa9031031641f44b7854f14d61d8c053818b20fa25bc2a784530ad61b0455e80a9004236a2053d03112de114c1eb80a5014e01345ee40a787ae25bc3f781e7097215ac3608067170500fe818818b13ba029c1c983a106fa18d401f84e9000a11dc1b0898512a2269c4b0824b132900fe0c58b931d7a088c818855509ae057c1af84f90aaa0ca4546869d007e16e4061855915e6082461a403f9d7a1dd401f8af286bf062c5c98ebd044611dc1af832988d20ca21afc3a520d20d7a1d2c51b1519029e4ee90310aaa062c4b7854f14d6114c05383a5084a25bc2298655075a419c0108ce68cab1d1c818865508fe0fac6e246558c3e177432a8603064e112e8348d6a814f15540c589dd12de153c2298a6b2062029c1d2c4e50fde2692053c555031627744b7854f084a40b4052845307ae29ac81880a7075a2afc16285dd178e012427986fe814f029c22983d70732046c22583a50e8f13cc87d444b814a1094225847f048a013401543a58c3e177432a8603064e0e943a3465588e6079a28dc9db103221742ac877486bf062c1af86550a352d6630790450c55140e5e18bbe849f39448478fa1026601cc28142478c3e093a0d0c2471e79028e0518a00833317fc7394197832e06640d08c68832f2e540cb8baa90c321840cb8199173d27864f0819f03262e824f0cba3033232f23b3c58713c10c06099813100d60c021afc35f0ece2d62596c39f07521d723b3cdd1165a15646818db300123782087c0f9021d146e28d8d368a0712d428085030c361d9a5e1cbc3033a) (q (ReplayFast.packedGroup 6 0xa2c26c8c51036e06f46a8858908b113560248047107112f603180670a590b6630f82d8897717b417f4211809a01246c68cdf1b2a2c847724183830608420ddc1db0032005c0c380470092213c0dd87bf03360d5482f44b983b614e405383ee8957012c023804908e232fc0d88c1488e3012c023804908e112660538b68890b172c54042c7860e0b1a23fc86f0ab50aa6154865288e7392c31c4471999e309c0db8d0c88b301340248df719ea13646ff42d985b23b6a225c04d0092180428242bf8f46183c15f443d964e381a215c3870c910fc6026804900c6019c2968501008e014c1f8882d0a22207a1f8ca270a1a20fa0edc06300c207443da87a50f161ecc1f88019002e011c02481db0892061c77983551e1610ac3d841db87e20e2c3d287b307e20e043da8f8d0efe28a43c5804b00921e441c7828107260e5c3d8843d0f3a154c7ba82cb03b510f63d987b51e1610ae3cc82e10f250fc61f8841d0032005c023804912ce1e2a20ec30306ad0fc61d487e887d70134023804909c10f862df8249158107360e68357146d0f3e39287830ade14c20e6c95314f207345328181070e212452c41cd91a2254c52c8275038a0f3c3968a690abe297c1b0848d091e293c0e68a44879f234453c89531c421b4c1e78a3702f63e021e7c9531ef63aec4f7808b14e10ede2298788860b07140bd83671a420e8c6a1413186ca224443e8131050102568728094811b023458f419f860a3f9c477419d9a42350c0ce819f18e62ed484d90310891083639a820c874b100c0b0864e871b0be4834437982a23eea1afc3130bd90d4620c87dc8693119416b4347847216ca145cb25182108f611e82b705150bce0bf87a709fe17cc2fd87270cd216d42d682f2866f05fc83f4331944a2ac205bc275016e0842193c4170a590c96024864084cb10e41df9117087a1074242882b08f508465858981121a0c9454b83570662283c1c4826515fe176431f877f0e420c9c108426584ca0c942c78a9684cb2c1c5668331141e169c7bd87830d6a1d1419b89c9047a026c15b876f04ca16540ee856c866f0c943304331864a2a5c1b883251c5e2a5a192c275064a29545858b0713020e1c329877f1452196c4e48e3f12190c9e25684b31fde187c57a432593022c2c13a8b07070e194c3bf8a290f2e243217ac96b15aa23b40e28adb15ae172c56c906115950ba608e8f7c85a712c43f042c79d761dea162c23f059a0d943ef42c187060e2447342bf9f5239ea0ccc61103310ab639385270e2e41fc2ae855b0a2e3ab2140c675207a22f415688b305020aac42488b0857b14444d842ad91720ab41b188bd116a22ec45882e11e1622ba146c1171efe426c14642ad855a22f433a85f510f10ab645e88b50ed222ec30788b1056239ec1968595055a22bc2a688cb11720a7c45b86370ad615b430e837d072641a419085910de213e43b242ad917622c445c88bd05c222d2146c33b01310a1633582dc82bf057c48f861312750a060bf818110f109b651288e703ae2ac2130c02b0c76042408d42559a42350c0cf819d176a31cc186909b0891091e0be8800801705f4005423582fa05fc4ac422582fa41d2108c17d0a65082e1e583d684130e3c72941f58ed212620f4c6391d76185c48c41e1865a18a20ecc387071227fa0ebc17d0ffd06ee4288c848333158c2cb86c8831b28bc1c18ac482cb23941c288ba82bf183c50d41418c1e185c4c7413b827612ec69081bb186d04ee25d8d8482670dcc16941318bb20d22041c047010501d6039807481db17fc076411786f207a2086c3470b5616a206cc40f04c1034e1d385d480eb01d442540cd87f20f82062c53d1de5030e08381ab027502be0338061095502a608881a8814f0064031812c813b289c4fa40999c3a0bf4190861d209502265138b4e810f0dec000407f8c3e3fbc2798e1c807f41bc2a740258282396a010cb8d1dad003e29e8ef30e12154a000c35700010036205800c801705fc4b14001807e00040108e51001e002c1cc83a701123e84012830103f63c2c09985190f36277c03f8a2308ed01fe4be80870ee90096010803f0412000416382c30042003c00580891f420e9c1cc8e5103f604c42c68027003e033423b824712f9008600083ab007e00040078025011225bc010854d1e0d008601f8001001e0094044896f05860b14139826d07320e9c785807f10ea026426a86cb091600841b3866d07190266108854a811300fc0078098804b0f6429e875c801f0e84000c0010112066483e800e80431354365802506ce1f6a007c001011200fc007839f1e160082007c0a700020d0404e8089007e0e7c4b783251e1640c429d8b1b08ee1dd4054847100fe21d441b85e50aa240b4215800f0a0e2f543ed407f81f201fc2348f2281531dd44b7853b1e1644bc42b8875106e1544816897d0fe22f54215848f12ea255c1c28940814f0e5c000409d80020e7c04c803e8113000483e839f07522cb478283d8810f154441b407f88a21282012c92b07061f32007c3611f160a12006c45120ed000601f80011ea23a9c0078f0b032e0f0400680f520621dac05580230112021c1e786370ad614e406c400d800200fc156807f001e0e6c7538f0b1ea218dc29d8539004a00342b6856b03ea00a41e7400d81a63a9c1e081971ea2095c85c8f730ad6) (ReplayFast.packedGroup 6 0xdf41cc839b072e415c0c580b70702275c3c186bb0b9640bc30e8e5f0bba08ec31b865b047a39cc13e8b6903e20a0413082770ad216848138487093e1f5c00e850b02ee43ec18c8143028e12fc1dc8fb284ef0e047f9886d03ee0c642a984a5051d09861be83990c6e08f413e81f10736415c0c5861d0cb639cc5b48397016e0e041308ff310da15ac18c8553089a2484690426193ae1dfc39085950ad216848138487093e1f5c373801d0a1616940bb8535028e2cec0d0423d8bba1094818845109021d8c2a941d783ae0cc2108c37d04e2415c108833b065a06dc2a28277047a0984504423d8b9608f213bc8f71182235445788f50b96182c1c28a2716b10846108854506fa415c1388277115e235447a83850c1e194c3c0870b036e0a7c73d88f10b2a10c41514277a0ae08442a285cb0cb608f2138c5e1071e0b0c3a6423d836e08f4217902d04e2071483081cd150a281c090824284e3252c4b989571716250211ec1b700020df42a7818b047a28fc53f830512d908f60008ae31aba070c830800a84232b941088add085e40b4504823d04c323dc4ba8a47036e04841218003150d090e1208367059a1b6a11ec37f05a23c62108c52f000633a4543852f11ee291c000897503160c120f7c7450df6170422085eb012e0acc7b941e1870e275a0edc24505b63fe413b41d1867a07bc17e41bb890e12120dbcad3083a29f40dd81b7159d06ee53e8ad10c1e23ac0dd85cb159d06ee51e82cd06ce41e44b441b78b96196c4df81ad20de23ac17a880312d106b62a7865683432c0458281a114a625fc20e8a95070e275c3bf8a290f2e242a0d0c1a10cb6271a0d0c41d160a2c0c54a8b0103421dfc514897f1c7e242a0d0c41d152a194c1c3897e82630e1c097c0b7025e21ec448862f034221f4166813110ee0df444786090c1e220c41788871e1621fc170888c826304bc43d81a110fa0b340c48130834304bc1ab4189831221dc05b8891111e068444085d70e6e1e0c3a2888d0b8612342f385950b2e111c44541a18bc23adc1c780b71122223c307812f10f6182443e818910ee08fc1b282cd111a1d2c3c0877f0e1628a41a78179012a0684445829f110506862738b6107ce014a0c4c2c30312090c72390310e7d06261618891016e22342ef888b0c2a171c2f088810c721e14293848d0abe070c2e385df1116223444886150c721e04385812f10f60df41c7888f075a18240f041878c3e0dda097c891111a172c447837b016e3dfc08e812f110e1e7c3c086ed1106181c513867e825f223c4468891119641bc43f82bd1109005e00b83e0821f005c13040c5802e1a9a05ac0170b9102be00b8aba814f005c2ba4077802e0a1a033c0171565019600b841480c7005c37f4061802e09ea029c0170e39013600b84328097005c1e44049802e3aca023c0170bdd00f600b8e6c8057005c015401d802e01da00dcdff0ab237ea00cc5c30479005e0298017008e013402580a708fa20441f880b6802f011c026804b014e11f401e881d008e013402580a708fa007400d801700321abc30b8049016e0c1c3c084bd103614447048d0509b620c4407403d807a018c030806500ce1f3c3e98f0d0f0a02dc29380af0a161b72057c0a7009601340238049091a10f414540a780c6076c03081d100a6012c00b80b50aa618d429e854d014e02ac1ec405380a600f4031806100ca019c3e887d3015e1ef41c582d8815f183c01e81db00c6006459187b707221eec0968f7e80a7076c0318067010e14b4192404b80c601840e880af018a018403384a9084a076c00c8017021e11a42a88189014e012c029827107dd043e05780c5007a006400b83250f9e0014785810f0c6d031603180610032005c05781d1018a1534087c18900a5031601e806100ce03143e287cf00c601943e981db016e0c1c3c086ed06ea1eec05d87c2818b00f43e287cf00c6019403080670fa6076c183877f0e4202bc254842503a2006400b81870f7a014c19b87c7201a3c2c721846904e212e2029c1db002e3e7c24c404b83b60f644b78451212d00f6031806103a2011c024803d009602d4062839908ed012e01e835500a60184025804700ca019c254846908c202bc4ea8e9f03763c74164403d86aa014c0308067036e068401e810f095100f6033806300c201940db89e506aa0dbc84b843903a2014c01e8019002e011c02480b50d3a2bc480883eb08ee202c4228373035a20ec1fb8397025e085c01983af0f961a320dbc35500c601840e88047009206dc05a80c5071611da062c0c500a506de031806103a2014c00c8047009202bc0dd84771de614f40db88cb025d06ee03080670952014c230846906aa018c0ed81d1003206ec2df8353042106ee030805300c6074400c8ef30a7a06ea1aac06303b601840e880470092006400b818708ee0e4c1aa80ab04210d5600c8017030e018c03081d1008e012423b839306a906b603181db00c20744023804908e212ac0c981ac86ab014c0ed806300ce00041cb88cb0aa6029c296844b05fd084609683d8821f11a408741bb825a06de0ed8019002e0fbc0c381db008e01241f7875d06aa285a029c0531316018c03080470092074422480a709aa126c0dd405380c2019c254806303b607440268049097a140410881c5106a204c25e804d0032005c023804900a6)))) (q (q (ReplayFast.packedGroup 6 0x67c20f85cd0b822df45bf839f0742377c6e7814b0e6e16ec3c186250fe5052e47388ab047e0adc3a482810ea2052c2f341bf920a067c2e084390382241c0e888d703b6226c0df8281070a194c3c186fb0e8a17ac2f382b30b2a165c1be856b12020efc30e843f012e42e432f41bf83b6226c483819f0b8210e40df82d50ea61d3c7438e210ca60e041be82c3129e070c1ea41db83a2235c48381c1033e17040eb8281037e2e7416a41d7870a0adc15441d1920e183c0cf85c120ae226c1b88b15056e12120e1c1f70af224020e0c5cb120d06fe2ca8597088e24020cfc4390f9105de2bd84470f5105d621285c306c618d47da809704ce0cac11d8f430501052e2ca844710d1050e48f80199236006448b408b811605d200cc01905ea247417089088033050c3c1812f0296022c14083890d7601cc30e889f00321b1c2ee88fa82eb247c0a5c5cb03d21e043858919123a0a7c484408b923e177c0a187830e8a04bc2e5808b088e139c30e820f11b61654207904105ea399c7b6889f01a6082446341438f462472051c0a3158504d675486d31fc212c4807411b958e266c56f41178e4a1e0c74b8532821f172c247842110520f3a056c3611222248c3d787ad0c1e14542538607096202b416940d3a10a0e1c11640d1a07238ca04ec09d13ee27fc30989fd14021d2c3c086ed0e1613044fa40bb940227e404e89f713d60a044fe83070f021bb405d89f4813b027450040ad946607d423f40a58c0e1aa204ec0a513fa27fc4fc809d0b1502964ff89fd13f202b42cb80a4815b27e44ff89fd09ae27cc2ca80a5857e27d2039c4390036005c052837d20ae01cc785892f015a073446288c30c8e2322056c92f015a034449288fd144e162a068c0b311ca191c46b40b3896238b409740ad925e172c48981a111b223e430786090f460b3424684230f061c0422f83d10b1604342858047095a2bb2039c37d20ae2e6400080b7031602b4059894f00e60684068895912860e1417940d1838a05f430c8d4306ce2a22039c18b016e00040908073018e287c4cb8243155d02ce056818b016e00041be80b300e6031c4cb8305155d031e09084b1001614246a18c7307020d9c84d909111de258a059c0ad016e062c00081a10166071430c8305151102ce4ac898306ce1f62056c0b7039a1e8c3bf872100e606845248225129901ce3d1877f0e421e0437685cb144e181c830858b0d5225da00dc017003602b443380a5173201cc1b38a5114f2296c3238a66815b0df482b8ab9158a2a4454f86471e162ac2052c0610cad01ce1a180011732062c512837d1a85006e1be893b120e245449786471e16249a00bc21100360df4785886720ae40bc0528017015a1cc40398b351c4e2662039d02f20ae0df478580a5002e02b439181d720fe29344c8810f0235005e1be88671e16415c0eb818b205e2a7c0d08a15131207141c189d10e5a157421a80730e5214cc256906b0002005c6a640738c3e0df478581a110ce262482b8a9f205e28541c181c50482075c3488ec1037e111409a8a5b00e605d2056d02f20ae0df478580a510ce02cc25880c7015a2b147c38964818f12c44a48f87145d02ce385837d1e16219c59a829f165e187472f85dd049213740a18b18815b09041be88671e1640bc82b80a503ae290c3948ec1088a02b44aa810f051902b61208a430e523b042228ea90e5a1a4425881c507063c247ba81c10abe094c0df8435059602cc2438a79026a1d8c0e881170676079a052c867117a239c49d8891122a289c3038927014a12c44e886ed0e161cb4265829f1dde0efc49a8487204e08f475a40a58e461b5c4488761124d006e00d8210811b0ac431586091189011e59b80b68037006c023837d20ae15440c58143011a02b2023c37d008e006c0a59057205e3c2c0c5863703d605dc05280ad0492031c13c846301a20eac1e688ef028e034a00dc37d0a0e02dc0a5804720ae40bc785818b0aa6076c2ff860d0c3a1d2c3c28527033e006c0e18ea71ea20eac2ae855f0b46284c24383891639006e1be801a833f0ea40cf41db86fa3c2c2a990570316076c1a083a9220223ba0edc37d1e16154c82b818b0a0e02dc81781db003704ec47783ad2062426c153885308da0aac00d8d8483b7141c05b902f1ea220345458b3f0bba284c7688389168d052e023837d016e415c097811b0a0e05044be814b0aa6232c000414b825e3c2c0c58dff1ab637c41a2819312b60b4c4ac411b825e0df430f8b130002415c1be8f0b0316187c09780690236050e31b81eb02ed046e1be80a504922da41d58278808f0df47858047021f04bc82b837d1e16062c1cd80730aa6141c4be8d5b1be2064c6ca40738652005c0308000802f187c1be90571e16062c194839907360e5c817820d002e426c73981db05a207440f340178c3e2da408d80a52062114400b81db07c9011e1be905703160e5c1cc80730aa6187c0a180ad021e18dc22983d700c6011c27981da821f02b40878e468287023458f810f848a05da039c14306fa0e6482b818b084a01cc818814b1c8e42e424f80c721de091422b847b076238943ca810e80e70df41cd83990286415c0c5844900e6005e18a84250c6e43ec27e801708fa42e424e900482ef011c1058062829740c459e4073863a43ec819814b097e01cc1e58db48287) (q (ReplayFast.packedGroup 6 0x2d52021c6e300262d4c02085670aca041c0e086428057066c0c78b4916aa126c5ba4013806e00ac5b9804516ba01940b3830b16d601345b68085169a004c109821b042e2de45af8049009603ec07880f716e22d5c5a58b490ab2066c0da82890395004e0428b4d005e01345b6806502ce01145ae804300562dcc01b85670aca158c10086ad0d461aac37b80130466016c5af80af16e2100c80c864f1692035c06f840916962dbc7e6845b07b902be20880ff0fcd016e03280130466159c2b1804516ba08043518693010a2d34017804d16da0c2c5b5804300562dcc01b85db16e2104415787e716ae03e40798b49169606d40e440138ace158c0228b5d04021a941ce804d16da01940b3802b16e62d6c216825700b6100c2038b7116f2012c11c8b5f002609745a4405b8ace158c0228b5d04021a941ce8b5b085a019404286ad0e861aac5a6802f009a2db40b38043006e193c06b80af16f2167415d805a810b01940228b5d0ace158c0848e510ba60b8c5ad82150d350136026909b169901360158b7307fe01941858b6b02ce01145ae80370ace15942b184c7009a1bac37186df0d561bbc33c8201040a086c10b827f05122de45af8b4b046e03c42078f1b16de2d541ee8fdf08b619bc5a44065808a2d740158b730ace158c5b2821904021a94372909b169a01945b6808387fe0132032cb65008a2d7410c85670ac60804352802b16e61ab43a1804f16f2426c5a6839d00b215a45ad40598ace0bb40f2404f8ac6189411384070b3d01161878b6500562dcc01b8563008a2de43128227080e1b42026c5652275011618f83170c0a0c7c18b8065010a01645af804d045e0c3c5b2802b16e600dc02283f901062dc4075804f16da15a417e8b5b1ca200c45a682ed0d85020e20c82af16ae039c0278b6d076a01de2268b7480cb01645af804d045e0c3c5b2802b16e600dc2b2856309ae13d45b7804507f20f7c37a86ef0d9e396c1718e51169a00bc0fe85db16ae2dc420c82ae80b301940a4814700962dc403b84f5096e2dbc02c80df01ca2d2c0418b4880cb0c7c18b806500b2021606c8b6e80cb0c7c0328b7101d220345ab4065845e10641578b5701c2036c5a48b4b0532429202cc02b16e60fe4022804d061e2d9401b8567009e2db42b482fd16b639440188b4d0c9a0bb446f404f80562dcc1fc8045006e15942b180332166017c36686f70dbe0f7c1e3850f098e0cd45378b4c809b08bc1878b65063e0c6418b802b16e60154067821f044604545ad8b5f03aa15a414d8b6d00b203640268b6f0e360c8c0b1804b009e01bc16480d5052202d42e785bf00ca10da02cc4f316ed0136135804d0775013e2b2804b046e00745b88b4b01f603dc22e8b571692156421d8496805705a4015804f16ba0c3c5b280cf044e138c87f8b78809f00ac10c804f16ca187c2718fe4809f086410d8b6522522de2015c04f169a00bc0b480370ace158c0158b5d00860804351805916ae02140828b4b01b619141f98528820b02142b3856300562d7410086a50086013c5a6802f0aca436c5aa8105002202a603e812a80b302142b3856300562d7410086a50086013c5a6802f0aca2a8c5aa8105038500ae283802b16ae0c3c5b2804f169a00bc01b85650ac6135c2768b6f008a01645b683f507be1bbc32280d714e901660b4841300b244bc5bc4059805e05a402c80a90dea035c367801d023e08a45ad40a989da2dbc022803700b20fec7f5402b80562db4209808507b500ae0b4802b06322dac0278b4d005e021408880a9008a41b45b74111835e3d745aa40a9815200dc87f8eb108022de2054c0e901ce2dc45af822b014d02162748b768057013c18c8317169a063c0cd8b5516ea2d2408890db0152021481484e306b20b7c456835d005616f422983bc819f08645ae8077862e0c7c302405b874e2d7a02cc5650ac6135c2768b6f07f60f7a028c21704362d7c03b8b78809f013c1af8b6504320142027ce510ace158c02786a3040201465ae831f0bd9013e1af82e316ca0ccc01bc5670ac6016401b8b5702ae05740a8804e806f01642b38563006e2dcc0ad815502c2013e5a68b5316ca0c3c5ae82010d4a0e7472882e305f2033a01bc051009e01642b385650ac6016c5a9814f02a62d345b2819f16ba0804352839d006e2d5408381c380220706040807d02b32d2c095d031169100de2b3812b006e05620cfc05b16a6054c5b2814f033e2d320dfcb5d033f0c442f6415985c6033e0f28b5a80b7014402780590ace15942b180cf1696016c080811102122d545a6808102b200445b286a5061e05361008b5c80b7016c02c814d0ace15942b18f21205239bc26b84e316de3fbc1ef86f50d5608040df40cf80b601640a685650ac603bc0678f21205239bc26b84e316de3fbc1ef86f50d56067c0dfcb5d061e2d9472881591699033e02d8059029a159c2b28563004e007c0a488250212033c13f8b4d08b605645b2830f06262d740ff86ad0dee0f745b7840d068e080a0cfc5670ac60802098c131037e067c0e0893b125e244c403891d083e173421c86371052153c3c18fa311ca10ac09741c1837e107c2e6819f125e20a439987830e6e3bbc48a41318c6a04c20a5c77d025d04c61bd837d06e20d8c0df814b11ca22a40e6893b026217c20a5c92f087212841be8371037e) (ReplayFast.packedGroup 6 0x2d4c0dc839b16d500360268b5716e2001c5b6801316a6010401b85670aca007c5a68b750ce20edc80f8b5516920404016807d002200ac33e8b4b027a00345bb402b81be001c5b6801316a6010401b85670aca004401c867d08b6117409e8b6f09ae0b5a00fc00716da004c5a98041005e040c5bb801f09ae13640068b6f16960b5c06f845b007200ac5ba40398ace1594060402b800e2db403c807b22562d2200fcb7700262d4c081802f0806001c5b680410ace15942b18677090619f45b7801100f22dd48958b4900f601f45a5866716a900360038b6d00262d4c26b84d9216e2dba004c5650ac613641ef40078aca001c0048b7307fe020c1e28b4d087200345b8843b16921e240218b56801b001c0048b7301062d340098b530ac600340b58b57002a00e45aa8107003e00ac5b74039800e00245b9856507fe2dd41e284390067153c29e8b76803f001c0048b73001a15941ff83c50872007c42d400d80122dcc0038083169a004c5a985631fd22d540838ee916ae0054015800d16dd00ae374900b00a90036015800700122dcc0418b4d0aca0ffc1e2843916ea3ba45ab801500262d4c7f48b55020e00cc02080370ace0324205800d1696128c5a48ab5010203fc0c880110c862d7c332864d0cb228ac15a82dc8057001c0048b7301062d347748b57002a004c5a98fe916aa041c2b1802988b603345b7801f88ca2dda004c0070aca007c5b8841700522d5c00483c508720f02004c01f16e2105c0148b5702e603f400e821300122d3420083f5008a2de45b786a5018a00e41ce8b6500b22d6a014c01f16e200a400ac013002a2d4a014c01f16e2105c014812916c900a65ba8565000e00ac5a4802908720f141fa8b6f003e2dc40048b4d00262d4c08181c90d2a015c3af8b4a8053038400f8b7100262d4c0048b4d020600cc01483f516de03245a58057052500ae00f8b71082e4012014c02b00262d4c0208037155621645af401f800e15941fe83c5087210ec5a4801f16aa43bc7ee401f800e15941fe83c500122d3421d8b4909de2d5c283801316a606ac2b2856309ae120c5b784e516ed0026003856502de00245bc8401078a10e41938b7108762d2409685ed003e02ac30f8e4c801305bc004832716e100260148b6f0aca001c00483c5087205bc0098b5308762d243c48fe916ae2d5418681ab1696048c87f402982de1b542f64009883605bc2b3805d07fa0fd45b88b6f00962d7c0048b57008a03f4352801d00720e745ad81e503c60b8c12b825d15c22d22004c01316a6002400ac1ab03622d545a5851f16ed00260048b4b01e6119c381400982de012c5af841b00262d4c00a80670fba2d940048b5c802b159c2b180f916922f4c5ae8283050a07fa003c03300262d4c37586e30d56198c00a8b57000e0fcc02e83ff07fa10041fa8b7316e22de45b7804916be016c5a6805101e603e45a58b4903620b74881827f0506116c5ae852100521d9a02dc67b00262d4c02085670aca040c0328643036201e412c8b4a80a3159c2b1816f0fba0532024c00707ea2dbc2008b7907fa2dc41f980150dc6198c00980ff16ea41cc802875f1cb2116c5a48b4b15de440a003c01516ae1b8c33d86eb0d421b7c019801316a6013c00380d700a2016a003c085169a00cc36f800716e6004c5a98041006e017c0248b5f0446085c0df8b648093004c5a98041006e1b7c019805f0426001c5b98085169a05bc00a8b57009e1b8c33d86ef0aca158c0538b7100922d2c078813f16de0f7422d8f1300b70de45aa4049800e2dcc0428b4d02de00545ab86e10cba1b8c377803300b62dbc02480f7169204e48618b5480b715942b1805a810b00cc36f801516ae013c371867b00cb004c8548b5280b711741ee404f80262d4c0208037035606c40d98b5516962dac14e8b5f01ce017c111821716ca0c245ae4007802a2d5c36f867900262d4c0038b4d0206131c092802b009b2dc4021c559016d001e2b1801316a61b8c377805516de00cc36f801516ae010c5aa867b0cc61bac39586a1008200dc026806b02da2d940278b7900a2017c10f821904462d6c5ae8b5f03aa161c3b3829704fe0a645b58b4b036614dc00380be80ab136429240518ace015407380e116be2d2408981f904ae078c5ad404d8dc600545ab80431fd22d52021c67b00262d4c01b80c2802b1bac3558033008a00540268b73098e2d340b58fe900862d52026c6eb0d560114370865d0dbe1b8c019801316a6010401b85670aca2a645b8804d01ae03ec07780f500be2d7c5a58b4900a2088c10e80a100f62d745b28b5b04ae190c1c681031699013654c8b7102e61bac35580450dc61bbc01985650ac601245b7852507ba2ddc26b845b0aad012636f86eb00262d4c02080370ac6103409f821300be03ac5af886504622d740e98b5a808b158c1ff83fd08020fd45b98b7116f22dbc0b980fd06a200e45ae899316b5005636f86790dc61bbc019801316a601042b385650ac601145a68103002a190c0248b55009a2d2403d8b4b03be03bc22d83dd16de42ec5bb404d808a1b7c33c801316a62d3400a856500661b8c02085670206190c420804916aa00dc8188127169613240b88b6505da2d6c1398b5f0446037402f4049969a06540408158808b1b8c019801316a601042b38565203e040408586430382))) (q (q (ReplayFast.packedGroup 6 0x232c1818fb902f20d8413a8011158a2bac2478ec70e5e1a240108fb713d100861b481a680230d842e58275038a0044542838703c23e9c3bf884714521a5c00b89c08023172c24783e91f4e0e1c0104009806e073400f88cb04ea07141b0800902f600441cd835b158a2a141f48021a0de2a9a008c00902f609d400f8037039a232c0e2837b06c2004458483810082000c738813306e6172c4eb8fa700421e0c24785e50e8a27043b78a0680832b1454285cb00a50046159839906b62b1454285cb05dd002613a801f006e073446581c506f6002412a804b0a7601041cc835b1a2a004416182951e0e11dc84d8b68808300dc0e6833b001200dc0e6837b075a0e0413a81c51a1e3444111801f11960d840288f7f023a426c65e804102a60ce4367805503e609f202ac223038a025c81881a318261a1c34780dd1c421ce44eb855d0abe21cc1d240518702344468981cd06c209d47bf909b099a32f45d3815304be01444e089e90bb2014e2478fa6809711bc501400984ea007c01b81cd119607141bd83ab07360ea41ad804b1d4e0f040cb836104ea00242478847036e2bac5428551070e3d0417a40099a7a34b469a8d471aa60584008827f00a22ebc818800914090146071825f0d7d007e01b81cd06f61074005818b009e195c00f8d43033a0eac1cd8ea71ea2065c1d48d311a9a356c69c80110446058413f83390d9a01446ab844d08a20abc6a78bb5011e0ffc34f405184ea062c0058361091a12542f286bf1ac20da412f85a3151e08f45da401f806e07340278657083a062c0058275038a0dec1b085550aa6135c0288d1300a6346c24980552062007c8138b0d0ad217a202ac18b04ea07140058d1b039a28846098cbd08ee0e5c1cc8d111a1e054c11183390d9a2b9c04f8ba708a6345a029c45b08720714243844d08a21194235855f1a2e2da468c8c130e5e1cb484d90d70e4238844f08a43037a275c59a40518aa600dc0e6839b075201fa027c037035a0732025c36104ea06741cd8ea7078235346ab848f15d60e1c542403785c6000401b841d0016062c6ae86351a860d9c0258ac4806f0b8c1ab82e300020d8413a8037009e0714029805106c63c2c542908f153a123c0908cb5135a3212028c2e30002423c54e812100a1014e13a8037009e07140bc82e300020d841b382cd0696423c4968051990a0e8c651404f92c60d9c1718001211e261c0908ca30c6a32e201bc2e300020d8413a8afb006e258c4c3897313520d9c2478805131e38cc73a84a1177500de171800106c209d41828a9d150a2b14090848f100a2a9c1278e33006d0136021909118e5012e0c5800b039a350c1b38a9d018e2aba012c153004901265138afc808b183c2588a2702422e6a021c17d033900f62588a330ed21c1c3038a270c9639ec01184cf044e0b3416787788073183c25888431d9100de2508cb48063107445f88d3005e232405988c4805f24bc0e6802f118a153446088d305c2233a017c8cf006238d446381cd11a624bc3d187810e161c54288860f118a023429182bf09a2089c0174031839a00c446088c311a624bc56488c48067014c3024031925e07344618031118e0d5c45f88d30a221cdc3c0870b0e2a1e0c35d860f0f1a1e3c462808d095e268470d82a5044e3b2c1e883d3119a233c86684e700e60a044498895070a02e4137403186ae04bc46188d30e6e1dfc514854d117e0e1c30f88cf00e6225411f87551fe100be0818778805b05fc09a401f88f2007a015c3c3012900a60378074804f18cc5c340238c6220ba00fc0f1088500764aa868b147100561c383890175004e4f18207069a279a008c1d90319002e0e7800b02f62aba007c2470fca2ab2006c08717d9002607a876a800f2dd4006800716da1044004801516ae11341e0400980262d4c0048b4d0206007c5b9801d019619f40068563005215942b3801316a600245a68103001e0104008800716da00342088815169201ec5ba8b4b089a0b9a00fc00d0046007c5a5800716da01dc4944023801a007c5a5846b16ed007e2b2856700262d4c0048b4d0206003c020801f169201ec008867d2152003400a8a9916ad007e0038b6d001a15cc011800d000e0ecc5b640098012001c4cf8b6c801300340038b6d00262d4c5b9801d16ea11341ca90b116de009c1fc8009203e1bdc5ab8685028a00cc5aa401d89ae00340038b6d00262d4c26c8b7706922dba007c00716da00340178b4d00622d6c0168b49001e2dcc07c844f0ac600d4208801316a60fb428e8b0f0ad22dbc01e883316f213645b286251079003e07c841102de147400e400d800e2db42b1800d16e6104c007802f006a2d340b785ed0c3614a2007cb77006e003c0068b7321862d34283800d16e62dc40098b5309ae139400f8b6e801f003c5ab8b77006e2dd429e802b16e215942b185550aa6116c23a84d716de0fdc1f186f7009d00ae01b800f16ae2dc40098b53169606c401c8b4d020600ac03d8b4916ea00345b98b71000e2db40098b5308a6205c88b8b6f0636007a01cc00d21862dca01bc00f16ae2dc40098b5316aa041c0d5803716960204015403796aa02a40078b5700262d4c0d581070082159c2b280110cfa0de200fc5650ac61f02007c00716da00345b98173207500360268b57001a007c5aa8b7516ee003c782401f8026) (ReplayFast.packedGroup 6 0x474004891520de057c0244007816e00440018007013600345618369003a18d400f80130022001c006801d0c6a007c0018ac3047e0da404d80091622289c00d8bd920de141a00fc003158608fc1b480110136095c21c8b11099a3dfc00d401d800e000c0068ac306d2095c0088439003a0c347c480b118ae16dc00f8d411bd627ec0bf84891c9a38d4599401f8726021c09d89a6803b001c001800d15860da4008809b17b60e8c22a8bc0801b0044003809b04ae10e4247801f003a00842db800d0c6d00865f48da31f1202c462b806d00d62a343ac82fb0c6d00760048011091e001c04d82570872000c31a801d09421e6c536854f064e008421a8bd906d22a7c55488a30df21d4c21f904d0f0d008624785c50aa200ec0108a9f069a2382010c09b06d22e0200ec0110872153c0108635003e004424780070136171412b84390006002400e8bd7178a2f2c1b480a3153e00bc513834d17ce238428384c30c360bdc01491410ead008631a8011091e001c04d82570872000c00483ab1e0e1d5c4ef8bd721860da45f38a27153d007e008848f000e026c12b8439000600240ee801f004218d400e802717ae2f2c1b483ab153e1d5c4ef8a2721862f9a013c6350022026c21c800300121e6c1938027179a2f245138369153d009e5a1856c804300845e783a10c6d00862db8f071b9d007e0ee8011091e001c04d82570872096c37e801f00423e2462b85b706022a32010c00d17b5007e00082570c6a2e0400ecf8918ae16dc2668874802709b40c58bb30c6a2eb2003c0070cb6001c1bd80110042170421c8009139a289c00986370a9e3dfc01f88270c3a133428390370a7e07ea003c0110042123c0018009003e004424785c1000600241be802f003a26244aa8a27069a04841b389a3000e00b430e8027133239cc4c88c9f193a00ec4ce401d8012000c008802f091e17040e2817b049a010452d8a67144e0d342b08a730e621cbc4a788a3145200744f88a611c7a0b2c2614041802207141be848f1d8e0d9c166817b0e661cbc51486890eb629740d285af0b6a04840f78a14805f3eb42478a9f147225945138121038a15840c2873080430044001800913ce0df456184391622289c32d893714ee269c1218367038a05ec51681a504e21a3c24587390ac1007e4de89cd136624fc4a28a27024207140bd81a50ac21a24397401b94ee269c0bd836c8023002400f801115ca2ba400d863700420b8c7bf833b171223dc2e1823f05fa077408e82e3036e289c3198369007e426c00382f50a0e33b44518b8f1bb6054c3598731059e098c534853705721a0a010c011003618dc00f8009148e23dc1b38007148e06dc5138ae500020484013854f12ea0bd40e2824f18f6065c64f401b80222b940db801f06c60dec1be88f7148e270c09082cd047e1b6c4ba4011803e00441be80210a5e000c31b8061003605fc000818b00e6269c49b804c8037006c49c4011804200442978003144a062c0208001128a00bc6a14041922a22ac01882c5025d00be001852f031628940008ba4805b3eb44c489550962289c1668121005a3b3a008c52f00060dec0178915139a05fc1b48915016e3dfc0c589890022071430f90371a2500be1bd8009144e12c4303852f144a3dfc08e84cf170a1c1a010c021124e24540048a270a9a24e431b839f07420df41c983a3119600bc21480030c6604bc020891f0a0e12bc0cc89350c3a39dc0258549044216e407682a11cbd012e09790dd0bba36fc2ef8907017a0a02020cfed1272153431b8429096a1d940388e35000a018c31e890705e2024c1e180911b5202f47fe8705050240ac6dd4021804202dc0048a270006002c599807313b208fc1b4804106f602dc19889990316071469f81971a25010653382cd02421b6c4cc40218342153431b89890746021c05b81c50eca141c21a8d94803f000c54388e7003e2ac40058a9e803f000c473800915722a7c51384b11e122592005c8cb049610a42a68009144e00047858afb0eca150c1d18507023206a45dc4009801224ec010800906c209d4454891300162474402801e8017008400488a900160d8402088f5026210bc816828100961d3c7108f7b025d012e004800b06c2010447a8131007624cc30a8021115210bc81682811c6605e413a90410b2a415c7af88e502ca07341208e8b168a3c42020c009004222a40398360806f170c2e5848f02621adc8208551056e1654140856b0bc20992010c009025e0d84004802105020adc2e185cb001609d41c48f7b0f061ad435d87450d8e1adc2f5890511ea121c0ba8f0a8043010475b83610b96002c004827511ea00dc017906f0042022a020ceb706c2172c00580091196073401bc8e501a604ba010c8051225002e010800b083a00244728165070e0622010c0091275002e004893b083a00240058924803f01cc47a400b8016212400488e5030204ba005c91300130d8413a801f004200dc004800b132e25cc09b89d6806f002c00f8009006e07341b0827512e6261c402906f131d0086005801f001200dc0e6837b06c209d4010838112e6123c2e0833b20de05044c783e91ede1212010c04f0017007c0048037039a0dec1b088cb083a002c4cb84c50042263c1c0833b030d008617988491539007e00489a88023141c21a8d3e8013002401b81cd003e)) (q (ReplayFast.packedGroup 6 0x109c1c383671299004600180b7002600243d1877f0e42172c00387810dda0294297800d03160004518801100e608d44db836b1a8500460068009000602dc0098007172e1e8c3bf87210b961e0437680a5146214bc0c580010e3e255c259817d20ea010c0088a7b07520e6c7a8861f00d2005c19187f68027004c0068009000602dc30780070002007478581b70036007c52b898507220d9c1c38a11071e379a00fc48f0c1e1d2c3c187850e8a149c8208ec70b2a165c4a689830722298a00dc95900362a6a00ec0130341006e2e586391c721e8200cc9850efa272a009c00d0012000c05b8013000e0056513860f038a09442ae85d10e621cb43858e211cf63e342ca838714820052009c013001a002400180b70c1e001c4a88961132a04841c88f0b0032251c4b8898d1592187c4bd85e101a1004e00980030b96002405b8251000d004e0048003144e02dc00385cb001a183c3a582bf08e641843c085990b3612540e386ed0e161b14158832f02421ee48664011800600245508aa5172e0bd2006c37b000e000c00481831efe0474008800d119641bc2838013144e006417a82e11efe196c26689d301360da45ec40198c1e16c4383870f1c421bcc3b98639058e268473d85c70c3a3cba009d06f11960dec7bf909b0012000c0c18007036e004c57c8019058e1e142938a4b130900668378f8b0a0e3dfc30e8827206e261431b81c50a723652009c5e903ba0cec16885cb0b82123c15e80130cb63f5c4e281d71419004e57b865b0b2e2714820823f06d21d443588930801b00441bd8f7f21360cec0048003000e00340d0817f05e60e04589832120a218740fb80130b96131408b902115ed004e57c87ab0ef50036008837b1efe426c08e833b05a2000c0c180070012289c00680130032187c25d9037001e26540c581c51a3900663078b170b621c1c7108f971f1a0b1c50e83811651004e004800306f6060c513800d0c0e3dfc08e85e903ba0cec171860f1012004c283865b065e273c35986d70b8608fc1b48e3f04c6376c0128cec8027181c828906b070212b47b3865280230dec7bf909b023a0cec00480030306001c30780110026181c513800d155a20245509051065e0e043c08652802700441bd85e903ba0cec00480030306068454d87a3026e06dc31b8061136e004c828906b070208d425685088027170c0c187a30efe1c843c186b50b9602245498e8d0e7613142da8191032609a2008c00303060024465906f011200440db89b11535004683788cb0676002400182e30c1e004c54187fb0ffa2a9400886391f1a0b1c2ec838116520272009c0090c0e41bc465837b1efe047400188090006002417a82e11549004651387810f0a1c2c2938e7b0562156c2ae8405044e12445d4400d8c0e183c01184b10c960b2c519832d05fe1c1c7e140078012000c00980070062232c1bd841d00320a042ec860f0bd20cec7bf81ed213602641c08e89025e1e043bf800d0e4228a446c87610341001e20e801b0006006414080090c1e00443b683650006006414085d90012183c1c28e890f0a149c4978007015a0074513803d0dba228400b88fc803b004c039889c8023006c00180190502176400488dd11b2289c008401b8026006414080090006183c2a6892f0036238c785837d07460e8444b82b70b8600140dd8dd0800b0014283401b80060024307876d06c63c2a008c6090c1e18bc258879f00220b92009c0070006002447980131132084449788e90b16289c0db4013800e23cc00480190502000c20e88d5070a134c00988c08033001c001800900360e3c00c889906fa253c161827107aa23c447481f711e6165c19f87368033000c003801b1d6e23540048019029600c200dc41d003a006c488401d803a006c00480190062000c0a588e2803b006c0048003125e183c47188a7007a0df4785892280370024001892f0c1e01cc00d801d0f02007c3858e7b053e165422388a4803f170c00480190062000c49780070c1e1e0c3c0877f0d6a1d043858a291cf63de414f85950b3616642238177006a23842b682cd047e0d940ee834f147609a4328865d221d006e039801b1139007600185cb0f3e002200dc00900060064018814b11b100660018013119624bc1bd80090c1e0cec7bf838f21364144594801916720b1c3c08785001a0ab40d0401386f6000c00388f30c6e00fc17a83070f0200340db4007883a001a006c0090006183c513862d065e0cb417440078012000c49784390c1e04bc0068013070e006c7c688a70f020df432d870b006224445648a270562240c197827105d6001a00dc4390006002409882e10f461e0c3a290410b2a165c2b591170546243a009c00300260022006c12f001a006c018400d925e000c004800d00260e1c7c687830f021bec3a2801d122226c401b8046803b228c8378142803724bc001812f00121df4009c8e305c22362008c5f70bf20432006c009000624bc006892305c20682006c92f0012000c01c810f1221001e3b682808007001c4978007122a000c004800d00621824009801102621704247834d126a006c140812f0b82123c1a6893511ce0b0474089270076247c38888a30e61006e2ee861d00560e3c39a84e7041e0f9c07680328027001c49c400d800e24e41bd8f7f00220dec21c86370a9e0044003892f091e) (ReplayFast.packedGroup 3 0x20e80b7001a00441be8007000600240058635000200144af8b2b0a8e423c49e400b87460042004c011001a001c0c5800106fa0e8c31a8ac706022b7a001c015001a00440038001001e004c1be80090006423c005801914ad002e003837d002e002c62b4017800e0e8c3ea40138026003e0088007001a00040c5800f174900560068007016e000c0048961002a2a6a009c00d0022001c000837d15f60e8c31a811a802300340048003002614bc0038001031600441238d43002e28d430480451535005e17983670ff10046009800d000e02dc00180090b961e8c3c0877f0dda1c84052801105e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25751 : (runProg 6 (evenMask 217) (s25751,get4 s25751 0) p25751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h96 h106 h114 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u114 Z2784 114) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u114 Z2977 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4412 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z5234 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),Z6902,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2938 121),(R (R Z7791 u46 46) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4740 u78 78) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z5525 u112 112),Z1134,Z1134⟩,⟨Z2027,Z7077,Z2027,Z2027⟩,Z3427⟩,⟨⟨Z387,(R Z4854 u78 78),Z387,Z387⟩,⟨(R Z1339 u122 122),(R (R Z5764 u106 106) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2237,(R Z7280 u47 47),Z2237,Z2237⟩,Z3684⟩,⟨⟨Z615,(R (R (R Z5014 u79 79) u106 106) u112 112),Z615,Z615⟩,⟨Z1553,(R Z6673 u46 46),Z1553,Z1553⟩,⟨Z2646,Z7456,Z2646,Z2646⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4561 u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5291 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6927,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3061⟩,⟨⟨Z251,(R Z4760 u78 78),Z251,Z251⟩,⟨Z1167,Z5551,Z1167,Z1167⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7133 u46 46),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3495⟩,⟨⟨Z459,(R (R Z4876 u78 78) u112 112),Z459,Z459⟩,⟨(R u91 Z1388 91),(R (R Z5801 u112 112) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2268,(R Z7304 u47 47),Z2268,Z2268⟩,Z3735⟩,⟨⟨Z669,(R (R Z5047 u79 79) u120 120),Z669,Z669⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6748,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2695 114),Z7525,(R u114 Z2695 114),(R u114 Z2695 114)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4620 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5356 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),Z6976,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3237 u47 47)⟩,⟨⟨Z303,(R Z4787 u78 78),Z303,Z303⟩,⟨(R Z1208 u32 32),(R (R Z5581 u120 120) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2138,Z7176,Z2138,Z2138⟩,Z3550⟩,⟨⟨(R Z518 u27 27),(R Z4925 u79 79),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2336,(R Z7358 u46 46),Z2336,Z2336⟩,Z3789⟩,⟨⟨(R Z729 u47 47),(R Z5135 u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1723,(R Z6789 u46 46),Z1723,Z1723⟩,⟨(R u53 Z2756 53),Z7647,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4697 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1095,(R Z5389 u127 127),Z1095,Z1095⟩,⟨Z2005,Z7042,Z2005,Z2005⟩,Z3380⟩,⟨⟨(R u4 Z345 4),(R Z4821 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z5689 u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z7200,Z2216,Z2216⟩,Z3620⟩,⟨⟨(R u4 Z566 4),(R (R Z4975 u79 79) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u125 125),Z6455,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7395 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3839⟩,⟨⟨Z885,(R (R Z5177 u112 112) u127 127),Z885,Z885⟩,⟨Z1790,Z6851,Z1790,Z1790⟩,⟨(R u117 Z2848 117),(R Z7723 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4493,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z5257 u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),Z6909,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2950 57),(R Z7824 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4744 u78 78) u79 79) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R Z5532 u106 106),Z1146,Z1146⟩,⟨Z2032,Z7089,Z2032,Z2032⟩,Z3452⟩,⟨⟨(R u65 Z415 65),(R (R Z4859 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2241,(R Z7288 u46 46),Z2241,Z2241⟩,Z3708⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z5020 u79 79) u106 106) u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1573,Z6721,Z1573,Z1573⟩,⟨Z2658,(R Z7464 u46 46),Z2658,Z2658⟩,(R Z3970 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4572 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5303 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z6934,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z4765 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z5558 u127 127),Z1177,Z1177⟩,⟨(R (R Z2081 u112 112) u120 120),Z7140,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3503⟩,⟨⟨Z469,(R (R Z4884 u78 78) u112 112),Z469,Z469⟩,⟨(R u91 Z1392 91),(R (R Z5819 u112 112) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7328 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3741⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5055 u79 79) u124 124) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6767,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2726 53),Z7568,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5363 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z7005 u46 46),Z1957,Z1957⟩,Z3337⟩,⟨⟨Z317,(R Z4791 u78 78),Z317,Z317⟩,⟨(R Z1231 u120 120),(R Z5662 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2152,Z7182,Z2152,Z2152⟩,Z3581⟩,⟨⟨(R u91 Z535 91),(R (R Z4936 u79 79) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1469,Z5989,Z1469,Z1469⟩,⟨(R Z2346 u125 125),Z7365,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3803⟩,⟨⟨(R Z779 u32 32),(R (R Z5150 u106 106) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1738 u50 50),Z6819,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u53 Z2807 53),Z7654,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4096 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4712 u120 120) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R Z5398 u112 112),Z1101,Z1101⟩,⟨Z2011,Z7057,Z2011,Z2011⟩,Z3386⟩,⟨⟨(R u4 Z352 4),(R Z4838 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R (R Z5704 u120 120) u127 127),Z1299,Z1299⟩,⟨Z2222,Z7229,Z2222,Z2222⟩,Z3637⟩,⟨⟨(R u68 Z581 68),(R (R Z4992 u79 79) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,(R Z6517 u46 46),Z1508,Z1508⟩,⟨(R u114 Z2602 114),Z7425,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3858⟩,⟨⟨Z895,(R (R Z5191 u124 124) u127 127),Z895,Z895⟩,⟨Z1805,(R Z6870 u46 46),Z1805,Z1805⟩,⟨(R Z2881 u64 64),Z7754,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R (R Z5273 u106 106) u120 120),Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z6914 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z3001 57),(R Z7834 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4750 u78 78) u79 79) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R Z5541 u127 127),Z1156,Z1156⟩,⟨Z2045,(R Z7114 u46 46),Z2045,Z2045⟩,Z3467⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2248,Z7296,Z2248,Z2248⟩,Z3715⟩,⟨⟨Z654,(R (R Z5028 u79 79) u127 127),Z654,Z654⟩,⟨(R u91 Z1590 91),Z6733,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2663 u113 113),(R Z7476 u47 47),(R Z2663 u113 113),(R Z2663 u113 113)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4593 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5330 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z6940,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z280 u78 78),(R (R Z4774 u78 78) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z5565 u127 127),Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z7158,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3528⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4894 u78 78) u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1410,(R (R Z5832 u120 120) u124 124),Z1410,Z1410⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7340 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3760⟩,⟨⟨Z710,(R Z5084 u120 120),Z710,Z710⟩,⟨(R u65 Z1689 65),Z6774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z7619 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4648 u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R Z5372 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z7019 u47 47),Z1965,Z1965⟩,Z3353⟩,⟨⟨Z330,(R (R Z4796 u78 78) u124 124),Z330,Z330⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5669 u106 106) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2160,Z7190,Z2160,Z2160⟩,Z3587⟩,⟨⟨(R u4 Z551 4),(R (R Z4948 u79 79) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z6149,Z1473,Z1473⟩,⟨Z2438,(R Z7380 u47 47),Z2438,Z2438⟩,Z3827⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5158 u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1765,Z6829,Z1765,Z1765⟩,⟨(R u53 Z2817 53),(R Z7678 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4112 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4720 u120 120) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R Z5409 u124 124),Z1110,Z1110⟩,⟨Z2018,(R Z7064 u46 46),Z2018,Z2018⟩,Z3413⟩,⟨⟨(R u68 Z366 68),(R Z4844 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R Z5747 u120 120) u124 124),Z1311,Z1311⟩,⟨Z2226,Z7259,Z2226,Z2226⟩,Z3644⟩,⟨⟨(R u68 Z589 68),(R (R Z4998 u79 79) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6545,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7439,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3862⟩,⟨⟨(R u114 Z903 114),(R Z5207 u127 127),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1815,Z6884,Z1815,Z1815⟩,⟨(R u57 Z2920 57),(R Z7760 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4288 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5282 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z6923,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z3013 57),(R (R Z7849 u46 46) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z242,(R Z4756 u78 78),Z242,Z242⟩,⟨Z1161,(R Z5546 u106 106),Z1161,Z1161⟩,⟨Z2053,(R Z7124 u46 46),Z2053,Z2053⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R Z4871 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z5795 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2258,Z7300,Z2258,Z2258⟩,Z3726⟩,⟨⟨Z660,(R (R Z5035 u79 79) u127 127),Z660,Z660⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6742,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2683,(R Z7484 u46 46),Z2683,Z2683⟩,(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4604,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5339 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6944,Z1924,Z1924⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z291,(R (R Z4780 u78 78) u120 120),Z291,Z291⟩,⟨Z1195,(R (R Z5571 u112 112) u127 127),Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3534⟩,⟨⟨Z506,(R (R (R Z4900 u78 78) u120 120) u127 127),Z506,Z506⟩,⟨(R Z1420 u32 32),(R (R Z5844 u112 112) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,(R Z7350 u47 47),Z2322,Z2322⟩,Z3764⟩,⟨⟨Z717,(R Z5108 u112 112),Z717,Z717⟩,⟨(R u65 Z1700 65),Z6781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z7643,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4059 u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4664 u112 112) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1082,(R (R Z5379 u106 106) u124 124),Z1082,Z1082⟩,⟨(R Z1974 u118 118),(R (R Z7031 u46 46) u47 47),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3372⟩,⟨⟨(R u4 Z335 4),(R (R Z4816 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5677 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z7195,Z2198,Z2198⟩,Z3594⟩,⟨⟨(R u4 Z560 4),(R (R Z4969 u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u125 125),Z6329,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,(R Z7388 u46 46),Z2472,Z2472⟩,Z3832⟩,⟨⟨(R u65 Z845 65),(R Z5171 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6843,Z1782,Z1782⟩,⟨(R u53 Z2821 53),Z7691,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4169⟩⟩,⟨⟨⟨Z175,(R (R Z4734 u78 78) u79 79),Z175,Z175⟩,⟨(R Z1126 u118 118),(R (R Z5416 u124 124) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2023,Z7071,Z2023,Z2023⟩,Z3420⟩,⟨⟨(R u68 Z373 68),(R (R Z4849 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R (R Z5757 u106 106) u120 120),Z1328,Z1328⟩,⟨Z2233,(R Z7268 u46 46),Z2233,Z2233⟩,Z3674⟩,⟨⟨Z599,(R (R Z5005 u79 79) u112 112),Z599,Z599⟩,⟨(R u96 Z1537 96),Z6561,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2635,Z7448,Z2635,Z2635⟩,Z3875⟩,⟨⟨Z924,(R Z5228 u112 112),Z924,Z924⟩,⟨(R u4 Z1827 4),Z6892,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2927 57),(R Z7783 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4396 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4476 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u27 27),Z5247,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),Z6905,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2944 121),(R Z7794 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R Z5528 u120 120),Z1135,Z1135⟩,⟨Z2028,(R Z7078 u46 46),Z2028,Z2028⟩,Z3428⟩,⟨⟨(R u1 Z389 1),(R (R Z4855 u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u122 122),(R (R Z5765 u106 106) u124 124),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2238,(R Z7283 u46 46),Z2238,Z2238⟩,Z3691⟩,⟨⟨Z644,(R (R Z5016 u79 79) u106 106),Z644,Z644⟩,⟨Z1567,Z6716,Z1567,Z1567⟩,⟨Z2647,(R Z7457 u46 46),Z2647,Z2647⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4563 u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5294 u112 112) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6928 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3062⟩,⟨⟨Z254,(R (R Z4761 u78 78) u112 112),Z254,Z254⟩,⟨Z1172,(R Z5552 u112 112),Z1172,Z1172⟩,⟨(R Z2078 u112 112),(R Z7134 u47 47),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3498⟩,⟨⟨Z461,(R (R Z4879 u78 78) u120 120),Z461,Z461⟩,⟨(R u91 Z1389 91),(R (R Z5811 u120 120) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7305,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3737⟩,⟨⟨(R Z674 u46 46),(R (R Z5050 u79 79) u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6749,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7553 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4622 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5359 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z6998 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3317⟩,⟨⟨Z306,(R Z4788 u78 78),Z306,Z306⟩,⟨(R u96 Z1210 96),(R (R Z5583 u120 120) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2140,Z7179,Z2140,Z2140⟩,Z3566⟩,⟨⟨(R u91 Z522 91),(R (R Z4927 u79 79) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1447,(R (R Z5863 u120 120) u124 124),Z1447,Z1447⟩,⟨(R Z2342 u125 125),(R Z7359 u47 47),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3799⟩,⟨⟨Z758,(R Z5137 u127 127),Z758,Z758⟩,⟨Z1734,(R Z6790 u47 47),Z1734,Z1734⟩,⟨(R u53 Z2757 53),(R Z7648 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4084 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4705 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R Z5390 u112 112),Z1098,Z1098⟩,⟨Z2007,(R Z7050 u47 47),Z2007,Z2007⟩,Z3382⟩,⟨⟨(R u4 Z346 4),(R (R Z4822 u78 78) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R (R Z5690 u112 112) u124 124),Z1288,Z1288⟩,⟨Z2219,(R Z7212 u47 47),Z2219,Z2219⟩,Z3632⟩,⟨⟨(R u68 Z574 68),(R (R Z4976 u79 79) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,Z6473,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7407 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3840⟩,⟨⟨(R Z887 u50 50),(R Z5186 u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1791,(R Z6852 u46 46),Z1791,Z1791⟩,⟨(R (R Z2857 u120 120) u127 127),Z7733,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩,(R Z4237 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z956,(R Z5261 u112 112),Z956,Z956⟩,⟨(R u68 Z1851 68),Z6910,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2956 57),Z7825,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4746 u78 78) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R Z5535 u112 112),Z1151,Z1151⟩,⟨Z2033,Z7098,Z2033,Z2033⟩,Z3454⟩,⟨⟨(R u65 Z418 65),(R (R Z4860 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2242,(R Z7290 u47 47),Z2242,Z2242⟩,Z3710⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5022 u79 79) u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6722,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2659,(R Z7470 u46 46),Z2659,Z2659⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4576 u106 106) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z5307 u120 120) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6937,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4767 u78 78) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z5559 u112 112),Z1178,Z1178⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7141 u46 46),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3505⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1393 91),(R (R Z5820 u112 112) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7333,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3756⟩,⟨⟨Z706,Z5057,Z706,Z706⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6768,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2727 53),Z7572,(R u53 Z2727 53),(R u53 Z2727 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4634 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5366 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R Z7006 u47 47),Z1959,Z1959⟩,Z3341⟩,⟨⟨Z323,(R (R Z4792 u78 78) u112 112),Z323,Z323⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z7184 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3583⟩,⟨⟨(R Z541 u79 79),(R Z4940 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1470,Z6061,Z1470,Z1470⟩,⟨(R Z2347 u125 125),(R Z7366 u46 46),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3806⟩,⟨⟨Z780,(R (R Z5153 u106 106) u120 120),Z780,Z780⟩,⟨(R u114 Z1744 114),Z6823,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2808 53),(R Z7657 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4101 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4717 u120 120) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R (R Z5399 u112 112) u120 120),Z1103,Z1103⟩,⟨Z2012,Z7058,Z2012,Z2012⟩,Z3388⟩,⟨⟨(R u4 Z353 4),(R (R Z4839 u78 78) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R (R Z5706 u124 124) u127 127),Z1300,Z1300⟩,⟨Z2223,(R Z7235 u47 47),Z2223,Z2223⟩,Z3639⟩,⟨⟨(R u68 Z583 68),(R Z4993 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1517,Z6533,Z1517,Z1517⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7428,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u114 Z897 114),Z5194,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1808,(R Z6874 u46 46),Z1808,Z1808⟩,⟨(R Z2883 u64 64),(R Z7755 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4528 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5274 u106 106) u124 124),Z970,Z970⟩,⟨(R u68 Z1859 68),Z6917,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z3002 57),(R (R Z7837 u46 46) u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4751 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R Z5542 u106 106),Z1157,Z1157⟩,⟨Z2047,Z7118,Z2047,Z2047⟩,Z3469⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2253,Z7297,Z2253,Z2253⟩,Z3716⟩,⟨⟨Z655,(R (R Z5029 u79 79) u112 112),Z655,Z655⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6734,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2665 u113 113),(R Z7479 u46 46),(R Z2665 u113 113),(R Z2665 u113 113)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4595 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5333 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z6941,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z281,(R Z4776 u78 78),Z281,Z281⟩,⟨Z1182,(R Z5567 u112 112),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z7159 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3530⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4895 u78 78) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5834 u120 120) u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7343,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3761⟩,⟨⟨Z711,(R Z5087 u127 127),Z711,Z711⟩,⟨(R u65 Z1692 65),(R Z6775 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z7623 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4653 u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R Z5374 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z7023 u46 46),Z1968,Z1968⟩,Z3355⟩,⟨⟨(R Z332 u79 79),(R (R Z4798 u78 78) u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5671 u106 106) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z7191,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3589⟩,⟨⟨(R u4 Z554 4),(R (R Z4949 u79 79) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1475,Z6193,Z1475,Z1475⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7383,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R Z5161 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z6835 u46 46),Z1770,Z1770⟩,⟨(R u53 Z2818 53),(R (R Z7682 u46 46) u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4118 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4725 u124 124) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z5411 u127 127),Z1114,Z1114⟩,⟨Z2020,(R Z7065 u47 47),Z2020,Z2020⟩,Z3415⟩,⟨⟨(R u68 Z367 68),(R (R Z4845 u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R (R Z5749 u120 120) u127 127),Z1313,Z1313⟩,⟨Z2228,(R Z7261 u46 46),Z2228,Z2228⟩,Z3647⟩,⟨⟨(R u68 Z590 68),(R (R Z4999 u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1531,Z6549,Z1531,Z1531⟩,⟨Z2613,(R Z7440 u46 46),Z2613,Z2613⟩,Z3863⟩,⟨⟨(R u114 Z908 114),Z5224,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1818,Z6885,Z1818,Z1818⟩,⟨(R u57 Z2921 57),(R (R Z7763 u46 46) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4544 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5285 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z6924,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z3039 121)⟩,⟨⟨Z248,(R Z4757 u78 78),Z248,Z248⟩,⟨Z1162,(R (R Z5547 u106 106) u120 120),Z1162,Z1162⟩,⟨Z2056,Z7128,Z2056,Z2056⟩,Z3488⟩,⟨⟨Z436,(R (R Z4872 u78 78) u120 120),Z436,Z436⟩,⟨(R u91 Z1385 91),(R Z5797 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2264,Z7301,Z2264,Z2264⟩,Z3729⟩,⟨⟨Z663,(R (R (R Z5038 u79 79) u112 112) u120 120),Z663,Z663⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6744 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2684,Z7502,Z2684,Z2684⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4607 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5352,Z1023,Z1023⟩,⟨Z1937,Z6964,Z1937,Z1937⟩,(R Z3233 u64 64)⟩,⟨⟨Z295,(R (R Z4781 u78 78) u124 124),Z295,Z295⟩,⟨Z1198,(R Z5577 u120 120),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z7168 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3540⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5846 u112 112) u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2323,Z7353,Z2323,Z2323⟩,Z3784⟩,⟨⟨Z719,(R Z5111 u120 120),Z719,Z719⟩,⟨(R u65 Z1703 65),Z6783,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),Z7644,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4060 u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4670 u112 112) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R (R Z5381 u106 106) u127 127),Z1087,Z1087⟩,⟨Z1977,(R Z7032 u46 46),Z1977,Z1977⟩,Z3373⟩,⟨⟨(R u4 Z339 4),(R Z4817 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5679 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2204,Z7196,Z2204,Z2204⟩,Z3595⟩,⟨⟨(R u4 Z561 4),(R Z4971 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u125 125),Z6361,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7389 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5173 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z6844 u46 46),Z1787,Z1787⟩,⟨(R u53 Z2822 53),Z7692,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4735 u78 78) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1127 u118 118),Z5521,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2024,Z7072,Z2024,Z2024⟩,Z3422⟩,⟨⟨(R u68 Z377 68),(R Z4850 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R (R Z5758 u106 106) u124 124),Z1331,Z1331⟩,⟨Z2234,(R Z7274 u46 46),Z2234,Z2234⟩,Z3675⟩,⟨⟨Z602,(R (R Z5008 u79 79) u120 120),Z602,Z602⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6581,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2639,(R Z7449 u46 46),Z2639,Z2639⟩,Z3880⟩,⟨⟨Z930,Z5230,Z930,Z930⟩,⟨(R u4 Z1828 4),Z6893,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2928 57),(R Z7784 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4405 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4480,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z943 u27 27),(R Z5251 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1837 4),Z6907,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R Z7819 u46 46),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4742 u78 78) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R Z5529 u124 124),Z1137,Z1137⟩,⟨Z2029,(R Z7079 u47 47),Z2029,Z2029⟩,Z3430⟩,⟨⟨(R u1 Z392 1),(R (R Z4856 u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R (R Z5767 u106 106) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2239,(R Z7284 u47 47),Z2239,Z2239⟩,Z3696⟩,⟨⟨Z645,(R (R (R Z5017 u79 79) u106 106) u120 120),Z645,Z645⟩,⟨Z1568,Z6718,Z1568,Z1568⟩,⟨Z2648,(R Z7458 u47 47),Z2648,Z2648⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4564 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5295 u112 112) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),(R Z6929 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3072⟩,⟨⟨Z264,(R Z4763 u78 78),Z264,Z264⟩,⟨Z1174,(R Z5555 u120 120),Z1174,Z1174⟩,⟨(R Z2079 u120 120),Z7135,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3500⟩,⟨⟨Z462,(R (R Z4880 u78 78) u124 124),Z462,Z462⟩,⟨(R u91 Z1390 91),(R (R Z5815 u124 124) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7317 u47 47),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3738⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5051 u79 79) u120 120) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1649 96),(R Z6761 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2724 53),(R Z7557 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4624 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5360 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),Z7003,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3319⟩,⟨⟨Z310,(R (R Z4789 u78 78) u106 106),Z310,Z310⟩,⟨(R u96 Z1219 96),(R (R Z5585 u124 124) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2145,Z7180,Z2145,Z2145⟩,Z3568⟩,⟨⟨Z523,(R (R Z4930 u79 79) u112 112),Z523,Z523⟩,⟨Z1450,(R (R Z5865 u120 120) u127 127),Z1450,Z1450⟩,⟨(R Z2344 u125 125),Z7360,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3800⟩,⟨⟨Z762,(R Z5148 u106 106),Z762,Z762⟩,⟨(R Z1735 u50 50),Z6800,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u53 Z2763 53),(R Z7649 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4708 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1099,(R Z5394 u124 124),Z1099,Z1099⟩,⟨Z2008,Z7053,Z2008,Z2008⟩,Z3384⟩,⟨⟨(R u4 Z347 4),(R (R Z4823 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,(R (R Z5692 u112 112) u127 127),Z1291,Z1291⟩,⟨Z2220,(R Z7224 u47 47),Z2220,Z2220⟩,Z3633⟩,⟨⟨(R u68 Z577 68),(R (R Z4978 u79 79) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z6493,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7419 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3841⟩,⟨⟨(R Z888 u50 50),(R (R Z5187 u120 120) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1802,(R Z6853 u47 47),Z1802,Z1802⟩,⟨Z2878,Z7736,Z2878,Z2878⟩,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4512 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R Z5268 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),Z6911,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2999,(R (R Z7827 u46 46) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5538 u120 120),Z1153,Z1153⟩,⟨Z2038,Z7108,Z2038,Z2038⟩,Z3456⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1374 91),(R (R Z5779 u106 106) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2243,Z7294,Z2243,Z2243⟩,Z3712⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5025 u79 79) u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1581 96),(R Z6728 u47 47),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2660 u113 113),(R Z7471 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4580 u106 106) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z6938,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z3078 u64 64)⟩,⟨⟨Z277,(R Z4770 u78 78),Z277,Z277⟩,⟨Z1179,(R Z5562 u120 120),Z1179,Z1179⟩,⟨Z2083,(R Z7142 u47 47),Z2083,Z2083⟩,Z3506⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,(R (R Z5822 u112 112) u127 127),Z1394,Z1394⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7337,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3758⟩,⟨⟨Z707,(R Z5066 u112 112),Z707,Z707⟩,⟨(R u96 Z1653 96),Z6769,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2728 53),Z7576,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4636 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5369 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,(R Z7012 u46 46),Z1961,Z1961⟩,Z3351⟩,⟨⟨(R Z328 u79 79),(R Z4794 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5665 u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2158 u46 46),(R Z7185 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3585⟩,⟨⟨Z546,(R (R Z4942 u79 79) u106 106),Z546,Z546⟩,⟨Z1471,Z6129,Z1471,Z1471⟩,⟨(R u126 Z2382 126),(R Z7367 u47 47),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3823⟩,⟨⟨(R Z783 u32 32),(R (R Z5156 u106 106) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u114 Z1750 114),Z6824,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2809 53),Z7673,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4718 u120 120) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R (R Z5400 u112 112) u124 124),Z1105,Z1105⟩,⟨Z2013,Z7059,Z2013,Z2013⟩,Z3390⟩,⟨⟨(R u68 Z361 68),(R Z4840 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R (R Z5735 u112 112) u124 124),Z1302,Z1302⟩,⟨Z2224,Z7252,Z2224,Z2224⟩,Z3641⟩,⟨⟨(R u68 Z586 68),(R Z4994 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),Z6537,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7430 u46 46),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R u114 Z899 114),(R Z5201 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1813,(R (R Z6878 u46 46) u47 47),Z1813,Z1813⟩,⟨(R u57 Z2917 57),(R Z7756 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z5276 u106 106) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6919,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z3010 57),(R (R Z7843 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z225,(R Z4752 u78 78),Z225,Z225⟩,⟨Z1158,(R Z5543 u106 106),Z1158,Z1158⟩,⟨Z2050,Z7122,Z2050,Z2050⟩,Z3470⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R Z5789 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2254,Z7298,Z2254,Z2254⟩,Z3719⟩,⟨⟨Z657,(R (R Z5032 u79 79) u120 120),Z657,Z657⟩,⟨(R u96 Z1638 96),Z6737,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2666,(R Z7480 u47 47),Z2666,Z2666⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4596 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5336 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z6942 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z289,(R (R Z4777 u78 78) u112 112),Z289,Z289⟩,⟨Z1183,(R (R Z5568 u112 112) u120 120),Z1183,Z1183⟩,⟨(R u121 Z2121 121),(R Z7160 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3531⟩,⟨⟨Z493,(R (R Z4897 u78 78) u127 127),Z493,Z493⟩,⟨(R Z1418 u27 27),(R (R Z5836 u124 124) u127 127),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7347,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3762⟩,⟨⟨Z713,Z5104,Z713,Z713⟩,⟨(R u65 Z1694 65),(R Z6776 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),Z7633,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4656 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1070,(R (R Z5375 u106 106) u112 112),Z1070,Z1070⟩,⟨(R Z1971 u118 118),(R Z7027 u46 46),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3357⟩,⟨⟨(R Z333 u79 79),(R Z4814 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5673 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z7193,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3591⟩,⟨⟨(R u4 Z555 4),(R (R Z4951 u79 79) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z6253,Z1476,Z1476⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z7384 u46 46),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R Z5164 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6839,Z1773,Z1773⟩,⟨(R u53 Z2819 53),(R Z7683 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4120 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4728 u124 124) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R Z5412 u120 120) u124 124),Z1119,Z1119⟩,⟨Z2021,Z7066,Z2021,Z2021⟩,Z3417⟩,⟨⟨(R u68 Z371 68),(R (R Z4846 u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,(R (R Z5754 u106 106) u112 112),Z1319,Z1319⟩,⟨Z2230,(R Z7262 u47 47),Z2230,Z2230⟩,Z3649⟩,⟨⟨(R u68 Z592 68),(R (R Z5001 u79 79) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u126 Z1533 126),(R Z6553 u46 46),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2623,Z7444,Z2623,Z2623⟩,Z3866⟩,⟨⟨Z911,(R Z5225 u106 106),Z911,Z911⟩,⟨(R u4 Z1822 4),Z6886,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2922 57),(R Z7778 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4297 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4552 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5288 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z249,(R (R Z4758 u78 78) u106 106),Z249,Z249⟩,⟨Z1163,(R (R Z5548 u106 106) u124 124),Z1163,Z1163⟩,⟨Z2057,Z7131,Z2057,Z2057⟩,Z3489⟩,⟨⟨Z440,(R (R Z4873 u78 78) u124 124),Z440,Z440⟩,⟨(R u91 Z1386 91),(R (R Z5798 u112 112) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2266,Z7302,Z2266,Z2266⟩,Z3732⟩,⟨⟨Z664,(R (R (R Z5039 u79 79) u112 112) u124 124),Z664,Z664⟩,⟨(R u96 Z1644 96),(R Z6745 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2689 u50 50),Z7516,(R Z2689 u50 50),(R Z2689 u50 50)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4609 u124 124),Z88,Z88⟩,⟨(R u53 Z1027 53),(R Z5353 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),Z6972,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z301,(R (R Z4783 u78 78) u127 127),Z301,Z301⟩,⟨(R Z1203 u32 32),(R Z5578 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),Z7173,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545⟩,⟨⟨Z515,(R (R Z4914 u79 79) u112 112),Z515,Z515⟩,⟨(R u91 Z1422 91),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,Z7356,Z2325,Z2325⟩,Z3786⟩,⟨⟨Z722,(R Z5114 u127 127),Z722,Z722⟩,⟨(R Z1706 u113 113),Z6787,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2751 117),Z7645,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4068 u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4672 u112 112) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z5383 u112 112),Z1088,Z1088⟩,⟨Z1984,Z7037,Z1984,Z1984⟩,Z3375⟩,⟨⟨(R u4 Z340 4),(R Z4818 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5686 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2210 u47 47),(R Z7198 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3596⟩,⟨⟨(R u4 Z563 4),(R (R Z4972 u79 79) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u125 125),Z6409,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7392 u46 46) u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3835⟩,⟨⟨Z864,(R (R Z5174 u112 112) u120 120),Z864,Z864⟩,⟨Z1788,(R Z6845 u47 47),Z1788,Z1788⟩,⟨(R u117 Z2844 117),Z7718,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4737 u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1128 u118 118),(R Z5522 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2025,Z7074,Z2025,Z2025⟩,Z3424⟩,⟨⟨(R u68 Z378 68),(R Z4851 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1336 u122 122),(R (R Z5760 u106 106) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2235,(R Z7275 u47 47),Z2235,Z2235⟩,Z3677⟩,⟨⟨Z603,(R (R Z5012 u79 79) u106 106),Z603,Z603⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6657 u46 46),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2644,(R Z7450 u47 47),Z2644,Z2644⟩,Z3881⟩,⟨⟨(R Z938 u27 27),(R Z5231 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),(R Z6898 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2929 57),(R Z7787 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4407 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4488 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R Z5255 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1838 4),Z6908,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2949 57),(R Z7820 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4743 u78 78) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,(R Z5531 u127 127),Z1141,Z1141⟩,⟨Z2030,Z7080,Z2030,Z2030⟩,Z3451⟩,⟨⟨(R u1 Z398 1),(R (R Z4858 u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2240,(R (R Z7287 u46 46) u47 47),Z2240,Z2240⟩,Z3707⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5018 u79 79) u106 106) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1569,Z6719,Z1569,Z1569⟩,⟨Z2649,Z7459,Z2649,Z2649⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4569 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R Z5297 u112 112) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6933,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3073 u64 64)⟩,⟨⟨Z270,(R (R Z4764 u78 78) u120 120),Z270,Z270⟩,⟨Z1176,(R Z5556 u124 124),Z1176,Z1176⟩,⟨(R (R Z2080 u112 112) u120 120),Z7137,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3501⟩,⟨⟨Z464,(R (R Z4882 u78 78) u127 127),Z464,Z464⟩,⟨(R u91 Z1391 91),(R Z5818 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7323,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3739⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5053 u79 79) u120 120) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6764,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2725 53),Z7567,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4629,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5362 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z7004,Z1954,Z1954⟩,Z3331⟩,⟨⟨Z311,(R Z4790 u78 78),Z311,Z311⟩,⟨(R u96 Z1222 96),(R Z5660 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z7181,Z2151,Z2151⟩,Z3570⟩,⟨⟨(R u91 Z529 91),(R (R Z4933 u79 79) u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1459,(R (R (R Z5870 u120 120) u124 124) u127 127),Z1459,Z1459⟩,⟨(R Z2345 u125 125),Z7364,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3801⟩,⟨⟨Z771,(R Z5149 u106 106),Z771,Z771⟩,⟨(R Z1736 u50 50),Z6809,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2806,Z7650,Z2806,Z2806⟩,(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4710 u120 120) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R Z5396 u127 127),Z1100,Z1100⟩,⟨Z2010,Z7056,Z2010,Z2010⟩,Z3385⟩,⟨⟨(R u4 Z351 4),(R (R Z4825 u78 78) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z5702 u120 120) u124 124),Z1296,Z1296⟩,⟨Z2221,Z7228,Z2221,Z2221⟩,Z3635⟩,⟨⟨(R u68 Z580 68),(R Z4991 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,Z6497,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7424,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3854⟩,⟨⟨(R Z890 u50 50),(R (R Z5189 u120 120) u127 127),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1803,Z6869,Z1803,Z1803⟩,⟨(R Z2880 u64 64),(R Z7738 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4239 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4516 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R (R Z5270 u106 106) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R Z6913 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z3000 57),(R Z7833 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4748 u78 78) u79 79) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R Z5539 u124 124),Z1155,Z1155⟩,⟨Z2044,Z7112,Z2044,Z2044⟩,Z3458⟩,⟨⟨(R u65 Z422 65),(R (R Z4863 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2245,Z7295,Z2245,Z2245⟩,Z3713⟩,⟨⟨Z653,(R (R Z5026 u79 79) u124 124),Z653,Z653⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6732,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2661 u113 113),(R Z7475 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4588 u106 106) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5311 u124 124) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),Z6939,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z279 u78 78),(R Z4772 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z5563 u124 124),Z1180,Z1180⟩,⟨(R u57 Z2086 57),Z7145,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3527⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1409,(R Z5831 u127 127),Z1409,Z1409⟩,⟨Z2295,(R Z7339 u46 46),Z2295,Z2295⟩,Z3759⟩,⟨⟨Z708,(R Z5081 u112 112),Z708,Z708⟩,⟨(R u1 Z1663 1),Z6773,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),Z7586,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4640 u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z5370 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z7018 u46 46),Z1963,Z1963⟩,Z3352⟩,⟨⟨(R Z329 u79 79),(R (R Z4795 u78 78) u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5668 u106 106) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u46 46),Z7189,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3586⟩,⟨⟨(R u4 Z548 4),(R (R Z4945 u79 79) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z6133,Z1472,Z1472⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z7374 u47 47),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3826⟩,⟨⟨(R Z784 u32 32),Z5157,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1760 u106 106),(R Z6825 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2810 53),(R Z7674 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4108 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4719 u120 120) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z5402 u112 112) u127 127),Z1108,Z1108⟩,⟨Z2016,Z7062,Z2016,Z2016⟩,Z3412⟩,⟨⟨(R u68 Z365 68),(R (R Z4842 u78 78) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z5737 u112 112) u127 127),Z1305,Z1305⟩,⟨Z2225,(R Z7254 u47 47),Z2225,Z2225⟩,Z3642⟩,⟨⟨(R u68 Z587 68),(R (R Z4995 u79 79) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1528 96),Z6541,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7434,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3861⟩,⟨⟨Z901,(R Z5205 u124 124),Z901,Z901⟩,⟨Z1814,(R Z6879 u46 46),Z1814,Z1814⟩,⟨(R u57 Z2918 57),(R Z7759 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4538 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5278 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z6920,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z3011 57),(R Z7844 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z228,(R Z4754 u78 78),Z228,Z228⟩,⟨Z1160,(R (R Z5544 u106 106) u112 112),Z1160,Z1160⟩,⟨Z2052,Z7123,Z2052,Z2052⟩,Z3471⟩,⟨⟨(R u65 Z430 65),(R (R Z4869 u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z5792 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2256,Z7299,Z2256,Z2256⟩,Z3722⟩,⟨⟨Z658,(R (R Z5033 u79 79) u124 124),Z658,Z658⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6738,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2671,(R (R Z7483 u46 46) u47 47),Z2671,Z2671⟩,(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4601,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5337 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1919,(R Z6943 u47 47),Z1919,Z1919⟩,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z290,(R Z4779 u78 78),Z290,Z290⟩,⟨Z1186,(R (R Z5569 u112 112) u124 124),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z7163 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3533⟩,⟨⟨Z500,(R (R (R Z4898 u78 78) u120 120) u124 124),Z500,Z500⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5843 u112 112) u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2320 u46 46),(R Z7349 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3763⟩,⟨⟨Z716,(R Z5105 u106 106),Z716,Z716⟩,⟨(R u65 Z1698 65),Z6777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z7641,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4662 u112 112) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R (R Z5378 u106 106) u120 120),Z1076,Z1076⟩,⟨(R Z1973 u118 118),(R Z7028 u47 47),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3359⟩,⟨⟨Z334,(R Z4815 u78 78),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5676 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z7194,Z2189,Z2189⟩,Z3593⟩,⟨⟨(R u4 Z557 4),(R Z4967 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1490,Z6309,Z1490,Z1490⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z7385 u47 47),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R Z5165 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6842,Z1779,Z1779⟩,⟨(R u53 Z2820 53),Z7688,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4733 u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u118 118),(R (R Z5414 u120 120) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2022,Z7070,Z2022,Z2022⟩,Z3418⟩,⟨⟨(R u68 Z372 68),(R (R Z4848 u78 78) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,(R Z5756 u106 106),Z1322,Z1322⟩,⟨Z2232,Z7263,Z2232,Z2232⟩,Z3651⟩,⟨⟨Z595,(R Z5004 u79 79),Z595,Z595⟩,⟨(R u126 Z1535 126),(R Z6557 u47 47),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2634,Z7447,Z2634,Z2634⟩,Z3868⟩,⟨⟨Z917,Z5226,Z917,Z917⟩,⟨(R u4 Z1825 4),Z6888,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2926 57),(R Z7779 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4556 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5289 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6926,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z250,(R Z4759 u78 78),Z250,Z250⟩,⟨Z1165,(R (R Z5550 u106 106) u127 127),Z1165,Z1165⟩,⟨Z2060,Z7132,Z2060,Z2060⟩,Z3493⟩,⟨⟨Z453,(R (R Z4875 u78 78) u127 127),Z453,Z453⟩,⟨(R u91 Z1387 91),(R (R Z5799 u112 112) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,(R Z7303 u46 46),Z2267,Z2267⟩,Z3733⟩,⟨⟨Z666,(R (R (R Z5041 u79 79) u112 112) u127 127),Z666,Z666⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6746,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2690 u50 50),Z7522,(R Z2690 u50 50),(R Z2690 u50 50)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4612 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5355,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),Z6973,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z302,(R Z4785 u78 78),Z302,Z302⟩,⟨(R Z1207 u32 32),(R Z5580 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2131 u106 106),Z7175,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3547⟩,⟨⟨(R Z517 u27 27),(R (R Z4920 u79 79) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2328,Z7357,Z2328,Z2328⟩,Z3787⟩,⟨⟨(R Z728 u47 47),(R Z5128 u106 106),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),Z7646,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125)⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4693 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R Z5387 u124 124),Z1090,Z1090⟩,⟨(R Z1998 u47 47),Z7038,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3376⟩,⟨⟨(R u4 Z341 4),(R (R Z4819 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5688 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),(R Z7199 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3613⟩,⟨⟨(R u4 Z564 4),(R Z4974 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u125 125),Z6453,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7393 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3837⟩,⟨⟨Z869,(R (R Z5175 u112 112) u124 124),Z869,Z869⟩,⟨Z1789,Z6846,Z1789,Z1789⟩,⟨(R u117 Z2845 117),(R Z7719 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4233⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4739 u78 78) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1129,Z5524,Z1129,Z1129⟩,⟨Z2026,Z7076,Z2026,Z2026⟩,Z3425⟩,⟨⟨(R u68 Z379 68),(R (R Z4852 u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u122 122),(R (R Z5761 u106 106) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2236,(R Z7279 u46 46),Z2236,Z2236⟩,Z3683⟩,⟨⟨Z609,(R (R Z5013 u79 79) u106 106),Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z6659 u46 46),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3882⟩,⟨⟨Z940,(R Z5232 u124 124),Z940,Z940⟩,⟨(R u4 Z1833 4),Z6901,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2937 121),(R Z7788 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4408 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25751 ok25751)
