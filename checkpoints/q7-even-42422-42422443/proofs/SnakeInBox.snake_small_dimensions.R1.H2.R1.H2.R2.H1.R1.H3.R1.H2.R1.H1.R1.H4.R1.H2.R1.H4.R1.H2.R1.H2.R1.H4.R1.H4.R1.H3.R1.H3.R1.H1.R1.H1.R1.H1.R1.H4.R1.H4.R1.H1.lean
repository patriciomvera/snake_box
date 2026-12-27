import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s36567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 7231799294908138962958) (lf 90117)) (node (lf 105014166282395) (lf 1035947770123173978) (lf 1153049060304551992) (lf 105014166282395)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915945) (lf 1022418280415428628) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646725) (lf 3342681) (lf 1153009475469443092) (lf 1646725)) (node (lf 3825541157) (lf 17046683676) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 9298086856935755857978) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 1022413883442593828) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 229383) (lf 1153030366324899862) (lf 11879456911)) (node (lf 61026184060943) (lf 125354929586206) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232775720983) (lf 927853679196356684) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 1044938474623098940) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 138547391594550) (lf 8117423164328507850784) (lf 50031738740763)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810649) (lf 9298276025712291807322) (lf 1810649) (lf 1810649)) (node (lf 1153061709118619838) (lf 1153003977374351372) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1204359) (lf 3522863) (lf 7010483402019495477262) (lf 1204359)) (node (lf 1297054836638056472) (lf 1117019159478976517) (lf 990896377935134782) (lf 1297054836638056472)) (node (lf 15369609413) (lf 16643981366) (lf 15369609413) (lf 15369609413)) (node (lf 909411) (lf 846759199962005526) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3359079) (lf 8117459186528457113620) (lf 11476770955)) (node (lf 3154485291) (lf 131948912230428) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339946054) (lf 9372026955618059157562) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 1022421580158320678) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 86870344777758) (lf 8117306067439661121562) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 8855364983772758523934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711884953) (lf 8855473095452583051340) (lf 16711884953) (lf 16711884953)) (node (lf 141303956300009) (lf 140754334285892) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 981886983952621706) (lf 15301910628) (lf 1153024869706203172) (lf 981886983952621706)) (node (lf 94905178124558541550665754) (lf 11677384750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 127558583541864) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 720652912501719052) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3522875) (lf 846754801579950094) (lf 1351813)) (node (lf 10773348921001831055364) (lf 1116979577059786780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 139646433148982) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 846761398985261082) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 3441009) (lf 6789122477532624715798) (lf 112711552868493)) (node (lf 33538393350157) (lf 1135039055815114780) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679561) (lf 131955220676686) (lf 1679561) (lf 1679561)) (node (lf 9445818464107210014896) (lf 1022425978875985968) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517546404981246148614) (lf 981879285692973100) (lf 891797394923503642) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 9371927861033094037534) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020867820241098) (lf 8855419053356566134862) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1024123) (lf 17181728862) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 927853682350473292) (lf 1153049059096592422) (lf 33537319477261)) (node (lf 33539064438813) (lf 126455514972206) (lf 33539064438813) (lf 33539064438813)) (node (lf 1044961022799544484) (lf 1130524462145044492) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598021) (lf 3375437) (lf 8117243013746342936596) (lf 598021)) (node (lf 88859811120685952419553286) (lf 125351036895260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 126456320278586) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 1022418281220735008) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198697611) (lf 3391869) (lf 1153018271696814102) (lf 113811198697611)) (node (lf 103915460010125) (lf 918821190502891550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352149) (lf 139652607492186) (lf 14564352149) (lf 14564352149)) (node (lf 2056419) (lf 124806918553656) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 1026916381478387758) (lf 6936768493214165762080) (lf 5973155865)) (node (lf 12013838485) (lf 9371729710346070769708) (lf 12013838485) (lf 12013838485)) (node (lf 16980353243) (lf 1117012562409111638) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606910140) (lf 6789068428839538032652) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121423) (lf 1026933973664432206) (lf 1153030368069730352) (lf 34636831121423)) (node (lf 69823216705567) (lf 8855364992568851546158) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 1130507969604599822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 8560280119092047478796) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 675618015739559950) (lf 548871)) (node (lf 87421577519247) (lf 1135026961791287386) (lf 8117459208518689669180) (lf 87421577519247)) (node (lf 14161633475) (lf 12482723894) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803273) (lf 1022425976996937748) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384601) (lf 3473755) (lf 6936768486617095995412) (lf 1384601)) (node (lf 7046897705) (lf 1026932871938015260) (lf 7046897705) (lf 7046897705)) (node (lf 14832738507) (lf 1080966172667199546) (lf 14832738507) (lf 14832738507)) (node (lf 8523735119) (lf 1022425978070679588) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187981) (lf 9060401180) (lf 1044917583902130198) (lf 1187981)) (node (lf 97318524510375) (lf 138549069316126) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151174) (lf 1080976068271849548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 140752723607612) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897477251082) (lf 918836587491065914) (lf 8117459193125526880288) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 927836087010312236) (lf 1515577) (lf 1515577)) (node (lf 1810593) (lf 9298194966416557129828) (lf 1810593) (lf 1810593)) (node (lf 141304359002353) (lf 6936669403027247153164) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597579) (lf 3473719) (lf 720654012013346830) (lf 1597579)) (node (lf 10805829785) (lf 1135039056419192944) (lf 1153049061109858372) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 112155958018102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 1022435872735952918) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3506535) (lf 140747421237268) (lf 13624270987)) (node (lf 11611234467) (lf 1035947767908483100) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 113263388508236) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171696) (lf 1022435873809694758) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161240211) (lf 1080950781048127518) (lf 1153018271965249562) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 981871586225864734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133398212635) (lf 9372026965513663807564) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 1044959921408114758) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236557) (lf 16107044869) (lf 8560081975002093977638) (lf 18143888236557)) (node (lf 105016045559979) (lf 1035923578652377134) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 1022401787203895308) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 7231862344203410636812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3547567) (lf 1153025967741452302) (lf 188423)) (node (lf 125905692565667) (lf 11543085084) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 1135026961187029046) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1130507970409906202) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 3359091) (lf 7969714098252183502870) (lf 918828891447050372)) (node (lf 90673421238057828838834188) (lf 774706003098042398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174915729) (lf 14630469718) (lf 16174915729) (lf 16174915729)) (node (lf 958515) (lf 124806381682736) (lf 958515) (lf 958515))) (node (node (lf 86871620378758) (lf 1135001673023848492) (lf 8560280126788628873242) (lf 86871620378758)) (node (lf 1080961229026328720) (lf 9150620975343705309214) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1126020317460381850) (lf 8486529207877977800782) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 5460875833932270125068) (lf 2072827) (lf 2072827))) (node (node (lf 51129237020685) (lf 981896877879017548) (lf 8560118009296671146032) (lf 51129237020685)) (node (lf 1423171021246398492) (lf 139649654702126) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 108203214782563847118798918) (lf 140752723214348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 846753702068322316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3440975) (lf 6936669407425293664276) (lf 335897)) (node (lf 127005338427555) (lf 1026922976333217820) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 139650460008506) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 1022421579755667488) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 1153022669743390742) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 1134993975837900830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832836805) (lf 138553766936676) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 855787289937690684) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 102263507337270) (lf 8560081971703559094304) (lf 14563877015)) (node (lf 12684927125) (lf 1144008871808253996) (lf 12684927125) (lf 12684927125)) (node (lf 52232909938767) (lf 1135033558256894038) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826975096895) (lf 7305577262904345001996) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 34636696870935) (lf 119855693643862) (lf 1153042462697816112) (lf 34636696870935)) (node (lf 69823216607263) (lf 981880382318886958) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243913) (lf 124804099981326) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195163) (lf 5534689832924518449166) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 7010456380421731205134) (lf 286739)) (node (lf 720663361889681550) (lf 1080989263820882020) (lf 1153040264479834172) (lf 720663361889681550)) (node (lf 11953832472922519257092) (lf 1135009369000722486) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8855486620552901755048) (lf 1044959918052671508) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3162463) (lf 8117396136133673811988) (lf 1138699)) (node (lf 15637749927) (lf 113255469662236) (lf 15637749927) (lf 15637749927)) (node (lf 13758931085) (lf 8855419042361449857082) (lf 13758931085) (lf 13758931085)) (node (lf 17114734831) (lf 1044959919126413348) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 126450682527751) (lf 6789122479731647971354) (lf 1204243)) (node (lf 97318524477583) (lf 8855355976573503766558) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549287205854838808) (lf 8855419052257054507084) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 139654621749478) (lf 1022438074443595838) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 102815008776331) (lf 1026922978548154426) (lf 8560280130087163756576) (lf 102815008776331)) (node (lf 1405189058262794264) (lf 981879282807259180) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17248755873) (lf 9372063007504822370404) (lf 17248755873) (lf 17248755873)) (node (lf 17249067249) (lf 1153006176397639692) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 8117315068041846112270) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 10603446300) (lf 1153049061244076102) (lf 2617548835)) (node (lf 127007486173379) (lf 1080977167783411766) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 1044959918186889238) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3359083) (lf 7010456384819777716246) (lf 1155085)) (node (lf 12550791339) (lf 1035953265466703900) (lf 12550791339) (lf 12550791339)) (node (lf 16040714383) (lf 126457528238156) (lf 16040714383) (lf 16040714383)) (node (lf 16175177961) (lf 1044959919260631078) (lf 16175177961) (lf 16175177961))) (node (node (lf 1243006692703223812) (lf 1144001175831429150) (lf 1153024869035114522) (lf 1243006692703223812)) (node (lf 11215841098488869093392) (lf 1116979577060245534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961290) (lf 1026933971449725006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956054201) (lf 124809066037336) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537051025429) (lf 16643981317) (lf 846767995719483430) (lf 33537051025429)) (node (lf 105015911276699) (lf 837765193974366254) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 1022413881831981068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 8117315066942334484492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3260741) (lf 990869989656068110) (lf 1237127)) (node (lf 15369314469) (lf 1116987273641295900) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 1135043453861691446) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1130524463084568602) (lf 8389533805) (lf 8389533805))) (node (node (lf 43433863667727) (lf 3252619) (lf 1153009475603660822) (lf 43433863667727)) (node (lf 103915460059301) (lf 7600842271570151194654) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 16643981398) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 846777891659677752) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 11678031918) (lf 1153049058291286042) (lf 2214797335)) (node (lf 1532083) (lf 9298275992726942973982) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 9371981930616901648462) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 6493893502061884063756) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1080976069681348684) (lf 1153024870511509552) (lf 1302559)) (node (lf 16980091053) (lf 8412634127599762243630) (lf 16980091053) (lf 16980091053)) (node (lf 135805324288199) (lf 1130488178395004942) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195157) (lf 8117423153333391573004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3424599) (lf 6493974571253223391252) (lf 1106053)) (node (lf 1035923583082487942) (lf 13825064988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698537163) (lf 8855355991966666555450) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 1022438072430329888) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 3408255) (lf 1153024868766679062) (lf 1140973581)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 120960776290500) (lf 138553901154406) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121131109) (lf 1130512370738184252) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 112159246352438) (lf 828750298675085344) (lf 12416458905)) (node (lf 103366039732372) (lf 9371783753541599313964) (lf 103366039732372) (lf 103366039732372)) (node (lf 52232909873183) (lf 1144050653250650198) (lf 52232909873183) (lf 52232909873183)) (node (lf 14093884496544902398014) (lf 1153002877862707212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52231030431771) (lf 131950321729622) (lf 1153024871048380472) (lf 52231030431771)) (node (lf 140200551768223) (lf 1144009971320143918) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642281) (lf 140747018821646) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 8117234003248553295886) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1153006176531857422) (lf 1204357)) (node (lf 855771350710796430) (lf 1135032459483644004) (lf 140750105591868) (lf 855771350710796430)) (node (lf 125907840311491) (lf 14630469686) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 1022405086409916438) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3375461) (lf 1153024868632461332) (lf 2885902347)) (node (lf 12416589993) (lf 1080977167783411740) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 8486529196882861523002) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1022418281623388198) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 10604290078) (lf 8117288053041151606810) (lf 10134659219)) (node (lf 131403519221903) (lf 927828390428917790) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777865) (lf 8855464088253328293964) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466164312) (lf 138001460740158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073868939) (lf 13825515598) (lf 1153049058693939232) (lf 120409073868939)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 9372063008604333998182) (lf 827491) (lf 827491)) (node (lf 17249018097) (lf 6936696424625011425292) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 303109) (lf 3391803) (lf 8560081961807954444302) (lf 303109)) (node (lf 8338730055520019054755) (lf 981871586225405980) (lf 1153049062452035672) (lf 8338730055520019054755)) (node (lf 1035941177416278150) (lf 126450683002934) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958115) (lf 1022407285701640218) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 693636812295585814) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1080990361923141660) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 139651667968076) (lf 1695945) (lf 1695945)) (node (lf 17248952553) (lf 140754334040102) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 11543814188) (lf 855768597904474138) (lf 1237015)) (node (lf 132503030849709) (lf 8486484145493424947230) (lf 132503030849709) (lf 132503030849709)) (node (lf 104576584825607806998102042) (lf 1135020364117229646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315055288) (lf 138003474006108) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569883) (lf 16912523388) (lf 1153025969352065062) (lf 51131384569883)) (node (lf 9224227824150619963546) (lf 113261375242286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307497435301) (lf 1022421578413490188) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293449) (lf 7305703363693911605260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3211591) (lf 1153049057485979662) (lf 204807)) (node (lf 56628540203047) (lf 1080959575597105180) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777865) (lf 113262180548666) (lf 1777865) (lf 1777865)) (node (lf 7315693645) (lf 140752723329050) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044522893318) (lf 3449251) (lf 7305703369191469744150) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 8855220868584682405918) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 126458467762266) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 1022425979412856888) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 95666437799982) (lf 6936723457217891975200) (lf 3825410069)) (node (lf 12550824083) (lf 95669054717996) (lf 12550824083) (lf 12550824083)) (node (lf 1810651) (lf 9372062995410194464846) (lf 1810651) (lf 1810651)) (node (lf 14020088513050138345532) (lf 5534689831825006821388) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 52229017165851) (lf 1144026464598868044) (lf 1153025970023153712) (lf 52229017165851)) (node (lf 34638576148511) (lf 9298077843139431333934) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870068535266394278) (lf 1022413881966198798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 1153030365653811212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3211609) (lf 7305631310497920057364) (lf 1646727)) (node (lf 3288670247) (lf 15435874332) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 8043708259921224646714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1044959918857977888) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3539327) (lf 1153025968278323222) (lf 3288473613)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776175764) (lf 139654083887216) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121147495) (lf 1022438074309378108) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 125353251864630) (lf 846764697184600096) (lf 1269787)) (node (lf 34638441930791) (lf 119858310889516) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364418591) (lf 9150612001129799385178) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 6936651388628737638412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52231030431759) (lf 138547525812310) (lf 1153040264211398712) (lf 52231030431759)) (node (lf 1144019321196232862) (lf 9298140893534214635566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136904835916005) (lf 1022405086275698708) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244321) (lf 6493929531958414721038) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 7305586271203111387150) (lf 155653)) (node (lf 88521357582479) (lf 1080983766262743130) (lf 1153025970828460092) (lf 88521357582479)) (node (lf 14161584323) (lf 9298239972726016966702) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803301) (lf 846758100450377748) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253521) (lf 3359067) (lf 7010501419716539875348) (lf 1253521)) (node (lf 7046766629) (lf 927853678659469340) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285601153036) (lf 9371873833230728282170) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187983) (lf 1105948) (lf 972859989193064470) (lf 1187983)) (node (lf 34637770711055) (lf 126454441230366) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 9150512914241415659596) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1044959920737026108) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 139647037456438) (lf 855771896439357472) (lf 50031738707979)) (node (lf 93696104730989123407855654) (lf 138550008840236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248788697) (lf 9372063002007264231514) (lf 17248788697) (lf 17248788697)) (node (lf 1153061709118554302) (lf 5903651734897633214476) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597575) (lf 3211569) (lf 7231844330904412749838) (lf 1597575)) (node (lf 1297054836638056464) (lf 1135033558861054054) (lf 140750239809598) (lf 1297054836638056464)) (node (lf 8412634141899923931268) (lf 16912449590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 1022420479572934678) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3408231) (lf 990873288190951444) (lf 13624254603)) (node (lf 3959791659) (lf 136347495612444) (lf 3959791659) (lf 3959791659)) (node (lf 12322920488879339945998) (lf 9298276008120105762874) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1130507971215212582) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 86870478995486) (lf 8117315074638915878938) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 9150512888952648220702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 9150621000632472748108) (lf 1794139) (lf 1794139)) (node (lf 141303956299993) (lf 1022435875957178438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 981886983751221386) (lf 15435874309) (lf 140748494979108) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 918829986595913774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579)) (node (lf 3293443) (lf 8560009903114404757516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3195197) (lf 1153024868229808142) (lf 1613957)) (node (lf 10773348923201055662084) (lf 1134993975837704220) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028807) (lf 1026940568519524406) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1022420479841370138) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3457393) (lf 6936696430122569564182) (lf 774698310208405636)) (node (lf 33538124849165) (lf 1144046255204073500) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174915785) (lf 136353267253326) (lf 16174915785) (lf 16174915785)) (node (lf 974965) (lf 1022435874480783408) (lf 974965) (lf 974965))) (node (node (lf 711652314142883974) (lf 1026915281966759980) (lf 8117540254620284813338) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 8486529181489698734110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1126020867820241050) (lf 9150566958536455831630) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1040507) (lf 17181925470) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521677) (lf 927853682484691020) (lf 7010591507102250238000) (lf 51129505521677)) (node (lf 68723570860077) (lf 131953073193006) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062975421309026468) (lf 76972458491916) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260685) (lf 1153022669072302092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3391821) (lf 675621314274443284) (lf 204817)) (node (lf 96218610196643) (lf 139646432886812) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107537483) (lf 131953878499386) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 846764697520144416) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198828687) (lf 3416479) (lf 7969822184643240591382) (lf 113811198828687)) (node (lf 130304812884133) (lf 927828389891850270) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832787653) (lf 126459138850916) (lf 14832787653) (lf 14832787653)) (node (lf 2056403) (lf 1044959920468590648) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1035923580867362862) (lf 7010555469509138186272) (lf 10268893333)) (node (lf 12685090981) (lf 837764092583657516) (lf 12685090981) (lf 12685090981)) (node (lf 1810637) (lf 1135026961187029078) (lf 1810637) (lf 1810637)) (node (lf 1153060609606779068) (lf 6936642381429482881036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52229017165839) (lf 1135020364721520718) (lf 8117540266714912718896) (lf 52229017165839)) (node (lf 34638307647519) (lf 9150512897748741242926) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500755045) (lf 1022425976594284558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293463) (lf 1153042460281896972) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8559964868217642598414) (lf 155659)) (node (lf 105014032031895) (lf 1135026961925505114) (lf 891816086621175868) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 102260353220662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803241) (lf 1022438071625023508) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646745) (lf 3490139) (lf 8117360107336654782484) (lf 1646745)) (node (lf 11342766245) (lf 1117004865827602460) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 1116994970223034426) (lf 13758980237) (lf 13758980237)) (node (lf 8523735087) (lf 1022435873675477028) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 119855693643804) (lf 140747555454998) (lf 11879587985)) (node (lf 105015240155307) (lf 139648580960286) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511432038939215151126) (lf 1117004865827684428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 140754334220348) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897410068490) (lf 927843786880041018) (lf 8117540257918819696672) (lf 85232590957989897410068490)) (node (lf 66524279136297) (lf 8043708252224643252268) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248788641) (lf 9371981942711529554020) (lf 17248788641) (lf 17248788641)) (node (lf 17249067261) (lf 7010456379322219577356) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8560009904213916385294) (lf 1335443)) (node (lf 10805829777) (lf 1135039056553410672) (lf 990900775981645894) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 981896874993221686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1022438071759241238) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 3211625) (lf 1153049057888632852) (lf 11476885643)) (node (lf 12550774955) (lf 1117012562409111580) (lf 12550774955) (lf 12550774955)) (node (lf 13893197967) (lf 13690912844) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 1022438072832983078) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 1134993975837704197) (lf 8117396139432208695322) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 1026907583170658334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232909905995) (lf 9298276018015710412876) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775325369) (lf 140752723689542) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477275) (lf 16107217008) (lf 1153018272770555942) (lf 33537319477275)) (node (lf 105016045559963) (lf 1135002771930923054) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 1022405085738827788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 8117306059743079727116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3178821) (lf 1153029266276384782) (lf 319495)) (node (lf 15369281699) (lf 927836086473162780) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 1144034160575987766) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 1022425977399590938) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918828891648401540) (lf 3391859) (lf 8117288050842128351254) (lf 918828891648401540)) (node (lf 97318390292645) (lf 9150359766565317345310) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974473) (lf 15301640278) (lf 1974473) (lf 1974473)) (node (lf 974947) (lf 1044959919931719728) (lf 974947) (lf 974947))) (node (node (lf 86871553228934) (lf 95666437537838) (lf 1153042461221421082) (lf 86871553228934)) (node (lf 1080961229026295952) (lf 9298194927933650157598) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1810525) (lf 9371972923417646891086) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 5534662810227242549260) (lf 2089211) (lf 2089211))) (node (node (lf 51131384569877) (lf 1026932874152804428) (lf 1153022671488221232) (lf 51131384569877)) (node (lf 12685107373) (lf 7600977388355065577518) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 140754333827084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260687) (lf 8560136003903971360780) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3457359) (lf 8117261028144852451348) (lf 598041)) (node (lf 783718705347707014) (lf 1116994970222805020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698520779) (lf 7600977394952135344186) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 1130507970812559392) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574581174406) (lf 3539325) (lf 7305757412386998288406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 102265185058846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832836757) (lf 139653278580836) (lf 14832836757) (lf 14832836757)) (node (lf 1728691) (lf 1022421581634715708) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 1089590) (lf 1153018272367902752) (lf 10805780629)) (node (lf 103366442500260) (lf 102266124582956) (lf 103366442500260) (lf 103366442500260)) (node (lf 69825364451415) (lf 1135039055815114838) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826438225983) (lf 7969660049559096819724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52228882915351) (lf 119855827861590) (lf 1044931877553291312) (lf 52228882915351)) (node (lf 105015911243935) (lf 1080959575597432878) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642341) (lf 1044959917650018318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244315) (lf 5682263785514463297550) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 7231817309306648477710) (lf 548883)) (node (lf 855771900802187414) (lf 1117018059967332357) (lf 990895278423507004) (lf 855771900802187414)) (node (lf 97926681079912863791333380) (lf 13690830902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150634525732254580904) (lf 140754333892628) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3318163) (lf 8117414150532183326740) (lf 1006739467)) (node (lf 11879653541) (lf 981897974504865820) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 9150566947541339553850) (lf 15906611405) (lf 15906611405)) (node (lf 16175194319) (lf 140752723410980) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 126452897726492) (lf 6936696432321592819738) (lf 1543675923)) (node (lf 131403519221927) (lf 9150503881753393463326) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900403601495359512) (lf 9150566957436944203852) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 1130524465500487742) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820747) (lf 1080966174076698682) (lf 1153042461624074272) (lf 120407194820747)) (node (lf 16711622825) (lf 8486484153190006341676) (lf 16711622825) (lf 16711622825)) (node (lf 2105505) (lf 9298240003512342544486) (lf 2105505) (lf 2105505)) (node (lf 141304224751857) (lf 6125039685380314759180) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1153012773601722382) (lf 1089541)) (node (lf 11208532131) (lf 918821190502694940) (lf 990910671586295896) (lf 11208532131)) (node (lf 927851487757353094) (lf 1135020364117164086) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056429) (lf 140754333909014) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 3391851) (lf 7231817313704694988822) (lf 42334217805837)) (node (lf 11745452171) (lf 1080989262411497500) (lf 11745452171) (lf 11745452171)) (node (lf 1071970524325265550) (lf 131955086458956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856689) (lf 140748629237798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243008891927830532) (lf 783720902088310828) (lf 7305766421785276301338) (lf 1243008891927830532)) (node (lf 11216124826914660876304) (lf 1134993975838162974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357961242) (lf 1035941170838683726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 1044959922616074328) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069845) (lf 16644087928) (lf 1153024869840420902) (lf 51129237069845)) (node (lf 105015911211163) (lf 8855274920576303972398) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 1022418279878557708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 1153012773467504652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3293509) (lf 1153042460416114702) (lf 1368199)) (node (lf 15369347237) (lf 11677319196) (lf 15369347237) (lf 15369347237)) (node (lf 1646789) (lf 1144050653250650166) (lf 1646789) (lf 1646789)) (node (lf 7584194637) (lf 124804905287706) (lf 7584194637) (lf 7584194637))) (node (node (lf 81604190059559036492267526) (lf 3375481) (lf 7305658333195195957270) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 783713202352799774) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 16912449622) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1022420481854636088) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 11678048302) (lf 7010501426313609642016) (lf 3825410071)) (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 68725718491165) (lf 9298239990318203011150) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675347548) (lf 8117206980551277395980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022454295) (lf 1117004866700378188) (lf 8117423173124600873008) (lf 18144022454295)) (node (lf 138551150198956) (lf 8486421103894734667822) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288167) (lf 1022405085873045518) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227925) (lf 8560145011103226118156) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3473751) (lf 6789122476433113088020) (lf 1187975)) (node (lf 1035923583015338118) (lf 704540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 9150503897146556252218) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 1130524463487221792) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 3441023) (lf 8117423158830949711894) (lf 2214731791)) (node (lf 26941189349415) (lf 8855274911780210950174) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960776290452) (lf 139653412798566) (lf 120960776290452) (lf 120960776290452)) (node (lf 8389566565) (lf 972880880249536572) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 8926183478) (lf 1153022670414479392) (lf 14563942553)) (node (lf 103366442385556) (lf 112161729380396) (lf 103366442385556) (lf 103366442385556)) (node (lf 69825364451359) (lf 1144052852273938518) (lf 69825364451359) (lf 69825364451359)) (node (lf 14093884496544365527102) (lf 5903633720499123699724) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696838159) (lf 131950455947350) (lf 1153025970560024632) (lf 34636696838159)) (node (lf 105015844126878) (lf 8412697177994545545262) (lf 105015844126878) (lf 105015844126878)) (node (lf 108807751456828358694338600) (lf 140754333843470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 666610816484802574) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 6493974567954688507918) (lf 1335429)) (node (lf 1318945) (lf 1144039658604183652) (lf 1153049060572987452) (lf 1318945)) (node (lf 15369543875) (lf 15301640246) (lf 15369543875) (lf 15369543875)) (node (lf 893027) (lf 1022407285433204758) (lf 893027) (lf 893027))) (node (node (lf 5033385995) (lf 3391845) (lf 7231979442191768993812) (lf 5033385995)) (node (lf 15637815465) (lf 1144027563506122780) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 8855464078357723643962) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 846767996055027750) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 10604306462) (lf 720660609083113498) (lf 10403094675)) (node (lf 105015105904783) (lf 8043708244528061857822) (lf 105015105904783) (lf 105015105904783)) (node (lf 2040025) (lf 9150611993433217990732) (lf 2040025) (lf 2040025)) (node (lf 13872496543863466164280) (lf 1044959920871243838) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 837756402512576650) (lf 1089622) (lf 7010510435711887654948) (lf 837756402512576650)) (node (lf 34638710399003) (lf 9372026947921477763116) (lf 34638710399003) (lf 34638710399003)) (node (lf 843875) (lf 9372081032898448162936) (lf 843875) (lf 843875)) (node (lf 1157564759124410608) (lf 7010483400919983849484) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 565253) (lf 3440955) (lf 1153018271159943182) (lf 565253)) (node (lf 1351717) (lf 1026907583170199580) (lf 140752253075548) (lf 1351717)) (node (lf 1035941177349128326) (lf 131948912230454) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056431) (lf 1022408385213284378) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 8559982887014198624278) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 1117019159478976540) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974479) (lf 13825130574) (lf 1974479) (lf 1974479)) (node (lf 141303419314353) (lf 1022418282294476848) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47832447049751) (lf 11543830572) (lf 1153025968546758682) (lf 47832447049751)) (node (lf 132503030849705) (lf 8855419026968287068190) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510733439131) (lf 1144027563506188366) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531562716496056) (lf 1044959922884509788) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 16912539772) (lf 1153030367398641702) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 11677646894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1062977070778040516) (lf 1022425976460066828) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326217) (lf 8117360102938608271372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139269) (lf 3260743) (lf 5682272796012252938260) (lf 139269)) (node (lf 88858040197222780681601030) (lf 442396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1908937) (lf 12482953274) (lf 1908937) (lf 1908937)) (node (lf 7315693613) (lf 1022407286104293408) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938927759) (lf 3187075) (lf 8117360108436166410262) (lf 96217938927759)) (node (lf 103915728511117) (lf 9150368773764572102686) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 131956025983066) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1022435875017654328) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 95666572017710) (lf 8117315077937450762272) (lf 5972893717)) (node (lf 12416606373) (lf 783720898934194220) (lf 12416606373) (lf 12416606373)) (node (lf 14832853197) (lf 9372081009808703979598) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 5682263784414951669772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18144022421519) (lf 113258623844430) (lf 1153029268558086192) (lf 18144022421519)) (node (lf 69823216705591) (lf 9371864819434403758126) (lf 69823216705591) (lf 69823216705591)) (node (lf 8781695141208057757862) (lf 1022418280012775438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 8117540246923703418892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3227993) (lf 8117288049742616723476) (lf 1187973)) (node (lf 3825541159) (lf 16107044892) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 8412643141396086767674) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 140752723378208) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 102263507337244) (lf 1153029266813255702) (lf 3288604689)) (node (lf 61026184060967) (lf 113260301500446) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587207) (lf 138555109113976) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1130524465366270012) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 126452763508790) (lf 8560136014899087638560) (lf 32437673631771)) (node (lf 34638441930775) (lf 125355869110316) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364353055) (lf 8855473103149164445786) (lf 69825364353055) (lf 69825364353055)) (node (lf 140204310388927) (lf 7010438364923710062604) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572614550798358) (lf 139646903238742) (lf 990893079400251448) (lf 86441664369572614550798358)) (node (lf 139650795946142) (lf 9371927869829187059758) (lf 139650795946142) (lf 139650795946142)) (node (lf 136905372803303) (lf 1022407285298987028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277089) (lf 6789077437138304417806) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7969669057857863204878) (lf 548869)) (node (lf 105014166282391) (lf 1080983766396960858) (lf 1153029269363392572) (lf 105014166282391)) (node (lf 13624729795) (lf 9298276001523035996206) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 1022420479438716948) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1384593) (lf 3391835) (lf 6936723450620822208532) (lf 1384593)) (node (lf 3825606697) (lf 112155958018076) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 981886979388653626) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 846766896543399972) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 112159246352412) (lf 990874387702579222) (lf 10805715085)) (node (lf 91277957943850287122169894) (lf 131951999451166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232641470535) (lf 9371873843126332932172) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 1130531062436134972) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 12483338298) (lf 8560145022098342395936) (lf 85232590831888008332066826)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836769) (lf 9372081016405773746266) (lf 14832836769) (lf 14832836769)) (node (lf 1148555360443678910) (lf 6493947545257412608012) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1204363) (lf 3309873) (lf 7969714093854136991758) (lf 1204363)) (node (lf 1297054836638023696) (lf 1135033558995271782) (lf 1153030369411907652) (lf 1297054836638023696)) (node (lf 1630279) (lf 17046683702) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 1130507970141470742) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3424615) (lf 8560280123490093989908) (lf 10403045515)) (node (lf 3959808043) (lf 138546787303452) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339913230) (lf 9372062984415078187066) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 1022424878693253158) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 981871589111578654) (lf 7010555466210603302938) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 9298086841542593069086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52233044189267) (lf 9371981929517390020684) (lf 52233044189267) (lf 52233044189267)) (node (lf 141303956299961) (lf 1022438074980466758) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043618172539877081226) (lf 15436128358) (lf 6789194543922755797030) (lf 8043618172539877081226)) (node (lf 94905178115550791936065562) (lf 95663283421230) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779)) (node (lf 3326211) (lf 1153009474932572172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3277117) (lf 8117423154432903200782) (lf 1105927)) (node (lf 11342749859) (lf 94561624227868) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 1035947767908483126) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1130506870898262042) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 3482023) (lf 7010483406417541988374) (lf 918813498284261508)) (node (lf 90673421238059478307651620) (lf 1135043453861691420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974477) (lf 138552290541646) (lf 1974477) (lf 1974477)) (node (lf 958563) (lf 1022438073504071728) (lf 958563) (lf 958563))) (node (node (lf 711652314142883974) (lf 1035922481221517356) (lf 972862188216320026) (lf 711652314142883974)) (node (lf 1080961229026328744) (lf 9150611968144450551838) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1126020867820175514) (lf 9298140911126400680014) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007707) (lf 140753059471464) (lf 1007707) (lf 1007707))) (node (node (lf 51131384602653) (lf 112159112216652) (lf 8117396151526836600880) (lf 51131384602653)) (node (lf 68723570860061) (lf 136351119769646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 124803965763596) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 7010609501709550452748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3457357) (lf 1153003977911222292) (lf 335889)) (node (lf 127004935774371) (lf 12482723868) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107553867) (lf 136351925076026) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 1022420480244023328) (lf 16980517101) (lf 16980517101))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 828744801116946454) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 86867190399006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832787605) (lf 131956697071716) (lf 14832787605) (lf 14832787605)) (node (lf 2056371) (lf 140752723574840) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 1080959577006932014) (lf 8117360113933724549152) (lf 10805780631)) (node (lf 12685090965) (lf 11543167020) (lf 12685090965) (lf 12685090965)) (node (lf 2072797) (lf 1144034160575987798) (lf 2072797) (lf 2072797)) (node (lf 1139548160517701820) (lf 7010429357724455305228) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52231030448159) (lf 1135020364855738446) (lf 1153040263674527792) (lf 52231030448159)) (node (lf 69823216672815) (lf 9298086850338686091310) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498665) (lf 1022435872199081998) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326231) (lf 140746884366348) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 1153003977508569102) (lf 286731)) (node (lf 105014032031887) (lf 1035953267547095140) (lf 1153030368875036732) (lf 105014032031887)) (node (lf 1613893) (lf 1080966172666970166) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 1130524462681915412) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1646761) (lf 3539291) (lf 8560081965106489327636) (lf 1646761)) (node (lf 11879653543) (lf 1135019264605519900) (lf 11879653543) (lf 11879653543)) (node (lf 14832738501) (lf 1144016568389910586) (lf 14832738501) (lf 14832738501)) (node (lf 7449731119) (lf 1022438072698765348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1319057) (lf 125351036682247) (lf 1153049058022850582) (lf 1319057)) (node (lf 97318524510351) (lf 918821191174160414) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038389123694614) (lf 1135019264605601868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 1022425979815510078) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 102263507566650) (lf 972865486751203360) (lf 102815008776339)) (node (lf 1405154423445192728) (lf 9150512896649229615148) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2105561) (lf 9372026978707803340900) (lf 2105561) (lf 2105561)) (node (lf 141304358969585) (lf 8117261023746805940236) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597587) (lf 3178809) (lf 1153009475066789902) (lf 1597587)) (node (lf 88521290481808) (lf 1135043454465704056) (lf 1153042464174211142) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 1144026463994478646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1130524462816133142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 3228009) (lf 5903651740395191353366) (lf 13624369291)) (node (lf 11611234443) (lf 1135026961187029020) (lf 11611234443) (lf 11611234443)) (node (lf 16040714439) (lf 119860458373196) (lf 16040714439) (lf 16040714439)) (node (lf 17248952559) (lf 1130524463889874982) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 1134993976576671774) (lf 8117414153830718210074) (lf 1220629)) (node (lf 1450033) (lf 1035914782559617054) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 9372062994310682837068) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956185305) (lf 140754334302278) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129505521691) (lf 16107044871) (lf 8560118003799113007142) (lf 51129505521691)) (node (lf 103916399648923) (lf 102266258800686) (lf 103916399648923) (lf 103916399648923)) (node (lf 64328208785445) (lf 1022407284762116108) (lf 64328208785445) (lf 64328208785445)) (node (lf 3547567) (lf 6494001588452941152268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3195205) (lf 1153030365788028942) (lf 581639)) (node (lf 11611218085) (lf 1035922479140667420) (lf 11611218085) (lf 11611218085)) (node (lf 1646791) (lf 1035953265466703926) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 1022435873004388378) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3424627) (lf 720658410059857942) (lf 1171471)) (node (lf 103915728511147) (lf 95668115193886) (lf 103915728511147) (lf 103915728511147)) (node (lf 1974417) (lf 15435874390) (lf 1974417) (lf 1974417)) (node (lf 974931) (lf 140749300326448) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 95666571755566) (lf 1044919782925385754) (lf 1253401)) (node (lf 1080961228892078224) (lf 9298239963929923944478) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725718605901) (lf 8855473096552094679118) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056411) (lf 5903597691702104670220) (lf 2056411) (lf 2056411))) (node (node (lf 51131384569869) (lf 1026932874287022156) (lf 8117414165925346115632) (lf 51131384569869)) (node (lf 16980091067) (lf 918829987267182638) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 1022398488803180558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293455) (lf 1153024868095590412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3490127) (lf 693635712783958036) (lf 598057)) (node (lf 8486285992611741450374) (lf 1135009369000722460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 918836584336949306) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1022425977802244128) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 3359103) (lf 7969840199041750106134) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 7600896314765679738910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564237461) (lf 131956831289446) (lf 14564237461) (lf 14564237461)) (node (lf 1126035161941164210) (lf 882808887701962812) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416393365) (lf 1105974) (lf 7969822190140798730272) (lf 12416393365)) (node (lf 103366442500244) (lf 7600896322462261133356) (lf 103366442500244) (lf 103366442500244)) (node (lf 52232909938719) (lf 1144046255204073558) (lf 52232909938719) (lf 52232909938719)) (node (lf 14093884496544902529118) (lf 8117234002149041668108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 34636696870927) (lf 125353251864662) (lf 140749300285488) (lf 34636696870927)) (node (lf 140200551866543) (lf 1116988373153267758) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227529) (lf 140747018625038) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277083) (lf 5903624714399380570126) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 8117261024846317568014) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 1117018060839911524) (lf 8560280145480326545468) (lf 855771900802187406)) (node (lf 11953940559313576148996) (lf 13825065014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579047833768) (lf 1022401787874983958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812045835) (lf 3342687) (lf 846758100114833428) (lf 1812045835)) (node (lf 12416524453) (lf 1026933971449659420) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 9298140900131284402234) (lf 14832738445) (lf 14832738445)) (node (lf 16175194287) (lf 140754334023716) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 131948911755271) (lf 7010483408616565243930) (lf 1812111379)) (node (lf 105015240155279) (lf 9298077834343338311710) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900403601495359512) (lf 9371927886321861476428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528305946681) (lf 104460249186366) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120409073901723) (lf 1116994971095728186) (lf 1044923081460269088) (lf 120409073901723)) (node (lf 16711622809) (lf 8855419034664868462636) (lf 16711622809) (lf 16711622809)) (node (lf 140752254075040) (lf 9372026979807314968678) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249050873) (lf 6493974566855176880140) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 106501) (lf 3309881) (lf 8117360104038119899150) (lf 106501)) (node (lf 11476983971) (lf 927828389891653660) (lf 1153042465382170712) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1144027563506122806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 1022405086678351898) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 7305604289999667413014) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1117018059967332380) (lf 12550758563) (lf 12550758563)) (node (lf 1695949) (lf 136353133035596) (lf 1695949) (lf 1695949)) (node (lf 17248952557) (lf 140752723427366) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220755) (lf 94566925910060) (lf 7969849208440028119066) (lf 1220755)) (node (lf 97318524526761) (lf 1144001175227121694) (lf 97318524526761) (lf 97318524526761)) (node (lf 104576584825608357357895706) (lf 1080977167783477326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186392) (lf 140754334449752) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025421) (lf 16643981319) (lf 7231979452087373643814) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 9371783754641110941742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 846753702403866636) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 6936768482219049484300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3342661) (lf 1044913185855619086) (lf 1630343)) (node (lf 8412490009117514285188) (lf 1026916379263352860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 1144052852273938486) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 137999044821018) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370651179753903570950) (lf 3408249) (lf 1153012774138593302) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 8043564129339985739806) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794259) (lf 17046683734) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 1022421581366280248) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 8117306070738196004896) (lf 5972893719)) (node (lf 1466515) (lf 783720896786710572) (lf 1466515) (lf 1466515)) (node (lf 1567303803656044572) (lf 9372026966613175435342) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 14020088513050675347516) (lf 639588119208902668) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022454287) (lf 1117004866834595916) (lf 855780692532379696) (lf 18144022454287)) (node (lf 1564735) (lf 8855355985369596788782) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1022407284896333838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 1153025967607234572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3490135) (lf 6936696429023057936404) (lf 1253511)) (node (lf 1384489) (lf 14630469660) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 9371864826031473524794) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 124805307940896) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 3473791) (lf 855766398881218582) (lf 3288473615)) (node (lf 26941189349391) (lf 9150422816960100646942) (lf 26941189349391) (lf 26941189349391)) (node (lf 118761350267028) (lf 136355548954736) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023543) (lf 1022435875286089788) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 119855693643830) (lf 7010609512704666730528) (lf 14564139161)) (node (lf 31339772796967) (lf 113261241024556) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364418639) (lf 8486529214475047567450) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 6124994649384040972300) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882882575) (lf 136348368306262) (lf 8117459206319666413624) (lf 52228882882575)) (node (lf 139650796044462) (lf 8855419035764380090414) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751488355205353373736) (lf 1022399588717477908) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178785) (lf 5682272792713718054926) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 6789122473134578204686) (lf 1597573)) (node (lf 10625473221738958618640) (lf 1144039658738401380) (lf 1153030369009254462) (lf 10625473221738958618640)) (node (lf 13758963909) (lf 15435874358) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 1022408384944848918) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3424613) (lf 8117423157731438084116) (lf 9597722763)) (node (lf 15637881001) (lf 119852807929884) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 9371972912422530613306) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 1022420480646676518) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 918821194462494750) (lf 8560009910810986151962) (lf 12013707411)) (node (lf 105015105872015) (lf 8412643126002923978782) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777817) (lf 9298185946023162839116) (lf 1777817) (lf 1777817)) (node (lf 13872496543863466033208) (lf 1022425980218163268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 981871590588432522) (lf 14630821978) (lf 7010555471708161441828) (lf 981871590588432522)) (node (lf 34638576115739) (lf 9298276000423524368428) (lf 34638576115739) (lf 34638576115739)) (node (lf 811075) (lf 124805710831654) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3473723) (lf 828740403070435342) (lf 1155205)) (node (lf 10773096719422698307588) (lf 1035914782559158300) (lf 1153049062720471132) (lf 10773096719422698307588)) (node (lf 1646665) (lf 136347495612470) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1022413882771505178) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136398098436) (lf 3375473) (lf 1153006177068728342) (lf 81000834017453136398098436)) (node (lf 33538393350187) (lf 1135033558256893980) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695889) (lf 119860592590926) (lf 1695889) (lf 1695889)) (node (lf 16175145137) (lf 846773493613166640) (lf 16175145137) (lf 16175145137))) (node (node (lf 84022336846697872777953286) (lf 918828890909671468) (lf 882790195668746266) (lf 84022336846697872777953286)) (node (lf 132503030849681) (lf 9150566932148176764958) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510733373595) (lf 8412697195586731589710) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058409375531192) (lf 140752723869788) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537319477269) (lf 17046741118) (lf 1153042462026727462) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070778040484) (lf 1022435872064864268) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178765) (lf 792710506539778060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204805) (lf 3293511) (lf 5903633724897170210836) (lf 204805)) (node (lf 88859811084653856798556166) (lf 5771804700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 119859250413626) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1022408385615937568) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938911371) (lf 3219847) (lf 792716004097916950) (lf 96217938911371)) (node (lf 130304812916909) (lf 9297942726354516951070) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1022438074040942648) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 981880385204600878) (lf 1153012774809681952) (lf 3825475609)) (node (lf 12416606357) (lf 8043564137036567134252) (lf 12416606357) (lf 12416606357)) (node (lf 16980353243) (lf 1026940568519524438) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 5903624713299868942348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636831121431) (lf 113258758062158) (lf 8117459201921619902512) (lf 34636831121431)) (node (lf 34638576082975) (lf 927837186521940014) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870067985174806694) (lf 846754801915494414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 1153040261258608652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3277145) (lf 720657310548230164) (lf 1253509)) (node (lf 7046766631) (lf 16643981340) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 8855364999165921312826) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 140754333990944) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 229381) (lf 8117459187627968741398) (lf 9731956877)) (node (lf 34637904994319) (lf 10603905054) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106587159) (lf 139654620758136) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 103360737558588) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 131950321729590) (lf 1153024869437767712) (lf 50029859676187)) (node (lf 31339772698647) (lf 126455380754476) (lf 31339772698647) (lf 31339772698647)) (node (lf 12913288357382577569822) (lf 9150621008329054142554) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 1153061709118619886) (lf 8117243009348296425484) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88521357615255) (lf 139647037456470) (lf 1153042463234687032) (lf 88521357615255)) (node (lf 4765294659) (lf 8855473078959908634670) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404841) (lf 1022408384810631188) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293473) (lf 6936651389728249266190) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 8117243010447808053262) (lf 90119)) (node (lf 105014166282383) (lf 1117012563281772634) (lf 7969885255928744820796) (lf 105014166282383)) (node (lf 14161600707) (lf 9372080992216517935150) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899561) (lf 1022421578950361108) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1646737) (lf 3440987) (lf 6789194534027151147028) (lf 1646737)) (node (lf 7046832169) (lf 981896874993221660) (lf 7046832169) (lf 7046832169)) (node (lf 13758980293) (lf 1026922976333447226) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 1022421580024102948) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 113258757996572) (lf 1153042460952985622) (lf 11879456909)) (node (lf 91277957943849737030778894) (lf 136350046027806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 981896874993303628) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 140750105632828) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251090) (lf 12483354682) (lf 1153025968949411872) (lf 85232590957989897477251090)) (node (lf 93696104730988573316399126) (lf 8855355984270085161004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2105565) (lf 9150621013826612281444) (lf 2105565) (lf 2105565)) (node (lf 141304359002361) (lf 6789095450437302304780) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8117288046444081840142) (lf 1335435)) (node (lf 1297054836503805968) (lf 1144040758250029158) (lf 140750642462788) (lf 1297054836503805968)) (node (lf 56630687948871) (lf 927853678659469366) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 1022425977131155478) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 3457383) (lf 1153042460818767892) (lf 11476787339)) (node (lf 11745468587) (lf 139646433148956) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 9372080998813587701818) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992432) (lf 1022425978204897318) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 1026907583170199557) (lf 8117360110635189665818) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 9371873817837565493278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52233044189211) (lf 9298239989218691383372) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456473) (lf 124807858077766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236565) (lf 15436144742) (lf 8117360117232259432486) (lf 18143888236565)) (node (lf 94905178124557991190806554) (lf 981880382318624814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 1022399588180606988) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 7010501415318493364236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3350935) (lf 855762000834707470) (lf 122887)) (node (lf 11611185315) (lf 837764092583575580) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 1080983764853276726) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 1022421579353014298) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 7231844335302459260950) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 94568603549726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679505) (lf 139651802185806) (lf 1679505) (lf 1679505)) (node (lf 958547) (lf 1130524464560963632) (lf 958547) (lf 958547))) (node (node (lf 83573018345606) (lf 1080958477495304236) (lf 990876586725834778) (lf 83573018345606)) (node (lf 8855234388183685070992) (lf 8855473070163815612446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9224362949183415074970) (lf 9371927887421373104206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 140754334580840) (lf 1007675) (lf 1007675))) (node (node (lf 33537050976269) (lf 112159246434380) (lf 828759094768107568) (lf 33537050976269)) (node (lf 68723570745373) (lf 138550143057966) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273252903) (lf 1044959917515800588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211535) (lf 8117414146134136815628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3359055) (lf 5903651739295679725588) (lf 598033)) (node (lf 127005338443943) (lf 102260353220636) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 138550948364346) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 1130506871300915232) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 8560117995003019984918) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 981871586225602590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14161584277) (lf 136354743648356) (lf 14161584277) (lf 14161584277)) (node (lf 1859795) (lf 140754334187576) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1144009971924451374) (lf 792721501656055840) (lf 12416393367)) (node (lf 12416491669) (lf 1135001672419295276) (lf 12416491669) (lf 12416491669)) (node (lf 16980353229) (lf 1080990361923141718) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 7231790286609372577804) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 1144027563976278094) (lf 990888681353740336) (lf 17044242358287)) (node (lf 69823216672799) (lf 9371873826633658515502) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642343) (lf 1022438071222370318) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162395) (lf 1153049057351761932) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 5903651735997144842254) (lf 548875)) (node (lf 105014031999119) (lf 1035953267681312868) (lf 972880879913992252) (lf 105014031999119)) (node (lf 55530505183301) (lf 1116994970222805046) (lf 55530505183301) (lf 55530505183301)) (node (lf 9150666052579048063144) (lf 124804502634516) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767374980) (lf 3342685) (lf 1153018271562596372) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 1144026463994478620) (lf 12416524455) (lf 12416524455)) (node (lf 15906480325) (lf 8412697184591615311930) (lf 15906480325) (lf 15906480325)) (node (lf 16175194343) (lf 124805576376356) (lf 16175194343) (lf 16175194343))) (node (node (lf 1450129) (lf 125353386082332) (lf 6493974574551758274586) (lf 1450129)) (node (lf 105015240155303) (lf 8043699237328807100446) (lf 105015240155303) (lf 105015240155303)) (node (lf 1777753) (lf 8486484170782192386124) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1022435875420307518) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 102263641784378) (lf 990879885260718112) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 9298086849239174463532) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777825) (lf 9298276031209849946212) (lf 1777825) (lf 1777825)) (node (lf 17249067257) (lf 693631314737446924) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597603) (lf 3211577) (lf 7305658328797149446158) (lf 1597603)) (node (lf 1335331) (lf 837756396002066460) (lf 140750776680518) (lf 1335331)) (node (lf 127007486189767) (lf 113255469662262) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 124804636852246) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 6936669408524805292054) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1144034160575987740) (lf 11745452195) (lf 11745452195)) (node (lf 13893165199) (lf 125358016593996) (lf 13893165199) (lf 13893165199)) (node (lf 16175194289) (lf 124805710594086) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182728842672787832836) (lf 1144001175697211422) (lf 846761398649716762) (lf 10182728842672787832836)) (node (lf 62125695688749) (lf 1080950779504410654) (lf 62125695688749) (lf 62125695688749)) (node (lf 50033349713947) (lf 981897974504931406) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185273) (lf 1022438076188426328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 16107233392) (lf 1153022670817132582) (lf 15944730714125)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 1022408384273760268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 6936723446222775697420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3227973) (lf 972855591146553358) (lf 1171591)) (node (lf 125905692598437) (lf 1080958476085461020) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 1144046255204073526) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1022438072027676698) (lf 7584194661) (lf 7584194661))) (node (node (lf 43432789811215) (lf 3473779) (lf 8560009908611962896406) (lf 43432789811215)) (node (lf 97318390292621) (lf 7527055295275178770462) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080977173958426768) (lf 16107044950) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974899) (lf 140754334122032) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 837765197128482862) (lf 140747823890458) (lf 1677910037)) (node (lf 3959873587) (lf 9372026940224896368670) (lf 3959873587) (lf 3959873587)) (node (lf 51133398229021) (lf 9298194954321929224270) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056379) (lf 6124958620587021942796) (lf 2056379) (lf 2056379))) (node (node (lf 85837127663781805736280084) (lf 1035940073541779532) (lf 846773493277622320) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 8043699246124900122670) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777095) (lf 1022399588314824718) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 7231979437793722482700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3359063) (lf 1153006176934510612) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 13690830876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 8043699252721969889338) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 1022435873407041568) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 3383707) (lf 846759199626461206) (lf 1187857)) (node (lf 8707709976289488437388) (lf 837756397881344030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832672917) (lf 136354877866086) (lf 14832672917) (lf 14832672917)) (node (lf 8389599349) (lf 891816086956720188) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877013) (lf 112159112134710) (lf 8117396142730743578656) (lf 14563877013)) (node (lf 101167016476820) (lf 837764094462738476) (lf 101167016476820) (lf 101167016476820)) (node (lf 69825364451407) (lf 1135043453861691478) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 666609716973174796) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52228882915343) (lf 126452897726550) (lf 1153049059767681072) (lf 52228882915343)) (node (lf 140200551866527) (lf 1135002771931185198) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 140752723230734) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 6493920524759159963662) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 693632414249074702) (lf 1138821)) (node (lf 855771900802154638) (lf 1135032459349426276) (lf 1153042463503122492) (lf 855771900802154638)) (node (lf 13758931139) (lf 704566) (lf 13758931139) (lf 13758931139)) (node (lf 9150666052578913616040) (lf 1130488178931875862) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812062219) (lf 3514795) (lf 8560136008302017871892) (lf 1812062219)) (node (lf 15637749925) (lf 1035941170838618140) (lf 15637749925) (lf 15637749925)) (node (lf 15906480269) (lf 9371927876426256826426) (lf 15906480269) (lf 15906480269)) (node (lf 17114718439) (lf 1022413883576811558) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 136348368306204) (lf 7231844337501482516506) (lf 1812127763)) (node (lf 131404458762415) (lf 9371864810638310735902) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248486395928) (lf 8486529206778466173004) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 66527500640313) (lf 124807321206846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868947) (lf 13691297868) (lf 140748226543648) (lf 120409073868947)) (node (lf 136351858360472) (lf 9150566939844758159404) (lf 136351858360472) (lf 136351858360472)) (node (lf 1859683) (lf 9298276032309361573990) (lf 1859683) (lf 1859683)) (node (lf 17249050865) (lf 6789122472035066576908) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3359035) (lf 792711606051405838) (lf 172037)) (node (lf 12013854883) (lf 86867190202396) (lf 140751984640088) (lf 12013854883)) (node (lf 1035937878814244998) (lf 119852807929910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 1130491477735243802) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 8117261029244364079126) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 1135032458745249820) (lf 12550758539) (lf 12550758539)) (node (lf 16174932173) (lf 138552156323916) (lf 16174932173) (lf 16174932173)) (node (lf 16175177905) (lf 140748629434406) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253525) (lf 837764097616855084) (lf 8117423161029972967450) (lf 1253525)) (node (lf 97318524526737) (lf 8412697169198452523038) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584816600607743361050) (lf 1117005965339312206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153058410315186360) (lf 124809334472796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129237069837) (lf 16644104312) (lf 8117423167627042734118) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 112161863598126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 1022420478901846028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 7010555458514021908492) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3162439) (lf 140747018584078) (lf 139271)) (node (lf 1368103) (lf 1035923578652311580) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 112162668904506) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1044959918455324698) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 7010555464011580047382) (lf 81605370723237347941498886)) (node (lf 97318390243469) (lf 8486285987109820284958) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 125358956118106) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 1022424879901212728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 918829990555516974) (lf 1153011675298037792) (lf 2214797333)) (node (lf 12550824099) (lf 6862972516317008347180) (lf 12550824099) (lf 12550824099)) (node (lf 1567320846287716380) (lf 9298276019115222040654) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14020088513050675216444) (lf 1152999579327774732) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 34636831121435) (lf 1135019265209892940) (lf 8560145030894435418160) (lf 34636831121435)) (node (lf 34638576148527) (lf 9150503890549486485550) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 1022408384407977998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 8117459182130410602508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3178841) (lf 7010483405318030360596) (lf 1384583)) (node (lf 2751782949) (lf 15301640220) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 927843783591706682) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007367613317292) (lf 137999447474208) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214731789) (lf 3506559) (lf 8560145016600784257046) (lf 2214731789)) (node (lf 34637904994343) (lf 9297996769550045495326) (lf 34637904994343) (lf 34637904994343)) (node (lf 120960373522580) (lf 138554572243056) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523817079) (lf 990895278759051324) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 119855827861558) (lf 8117414157129253093408) (lf 7969822190145161576596)) (node (lf 31339772796951) (lf 11543429164) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641437727) (lf 8855464095949909688410) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304358953151) (lf 6493929530858903093260) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 52231030431767) (lf 138547391594582) (lf 1153030368606601272) (lf 52231030431767)) (node (lf 139650796044446) (lf 9150566940944269787182) (lf 139650796044446) (lf 139650796044446)) (node (lf 132506789404901) (lf 1022401787740766228) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211553) (lf 5903633721598635327502) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 6936696425724523053070) (lf 1138823)) (node (lf 10625473221738958618640) (lf 1080990363332509798) (lf 1153040264614051902) (lf 10625473221738958618640)) (node (lf 15369576645) (lf 16107044918) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 1022413882503069718) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3457381) (lf 8560145015501272629268) (lf 10403029131)) (node (lf 1400875) (lf 125351037157404) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 9298239979323086733370) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 1130506871703568422) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 927828393717252126) (lf 1153009475872096282) (lf 14161191059)) (node (lf 131404458745999) (lf 8486430102297896402974) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711884953) (lf 9371972922318135263308) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543862660726840) (lf 140752723673156) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 981886983952621714) (lf 14630838362) (lf 1153018272636338212) (lf 981886983952621714)) (node (lf 94905178124558541550665770) (lf 9372062976718496792620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 138001326563388) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 8117288045344570212364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1153022669206519822) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 1080950779503951900) (lf 140753058463838) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 138546787303478) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1022418280818081818) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3408241) (lf 6493974572352735019030) (lf 112711552835723)) (node (lf 26941055082509) (lf 1117024657037197340) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932113) (lf 126457662455886) (lf 16174932113) (lf 16174932113)) (node (lf 17248952497) (lf 1022421580829409328) (lf 17248952497) (lf 17248952497))) (node (node (lf 84023517438318590189256710) (lf 94566926172204) (lf 8117459189826991996954) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 9298140884738121613342) (lf 132503030833321) (lf 132503030833321)) (node (lf 120410684874907) (lf 8486484171881704013902) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 127558583386206) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521685) (lf 17046757502) (lf 140748629196838) (lf 51129505521685)) (node (lf 1548349) (lf 125356003328046) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 1022438071088152588) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195149) (lf 1153018271025725452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335877) (lf 3342663) (lf 6789077440436839301140) (lf 335877)) (node (lf 88859811120682653817520134) (lf 119852807667740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1022413883174158368) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124955787) (lf 3375485) (lf 8560081966206000955414) (lf 113810124955787)) (node (lf 130304007577741) (lf 10603642910) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352197) (lf 138553095848026) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 1130524465097834552) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 981880385338818606) (lf 6789194540624220913696) (lf 5972959257)) (node (lf 12685041813) (lf 8855220876281263800364) (lf 12685041813) (lf 12685041813)) (node (lf 14832853197) (lf 1080983764853276758) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606910172) (lf 6493920523659648335884) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52229017165847) (lf 981897977390645326) (lf 891809489551409200) (lf 52229017165847)) (node (lf 69823216705583) (lf 8486430111093989425198) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 1022420479036063758) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 990868890144440332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3293529) (lf 8560009907512451268628) (lf 1384581)) (node (lf 3288670245) (lf 16912449564) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285601153092) (lf 9150512904345811009594) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211023) (lf 1022408385884373028) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 1089564) (lf 891795195900248086) (lf 10805715087)) (node (lf 61027123601455) (lf 119857371365406) (lf 61027123601455) (lf 61027123601455)) (node (lf 52232775721031) (lf 139654889193596) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 124807186989116) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 136348368306230) (lf 7231979448788838760480) (lf 50031738724379)) (node (lf 34638307680279) (lf 131952938975276) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357382309134366) (lf 9371981937213971415130) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445881521099734106302) (lf 675616916227932172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615247) (lf 1026940570734198874) (lf 140749837156408) (lf 88521357615247)) (node (lf 13356277955) (lf 9150620984139798331438) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 1022413882368851988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 7010438366023221690382) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c2de53b186721a5419353af87464e9c29c53ad880e10ca9d5c74d0d3a11c43c286dd0a814ea620383ff09e14cfe3a5869f267d4e9e420884911194e963a5870f0d2e1dfa9d1c74707b64d521c3c709070d4e863a685610ebd4ba63a492e890e32364438524189aa4902436c89710d94e7e91385ab2345494e33e856b0e02494a9cec17505324e6e087808ea5331d1c0bf854f25314e664248840a72f20a49cac8c5114d4bbe3a383db25dd4e4e3a3834f07b20e7a9c8c8ed106e1dbe3a1876f0d9e0e7a9c7d28111bd4e36196832290cf23bc43352f58b364bd29c5c2c31f6d4e2637f86830ed94e1e08080e6870f04ec1c35385884e172298bd353262d4cae22b808ea49311ac26a855f0a8d491e3a79247077649241ab835926554e0e3fa87e791b61f9a9c0c7fb26ff4b7403752478e9e192415a82b7248d20c64688830a6fb23c43b6537b852e18529bcc87f106b224c41a537789a6142a9bac74f07da1e0a3d7c7af10254dce33e935ea6e34bc43b6536f8cfa1db29b6c8b70c594dae348877ca64f1d3c375835706b24c9c2a448e189b600c23d3c7a711c14bc62a8874511da23c43d787a711be2214978861d0eb14c163a284630cba4c129b4c7af11be1d529b3c2b10c954d963a782b107da1a7c3c286df07794d7e3a2935326be4c5a9a5d34b10e14d8e37584f2a6c31d3c15883ed0d3e0ed436f8784a6bf220c3b687af0d86237c3a9535d91de220a98bc7450a6a14cc3119316a4f71d3c0cc847724f64d6a3b9c7430ee54d6e3a782b703320eea9acc6890ee54d5e3488782a6ab1c0c3b853538e8223b447887af0f4e237c4429352906701bc4198390a6a714d4299861d0d8e1d4a9a8c12102954d3e26b84d900610d263a783ef0f090d161a4808506894d3634587430e060f943b7534b91b223ca9a4c47308de00c29a3c821268b1d0c37f86830edd4d0e2cd85cca683119c983533f87da1dfa99ec291051616f299dc5a30b4e09b2929d2530ed922c63d788b10c5922ce31683051166238c40e53398eb64cde31688df11de22c23d5c7ab11154cd62a89330a66719742a693318ade1d0c997875311be1ebc44188ed24e14cbe2b784650d121d0c36186c70eda49f4298532d91c62212995c477264d4ca60568197264f11d4018532588da11a4018527da4fa2212991c02d03394c860568409025200c298fc3cf0ce60b9a98ec30f06954c6e2f085caa6334be447953178d9a1db298ac5a50b4e00c2989c7010aea1db2432c8c510c94c46230930f8166120a986c6a72617238447188bea613492c45e53078cea4b3a982c8f10f4e221447687af11be15343a986c70a614c0e33e93018e861dba97fc5a10cd616f297ec0e305620fac19352fb85620c9a410d2e311d91ea62cd8839107a1e9c3d4881d114622dc18385cd093a18b23d6c7ad10414be646c88a4a5ef0a841978304a4a3494431652f5884e1732979c62d1112231445b5277a4ee1dd2978c7450aa214c43638756a5df0d3c1cf52ed8c3e18ac35482f509454bae152834f074d1db63a1876ca5d315943af52e78a622186241888311de2182972c88325c723bc46f52e1918a207a0a2c0ed01d600940418144a5bf014c135869b254920ce41992dd91761eda96dc3ff0869030e01e82db01854b663e8818991ba1fda0c3c1890016061a08fc0f70439047608f811d0dd94b5e1a883b4a5ab00fc0b6808ea587175422892c2a5a708cc12a52d18b42169421152cf8e9e0aac32552cd8d32119c32552c380a64b0a965c053051e023a964c3f30d3e0fda963c2a70cea4b16235864aa58709bc0178436a58305c411652bf80aa114404752bd85b60d3295dc12909aa067295cc74f07ed4ade2d1874b0e1e1bb295ad2ad018a19d417352b38756066a958c10504594abe22d872f0d721852956c03d01854aae31685cb1166238c45152a991ba2002951c05325454a9614592a4a54f0034000823d0cb60902952c053046609ba951c26f0036023a950c053051a09c242bc8db10ad4a7e260808ea53b1d0494d85350742220c36487af11be1d6a94dc741106e20fc3d787ab11be222c29985350d8e18743ad5299874a1b5429b52978e9219ac3b052958e861c0c1f38774a527116c0475291a5221d6c46f87af106e23241cf86290dad4a4630d861f0dae0e7c947c8cd11b220ea946c5592517146c2ca528989aa1564933c74d24cd4a1e3a183e124de497c3ba52858d4212ca941c18f032600c2940c8ef106d49fe3a1834f0e060e9c92f876ea4fb1e9c478527b8dd61522922d2450a910b2633082c8a4f31d0c1ef868b054a1dcc93bd25f074549d61a88370a4e716842dd52718e861a24232876d0d9a14c2937c74307c205ec1e082a3074549b622a8734a4d706041d35269827607ea20cc4190061499e2388540a4cb094c931c5a10842170a930c74324c1496e3a1925b0f5e237c92c88390f4e23c4930c7710ee61b0c30c8754a4b30e843649258a4bf23c492ec8e31071496e3a1883711da0e843678770859302cc16452598746187c3aa525788ae185292ac743110622143d787a711be23c43a986190ed9494e31688f124a3238c459524f8dde19743aa524d869e0e92925c8ef11d949262a386eb0775491e2a3924589b613740185243880a10ea920c5610a81183e041808906991836306808d0c1d) (ReplayFast.packedGroup 6 0x220e34588378e82426a2e6c03f008617323d7c7af106d1d5637986570e531d043aa430f8b463cd2038c9b90e82010c796824300e24f0c4d089390cae1bcc4b5830f130a0a8c1e18729107226f49a392ee90731c2c9da4729869e4f0c49c83c30546010c79689a10de6195c3a083d526d10c3e4b580431e5a268437986570d2a1d04158883906a24f444de83bf11fe4b8c3ad88df11de220c476830f077a05e439483e7123206544ce909f13351ca61588351077a23fc020803f06de01f403d807f0102381c453870d0e524a8c8a98fcf1f4d229e32581790dda229c29f899c9c0f01f403d807f0102168c70392a322a50c3e41c89bd07d624649c892950d0626942d1870d061d466e9e39068914f192c376845f09a214da41cc70b267d205e4628816861f1a542fd85d9061e4f2a2e6c51b09f101c64dc874100863cb401f80410b9a168c3748071134225444c289a51072195c379837106de25ac1df838907ae0d3c12c87070eb60e0c41388e490731b9c40fc03f0086152c27b407180e201fc2e6933b0b4601ec01e804112a226949e883cb12d60d0c49c82591d2e36bc15f8e7e8b9b26e40218f2d007e01c400d804100fe090c9e787670b9a26844a889850b321a2c15283df04d625ac1fa8f350e060d3c4d28259236a466c2d585cb1146229c47188c5107220a49778383077e0e241b945cda79e1d040218f2d00f601c400d807f134225442cc86570de61a2c9e8826b12d60efc1e58f350e060f941a1893911fe269415092e304b21d6c47388df118a23bc40f88a711da0c1c2e685cb0eea127c2ef89990d261b029e8c03f008249d23abc7410ead4f3e4de870b26d53cd62fd870d1e690b36166864aa79b42047d281af223d4f2e2fd93c98d1e1b027d3c03f007a01047d353918af2266a971c55322ff13144cb509f89a615ac299509b8eaa4b8c9c8486b918a21aa7e9c56b0ed93f3e01f803d1f9e16ac84f8fd3037646127e7c03f007a010c84d917f03763f3a9e3d3c51f3206bc88953c5834e06ec7c45369873e4d1e9b488369cd31d049a387549c0f00fc01e8e071b7206ec734515380f600fc02082b106a20cac1b783bd03fe4b02841c747054a0f5c1cf4fa7a106454c0dd8fa6a78700f40208339054e0ba29e0d2e11079233646c84d111994a3e94786d6903723bc40d53bf84ee3ac295cd2b900dd4ef6186831507794ee603792b901794ed6348877e9e6b1a3c2ec4f2d8b423cb2452c8a511b221a2796c6030b75090e121803f00861b8c75c489f918a227a75cc51b09e90fe63a5874f062a0fe274acaeb1cfb0f9c6044e338d0617223dac8d10f6a01ba4adc6f30cae16641b7836d04760efc2d887551197227446c88e4916f059c04747db90ee1cfe46d87da8db34e54444452b82e222da28fc8e311961b5a121c2431cfa14ac30585df277a1af428f84cd12b61b6439c86f30cae166439f86e325aa13d4279840d0a9616bc44e88d911ca1d4a6f9c21f1d2a1f7a4adcf351d9e191c31d8051009e014c02a8e331be63ae41928f2d05f2140c4ad52dd90f21f4646e87d0a57325b43d94ee78ff2089a28fc4cd0e661af4305851e929b141c24f89dc8a3f147c047863b009e191c029832500a23b9c7678e331be63ae41be82f912993d1e089813e9cfb1b6473e8e129e871d2c95c47bf82d2050a0c4c1890f7d3c8621b84b28a431484782c4cd011d209e46c88269cfb14ac30593bd1cfa0e547824e7d897e39f2782c9bb011d3bc646c88cd919a1b5a43dc8d110f53a8e3fa87c591b61f1274fc87b1d2b23443fc4e7d9e861d343a58d451b0a356c2b48d729a8b35149da8d629a8b15ac2ba8d448dcb1b9463349a7a72a20f24b6c8dd0f7d22de085808e8dcb0f6c611452b84864ef437086d90c761b0439b8e7d0532043c29588b7011e4b2c02a85d90dca2892295c52b116f01040218f471d2a16ac790452b8de6195c08786d90e6e39f42cc852a8dcb3d1c75c85c71e5914ae31d86e10db24b2c2ec8299011e1d343a5873f0e9e26fc4c3899f134e1a0c37f86e506724ee449d83d505460f0c4b6834f25de20f441d8841118a236442488b7119a23e431686d70a561dd2372c74b137e1d3c4c3895307be0fd44b682591d45090e9de86e10db218ec3a782430dca4b7430186c10b761cdc2de8299021e010c04792cb00aa17644dd8987134e3a7c1e1825312753a7e7828e9f0b8e3bc29dec6d90c124eee22c8734a767043404752dd84863c2c96e874f18bd4b7667483c514ed1b9612186e50db20e5439c816f06d939f636c873502ea1cda121c2430db2384e28d8738900315ac2b78d308487090c4008e130d7a3b3a709c27f06c63a52400c2430e6618249d987131002384c73e83650b121b8c2794e139d9e03ec79a815f06ca384c01b86e309ea010c79a84c508460ffc796804d088217d26e5c06f25ba21f2400c6bd04851ede1a0808e8beb01bc3db88bb10fa145a121c6d90c761a8c38986c10e6a0a64087845902ea3d1c9dd82b905b60b546e58e95006a0a0c9de85f5115623744008242a77b110c2238f2d1e420154021808ea7771d3c1e953b98c8e18ec965808f143b013c1954a1b9436287404753b78206023a445c175011d0686380856b09a614cc4458897107e23dc1d186250ee9067e0d08025033d4ed62b78d38a7671b8436c86030e6e)) (q (ReplayFast.packedGroup 6 0x501e090940582ce050a454c29d0c2121d614e861490db119426988a311524cb443688750a72129c0f3850ca8070c9c19482af04dd500628493ff90e2221a420c2b107691b3e1f088410d9d4ff605280eca7f7094c1b552bda57a48fa9fcd2e50eb5157e26a855f084213c29fbc6710ebd4fd60529386a7e7029407353f18d3e4fbe385877ca7db146c39e53eb89aa15029f4c69f0f054f9e32e8752a7cb19b42109272a7c719ac97453e18dde4f7e32e854d27aa4b943a953dda71e0e8a9edc10301d54f664358888a7af19c42b3875ea7ab134c2a684630a614f3e2ad8540a6731d0415283c526714f1681681dd20194ef614d8610a773119429853af8242050a3d9c7b3104a0cca9c2c6570eb54db615283a6a6ab0a6c30a52f78e164bb634e877c90d321a44388508a5d7040407552e7854222d295ed1ff0e2e48da95ac3ff086d4ace92888a28f531a343d45299806a4ee24adc74112b54a463a393aea4a71d0c929527f8d1a4bb2938c74525cd49ae3a09290a4b3013c9e74f21803e3c82290c4cb0a414936231929883431d1c0d052458e9a491288bc03d2569431e3a092588b7716842dd509f8e0a4e127a3c56f24e138ce3a3926a91df0f6c93f48e38e9a431a46ec1bf222d236e3a793bc91b306f49e248d780923d1a468c59b1c6514ae14c852a919f1d0c84f48c98d024bda0a2c051028923161eb92ea91871d0c9aa48bb813e4aca45cc09f257522b608392bc87471d1c1d145af8b3216ba2e4c59b0b9108fe01c823e848300e4120423d807208f2209c03b0825104601d8410882b00ec20a40b9806a02e205dc035017502d601a80b4816f00d405b40bd806a02f20a0c049028104fe024813e827b012409e4131806e04c2069c04701a5035e02380d681ab011c06a40d9808e036212ec04b04b9097e025825e84b7012c12d4133806e04ca130c04b04c104be01b812e91431d1c926442b809a10aa216c04d085910a602684288ee31d0c3b845cb8b36172a40ac8e31029218e47188629137238c44d47bb91de1eea44bc8ef114121be477886e8f4322ec3d0485191762142407c8bb101d200e45d88028f8722ec3e147cb91761f2a42dc8bb10b5213e46888ac90932344427480d91a220323efc8d10fbd1f4e46887d2905721244154819909220623f9c8490fe521d644b88748fe3225c3f847ef912e1fba45ac8c526d922be46288c2913b236446b489591b22272423c8471129223e423888e90ab211c42a4881908e220242fc84710bd224e44988ae904b224c412481191262042402c89310091e7e46e879e909b2374426484391ba210a3f4c8dd0fd11e7646d879c9123236c448480991b6202236bc8cf0dad1eee46486d68c5b22e431647b9916a18b2037c7bb00dd1ece3dc806e8f631ecc03747a58f6201ba00ac7a500291e863d080148f471e8c00a479f8f3e005293bc3df0d161d0c0bf82a524ed2106420884911f21dd298dc67b0b364c6a367c57307c206041d086d50e860e8c31586cf0c4a1dd49e9c8f1110b238c4428538a6b31d0c9ac439f8e8e0e7a1d3c747074d0e863a383a0874b1d1c1d247538e821d4a3adc7410eb51d663a08758a49f1d0492747758e861dd229ac7450a6914e63a285388a631d1429845338e8a14ca29bc7450a6d16c62cc85b08b6716642d944a980aa12a299fc04f267d1efe02887be90731d2c41c5387809e4e1a121c74904854eb602a93aca7630a9c9d853578e964d5a9b5c74b26d54dd634f9374a5bf0a2c96f40c3820e030a99ec5a126794b6e02a92daa63f0aac98f52fd8d424bf29a8c05126a14c4e3449312a5af1d3c96b52d385164b4a961c29125854abe14e92ae84d7014c135426d80a609b2137c05304dd09ce0298272886f015421b443b80aa10ea21ac055086910ce02a84328873015421c524380aa490a3c0c74b0f011dfe3a5877e8f071d2c3c1477d8e961df23c2c74b0f0909c6029827084ab010412a45458e9a15122a1c74d0a850ef63a783bc8a931d342a445418e9a15022a3c74d0a8d49063a692408ec71d243b140c9807a0322062c03d018908e62d382388817169420540e9809e03a2076c04f01d917762d185dc828f01440a3414b80a2052a0a4c051029103ae02780ea81cb013c07240e7809e039a063c03d018d032e01e80ca828701440a145bd8b4216f22e0c5a10b81176e2d185da8bb3168c2ec45d78b46175a211c04308450ed63a783b4876f1d3c1db43b98e9e0ee21ddc74f077516fe2d085be8b8716842e147658e921d923b0c7490ec11d7e3a4875ea6d3013c9b452498e9a4922796c6631e594f0e33493c2a677014c99d52d180864b423cec79d00294f3e07280a70152192a9e5ccf7178e0cbc5c153b58c8619040579314a72300b40128478a6d3040c255933e895312a42028434a68f1b6c39a533f8152039a971c04f00a60c92951d2a30aea15ec59952a3964a15e469c526d8c061cd28dad04905f246e22ddd26d0b753c8601484731e4142767e8909d037646028a9c47301be02ba88bc1a703763e32271c4e30dd9431e26a86eca13733c42138cd2a0ef41dc0df81c31edd41de85181bb1fbd408e7cd9077039246027e7d023218e079c88b4fa7a232432c0f390269e6b007c010819c9c0f1d049a348a78b361a1c38388a691db1bcc152888387be220a453c2590b95) (q (ReplayFast.packedGroup 6 0x1cd4abfc457084555f627884f90dba0d9439c557b8bf21ceaabcc427262615d4abbc8f52acb21ac25055578f32198c30185bd06ce1cf2a41c5df065a1a9aa22c4211e5950462ef93e4a4d31e2c97452658cfa1bdc2f5956526012fce375955d288a0eea5aec67524c9181632886050de62d743a94bd7852e18425e9c3e724d12f4647a88f3179f227c5e5c89d0b621c6c11d94108c0b18145e583c517592f3636f836a979719443ac8b5d8aa2154c5de946d176d18163288605077e1d64394854b0aa2154c3778bbf16ba13545db8ba3884219b42e1836909ed2d765e78bf7084219b428d85c312af0da427c495589aa06542a146058ca2555c2a585510aa62d7439486ef17a216841a8860512aa255c5e78bd7251213549238197032a146c4718bcb159e13c4279870d083e50a4a4a8ba3179a2f4c09d842721d518161a884210cda170ca41804104962fcc4af8bf70a3613c427c84d9026e4c943024bf388d64d6c24c810925592f465f9946d17a12d762a98551078e2efc5db84210cda520ca368b5caaaf19443ac8753078e1b0c5ac86510cfa0aac96b83d5260223d445795570bbe1a9c1968bbf2aeb094c33782e6aaaf555c1298bbeaaaf555c5df489b913622faa83d50711e555ce2f585ae918f492c98048199032231a302c66d093249cc08486070c0a023aab8c2ef05d6091c1568030a6bf05e49af556f8dba1ceaab6d24b0ed955ae0ca9248a6134c243b6556988e24faaab3c42109ed524e3379492aacb4c2435255638c1601c40475561828e049609281230dd9557e04e80fd255a0314a8c80e508cf119c35094a88263044c09854998c22526430b555d86ae0ad41dd555b887e0ff4097953f082155662e3825caaaf19bc2de5555800e02daaa9c5b5091e108aaa8c1bb0179553e35886ab0c9555360dd812eaa9704540d3812e8fcb217c3f255498d2e1e12a61c0892985551e09e801104b555162288438aa871b7427955418d3e0fc43c154a98cea52a2a9fc8550fb154f63998614aa7704843df530d8ca24c32a9cc4430f6954de046834aaa6b19cc3b255338916125c3255531895e03a2a97c1270dd954b6089812eaa570a2c13555298b6e185aa93c09f01895496055819caa4701ac03682410266548640287d6aa3f0df4118825eaa3b024c06a80b712da1f1aa8dc12f29b604fa3f5c117030a04fc3ef87eaaa33027407e80e68edf492c940876eaa2f1d1ca8a88b5107a23d43b755158d961b4ca89d3012a23497c1cf550f88e21522986d30d0ea54cae021932aaa1b4dfc03787e110be05040098428aa170fd407183f6aa1315ac93b5507913a1c6aa28c56b28a1541630c9300aa071eec4695501919616baa7fc117027953f604b80d4a9f705b41b854f99e463aa42e38f32a9ef040418a83f924b153c6045808d072d211e04294f08aff15fc42387e4a9eb1bfc9a2931911a153ce0958030a9e3020c1cb54ef81160e5a95ac44b256953b644e88f2a9d708c411e54e985ae0952a73c31502020d0aa72c35128ab0eeca2a83b6a9c70f1ca70c65f0eb1537e08280caa9bb05940a454db8fa21f72a6cc09f0339535e11d82c8a9ab02940ce54d381fa032aa68c68b0ee9533e1e683510ec2533631b83baa9970ef41ac814aa9930a0c9bf54c78dde1d5aa62c7c30fa9530e041834aa9830ac41de448588c61212a5fc65d0eb152f609d8384a97718fc1de54b98ce61d82a5bc6f7294152d61f388c2a96718ac1d3477387d21a2c3b954b18df23bc2a57c61f074952b615382eaa9570a9c19354a9854e192a5c3c65d170d529e385851b0e69529634f83ed0f09528e232868d094d1eb60688461060e1eb431654a18ea620843b8549f878a05fca3b54718f021e0c36f9470a93b1c2c3c0549b8cbe1d4aa4cc70d0bb92ff63458bfc834305fc0d054978d124a529fcc65d27f152560b18142a927094c2de4b878cbe2e1aa48d319114d523e3838259114e4e5e9cb8382a91b0d441db548b87b23282a44c17d290f4d4c3b852e78d1a4b9a1dcc2b7077152162ef85d8a907094c2e154818f76237a9c0d381043951fe32482eaa8fb04ec3849376a8f71194068868d094551e61a783a0a8ef4a6c1d0547582d20522a39c28f04e151c631f83b4a8df021c211546d89aa4f3aa35d2e50a6951a60b88396882f105c278546782f60e82a32c35106d9440e1d5819ea09f440c0ed904e85c70b8c325546384a6518633785c2a8bf0f343b2545d85460e8aa2dc3ab07ed516615583b4a8af0d44376545585620feaa29c7ab11ee1dc2a28c6f70dde4d2aa27c8f10f4e1d4aa26c6570de61d4aa25c0a701d9512615592d6a88f0ad4a22c2b7269d510e05092aca883091c173543f82e2023a9e7c46b279d50f62a78534a87717e49f253a1a48218d49d054398e1e1a5c3be534ba4aa14c430e86230ea620843b6450ba696142aa1bd24b0a62188c3b654358bbe10942eb543381a24122a18c50f0e3150be26a84f0a85b2084394542b8d36175aa14c3ff0865509e394938f0741509634b870f0bba175c1488616a847195c9985421852209aaa0fc8e90ea550769968530a837104442a806ea83319ac3af5417a13e1c64a0ac89711a516ee30285baa8270ac4195541187120daaa07c66b24e5503605280e4a8171cdc22e873891ab1e9c46a5409852a0e5a99cc4612671) (ReplayFast.packedGroup 6 0x123c2dc8422ae0b00bc12a552b846654aab81d245032e00c2b80c65d08c6153423f53b382ca4ecab5dd6bb0821515e3c6936a9acb1d3ca2b477f8d3e0fc43bf4d3b820249625a0c46108fd2cd636e8738964f34ec59a8b270ad22d0269dd7011a7615c46b257018aee15b46a356ff8e961a7c3be86db0c955bf60b5822c865319949744321865218fc19056fb8cd61d92b7cd2d72def18dc3b256f591e24974a3c4bd397a61fcc47c92948fe315e43f856f389ba1502b78c8e7113e16cab77c0ff27e51fc6a5a8bd30fe223dab76c09f25595bae37795a8add30a9447756e78d1e175ab72c6dd0a815b8e0c287e70f9d5b86100854490fb053ca964515a6fe21f428a56df8cc616f2a97c1292a5d5b6e04996daadbb1834931c66d24c55b6e07880b6adb30224042822cadaf08c412d56d5aa660312b69c021003205bc22c808eac1f583c05b56d1889e023ab65c1092d955b3e38b8516ad9b11342578432ad970094b64c49101895b1e0e8822cac730424b1c56c582125822b61c45b0cde1ac430b42ef892a549a172c2e50c6e0bbab60c7f7043d5afe3f2842cad7b07fcaaf56bb90a21442b5cc5d504dd5ade0ba8396ad6b041406252d9a5b20872b59c095016d5a760ab81df2d3937ce0a881d31be604fab58c29d011d5abe41a87e2ad5b18d425956ab83fa4ebab54c09301e20352b53c6030cc61b02b52c12502855a8e0ba92ca90731e3441c56a1889e10cab4fc7f7044d5a7608995d0ad3704840a35699813a03f4062569787fa141c21456958232083c0a152bf852e4afab49c52703de06dc51c493189aa150a497c931125e023ab48c69d0f05445e04f9116ad1f0134a9c568d80320084047568b802e007c047568988fa02dab43c40108455a1600580b6ad0701341fe941aad03077cb03567f8d321762aa5c1572a9559f609484d50345028605080a30c954de628b9379072159ee2db8422acf30c0c069567783ce0be4069567583ce53f2b21c0372c8559ce1fe85c7085559c6106940cacdf0b741a2566d8aca1d8ab35c0fd255959a601e8105011d599e25584b10c95599634e8784acc71bbc39455e987a254d218cc69d2bd21e0a186c30d0632192ab30c503027d597e08a812eacbb0afc05c552988ae54a274fc21f1d3e1442a64c03902aa012422494c8acb704540d992dd82b604bc96e8510acb30a041bd838cacaf09dc1188240acab0a7414a85bcaca7053c08981eb0366546a002c85b26fe001421455f181f657c2ae8c1bf2ba2087a949c10f2525594601d844526fd593e04b80d291b323647ad81ab1ec5593617382ed020e0312b25c5031c61554607b9550ac93029498a4e959d2a31a461283d916153a5674a83db07c22b7ab23c1d107ed59162f38ce2ac6f178469153bfac6e4efc7484011802208f2b21d37f2c831f54097563f808200f4176563d812a02d2b1dc3f10f0953be2d185a1053a53bc3095639892a0312a7dd4fb072d58de141827d1cfd58d6b1a81bd035637dab1ace05034e390ab19c101062a0d2ab18c67307a258be2b28764ac5b007c03980c4ac570a641cb5629813a03a2b13d6271d9609e47585627850e09f474b56258fc204fab11c6bd1151584607b80952c21588645a883d0749587e55f8f44ac3b3cdc0d68e52a4cb193c932561b8b2616243af561982ca081411656178a4e38aab0ac5e119e91f6e09f87db0a21584e2f08cee9563179c2f58ab0ac0703c49bf4abfac062afab08c0b52c1f062410f560d8ce64ba2968c45325a1582e37384f0ac13009406256038b46580c2f38a78ac0f054409f5605809a012471356038b42168c559cab90bc62acab00c62b0a6d4b469eb92d0abff25b405a55fd891a57ee2298422abc700fcaf14abf8b42168c55acab5157e178455d55f991e257de92e83a0abeb16842d1807900ee1842af9d5f31b7e06ec70555f3837e070c6d24ed79d0616ac76b55e59e7606b4af255f18f6a573aaf7c175011e0a6414a82e8abdb1b6c22d93baabd73c9c79885031c5d57a610684b2abcf0ce436055e59cae3cec0df81c31c22371caf1c11b013e4c52af0c5a10b46577e04580890c2152be47388df115e4a04a5786a4abbb19f437b93009b97372c28855db90b621f2aecc66f24e5575e0b48146abab04640a3485190a221f2ae9c02b028d57463fb87d1025d573e3fc8224ab9b0a3c13755cb8232058c0a355c986ae0ad41da55c78bba50842eb55c58b860a5c93955738de255caae1c7250dd9570607f940c8d5f1adc357864a843301440278218ab77065499395baab7f192415a88e10a8156f6adc83baab770654adc83bca64f1bac99355b98c920ad415b9244ab6f134c29c55b58e064c02ab6d56d11a556ce3e587ecab631994ad7c3cd0ec156b629c95ab8f5623dc98953f9a7aa15349fc55a9a85a1db2ad3c59b213d56969728536ab471d4c97293b8ab431a741a4559f8ea6235646a8718a83f1eac328941ea82f19fc2cd85e7282d56760b38148ab37225c46f559991ce565e45786a4a64f152423b93269fa71c047e94ee78f6a3b9aacac66f05d5564e2f587188acf159c3b252cd8b464b32ac8d39911f24c02ac7c1952a1d56361498342ab1703e419880b52b1325b441154158e3250542e4411d86aa04741b85587a60218941cf55858e36227446055839162204aac0c6dd09ae)))) (q (q (ReplayFast.packedGroup 6 0x5fae23088b4a67319743469338afd31a3445a480f901e1feabf3c05300aa1772bf2c64905d1096e12d880f0fc15e7e33d979eafc7118c24157e184b22322befc23304d9172e33d85e70df2172a2dfc66f0b7d5f7604a80f70352583abedc66d24e55f662f386f90e355f5e33f86a6ac13020cb0457d588e21512be9c47708ea5c2401897d1848e0daabe7c68511615f3629b862b07455f2e33f86a4af931a84238864aaf8f0804116481990321aa2be2d52f03455f0eab9889b91361a92be0c83b2f7f14dc3138ef0aef3183cb1554ab854e5de4a5592df05cd5d7e2ec975f0bb9521697088af060a1a9c12b9484af7b20143d148e18bbe524a0c9d249279e064c0c788e0ae830d4cba057bb8d2e1c3c2ec57b98e8e221c4468ef1273218a41d3486d884e21b4ad357b7a32a40ac0fa90ceae830aa4ba057b5855e09a411c57b3808200f417257b182f6060455641a5805a0692bd7d52f03495eb636988b4a58b199c96257ab8166198416351718112020c1a15093a1263f1c0dd9176a1cb198445a5025a19207d4812501fa03e430c0fa9178a07b071c0e491768803100423c501da04e432c0fa918e9ffb407487781e31ff940760ef81db20813fee7fd9171218207d480e4ffba07a43940f18ffaaf53417483e81f51fd95e9e7d08f4d03ea3dcabd2c2ab06a20f2c1dd544987965122bd1c4650a715e8633f86a8a1b7479c0ef90daaf3f179c353579da5820214a34579bab724c9c1dd57998a86151437586490775365e2f58d96af2f0ef431f86490f0a5e5636e8548a9830fb4a605793a25645bc0d48fc0af23530cbbe578f88c614dabc6c0a101895936b26809f05d95bdeb7b83baaf171a0435357898e1a176220cc66d24e610642de5787849608e2991c029264542761f59756a047021c045822c9ecb427481181bf03863d92bc2c63d0a915e0e08496ecaf034b4c191832b05265d9abbfc89711790c8619183210d424fcabbec10b04595dee14d834c9b17179c6c5577985d65a6419054ab85d65a64a55577780a2013c10b5775821e0d32bb9cd831ab215a46b857718dba18f42a0576fab8a185493952578b7a495c2e1576d8cde0b542de85c308ae4d52bb5c39706dd5da6195976782020d3220cc24b08315d969ca9342aec70ac41f583bc8c5b118c31688b527322224926541d9fa6134c2b5941d11e15d8604f80c8aebf114430b575da5c220a2a20c2a928815d6e2ef83890e355d662ef86a6aeaf0ac496b55bd832a56f2baad59d0292058c1b65753869e0604269928f28f15d4634a83390cd21b0417385df04765d32ba7c62526015d3632b86f30b615d2e2a1854509ba5d2623b8030ae8f136c23a8540ae8b11ac983546b88c61534a35944cae8753ec1b55741848e08e294fc4c7253d565e32785eb2b2d4e4e394938f27254c5e2b9855102fa4c5ab9fc66905560b9aa83c5eb2a0e5772b10c2a50d0e1d1cb10573d8bc6229ab9dc2a70cd2192ab9cc45108655cde013802b03395cd63a1868b054a0f7c45a883d11120e9c36a8536ab070cbc1509583058d5616ac286a6ae67009c154964ca85b50b49804f0589963c129cbc70704b24e5cb5dc5e1114d1eb634687aca6f305849bc55638c12558a002c0490009513e328944eaa1b1104a865683888a5aeaae8c43f2d0556fe15b95beab03055cae844df89be5602a0bc705282d21b62b8886ca4e3118c93855918e065642289c4410a250e3e0b0838e90931124424571181e25c426f9c1171be559660a89658add71bdcb755677812e59da5e9c57917a558460d49610a92b0464a4a55798d1255e2a8ac6212a29527e2a8949e8d9f15cc367572b869e5caaae3c6972b8d56d633e95b488231124208573182b204ca9d9c0512765597e0ac965eacbb03e4b2e5673888e59cab30c1552cc155360ab954caa3b03c4a8e572f82aa04c2aacc27d2ab108f6140823caa7b0a74a9e54a78f1e529a84fc685213d21460838850ae371144b8d555388b6554a256c45109595c2e22d970aae0f114cb8356f9879a5be2b4ac1632d2954a614b9528acf7115cb3d56b985225ae2a75c27729d555ce3279572ab4f1a14ad354e9852653a25c3c651170d525e2bd949691af053c46b48d18dfe2342462c747118922b614c88acacd71e549eb43298f2e0ca2b14c09d2cd5552607e9628a8531c3caa445678ce2159a319c44b285112a622684a8848718cc12152df84664b7a96dc44b25b54b4e02092d2ae5b1a84071832aab230f6cac892eeae570a8c1ed839eab8f1c3cae3503d83b6077c81e544fa89e56d2b84c3552e1152b619c94aca8f715c4a3d54578e16515ab94c56f0a695c9e93e8774aa27186430f951291170a644455725884600a4063485185260b5c1a6451382aa0ff4281841510a2144ab91c1090195139e27386ecabb7576c288438f8e2e0e3aa86c04d0a060016a86800500061f840a05721809205543da571f84fa16ac118823eae3b1a4c1a5571b8baa10d2b8cc29929860e5ab67c11502b606cc0974849851205843da441182c25b3a004c03b10921ed40048410ae2f041cb7657158c7e192425957138312089a177c10905dd5c4623e951ca84b5094306570f8636192ab86c10301d14a4e14d92928b9f02b4055864a895b173c2568434ae171af49aa56c982125b2299ed33d04dd5c261a98030ae0f) (ReplayFast.packedGroup 6 0x211cb2a871f25aa143c2ac84f2870b135466988f124ba29fcc328b83137626e4479889d11ea4e5444f89e307b61bf41a787472512156466298b52e8e58fc6748599119a3bc467b8385071213f42f1909e89fb1d34478925d11ea33c42d1868f09fa49249638179180113f6674855909aa1d344dd89b9196e619cc5d8135178e5f4cb9d4385913a209c37e838509fa630ab1fc4d529265d6c1aac25328c619bc5ae841b27f65ccc1b983552e1213bcb1f82ad2c9a151ac62c3ff084552ce92e932d2965630e38e871f0de2177cc60d49319d1579e33486952bcd62a629498a8add3079c3f5558989aa543aabac67d0d494b16ac4833098031d341ed834f2dd20e9c600829f2589130e153869525c619d4173824d05d60304bd995750922130ac4ed6990d2a0c9408492a5018a168c05055758cea0a9c24a82ea898713dc261989ca8634f9421085df286213c23edc1550fb5520ea4994832ae962fe1ed9264b17b13c4279841d3139619e27984f70a32108a297c34f0e8e619cb7488f50a5e23caa59d4b30a715fae32e97eab177166432c98ac8a5f3bc429798acb173108c27b574f8cba1534a5093e70c3614b446f924b25025d3ac5bd8ad316b117c2a058b3878a625ac58c3c3312d233644e88ccb15f18f424c58ad8e8e1a2c15288b4919b166437888cd2ae562ae1239732b1531d1c15186551169629e1ed834f0e8e0e9c4778541107618844665573aae6564c206850f09e13e6ec5381cd038a3e6ac53d18103823f42ac9c6f12b25628e22a84f6af7b5ef411f581db10615bcc0e589d826e023ac49c6f10cb216c2c48d32d0a6957e63509890a547627453f49e393c64a241df83db312e57e4c5198a511e24a8c92e9892b14b4e8c2b58cd2b1470efcc4b95f919bd62862bc8d6293c7278c951c3bf312e57e453f49e3877e57e4c4b83db13c64a8c478925d28f262760bf8cdea5470f6c37e989c93c71bf41df95f9312e156426a839913c60f4a6a7c2a70d2a0ce419149e387b60d3c2a1817907424e6447c930127464d1434497c12546353c4f189e5031e5d241349740b13f4e6447c883f0f56134c2b587750c47188c29c589d998a620c66f589b8d2a0c92c4bc6fd0dde4bbac45c5e72b4d57e61e8989706520efc1ed834f2bf22dfc2b0988b2bb9625e1df972b273223e49d182a32b2219f41949897311a626666d856b199d625e1df82a32b221a2433e989586523302c49c17f28f162460718324b11f1584498588d8ac255a2afcc3bf07a229245bf95f916f1622e478925d28f205e44984a4f972a05fc52755f982fe57e4aee57b9af7214dac44c17f2f1f153cbc758878c6a1502bdfc17f2f7d62162ba8cc8b1071a242b78774b0f31a242ba8774af831a2cc3c52ef869e0f6ca89872925de5f02c40c2a7064961fe31a863d0d8161f6b4c832485970b2c16c864ab0f706d47d258798d122f92ba7d74f074d61de34785daadd31a2cb74559585565652c3ac2a1065e5eaaa51c0d1294561ce1558342b0e31b743be57c1aa2650b2977c8df0c4a4a04977542782f6509a962c5a30d1e4b12b00c34f0e8a0604c2797c12c015e56238979525d9048e091814ab0df19a4360583d873e54169c7875a918f1a3cc1e461baa0a186c31088c70ea55f0e2f597c2b0db19443a947ad87c6166c3d6586b85324b52c34c5cb06ea5f62a40c59929025132c33c3e5303d61961e0972ab0c70a8cac8586184b220ec4138382b0bf00ac0cd54358bce1bf497c889d0b960de438d422388c21a94a1a84a0844308840318222aecb04940a54873aeca21cac2ed3e710432084989585b8bce616646289a7114d615e0b38146b07b198cc1e544f8cfa513ac1dc2a53075615695283228f5b09643d65853854e55d2b00d601074d56be1e692d70c6e56ba9ffc13b0ada05f49bb93ff0a6543963a382a308c24392c28c29104e14a3e12c85ca9c6718ac313928f1c6554163a0851f1de223c44729504b09f0f641a781812f7161362f385c8b0971bdc9b75849919e49f693e8fd2b08f19f47e958458b9e068abd6c3c105461954bd65843a4be5772c20c5a30c1a3d12b5ac09f2d6960fe066832ab07b17dc360583b8d1a118445857e988ca5fa2c1cc63f05d560de33482e8b06b197cb755505aa0a1d4aba4d7472e921502c19c66905d560c6341934291070f0c151865f11054f769ee8756b05f193c45a56218b365882a55c33929555d461539750ac7f192423a84772c7e00c2c16c0c92ec2028c2a3582b808200fc1b858298d121184a8b58278dbe1e12c12c8e927cd608e3d393e69167166c3438259116560860ca9762b03f1a2c98048c7918e237ac0ed27d277154563149514b037085c10980a501d14d9e34a9366ae771a54b9d5819aa920842be7c59b08ca5f3ac0bc74b0d3e4d9aa9bc0872a6d60562a086dd0f09604e8c990a703763f8ac08d219208607d4878579787de0654bcb566587e25992be2c5cf2f89603e0e38f82b01b0fb4420580b8cd6170ac04c0430082170ab1dc69f2c75601e2cd868508ca22d2a58c59b2961601634a83fab00717dca495801a5ca5132bffd2812ff15ff632086ec8a2b112428a57adaf5a0e92bfdd7090dd95fe631486d3073d5fde1a883bc882716ac20957f5835e3e7aa5ec70929795fce1fd9448afe30d44bb157ef8e1a175abf6c6df0e75)) (q (ReplayFast.packedGroup 6 0x15ac9ef573d8dee1db2b8ec2af2f9158be3d38758aa8f1e2c9eb54d7804e00ac0d153fba9da3f4a988c70b0f094c3e43584a6a5ff1f7c4069546a59b024c06952b185b65c5a69dc1011a765c740754bcf88aa010c027810111150f3e1e795348a5b3e5c0e4907286ef0ddc67f848518d214b4670856109aa0f34c4387648a5b0ddc67f848518d214b467588cd8cd60f34b174897a566229a064c0c92ec20adc1dd465984b233ca296c37719fe0ca42428c6906a20ddc67f83cd0a5a05e41dd86372c5d14b637e837719fe121463483cd06a2159c65c86590b5214b444b84631502153c29b84d319a9225e3788889179e221a2afc54d0dde239c9f3437786ee2a02233c56d27bd0dde3778751090a31a43a78713112e33e43cd865125fe23345c282ab0cea157c3a9837711ce331c9ca92cd19e6179c947984108ce2f222afd2ff112e1d44389879b090a31a42a88ce12ad649240cb855f19aa2c2c0a581c50396073409d906521a23e044adc13725610dde44b8cf90ca21bbc3a988e7115e225c67c867f090a31a44668b8505564bfc328855f077e520c1bb48cd878e157e44b8cf90ca21bbc39488e5113a4bfc37e930f0e32143c2af837799d6158c472889d112e33e497f930f0dde1bf438d8389090a31a41a8895b026a04dc473889f0ea21c4c3cd8741119a55cc1bb84d519c2051c2a891068abf1d44389879b0abe33842a8856312ae485a987c5df27ca14b297fccb9112e33e4377855327ce239c432865125fe4c449878b84a6231bbc2a993e711ca2274473889f090a31a437e93110e360e241a883cb06d64fec11d989319d54c46a6b88978dde121463484c5197219742a9889719e64c445c283c701661d6c473886525fe120a988c68f0b4632e42a989bf137a0f2cbd2866905564b3c0bc964d048e4ca46708cd509a65e3c44cc7ab3049225e262848518d217149888b8507965e9433482ab2c9a08ec12992a519d661f42f1974d1792226444b973ca6234c4425d8cc6a623131465c85530dde19741e3875b11ce219498854af89a615a49dc54abae9a232ca26448586aa2a042428cff078a1bbc1a79899170a52ac67c86510e52237c94098a711421894a6b94aea9570d54540848519fe1bbcc4c8b850cd20f141a798a511ce237c44f92810c362f241538339098a629c1d083d527625a641748253295633aac53c17902fe3384c4bc559126152ae19c82a70d2a19a49d894ab2d320ba411d83692e9a177cc4b58a58eaa493cc4ecceb16ba32e2c4cc3c50cbe0a8c39488df25026264450855902fe3382a6bc5df292614b297fc46308c233849448cc6890b0d541948cf90aca2a041a787470dfa58c45c283c10546626441e883b113e219440b88af119a33ac33594192df64bfc2ef8485197216344ab44858caa02cc164823b0b8610342428ce125125f2c66344858a9e12124abd2630842255a97fd3e525fe535c65c589985460f04450817902fe24c4670587d8d2a0a9c19c987d05d5000e3ed80031b954fe62b493f8b12f19a4360858d098a161c265987989e613e426b8422b0cb044cb21586188c622d2c20c5a130815f3e3a297cea6cf1d3c9b34413888e104a81ec1bb20795f263a697c8871f0a241c7567781ea59dac18c70130f1600e37f9830aa7b1174a9e57338f165cca5e8c6f117a15f4e2fb93e4af43178c6c65505aa0a51e283bd077231e41f40e48fa0aeb7186c4d3928eae9f0d3cc30861aae6715743af96e58c5e18d4b72877c8c53221c4468ef1273218a41d247a984b21ea2b74c77d25921e02b1fc13b21f1427e045909eac031e4453d551b8f161e4467b55038f22333aa33c3d9074d503e3359808a74701fc020803f00fa0e5c1b952c78bce5662920c0e32509427e04184cea1070d3c1ec94669803025cb7449e3a89a566cb9e471f881a177ca07462187b2580230dc34f210514be2cc95032b2514b667585eb19f11496089951a883f0a941cf43858ca65e821aac41f070a0d549d183db2bba0ca4c4c44c3a48218d43b2441f870a0d541ed86fd26021a24aee988d31290e161c2841f312e62c41e28a48883f0d541ed86fd2bba0f6c980868919ee12ec662438587b60d549a295dd083e130c2ac838489fb232c3a944c387b60d54aee9345083e1bf4980862509fa14941c2c4c307b61bf41aa93010c42186431293a3069e1d1c1c24525926211c40bc98a689fb0f6c37e835526021a2466298b314e1130e53a98b319bd107e37786f119ee33c4c018ce8870b0e141d3883b27323bc447585250ea662921c2c3db0dfa0d549d1834f0a5a149c30d98a486ab0d541c288f124ba278c19485652df6107cc328b7f317e2dea20fca7b317e29da1c2c9e306aa19ccb17435586aa625cc5883c514920d54c4b83c50dde23c43d388f3113a23d444f89e307b61bf41a78747070a29dc2cc8657289a3bc42a584d1119a29ec20f8a752e9e14bc5378a530672130a20fd897078a1d1c1a786fd11e60f6c4f1889d070a29dc47a889f11e21e9ca26854b119a29ec33486ef0b323bc426886570e9a62dc52982a706720b9c17584c331390e1648188ff0dde2d74b1f8a6f2e9e29d21aac8f107b60d3c669835519be4a8c269856b29650d56478925d14fe61945c189bb137223cc44e89e30dfa1c4c26a83850de233a4a4994630cde0d5420f85df0712) (q (ReplayFast.packedGroup 6 0x36ac72f82bf1cb5666e71c8e3d057e36a275dc28d26750d0e03f807b068507f60fe822c9d073aec74182bf1b653a0614082851d01666642b8428b1ef1194c7b59978db61cec35c8738b32b124421147b78b42169c02082930f6e0952cc9c5a30b4a10da752ce7f0b563a92cc8c1650459663e01c82811dcd207e0de81c51c2213ac79d45af8dce16442c18e791e76207caf244fd89fa16bacc6c67b0cfe3542cc5c8bf0f4e230444a86e70de651342d7854b24d96626b148324b30f0a4499d59858b42168ccc1c087010a1842228c5a30b4a11426c5c5a31b156606146834cb2ff16842d18ceb0bc233ca6cccbc9065e2e126c5cd8b0bd617846cc4d8b8b42168c6c58d90b2fb04649da597b8db6146c39d59798b42169c16a9973852609526c6c5a11b1a168c6ca86db32e565de22a84f2aa9b002caa659758e7211749de564982425922cb9c73719ea178c7a2597188b6184acb7c6370c7e1b02cb6d96b223e06dc7d2596b835a070c7c854f5a9ea42040e18f70a9eb06fca7a596988c6119465453b788b24edac01d1a323da0afc7f25389a7124c64c015157a2ae3e9415f916aa9eb07247d2481d8bc253d240ac8151039659e5de832f16f1659633785f90b79658e3ca92e8b2c31c2ccafc78f0ef951462699450b2bb197437785e72b324f9acadc6090c16023acacc19f033613540139748ad5b18bcb56559f8dde567aabcc4612af15cf6344973cb2af1a5c38797e6b2ab1194a0e574bae8e4a0cba557ef8bf65fbac72c65f31c965469d880cd09454afe02092beaf2f113caeb802d086526bebcb8c63135e33e467b855d32aa0654ca85955afaa33042ba8cce935f5e5c67c89af30fa15ec2388cc0935f26bc5825953b2a615e42ba8b20b2a72cbc2bd8d34b2a3333c2bc8b04af3702cc69449afaf2e33e463189af032a08644d595ba935f318c1f58195135e307c4d58bc32f364d341df88f10f4e55ac659865d0eb2152c4aa4c71a8da31c2bcbd79732a20fbc6315951a512652c582594fa62a238aca5ccc10aee333abcbd79732962c142bb95030f06653631e987cb2974a24660579798c65e160ca97970dbe1bacbc25949818a032c33480a084bf0df412f56d180aa5b42baec3872eba0c1aca3c20b2a7551761e0945cb07f095cc1f59458db24bd2a1ec46328794f0634393c0b2870f0c15183df32831a2c41b593f8a9a4f9ac9ec553247543fe2bb813b21fd627e23294af27b2129aa59c1d5208d0e9e2b584d3313e52cc1d388f10c4a1dd2bd1c4d32f4520663298681065e2064bd5593b889a10dac9cc7010af21dd2c9bc6c90e514bd638292f4aff71d3432084772ff55ff63a697fd0a9164d6c5d88f4b2671bfc3ba53938cbe4e4aba7c7072e9d63de2b88534b05f1664c1757ff8e8e1ca447388df2ffe5fa299bc5990cae4cdc3aa4e079c0e0e92935c6d10d8a1b2c369926a8c27168c2d08612afc719742a697e2aa2363dc46f4837906e64cc3649510b2674c043618836b2630f0cb95592f87b656d2c96c6510e51561e3819586b2570f0c32f82a3107e23a42a8817f0eb65ce636483a48bb317742ec84052e714f061eb861b04b24f041825929aa5609ac147836ab24f0a5c12a5925851e53eac91c37106da0a54a345921a1e2076c821591f883613da311d24b26ba134c2b586231fa54bd634292f4b23b134c2b5870126955ca62329728b237027c0185453a8a614d2c8cc6d50d8e189430c8e07073d645e020803f06dd5dae03f8041007e01f4bb558cf8bba633c2ec5915a71e107ac89c5eb0bc633b2bc2d7850f09644626981810a71643e9c78754b1bf50e4c6f590d8b3260ec45e98f2a82b1bec2138685282956e61d995b8a84f0f14a1358f38cfe63ca228c45108694b9e2cc92e6a95b19a4a56583b8e8e60ea15dc5b105761a9ac85c3c5150164268ed85ab233d5bbe0ff96ee86ef0ddc612590781a24032c82c5eb0d020cbc986590386aa30fac80c5e311a163fe1aa8c12b1fb0d5460a58f987be63e2c7dc3e7183150562f19414b1f30f9460458f7a4964d32c7ac65f07ca0f1ca1658f38bd61a92c78c58d0b1e465a624c355189150de9ae9436b1df0d546114c8199020d5461952e78cb64b9a5d7c6890d162ebac76c11b033563ae98294b4a9db1bdcc2594ed2b2563a691081e120a1639e3808aa2a5df0f0c97758e585424942bf4c2a52fd16006c008532a53b15441e2929cb1c71e449b5477391ea1dcaa82c3c507b65412439c8730a1963862f08b48b1bf183491f539385460f0c9c958dd8bc2569a436c70510d94ce62a99338b1b7043c26758d98ada4f52c6bc70325dd63560ca97a4b1a70f54a2458d18b0e499ac67c451052e185abafd52b049a5d7ac66c66726cd567e37c86510bce567ac65c6510b96566c3a958c98d1215bc3b657278ad65c9c46758b188ca62c2c63c3ef0f015a9e33f868117cd363e2f385e11b1d4e7633e85790e021db2936c40d09e116ee33186032d4e49b42dd939d0e6d5ebe2e797aeb187042c1a658bfa98a21f2c5bc2c11fc5571621095c5253d5ac622d96b0b16b415c0ed910aa4e3153c93858b38a9e5072c58c6892839629e33e941cb14b11c49205899886e12ca938c661016649c23c3c70b0f0e4bb2c49c70126dd621e2a894aeb0fb13542ac8540a7bf15a49ef582581c64a1425c8436af93) (ReplayFast.packedGroup 6 0x1484374841d322e3a746348ddf1c460fdc321863925c61b6c373820d041e1274bfe8ce102fe2a02290cd8b1bbe388c374841d322e190c31c92e3060e1b6c77583ab06ee2c2c1e58a81170a148472185af1d05390e31c86430dd216842d38451324e6614af0832506de08b4b1494951da6666a290c6a306ee107436d8e431d061ce430585209dd71ba4cd34e9d883a1ba474e836e9da766740e981a91b4d3afe07f96fc9d3b190c31c92e30dce1ba42d185a70b4a4a941b4832506460fdc06e820f041a53ca741c41d0db618e431887370d8236522d7c5af0e75390e6c68376893b38fc723831d093938fe01f85a70b4a029408d80309c4718e4321832308a23c6a6efc5df083a1b6c1bb997f0e6e36363cc8cf89b17042c5e4481f860e58c41e68d8d103e0fd46cc83451d7d207e1bb8d8d1b160c1c1e69631077e107436d85a10b4633cc6758b85150231a467c87070bc20a8c1a7839f107a4e5498d825706fa377c6ce8737103e1cea6efc41d0c72190c191832507ee58a4106820f040e369c24e81a91c3136366c69631083a1b6c37485a10c62169c3af83770e6e1ce4c9384eb06dd362e18383cd083a1b6c31c85a10c62362c6c68ddf1dc61b0439b997925a23b5c64e84851b21377e3188d8d0ebe58c420e86db0dd216842d3992706de0ddc27587389b1b1e4c1bb4d8b883a362c7848ee29b170c1c1e6841d1daa0fd4c858d8b0b42168c3ca860c9b1710746c584511bbd362e20e86db1dc6363439b8d8a9bbf58c436d86390c8616842d185a7324e1834a0593bd33123a0a6ced9852ef511462d185a7052209ba183c10b1b3a3bac6ef841d0dd2190c1dd8ed308a2168cc8b836b06da27f495283069bbf107476984510db618e437386430dd2168c71f8e23322e0dac1b692a5292a04640e8820b040a083c98a8e432ffa39946ef8e9d01220574079832501a62ed45fd87c502fe1fd410e4e9d8dd216842d3991706d60db4a74997c9c7f107476986e90b460df474e92a506d51146028805308a13676cd8810b083a190c37485a10c62169c1b5836d04762f2467586590bbe649cb188cff0cae668cba682eb295a22541968cf91182259e33d86a68cb30ddc20e997a8c13387471885c71c4d127671d8e1506fa38fa183d49508a1042e2d185a705e209cc08583f512ce3a82085c2f10c861ba424e83070776168c2d38273083a1b6c2d08ceb137e26f41bb86091c762a0432c8e5d02165e948b8834532b61cdc2c8873a8cb365e40d381ad035237f47558daf09de041c16d8ea522e20d14cad8eb0893b168c2d382f104e626fc4de860913fa0fec750430785e2168c4b389bd137e168c2d382f104e63a8474b83fb0cb20eac1df841d0db618e437485a10c6216941bb849d00625e945c28d99060e1b0439c845d324e182c73f82bf1b5e0dbc084816f2d1512762d185a705e209cc75083fb0cb20eac1df97a12f4a0c1e2d18cf30e0e1a1c1bb85a119d60bc42d382731d2e36743738b851b320a843c98cff0eaa4cdc47392e1272a0c1c9a1849d198e543c25b8ce13357118c65c57a186ee168c2d085a705e209cc74b841d0db61ba439b87392f4a2e146cc99270c1639fc15f836f1b5e0424b6946598c861ba42d385a5077606440c689bf137a00c2228ce2306fa3a7220ec4510b42169432c841d3342365426299ab2f42022c21159a18a364d1a6cacd951e891076cda84510cb216842d299a107260e5420e95fa9b33366467c441d8cb2010c20e84c7137e023acd0c0430dce16842d288470f3666accd08397011601d42118563317966d61bb863132c566becd78e6caf4318e431893472c561b026cacd8b0b42168c67a97a11b2966ce22184411e6566c62d18cf2abfb16842d295fcb35f39742e38e78b35366a47a256f18cae1bccb78944cab9b05d43988396a9df168c2d395cc9e3b3c742d58e888cb31964a7799ad8f320ddaa77d9ad0cb2114436d86390dce18c4360873529de58aacd6c65908a266ae0ba86390c62146cb15858d0d8166a675a85c71e55669e4fe9762a9df05b427a46598cb23c26cbf8cf88cb3169c2d08659052a0954b18836708a21b9c7a28eb90f353c0e14c97748cb333e4cbf8a8108a23a4478486e90cb23c0ca7796310ace642c1e082c318d203246e3590bac622e12a77c4511e1219647818a810dce190c37486310f36289c39883bb09e2162c2b18e792c9a5d840e08dc68cb31b9ca77875d0cb21e6aa77c6e706ca13da749cf451e3e16ac7494f0988a216847a28f1f1d2616ac67549fd831a064498a437786ee33f24b3c60917911146a77872f12ce11441b389fc944f31a4c858cfe93fb18c43b08f090c8618c467f99a315020bb41e38b8488a353bc14e84512bc257d4cc2932b0dce3ae24b3c4512bea661414e95e1265653bc373865986ca3ae2228d62308a1182632c8c2488a353bc30487330b46169c14e826f0dce16842d284c50976133421184513352669c2d180511306289c4b3825913fa3aa470e85031d4d66a62d085a529de182431c84c508461b9c14e84cd0c864b8ccd3d2d51d71669631c8643067a040c19256238b42168c22d9622b2e731a41eb8c24a5a31afc96855e58b42169ccb9481f937a26fc54085911cf2207caf2875d1e05668e4df86430dd2578c1dd990b18d166862d085a5011a667e2628422b33b))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac0218e190faa1f0c40180bd017603e40068e5f047a2f3c7304e199bf2013c32186310b4621f4b988e191cc2664c0b495ef259666bc526540b853a4b529a3cd9d08a6259c5528dab1cbe03e42d085a5084611ec2768d8b1bf239846988159017a1f043e98132954b16842d382b9324e667206ccf090dce03642c795fd09e636746f78e3f1e7a37240db8e58952b12bc96d40d99e1216842d284530846163ca799347098a587a05ccf09017203645528a94a77b193cbe152d184f20b0417c958a954b3c2455286e72bfa4b429dac3db02154cee0a78524954b3c246ce80cd00862a9402881191da64ed2552cf0909da168c24d92db0db616842d28453084618e43188f1f0b26586c26293bd33421df40858689153e2a945508aa30cae5f0a54ac5a309364b6c736849f1ce9036605c8f0901b22a5475d8e6c952b3c242d085a30b4a114c2118ebb096a164c26293bd152e2a54cd0841d1e513aee2d085a508a6108c2d18849896a4b6a06cc0b91e122124a7986e72bfa4b440b580d90b421694229842308f654740e887df821a08b206ccd9d008e03346e3844301b236c407a82870fbe3b4c6ce8da71d7636940a798649d7736746d384250c7219042768dbd0a0612cc54847df81ea114c6ce80431b523aec6d381e72cea1f243e987df28153aee6d48097050e03d4221810d008e033402893b302ca4ed408881191b4a590c0ac8db325960a546d78dad05f208c406b95590f9b20443e640d99b3a371c22980cd00864cec6d480972ac6036403180d50f921f4c3ef940b1b4e01449da852b023236cc0ac8da481b336746d495632bfa36fc22985a10b4a108c2d180d905e23aec6d785c7060636e4af08205096a2c7aaf0cda92ac6025c6d38dc50fd7149c28387eaa677109499d40d99b3a03340218da92ac6025c06c87c90fa61f7ca058da700a24ed40888119025e3692ab1c1ef1b894cee2d085a508a6108c25a858f2675543e35c8dc8a81721f408b8da52cc2502aa79c5a10b4a115c9de8422a81713b46de53bd8db616842d18593098a163c30688a90e71259e2d085a312cd21262d085a30b4a114cafe8d9d084636ac23d8035012603c405b951d0f821ef40e887c501ae0bc442499871cba0be44b38e5e90931f4c0238e790886212473784ed1bf221f470c959d1cc2056414487b49093110c02386e70a1e21242798e6106ce396c1419721292a386299dced31e3e2a4298dc6e70b421694cbb84229cd3195c3798e68a61705548b8c5031b953cde7848d9d8b4216942299994817302e48b88d9c9c573cdc79285071c5545c6373917125a3163c2795171abfa3c2227ec6f30cae13f278fd5eb1dff3bfc27f85011c4d3bfe79185071c513b4e0b296aa9b3b02e47848d311bf134f602881211da534c62d085a508a657f42118e71092207246d540b99e1234c427784ed008e16842d185a508a6108c23d84911a7a4b6c7988f371b8a39d47938035012603c40e684411dfe0d941b48ee11d1e058414087b500de1f04440965d01723b2415c84c50b26145c6ce92bc9a7b16842d28453096a108a698cf0909de34c473885931e7934c632086e70a96150478484ed0b42168c2d28453084612d426292db1a7a39bc736849f09fe34bc6988d331a6a1544327867b1a725f0cb358d369a7b1904373854b0a821b6c31c85a10c62168c2c9961b0efa042c6a285511e3e350469f8d3d0c9e19ec2f0998b0d493c7e24f8f2a9e133c242c68f1e9e13582c2c38f1e9dd7046498a4ee38386054410f4e3f809e38fa76bc5a30b4a64ea769c5a70b4a00f4c8d4e9d851a0c4499d4e8385720d12721c3152ce1388e0828ddf82e25f1a6ecc0ff258136560b8977c9b170a74399997093fb012c13e87b092cf1af49de481f8dd265e41b6473785c258a2383c3db1759196607980fb1bb112761489970883b178cb0a43379c3e04646ff4335809e014c195410b984a042c1ea841d0c861ba4c8b833507ae0f8c5858c69137e27f41de4335979266d408583d50c72190c2d1849d254a0c8c19595e506720cd419b804f1b161e6c32c872d2bc24cac2c3960a8d771c1c353449d893a1074374836b077e66d42d08cff19d6195c37986bb065a0ce467c89670e0f4c2cc9646bb984a042c1ea849d289231a41ec8b0b083a1ba44df836f322e18e432185a70b4a0c9c06e81350061127620e86e906de0daccda810b07aa18e4321849d00a628741938e3f077a0f4a24ec41d0dd20dbc1b599b502160f5431c864306460cac027849c8a433b8c1bc8eb0893b38fc46d83d28217042c6124307840e08b2085c37702162f2424e881f060e26fc3838737137a14842d18cf30b4233ac67f8657143a65e419683bf083a1b6c374875511ce22bc4b38cf90d760cec19e873b1b2a0dbc0b784ed292a5b447528ed706fa18226cac41d0dd23b8c758837d06de525471849678b4633cccbf89668e0f168c67987070b4233ac40f8cff0de6195c3a0849d065a0c1c1df859718d20d3c3aa88e711ca237c4578ef1250264641cf82a3170a0ce467c997f0d4d1cde6c58631143a669436d841d0e6e1ce4cbc86e92ac605bc1b74d8b883a16842d18d8b0c1a36526c5c6db0b42168ccba8736943b168c2d385af851a09ba290ceeb00a618e432183eb143a3baa24ecd8b0c72190c24e832508a2196224ec3071b16) (ReplayFast.packedGroup 6 0x2e20c4c5a10b4e589ca7493be8203040472140dd83525aca06bcf092bfa037437384f30172035c01a80f7038606a40e08f2f1c9e3be40af8e3f06ca379c76e804703123cec1c8c4490e2e0a242fa4189817203740e186e71e12114c27981a91c9e38fc6f3809303823be41b28edd01ee16842d2842308f6259c22883691d8a3aac7408e8d05f20afc962965c81af03743738f0908a613cc2d085a508463cdc05c80430b46169c6de8dbf02be06b40e28da91b6e38fc08d83651b4636cc02380f30992259c2288369031236c46d78d311d0201dc17c80310122179438985f5072211044168dbb0f8a4b6c24d80d68bcb16842d1950f0c1913266d98dbd0db616842d18dc70e76112438b82890bea1314510841d142506262d085a31cca184a06ec6e71e12114c27985a10b4a108c79b85a30f7a037422884c9031227f42f286130c224b54ccb45e59e12114c05c8daf0096259c6d882791c6a057c14b8d311dce110475d8dba83133cdc784845301ba259c22887bd0b42168c2f286110c1a09d414b86430c620ba43898035017238d40af85a10b4a3c24229842308f6168c487804b0bea110425a92db0311243e74b8e7f057e29220c4cec11d120afc11381890179179678484530b421694ccf44c98992661206ec5a10b4a3c242298423098e02e43de815f0b4216947848453084611ec37384f31e6e1b6c2d185a70bca38d4487826f29de09d439d8abf122a037495a8e192c0a36ac71f8a5881bb02e479b85a10b4a3c2422984230f7a1b6c48794ef0e762afc2d192a51a62169c1378275011209cc2f28e3502be11ec37384f30086046472e81430122037405b891114ad243e2f286e71e12114c27985a10b4a108c79b86db121e36c452a8abf009e1cec1c992d4921f589c05c8f371c6a1ef40af85a10b4a3c24229842308f61b9c27980430b4600d472692b51c32374c3d8929912da0ae405b96db0122243c09a9314921f16842d38077009e09546fc45e58f7a3cdc2d085a3143a38a402880551226243c48486091576140c2f28e5f1b7538a63738f0908a613cc2d085a508463cdc02186db1c52397c55f986b0e75397e50e80b90f7a057c2d085a51e12114c211847b0dce13cc79b85a3006a03dc72692b51c32374c3d8929912da0ae405b96db2bca02546fc8e3f1cbd393605c80f702be3c24021811902c639740a1809103a2583a48ac9151d95295e52b92b89c531b9c13a98bc9b5700d42d092990f6a0ae415f87c125a65acc71c4abf9b8e24562628abe922316842d284530846168c0268047121a24446f18deb0bc24b6c25b891494af112452b8dea94b300d42d087b525321f0415c82bf2db64b4c6ea4a578b4216947848453084611ec05c85a31c32112496d849b1cc23cfa52ac6430c720cb419285a10b46371c6d18daf05f2295452b85e1098a29624fec4c52be91ef62d085a51e12114c211847b0dce13cc79b80b91b7a03dc73887bd0f8a27f44b38ec31b56379407b84511d520be496681d103b638a26d5cf0908a627f437384f30b421694211847b1e6e36f405c80f71ce225b43fb804f020638fc7268e6d1cde05346d5829d265539be08f80b89cdb07440e98e29a92a38a2732d9970c2127f63738f0908a613cc2d085a5084611ec79b8dbd017203dc738896d1cca00d47998e6d1c3253e47548e6f13f939c605b96db012a379471f8e4c9cdf36f432186310b4636ac1b2836705da3bd474582c3149939b679b8dbd1cca3ccc79180b901ee00d42d085a51e12114c211847b0dce13cc02180531cde37940818e3f1c9a025405b87c11cda62f2737c0f7006a168c2d396db0f8209bc736c275051e36acb474e658b4216947848453084611ec05c85a325b62a5424d8de51e6239860f1951c9bef37dc72781a71c1537de0d681bf1bed397e72b85a31c9a38e470a8039050601246e58503256a392a72ec0511dd5396e0e980d89c6b03ec07b8db09c3366cc79184491e5137e669896051bd637946ea8da31b9e378c224815f050603dc8b84dd3809a012c7534dab82be057476d4d31807200d46d64abb9e66592c7944aa59c62110c7134a6794ba0d5453340d9822e1f6a05cc0b90b26036205cc0d901723c243738dd315762a94afe934709e52a962d285a1157613bc7388e3f1c6a13b47378457084611ec2d18d9d0d722a5495789671b5618447368e611cbe2a940db8275009a11040b095629577013c22981031a6237e4c358d9d1b5657f47388e3f1c6a06dc2768e6f0b462a546988e9d335e39e436d8e610e761c5c55d4df99cba34c4afe86e70dd213cc5e7836e9a63114c0818d9d2bfa397472d86e7333a39946fc84f31a623862732cd9d0c8618c472e82e9333a39e42d18a9508a657f473881030086190437384ed1c7e53cc71a85471cc205b496599af1726149c73a4e5d9cf2013c02186e70b42169422995fd0206108c72e8295011e05d4c5e4e5d8b462a5473684431b3a36ac01a85a11cc2562c15c95e525a6397c72e80f9058239941b48df91a62056409987d113f9562e73082890b462a547368443009a16842d28453084611ec6ce8dab29e613b46fc881f1a62056472f956381f24a62a79c5a10b4a114c211847b1b3a36acafe8e710dce39bc2798e3f1c6a06dc04a80bb0f8221ec20840d98172036473d4e1989da16842d2842308f6)) (q (ReplayFast.packedGroup 6 0x1f5440488032dae53ac29082b91e05026606b804f007a027498a811101723a7419b85a70b4253a402b806300ce0194077800700761b6c31c8597093612bc11082611e5238c47588e571d2236841fe8e5d0bea07641188e110f0a3c6c0d3810b0ed21dac09787cf0faa215c3f3879d100610a404d8099254e595c282856b116a16b40c3839d0dad09862d380b90b4253a419b809d009e00f498a811101ae126c257822101de11440ec826088a33a7400386db0c72190c37485a31c7638e470a8e4b2ce608c42fa85c710ba1e141de8e4718c2204408583df2ab109862d380b90b4253a419b809d009e00f498a811101ae126c25782210dd21b6c37397fd1d3a01940778007081a18e432185a3099217d43c283bd08a2042c07282f10cb23a942d58f1d2ce63a1c2e3885d18c220441ed82608cb3168459b856b165517d6107831501c9132600385a10b46386c30496390b56585c6ba445181c6169c05c85a129d20cdc04e804f007a4c5408880d7093612bc11086e90db61b9cbfe8e9d0436018c31c86430f0a084c1de810b1cba11447048ea71d12069c79586bf0992200cb2044c9800e3a0cb8f4451809e00f404e9315022202e474e85a70b4253a402b806300ce001c1fe84511bfa069c75a84c90f9e215c21484ff0b1a3aa2264c04f007a027498a8111025d114600383fd0b46171cb398c6110b2060c74383df07b62ea20c1c007007616842d182310b561e7c0c18d7484431ba436d86e72ffa02e474e805701de001c01d86430b42168c7578e8f1ca638bc7938f3f046208841fe85ab0b8e59cc5a18d7510b2083c3cf83bd0306326219bc45b12cd08860e881d701ca0c5478b40d781ae074c0ef8e5281af02e404e804f007a4c542d385a129d20444b1c80d71d3a018c03380ef000e0cdc074849b095e08847578ea707fa141c05ec0bd027d088637386e9027204ac08880b900c603bc1109607027a3c7c1be96d305323b842838ed88443019c3f0873f10b61fd422881ad044111460038e532d2e392a19bc5a701721684a74809d009e00f498a81110dce1ba409c812b2c72035c74e806505e20c5426487e308a2204471d8e39066e5b5a264c11101723a74027806301de04f476b84c907020df47868ed52cc20a640b693b71e1d13260888ea11d4e0decb308e991d520a64b694451835a1cfc3fa8220866f169c2d094e9007a0194077838106fa3a1c76a82310532588c0b6825d011e3c6c22685c71e19035e05c8e9d00c601940778e8d1d56393c11881d301ae03a417883151e220e0412dc25b0279035e09c806300ce001c24d84af1c563c9409f83fd017b1f8442d8428817303ec32c8e35013a02e4b1c8ec4817303ec71a8659009e0cdc05c80d701790cde0df81ad1bfe578c71e40d783be3b2205ec0b9009e00f404e931502223b2411087f50e7e581c2838ed71d8102e6027803d013a4c5419b8e1f1a7a38f476481a703b20116aa587d10fee0882003c0b91e12035c27684e91b3a57cc0038e35008a055cb4f80b91e12035c27684e92be601140ab8910816f25b43e8954d016d011678485a3256a3c2406b84ed1c1202e40038f0901ae13b46ff80fb09d24c6c23d85a10b4e3674af98da5008a38446c58e0102ba089c3fb896d017a0ae415f99271bf5011678480d709da13a498d84511c02131c02244518886001c78480d709da37fc1438d9d1b4a00d405c84e92be6013407d84c8808b001c78480d709da37fc6ce8da5017213a4af984550086190c31885a302ea4b2c6fe85c7008a373402793b72bde0a546fd82bf1499011678480d709da11540ba8043259637f42e38da5017213a4af980071bfe4c6c23d86390c86168c06696db05f20c943e08963101a023caac8295046237ea003cf0901ae13b422a8043021e259c0038e110bea3824022828904fa3804b518dfc808b02e40038f0901ae13b40228e0102ba3cdc6d280f7006a11544b38e1108a201342218ee6808b02e479b8f0901ae13b40038da501ee00d422a84e92636259c708810f08a211ec0218bcf11163734028804500aa5b6c6fa8e090f820544a9c40079e12035c2768f3701721ba400380f701e6368c5e7881f06dd001e22880070f821f4c05c81570265001e78480d709d213b498d8f370b4624543d88007109236ea003c9150f62243c05c81570f7a3c2406b845509d213b498d896708a211ec02180dd2db602dc04880070016590c4fe969d14260144cc993150242392a509c5a3154a2a546e749fd9e1237a42d18a951e4d24563de8f0901ae115427484ed26363cdc4b3845108f602e40218dc701ba5b6c72b8deb009e592479f969d1c611ec602680b902ae00dc2288443121e1ec4488c7d10265243e78480d71e6e043c22a804305120a0c13e890f1b665a8c6d7490f9e12035c22a84e909da4c6c4b3845108f602e4b6d9551057257949df8e9d1ba91ef678480d708aa13a4276931b1e6e259c228847b0172382c6df8f3b0bea055c07b8f25009a110c3de96db016e55446f3800b05723a74b2195e5277d1ef678480d709d213b479b80b91b7e03dc705815708a25c4a2facf0901ae1154cc940dd81ee552ca6280dc8bcb110c9bf44c982ba3b9a228cf0901ae13a427680b92be6114495884c91c16071470244c99e12035c27480b9037e06f477c44519e12035c27484ed1bee) (q (ReplayFast.packedGroup 6 0xdfc2c1803f008627d42cb8a15281e1ec451684f719ea135433e8521140d165e4fa837f0b06165c51683290f0a33d4503867d08c650742a789168b2f0dfc2d489f508f6160c37985972f92281a2cbc03f003a1354c33452188c61534a0e437f8b0600fc020804300fe02041bf89d324c6158c2908a1486ff160c020804306fe165c4e5940f0b821ec44eb85df13a21bbc33e87bb0a96156446b89c88f771bdc01f804309f213dc28789c509aa1c649fd89c88b2f1d9c03e807b007e00f4019801d0082010c03f808124c6158c27c84c50b1a12d430b8a1113da10cc2cb8fe531e248fc8549227245e055c07b85f12ba10dfe2c1803f0082010c03f80810b520dfc2b1852189f213142c684b50c2e51b4282939f247d14163b385050a410dfe37885990b061bdc46d850f06fe234c46f95930e3a27441c493c3065224f44eb865b0ea6152c3e9437f938a160c3a1924b10de4c4c4e09289139216ac26993770ee21eec1bf896e91b700fc02184f90a9615642b289c913ae235ea2889c4915b4f0c4d547ed8bce28323d8c0410086198c2e1478589aa00fc02187848b07160c4de476b8cba58ba2c1c583123200fc02195412c761b743b587b08f0b158427b458390ba1d440e8869f00fa01ec01f8019002e010c03f8081045a23fc4568eb90f0a26cc4c2819b02f60f1446b83d328c64f0c3f684f709ea268430b870f0b06644c8a848d7807e00f48cd47ed807e010c27b87ed09e922b647f885d03a2006400b84d10dd613544ce819d133605f42b68551298214cc4c287ab078a23a4c958939278626ac42fc6510eb1217601f80431372159427b85cd10b31bacbb5484983de079c866481fa05207ac7fb47ed8b061df23e9c03f0086645c3dec6eb09ed1e163c294a50f6300fc02187a18dba13da3c2c03f00864dd4a5286dd0ed7160c27a4769a0f65fd488c46d7879a4f4232ccf6320ea06a4834464381c65c54b96460992f2503c4c045f58cae197c4a145ad87964f422d5c9c50ad627222cbca1b0aea2782290c9e90aea277a282c5050ad615a44f3450593f615bc4ed44c9873a15cc2b689fa88a3014c02786490c7a0caa209c413124615d448f44138af215ec4ee439d925e24942b58920866f040c19b439b8896631219bc44d095e133a198c035008e580a130c2f90661060e0f6964e81bf4bb4a1c843881af138437640c3800e1034b0540b9800e103406140998a02045c0f587da80af1624003840d0dce163c278401580ce001c07b80f3017202646d183371d3a371c6d780d71b760ff42e380151b4e015c6d4811703a6037c21687e52c0d037e06b8dbb0a0e371202bc00701ae36ec1fe8e3f1b4a37140ef85072d7e235a00ac0f7013202e419b8dc701e6368c74e8daf01ae36ec2e38057009e592400a4057800e16842d1804101be283200ac09901ee02e40798da31d3a36bc19b8dc701ae36ec2e386430dd2168c6d4801500ae36dc1dd8c6107365a546dc40df8b5636b202bc09901ee02e40798da31d3a36bc19b8dc701ae36ec2e380070b42168ccbc8dad0b56338a00ac0f7013236a405c80f31b463a746d783371b8e035c6dd85c701de001c36d86390c861ba42d085a301be65e46d685ab002a17d46dc83bd18c21e149da8c4c802b026407b80b901e6368c74e8daf1b5a08c400383371b8e369408a81a701ae36ec2e383fd00ae019c01d80250122060c6dc81d7002a1e8442f87ed2ce610b40c285691b89060e374820f280a0dba06fcda91b4a069c74e8daf066e371c32186e91b6e0eec0c1802501be36e41079405103e0daa06fc5a30736075c6308a2f0b8e037c1108dba83073a746d783371b8e168c2fa8db9073631842e38ed71b75026605c8a1d01e602640c18ed71bc6001c05c83371bd6169c2d094e91baa16ac03380650db6168c6eb85c704c20e746c385f30e6a22ac35f92a91e060ae4b8f439d8532169c2d094e90dd21c4c6f786bf115a53ea130cde51bd61b6c2d085a30e76376c38b8d86830703cc04c8ed71bc6001c05c83371bd6169c2d094e91baa16ac01e80ef0b4611640c18dcf143a375c2e38a0f1116376c1be8c4c830711640c1800701e6026476b8de307fa02e419b8deb0b4e1684a748dd50b5600f403380ef0db6168c0288169011e0a346eb85c71a920984429841308f6133cc71885d1bd2042c2ba842c84c32014b2b418381323b5c31c8641096502f603180670179035e2578220813302641778007081a013caf180c38dce13da04dc703069e0e9a04cc04f007a027498a80b91d3a0cdc2d385a129d2015c07786db0dd2168c06b8099270e03a4178831511b6026c1108183018658ec73f8e891d0e042c2e38c6107b630720c1c111000e190437385a31c2a386c70e8e270c1258e411883fd2ab231842a38183101508862d185a50875030e003809b0b560274077809901d202e49c3803d1d3a1b6c37386e90b42168c72e97fd2c763b5c08580c30442383c6fe82611c11088604e93870db603bc074963b0216001c2d581d1009e00f498a81111d3a0882130c8010b8e35d2061c0c32c69088603180650b4204bc3e787d50fce200cb2b82411c763abc00688010309026e05c809d01de0264074831505e2035c027803d262a044474e83370b4e1684a74806300ca38c47588e571d223c6c72e8e11034e3d1435f812f0f9e) (ReplayFast.packedGroup 6 0xfc469803d003a0d3400d807f04d6010c03d89bd12a225ac1a783d700820e249cb89a52f761cbca1c404180860d344a8803f92d6217401e803f00820dcc1df990f0c3501ee00e89bd28ae26aa021c017130900f600b834d00f600f400d8041008601fc03e894f1322170c1c185c128c6198c1358969131224dc1a38993065e0c3c4ca85f911f6318405982591f590c3e00b834d00fa253c021899128c624dc02085c30cc6264c19786810b82177c326896910ba1bbc37e930d2b0a152c1c487d280fb010c03e9463134101f6020804300fa170c4d0407d80fa24e2040c61b271e493a03ec34310ba0f0c1ce885d078616b41a6801b00fe09ac20f88bf00fa02041eb861b273223ac39486ef061e2852040c9790cc625f203ec01d00fa01ec03f80810d461a0419786a70a0a177c50d8a152f76160a20fc85d24ba1e9c30d87290dde25fa1cec0170082010c4d085c10cc617e42e689aa8687217402080430c9a170c2fa430f8082010c2e085df0b86198c42e86c90dde107c67a883d0bf24e544be88a7143d005e00e80171379006640b88e70eb1005e01f804124ea0f2c1a8834d2ed60d0c00b83ef1072254436b8938802f0d0c03e8019028601ec01f804124ea08b400b834d01ca0d44bb5807f003609ac1e5803d12a224e447f896b12320cbc4d5830f073a269405982591e9e3e4c0ed8f7486870d44bb5834d007e010493a83cb068601f403d80170f5e0394116861712a223fc48c899901a2406c01f803d1ea206ec7f747af86a25dac3d787b18f1e631a3d7c3510e165daa3c9c2a107825eac3d7861a8f1b40e48eb830323511e162b4949e8daf0cbc4d5462d83c207cc85f46178e161e3c976459789a614da1cec39d003a26f44cb878d0b2d17361a6895112720cbc2e646098c9e64322e6c34d12a226944c2896b054a4f022c1c5830fd90e761ce87848b57096497a45838bd6178c50f437f8e8a18b200ec5ad115a16b400e837f13560d3403d807f06961a2c3b3803d0082160c49c832f0dae26144b583f530c64e2c8ce45838b5a00741bf834d00f601fc1a5868b007a010433997b3263e0ba41df8985053e56444b545058082010cc0485c10c9a5d6200ec01d065226e2141c66505050dfe00e89b885071e4c3b0407187be21ba019c3bf05c9007603886a3007e00f4019801d0082010c03f808106fe21642c184f90b9a14142d592630c2e12d42c698f1086648fc8d18fe52152489c0ab922f050603dcae845ab807e010c2c184f90a1e0dfc42c85050b9a01c433e804113a61bbc3dd94ed0bbe17044e5458386fe158c4cb45058b5612d4282437f8c1201c4328867d10b2160c290837f30da154c485437f8dde1bcc50389ff0b9a0dfc485854b12820f1c3ac458390b200fc02189e90a9a64fc3ac86ef077e27d42c1982a8c13237c92588590c124d344b98071269a235a304c0710cfa0d344ac852112b901c603889f1069a01c44b2868b106e148442c8a028b071bac75c407180e20d343d888ed0c12160c499460980e220dc3d888ed0cba1a2c441894313220a841e18608910701c43d888ed12721bcc4418911078e23ea488c6f311061d5446f924b269a25a2476c03f008249d41df834d134225443aa88df24964d344b54071807e010403883cb24e901c63348071130a010ca3188370cba0d344d088ed12a101c63a8803f0082010c1df982b06e64e8c37580710e6213d2487c553307922b61f2896a8d1f1a3cbf7486f854a650241bd17f135518261ef88368b0725844a7894b0de6160a2d6c34d12a1165e33380708b071c0c97743838082010c33685c286ff01040219460869b0e0c1bf886f06990e762b285cc86ff0dfc0218583008225e4304897324c63cb44b7897d0cfa14842d6434d87060d344d0837f00863cb44d5434d8082010c1a6839d142e51844a4439d873a26821a6c6a30b061c0c03d807f05720d344dc88ad260664bc1f38597130a4bf448c48ad8caa160c478925d0f4e64c402089a1130a498c9e88997077e1d642a988fe873b160c33e80430082498c2e1866f127e24f4290885912810e0e1c1839c89931c342fd8734873b0dfc2c1803f0086173475c88590a96158c2b286dd289a28244fb89d708c6507433e86831452243c511438387060e241bf858300fa00fc00c8017008613242e6851b1d72051c42c8b350a0a0e742c580e3042e08441f5967c8993237c925837f0b0600fc02188ad0a363ae43818b350eda1e6433e89aa87070dfc01f8043070622b42e68eb910b2152c2b1856509a21bac2c1870311be1324a1b899c8993160c46f85ab073a13242b5899c89934a049ae858313d227dc2318537326205e4bb1898c873b1d9c03e807b00fe02041ce84c90af227a2456c37f11be492c2c1897311ae25f4456868312f61c34487c5fb11b7146c3cc87348707237c9258583070624d44b993c312fa235e33e88ad9fa616b642c89748707237c92588e5104e0dfc2c187030b5a0f6cc97834f268a0e0c12b88ad128e0c3c4a245ad930a16b449c48d380fa01fc1cb486fa81e26822cbc9992626266a1bfc859133a1e142c1859706fe266c2b593e11371216601f804309aa156427b454989aa15223c2c03f0086159442c84f68b2f0dfc2c185970a9615642b28a07145a27d438084d30ad614849a5867d0de633d43d88a148b2f)))) (q (q (ReplayFast.packedGroup 6 0x37a6344877530622cdc3818c389bcf0a8c330837e9bcb0c6c9b4864a9bc72da41eb8b609bb70f7c1ed8b549baf0d441e696f69bab1544c8e4dcf88ea11dc018425586a609526e6c5652515371ea6e90f884d703b40758027010a09aa6dfc2851dcd36f615283df0745281e23a8a069b771bb4278840d000d36e62138db7aaca22226d9d6f5325d36c6385963a9b5f1e5cad844fb8df64be444e94b10b9213ec38c43b786b206341db4dad823606725e5c6f1112a2f2a40cc2a1103136ae2b095e89b53153c8a54da7852e0a741b74da5a86e237a6d1d8a309e52ff6341867d17f9157614c829505c90b4e08482d30a5f0284b6a451f8bd6193c28f852f17921bdc2ae8bbd319223d445795748abb14bc5e486f70a3e157426a895d1182225444e95728a5f1e2cb998da31779147e2d48bb90a5e2f243c597330a3e2ef2297cbb9251214bc5de4da38b52368c9eb8bb69b472efc2318bbb1b462f2428f943917722f042b487ae8a5f368c5dd451f8d461a74a1c878317422f045dd8bc30cf6134c37d8745177e17ac37885990e26637c2b68acd07de2eb41a7852f0a3e13fc45185c89b4719f47e9959711e91c1ec7c87071741368608b81e703093676659832f176d35263ca94189a7b1684376425b91122234006d3991279002e13c92ff0f92034c005800d04b534c61f7947099330e042864c4d87be53425f9c4630a9e14c25e7c29306d52ea60bf945c96db1b541d045fb8e1a1a3c2fd84250e6a143c2844b378d0664ca59ac78b24d218bc3be491182fe15444884ac588c664fc2a695a4957f0a2cbef42c98ba64a9200cc65d078e154c00c82c895770cbcbc54aa58e8a618254ac41b026a00c2234c469081529660178a57934a102a52ac463283910d632b84349497092447d84f0945f146c3c78a2d8e161ce2514c6032925289608484ce9447154c9154a219f023f742818fd8943f027c0cd4a1d88a6133a2d9c6570b6625f250dc3ef26ad285e01a803b08c2194c2404a15845208ac0474a11ab4e4c64989450b8af204ec2858a109427109c87f498d87ca2632508c579252928362a8875925ca52ba465c66f05560f2cbd2825316ba59322d9c8cb007200ec21ac6f30b6502361388273011a00bc21a48698e0a109c342856908ca134c43484a0802f005c9db4a0b802e656a504c017329d281e00b97fa9407005cb6849ff802e65624fec0172e9527ee00b95b893f3005cae249f7802e62f24fac017250527c600b97488833005c20c4193802e064a4f6c0172b7527a600b929e93cf005cade49e5802e3c124f0c0172765277e00b970893b7005cb81488b802e222a4ebc0172b7d274e00b929293a3005cab849cb802e511a4e4c01717e5271600b93269383005c990452b802e14aa4dec017248d26e600b93489367005c99449ab802e4c924d2c017269d268600b9244933b005c9654031802e00c2047c017011d266e3a7874d033d26662ba8b26932f1a2c4aa49958a9a29d24c9c5530a9e337a4c8ca0b13f227944368a24931b09644bd498996da2e3c1e28a4a930b0bac15682ab03352606348980492ff02b423c497d8de64e124bdd2f5263260c24bcc27128e60a4439e46e38dce1b74371976492eb005c22c939a92e74f140f981e121a125be0a9813c92d705fc94e49398d0224e2452c65f114916ee2dd952a84c303d413040b781ee02da4b4c0f71dc5259e2b4989e92cb1d04c7249638e824cda1d3c701074d2586377990492bb193cc7949598de250524aac7012e4d25463a297e8926f1bcc49b49358e1224d22ecc63d0bb121b6342886c929f15b4a3e494b8dde632a497c3d72e9d2056378892e88e7040c40a407f86a201fa020c47300811ec638587b092930fbcbc249478cfa5a9a4a2c55912a9250e07892cc928307fcae0493f8e8e5d4a49ec7472f5924e632a9582926f1d04a40493589a64ffa499c7412fd524be37b9506924b0554a8649218076574248fc6531681246614295f0922f0b5cb8b40d583ea053c089850701aa589248ac915230e465c0fc902c922b245491181e120ad24560f281e3209124461e293dc921754449f348ff878a420a47dc017084213649a79325017e1262476d10703ce414a46bc113029e556a469c55327cd23261e696fa8e3b057c0ae871c819f118406784a2916f07840ee9008915b4f3c22693ac914b0a8c1e197390e51220e2428b068b77005c34a92a50e1a17ecaf385bb25a50eb61e983ad06dd21be2fe93c890bb005cb58485b8a0e37ca214c01b158a36042a78d2a8037006c2a9854d155503563e5885b01aa003c214485987fa10fc20a483983c6087a41bd6c92c7213e240ac4af01cd1fb60aa8dca85bf5c8c06282df01411f4e150832f11922054bd547bb810e021430a47af8df619fc21385e70daf17242fcc8a5094117d600b86dd0e6a2cd414e943e8b9b038c35083eb282516b6392952e8b07134c2b485512b4514162a98a30883f154451842238cfe22bc4358222873b11841c1c67f09410d360528f2086870434b7e430f85fa0be48db42b3a06a40c417b904481c342640dd8fcc815f00a401681a280ff0f2c1b5407d820654c203dd46d0345010e0aa813e80830acc07080ae807f20fc9cc87ab11d614dc30e8758807b198c30185bc803b005c02888b680372a2c2a88d12802f005c1a68951130a) (q (ReplayFast.packedGroup 6 0x45947ee9070a05f0da41744ff59fea0842419c15d10653f8626a974728da62e27e5d02f12b13e8e00f819a947728ec7d18fcb038a3f827d1c1c10386485251dcfa322f607348c84959947a28ec51b8a3512b22902817d02f206206f40e290a4a06348540df9096a05f45ec83f81cb232140ae31a947ea03718bcc1c4fad934a3eb27b1cf63203640ac7ae81cd20f53d8e7b181c1037a07147b64f63a12606fc0e18f62a057072c81e8f9ea0373e6481e90749a2f0fbc10b4ab18bd6179c68b48598d462ac20acc85902b12ad63a581692ac12ac65588ab485c7113c21c42d185a20b8a7fcc81f16863fe2809c5e716054026a14869f30a9400e05784229ff33e8c8c8902b232a5a4c88e4ff5813e59f27a9c1bb037e3d4a7f7d69b042d3f760e48f949f7b3ef45c04bbf85365d9a28fc51f177d39f61f08e7c9fb313549e7974730cd3ef65b2848516d53b267648b809f7319f4cc64fadb23e00c2741c3d91d053ea634f83249f4f18d4bf24f938ca2193c6744f7798c2178462f4f759ea20cbc5c04f6797720cbc5ba4f51865e2d945be975b16d5295e52b80309b2f426c6624d8f82d25a6a6c4cd8f1b2e36227a7c04d0096011c8174f4585265da41a24f3788ba4dea799c037007600d47b34f31aede092427b995713493cbe0a8815d21cd3b060268ec082b3056482e815320e53c5e78b964519cd3c8e750905503ca077c87b400988fa002278ed16322ce07dc85f41a58052069278dcacd065e2b1a76dcedb03a607648844edba176077c8a647c18f823b6a5a2d02b1e3a433a5a1cf1b168a179c5a14f1d83e646126c3c5ed0bde17a46c34f1b8bd6638278bc5eb2c253c4680981db21653c3e85c8f0d83c63fd277cc6150c1a0a5cc054ef580923c32758d4290d3e500a4b4c1d303ba077c89c485982ae3bd23e0ceb11df2078c86e47b583be25a2004c0091e1e1ed208fc09303b6047c42c87f7065e57fa3dac03b0f6a1f0423e9689001e506a787c7c12aa93c36026804b21a53c26029828d011d18b63168eb19df23fe24b9c9732092461c0ed90f882b305640ab814f21813876964970f07e51fae0f587ea826700dc0ab81330f9e1f5439f8e1d01ee3ac486d8f092d3a437c2f290d89e1347ac2f291de9c3b3ddc7de8fb90a0e3872782c9b9250926464c8901b01e23e522aac5270aa93c0e88f902d03ce4342761c8491d853be60ed81df206d3bd60ae815120bd3bae1f882169dc72bac1ed8b0a97ff2ffc8cf4edd85260a641b74edba03642fc0fa91668c5b18b40ed90d6932303dc0798f50925b2644496493f8e1224fa5ffd65723552fde5f18bed17ee2b6c4368bfe8d77194437786ba9db31d5437995009dab18bcbb74ecb9b4e4adc30a4d9d9b3a2dca764c32f1789254e4a9832f12753b1634d97e69d873fac83381db20b5112e02a844b011d08760ab821c973317ac2f08b988b5316a41cd4ec1808e400a75dc0f501f23d3275ac11302813ac60ab92d902653abe3198433080e13da754c04926153a9e0b3969a9d4b2dec1978bbe9d43078c0ed91089d3f078c0ed90629d3b076c7bf45e5809a179274cc1ef012e061274bc20b26a13a463838bc8974f0f6c1ef8ba69d1b082ca4a427b84f63a34143827923593a3613d91a504fa472213dc27b05120a148d44859843a3a8c069482faa7e2162416c15d331d0046140837b2cb220b4417873f2552004409e4e8bad5e0e321dcc3b90061142e380850a959729040598aca91b319640e088d89d130bccbcf4e87836206d47ae4659a78e1962741c3e31759002e17c800a9d0306a40d38f709093207c42481d303b2402206ac49f01a939fe5328a31030229d240fce7f1092207a73fd00f215a07d488d40b5b17e02d273cc281050a467a414c2590aee109c4144e718cbe0a843a084650d1a39c445a888911ce4ee4363949a9ce31b4436295a29cdf09644a54e6d94b60f5c5294e65a03e5e9c0e6901c9cc3464c0e68fa49cbf464c0d990809cbb134ca0094ae8e3f0f0c151865f326e0e7a310c70909a61534310447f8ca622bc432847f0e3e1a9272bcc67118a308a729c9ab260d393e2ca817182e2043442e4e4d89a615b42994e4b94de1534723d28914e9390e940924b069e0f6cac34e3f8cbe650a71ed491269938ee08d94d89053034434683872eba20a4315930e9c73013c00b4e3595fa2c2c2b58afe9b9711240af8dca9c5f16dcb82967a849f1244084845302d65b24b91962d011e00a412795fa9c53057c74f4e278206013c0ba885c9c3f043c35e845b099d387608996809093075442443a782fe0e9a6edc7010af24a1a1d2c17f074a4e9c4674b579bb62d5a70dc23704dd298e1eb8a629c3304e47d381d303b6405270ac6310ebd38460d681a72145383e38186ff0e0230e2616c3d707be30b25abcb5716e1382e7058fdf1ede06cc7c74e0b9c16451c0e4906c9c1706bc0db90a29c130a94ac8448390ca120a702c0530522023a48cc15d12312f7e340867f0cf62f7a700c1c7038241f26ffc4bd0972023a6fec6350c5e013c02a84b29bf715ac2b78a909bf30f945294de79f9242540dd91789bc70f046f34b63884e259a19ac6370c5e0cd25abcb5707ca2d8a6edcddb1bc537de01d8039006a3ea26fac17f309137be0bf972894035a2cb4681a292ef42e40ed901692bf257c4bb892f1401) (ReplayFast.packedGroup 6 0x2d0a3dec1290b731a8c18cc51931b504a600b94750a3616042c780170b1a0c6409487bc8b6b2e645bd43cfa45248f423e8fe682531d2cb48869d25da1b6c25e812b28721a8c3d081290b6a1832095cde524b104a625584bd0a1e04ac052940d26ea04a2095d2ed0f42013c36d86dd0dbe5a44a1c874b1cbe04ac1e783f31c3a0c6c18e80410b7221645188ab59db641ca2dcc5b922390f3e97686dd28724dd407283cf00525064c3347bd88b20c6434e858d28723c8497686dd0dbe5a44351851b0b02163c00b850f0f424ad425997150c6a5a1c3af8ab50c2a0a448968fa902561ef41f94ab58d3a12cc31a97152d2250e42de92a51f520fcc3af83cf0f7b0eac7b18158879f397c72543198d46146c2c084590b1e005c2c6850f099e040c35194390f760c641e7943907724e840ac44558f060eac1f943cf9ec6461479183cf1e364dd40cf93a107a50f3ea1c83cf29263f621e7c19f079e442218cce5f126245ea13dd1a30f01005e2c0801681c303848be41599c963c7200bc0170b1a1d8c28d94390a1e05642c78f6c826704cc0ba836c82b3005c2c687630a3650e4287858f1fb904ce1b6940906e1005e2c0858d02b24bb436e86df0a361a8c6d18ecb0b1a056497694390f424ad400b83190c6a1d7c36e8da32d0e5a44a499092802f1a8c2c6851b02b250e497687a1256a1b746d196910b1e1b7c34e8ecb002e01440b48147041e37fc01684b3084618d412885bc802f1a8c97686df0dba368cb4883ef1d960efcaa094390a1e0844027851d002e09d476e8e5f04f65064b068a5310b23dd48b48133211909eea1c8e4a810f5504a1c94632126606c3c180871da905662c0858d156a363c22a8f330b1e50e4171954103a2146c3de87a10f021df41f78ebb0c5e18fc3af83d32006518c174836325be056413d86a30c1a53d478b923c956b160455a4e81a79a3a0485f906ea0073b7485d4ab58b1e115435180b90f422ad47a7c2111d0f146408184ce88ab163c2c6845509d2469c74393a128320f348014e878b1a363c22a851b28721a8c267810300e6211c3dd8d1707a63a1ca49900284f72644351860d04f63d3c0059381043e361c3fa90591fce48c491f87c52335469e27484550b1e1634aa091a72832108c014802d2e1a3f1a8d3c58d0a36469422a94390d460f4c26781030f763f1ca49802d084546961f798c723471e0c36f94baa33b3d8c481519b893e5aa275dc20d27f9264675d8990a32b318462c8c5b10d231728c8c1c1037a3dc28c2d077230a40740ef9036a30b46140f181df037e3fa28c2d7a703925ea2832c15702a241928bfc447088648928bdc769146945de85e81df229d45c68a590a7035e3f8a5ebc8cb17ae01fa8b3c3c1078a2e0a8b1d92122f945864ef8370a1573f9c8cc81bb2155457633797aea25b117430a94251e6e01dc148911d84723eb2884ca3520d6604a87fc1c5213143ee0e5917ca097412c0ed90fa801745ac81690e721a2002c8ae50f786ae00c2414c3e31051439e8b990d106fa457286fd3e512b1436e86d923ca1bb4f944768b4321b745440d69198a1af117430a82972db9246648c91fc9cbf435c72f90a7035a41ba86cc1a7037a44c27adc67b0d022b5a46ec8dd061e06b40e18f5a9d7703ec75d50d79cbe069c0df914a9cbf397c88f50d3839a3e42867c67505d542fe0dd8f90a1770f4c16a96b706dd42d60a8815d21d1400631798ae8b7f0e041be91f286f343e486a837921d10b5e16b85be91db23b4800506ba0d6154c835854f167d23b6476914aa1670c5497550959f1239848be41b59f1206d48bb40cb81961962800cb4324793f3e0b495d29e2307548244a35946a28e451b886914793c0e7e78f1103aa074c80047699e061da480c81db21794226c8491ee91b34e0c0c2476983aa074c806430f91b21da2181c601011d0ace18782b30606474a838d7f707a540e68a381d3220904a60cf819b0252499a7dacfb52072071484a50399f2a07348b24fb5a39a45840e18fb49ebf41c481c8f5f03824222838d1611f2a071c8384d898852362246ac6a31d924f2c6ce86ef11aa493a805cf171476392a7b6cf631c9729fc53c8e4b2b3e29f2750cea11eda402a852d7472645426e8a081df216941560a99054a07306ec0de8fb481930d440644fc7abae08427c4d0391f123f1c0d4912ca11706e40e68f82a07306ac0e29038a0d72c542a88b0e9fbb3d8c78e4e1ba54a386c1b74429885215442a985e71a1d3c8e7ee908b038606fc7af40b7816e5b0278eca7f14fa29c4539906b14f12d167918b448c5b18b478e4ff1856e03a27a9cf531fe1422e7dd81bb2115425e31886410931095612a836c877329e453a8a7110d229ca1b9d5c9076e0ee212ac25506e542560e08fbaa1270eac1e9507f94920cbc52943038606469a83dc6ef0b0541d64ef836ca0e7433c8ca81eb223941ae3779416a0ab0df40054ec180923b027b6c1df20a93a1e4fe8e1906a60dba70cc24713f90b764248e19216d0b3616e82cc91b3237483581a91ed9196646c86591d0e603c83350699462418e57583c5161141860ae89209f13070c0d68f88a0b70d7c06b50458cde5dba81ed2b50f4140e60e08f8c836b3e7c0da9118a06f3df40dd9060a06b432c8c081e922310c3e18782b28bc32c0c2f08b00a06306ec0df8fd69fbb))) (q (ReplayFast.packedGroup 6 0x41c1e988d6820f0ae4aec810706ca1572083cf1723323cbc7f3961122a1021e79082110236068a03dc01706321634ae58087020e163c03d815928da38ec35194390a360b5c9f2951909d6143c27b41598b72021a03dcebb00f6056218cc58f002e13ac27686a30b1a50e428d808705ae05bc28795d5063240043be8783069638749f2946d2c5624648818f35179a0a4c4f4434b89d613b418c90010efa1b7c28c816f021e3c24aa08345069619d403b829308da3c0c08d82108773362442c4159aa826062043c159010e005c214946d1c7610a4043851b002e1a8c2c6943921ae13ac1dc81592a325254287845489ef2fdc86d8769168511569f28bf70ed24372214c0870d46116451243b9810e05644ad801682b3021c00b858d2a825524ae5858f0212084468b807b813e046c03d952682533e8c4ff4087802e021c27584ed0a361634a1c850f0d4604a486b9001212e163c263878327ca51b4a4a943902b2046c79a93f313fe440cb9b93751ca60ee45fb4159a7ca51b49eb94390e962464075936926ea52a476e4129802e021ca4a84eb0a361634a1c850f0d46163c0ac812928321d8c3af93a10c5e1e0c8818e8709ed056622e87bb099d04a62c681290c5e005c275863527d61e0c31b858f010e5254276851b2872143c35184591d0e056448c91031d8505663519495287241142e08369254a056451d8fb51f523ccc9e58e6522c610a40e08fe28253163c00b8087292a13ac27084ed0a361634a1c850f0d461e8493984591d0e133c04280731232046c4ff937504e22fdca1c94951232046c4ff937508aa04a48818985077104a65cc8b45025111569f589f10c7a5d0422a83b8923324c427bcff91e2e2ad44ac996b11d9021e2c684f70c5e1e0caa0801709d6146ca1c850f0d46397c100808721ae19c49f2867521262b5c1dcca3b1f6a3b242f58ea4810f1634a1c84f70c5e1e0c72f801709d618d49f5820105c613b428d850f0d46116426787bb108e021ca0c899312320ee24c9d23d28323c5a48ccf171e1d021e3178783041a08041f7954128721a8c04381591f6a4654761866f1b3a459c4c99216810f50e4ae581d10d460da40438df712323c8c1dc49199d8248f46c391e91232464a791cd891e1f46640e18fe69cbf163427b862f0f060fbc00b84eb0c6a4fac28d94390a1e1a8c72f90d70ce24f9433a858f1dbb0f4c761cf1714760ee272fc0172b961a8c2c78f4e89ef005c27584ed1dba4004351858d2872146c3d092730ebe143c72f8f0f07de080427b8ec29e1f005c27584ed0d461634ae595410b1e11b410b4f038932192411c89aa9dbb16343c183ef09ee1df436d801709da1a8ca1c851b0f4249cc275875f0e96143c72f820102366114a368ec39e2e28ec0ac4e5f802e1634ae5954109d613b4351858f08da084246bd09502b11e8622e976f0c1913de00b858d28720b8c27b446d82063a1c074846d093113de275875f09da1a8c1e9813506d20ba47d382ad0552126452b811f80f201cc26740d582a2047a00bc58101aa163400b84f709221e843c09947096a122c9f5858f2872143c79144f781aa005c2c686a308b2289497695d72d961e8224bcbbd0a9a2f1a16bc45d26a903562c080170b1a3cc406a849725d90356351851b0b1a50e479890d708f6397c00b80d51dba13dc1718e1d0922235c3de810728725bb416b8f1691af0b747618849103e3c0c0df909b11ae3c3a798c01701aa041c2c6874b1e6216e272fc0170b1a397c9768497002e0354083874b0b1a397c798d2ed0db61a7416f4e5f8a36005c06a8edd09ee1634a1c850f0d463cc486b8e5f09224ac408396ed05ae2d0c7e5430ba7d20c2cb7f4e5f9e6213dc76e851b0b1a1a8ca1c90d70a1e397a798c5b901a924860f181df201903562c080170b1a0354976849701aa163497686db0d3a116400b810909ee50e43a580dfaabe3cc206ac4590b1a005c28d8edd0212037c27b94390d460b8ca8c84cf1d821f0423d90d70922122c3de82b32096035448a917f050e03ec01d89211eea0eac7b64f75856603ec8328f1d1dcd125e24887a081bf16042c6943908b2125c81e80de892f163400b810909ee50e43a58459092e4bb434e86db2abe12d4798cf210189125e22c858d002e146c76e810909ee50e428786a32a32133c86b84910916125c72f8f6d2dda0aac06a8f3107561e843c04f31adda027c3518f1d222e3cc44ac4e5fa872397c86f49219d86212440f8f0302ae248484d4f6d813e067cb79819a9e672bec57f8b0310d22bf2791ce5f07713b7600b810502e608b427bc58d002e163c75d8edd2a82158c25a84912a923fd427b42e187a60b841b74ebbaa820fbc75d8d1681ab03548534f1d9e3a43fc8404f1d837e43ea06ad23d232647a48299107247648b48bf80fb01a93b7600b9699002e163c0848ed5aa4e084275dd6912a913a86339926897ef21643de8958946b5f748a840178b1e1634a1c8017146a12d42878ad7a8da0ee251ac58129ea604a3decea12f6d0ace868919703ea40b2094ca3520d60acc5fb8add2b3e2b5a00bc6a30b1a005c09487bd0a36163cb48869d25da1b7c36d8ecb287211642c087a10a3a4ad475d4ecb82020c54a7b83f32cde533275dd4392e161a7425986352d0e16f41498dff2eea5db48ce4e1da1664fa49754b99922a) (q (ReplayFast.packedGroup 6 0x3d767ae8ffca0171c84376500789aa13ca801c1092a4d400638685d89ffb307ca458b4e9ff309a4195439182c20e427fac15321912f36122836a8a8f0dac5e686eb140e151a7f3c26906493f763888a069fb31bbca5b4fcb8dee55b438d4fb588c6153cc534fa38cfa49f429c4f8381663dd609d87f11ef207147be4f73838645d24dec19513793db686591890a06462a7b4c67d30913d7663183e116093d4e1ed8a5a9e9f1974b754393872a0e4a7a6cf4d22ce2dac1e38c669e9b299452483c314fd3d1ea268cca85530aa40184129823604a279bc6f32b513cce9e998829e631664327925281371b9404d8c229e5f1c0c60b4f23a05207cc8664edd8d5a3b72650cc4b090a325a627ccf5194212146274f19a1523f940dd91969b8339cc0d48dc09e1f40dc8654f0d98c605fc66d41afa29e3f940d790a89e073d4c813488395be220c5754efb86ee317460c835519b93be677c907d1f4206bc88d4c2d97b630b463a4ef99df241b40d48f6e9df306ec0d38f8e9dbb1ad43254edba45e48fc2e391be9db340d476c81dd03a644da76cd0b703ae43ca765d00d05f24352761cec322ca03e47cf4ec381f603dc7dd4ebb98c6121460f4ca79b36329c2428c54973b2e74651972b18a10cf60d1821086770cec19e808e86830cfc1a0808e9d6b0f6c60f4ea5a92e308a3b5c76b11e13a4610b83ab042139de32e807087270e4c0474e75a65e1d5c46f935d24963d1a735cc6307be2f0a732c02730bd283ecd48a0e86ff0a941bf4e5f8ca201c2725c65126e52ad680e8ab5220a076c8284e4583de4082717d1b505ee0bf48194e1d83ee07e48064dcfa1f2373c9114e119c2238740f481ed2019387680c81f32179384682490f903ce44ea706c70732e63a424bbc3fd087e10b2424c8570859207e424881f12ee077c7864dfb8566246a6fbc7f50fee1cfc4b69685027d2b5e081821092432b5c73b8e3703e239aa159c9210565373e0fa81f72091248649098b49b9b0484a6c483981e620e24ccc49b1331369e7fe901e9b430a3498e484982f221226c4c745300d361e32b8ed89a371e546e64bf78ae2528a55dc655157516ee02985ba84c309e4130427784ee547a098c14f02612e660a78eb496e30a5c7174b698d0252123f6c0490fd92d16129975e8007055400146d78d0a1b5a5a1c67b32b92b5e56b81d903ca392256bcf1903ae395246ace0d11aa39ca558cab1203a07940ef90f2956b077c0f19006956363a48c74a5183c64052523c08f13be369a31dc63b0c8a12ca522ca51148e0d5452242e187560b8251ad1d921c20dec8e5408d8baa02324ffcf73039241724c9cf4d03923fb2005d16b205a03d40054985812e36824add7d5267e151244dd89725125bba2d8c89b0b610c66818831892b32dc42428b68923324646fd8a930aea2a7248ccaa7155e15a454d434b95620d2a476d77311da15bc2b58d3691db350c2ba8d6091bb0d54621445588da10a422a955e91af12d4b4c48d5837e069c7284429885223540d681c31f1d235688d81b71f411e86ae582108b732a042daca750ad629ca27bc4f70b6a446c0e291468b6b06ac0dc918e89ef45e489781ad242512ae25584f7223606cc83e44f79c2206fc83644aba28e428c0d3918e88db587473a44559cee3ce40d68e5488533f7c8a381a9231d0f3e1e781ab038a39421e7cefb035a391212ac29304a90ee66e7854486333da40e190a0861f0c3c46e83191f0607248334319836e06cc7ae42d78cfa383c166d3090d510566327865516f5041e083903903b2077c85b4107a232432c0f5918e810f021c88f90d103d6465a06fc1032819021e8bb81d303b2442a03dd96d23263f8c0d4914a802f021c2c7807b002e13acab484ed0b1a4bb436d86df0d3a5a4497b95cb28721a8c06f94190ec61d7c9eb91030ce65c8c0ac8ecb020d05662c7858d002e572c03d969109d655a404380df0ec6440c97b9439283213b49eb875f0ce65c8c351860d020e12bc78b90db0631041e351860d1ff223b478b815881bf021c2c7807b002e13acab484ed0b1a4bb436d86df0d3a5a4497b95cb02de50e43a586a301be0b5c765962b08b2043c25a83b905be041caec85c105265dd2083cff91e2e3cbc76d8fe7079e28d206fc0870b1e01ec00b84eb2ad213b42c692ed0db61a7497b94390e96143c35181070bbe117486b87bb0c1a0ee406f904511ae4bb437a92f728720efc1e99375059a65b472542cd91aa47a2083c0870b1e01ec00b84eb2ad213b42c692ed0db61a74b4892f72b9605bca1c874b08b212d425e80df0772041c16692730b8237f41288dfe859b1a8c33b812b05990ee61a68dac820f13b4aec84eb02de0b3471c95d9020e3c5c55a42cd91da3fe41dc8159b2d62ad41e78a32810f163c03d801709d655a4276858d25da1b6c34e969125ee572ca1c874b0a1e1a8caa083ef02b20b5c1a29537096a576475080872d3212ac166900a82b3163403d969107de005c27692ed25ee50e4351815908ba3cdc306953d1df241141e98bcc863346648f7923f221a454491880fb10b505662c6807b2d220fbc0e8858f002e13acab484ed0d3a4bdcae5816f2872143c22c84b5010e083471c969902b21d8c750836906ca0c644c9434bac6e346a18cd419063246647f383cf22a242d4bee431990b216d4cb5915682b3) (ReplayFast.packedGroup 6 0x31ac1e3898916ba31ea130c38318c60e941c18c610d061c4c62c8575084e28449c485df0bd209847a694931eed098698988f10f4e23cc43888f510d615d432887012b52217c363854b0a121434ba381550876145c905887f07a60b5c2528825057209821c1c3a5078a11d41c18cdb0aa23ad40d04383878a1c047dc86512186288c2ba93132b5223c437987a710be154c98988f510d615d461498632b2218ac5c9842707052e4e6878b9316ba35d2614cc45188630ac605d4111421288e8618cbc88eb11d42ac987d28da490c660857519da32cc2138a2288eb0f14380989728da05e452783db182a304cabc8c1c874b0e9423a46059ae21214620447588ea33543028cd2931f640c6b746058c0a357c6448d350aa20f1473a46058ca21814642933518ed18164c783c50c0a242c6b08355186d263e1e2867d0c0a242c61b98d730c61bcc5c891b11ab9242e2a88e748c0b0f146178d2f07b61c0c0bf8a4e88eb33546698605191230ec1aa847519e918163028c2918ee322c3778c0b131e1564c3e946d13fa192431e8c6d0aa6234c485944f11ce2ec41ea88af233530a630283c528da30a42a994bf239b237c7218c169853342c1aa8c288c0b316c60b83db0e0618121d2c3a519fe47341bb51dd9942360a8ebcd59090a30d28e6ca272399474e916923b0a0e127c883820920a5473667c8cc70ca211d46abca0d19c10e961d28c67239a474a640cc811aad474ec778cfaa39f1a6c13485dca39b319c67b84751a8a1c0433e91c98eda46de478932d233333148d38cde874b0e948cc879b20021564a368c5918ae15d4c9e519988ea4006631867d1ff33a1c478932d1d8b3164c438c5c9d0f3f4c9898c7888eb1c348d443a5874a1e6c23a8e8719ea336c3778dd49d0f0f14328867d218632f48cc8cdc88eb0f14c4b987d02f2063c324863d1d8a0f543838e8708ea07fc7fc4ec58e02496c2ba8a4f19ea30c61aa8c30949f194433e9303285a23c436495f68c0b0f1472188df069e544c3ac854b0e1a4c0c30288f11d8a49744fe947904d205e48008544874b1c348d483c5149e0f6c60c85511baa1b241d24a4f8e1a46a41e291ad197a15d4989925b11e249743d3871f0eaa293c42f8553236b32b4a1d8cd6949f293c6bb91b184a665928d6c7010aa205fc2b59486a35361f426a863d2fce281a8d3c56922a1243e32e890ea34705e4c4b4605878a1944981807111e21e9c302519d91be4d74472874109a61544bdf4e878ab2625ca3685951b1e3a1c10b48fb8cea23ea8cdc269271a0e128ccc5752dd54656c45959b2cc5464ebbf979ea317479c8f184ff23b91016202897e9f4f0ce49d88d4f2e765a649528fa68f131e249d046d98ad2119429c86d931152db65b697cc9c0f4a3cbbf8aba86eb5f641ba84fa8a671ca446f935d02fe154429a85330c561b54703517faefe1a9238dc3750e353f263d588e9297d135e23292f3295d105e26b841690432084a5f475d9fca3f7c3ae8fc8a2f71a2c52a51778ac250ba8bac3eb13d911d623b847508a200c24f6c195043227b28b4d21121e2140490c42238ca6088a8abc4270dad269e4d392f48c4b153c0d043a582fe0e9431298488c531d1c314515182fe5e8a896c4d331111ba636d86e88e331c043aa865711ce2394ad49395113a1c6288ec25725e9445e37787550bc613ec47247198bc61c64c8048d18ca21bbc33e992d2b52239c4729395113a2342889c3df308636f2468c5e711a21c6627f8718a18705fc86151098e1a55ea87fc319231143ee9359338a1c70ac4c3950df84d21c4286ec6ef09a62b1286dc709069e3bc286bd09922fa069c8984a558a9e2952864c54b10bd13de27b9830a0bb15449a9505b9f9a417490b5015a73223ac42f4de787a60d4c123836e837b06f46f34f6fb03e13de92f8dbc88db13dc255846d20b53c7678e9015242d38064fe93eb0c9208e20dece011f4206f47b750c1a26245f486c81ad213213ac90b4fef9fde08522a4c2b506ae08e2051d46d2a4e0314051854893971bac4e54fd59faa476407c90c0a0ab03d482a4ed78c723b5c25950c38aa26122261c561098543068ec90f9209247cc82a91b8a0e7154483950a1a22607ac8615035a06a42848c150ada16a44540fb90ac8127024c96849cb93960ef278bcf1719ca644c67a4dbb99ee5bc467246e98dd21b9c6dd41a5a8ca069483a4bbf86ce0b92359c6b3177d40d68509034a0bf115c702416182aa056c0b0905ea17f485cc5b91e8a17711cc01496cca083473c82082f92361405e80b81d72965405e89c81e1202d428685089692172079485850b583d607c4862502da23e40b40f69186a1471c940b396a4a143075c0e990f4930b2614ad9967492df0dec4b7509ba446077488550959d3e3fca7aac9a5082e00c274ecfa11d3a3d52823d04721ea076c8c1508d82261f6a5e8c5eb17a13a8e75194fca0e71bcca27442f8bfe1c34217942aa0cb0f1472f4f999f3206dc889505d838645f26edc67d1bb50b2ea37952684ab0b2c12a504b82aa412a828c4032bf540e608490392e45412e0b090c0a08b05740a890e2a07b1b8c2795039a88654ca81bd235220e140c9165035a23607a4866503188ca56b280fd3bb203b1b742784e619cc207040e28fe2a02b3c748c981bd214d3ff605298ed1ec52976380870314b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a242ba862b0cba154cb759213136e0f4c4fe97410cf3437c503462bb1fe32d223ac3c508ea154ca5f88df1c86305223acd0306aa309a1d2c3a509f611d45f88bed06aa2e9223accd5078a0f7cc4b946d02f236f49cc88f908ea39dc68544758dee607a1d2c47509f60e9223ac4fb08ea0f14c4b817906ee13de1ef84f68ab71bbc11b44fb8ab2146ca369747200e50bcaab95fa874b0f14a3683a488eb331c15283c50e021a2c1ef981f0ede23c446f925d2346431a1d2cbc9178a2ee45db86890aea3d3a11bc3c50aa643ea0c9c193046e319c1d284fb07e250a423a8cd289f7334c8cc92a3178e129644693991cad11d666f8cf1059633121d2cc6719a633dc1d2847507e258eca1486dd279e33c46628cfb196e19ec2f3988b0ca645fa23ac76b17be51b423a43a599a633dc3c7949d32c219e431e94391b62005c1d2855b08eb1d1c6788cc5178e308c65b859b054a096432984610f724be497a42378326129411b8c5b0c5611d46af8cf509f62faca81954089f71bbc1528c3b07ae244223ac3c509f60f1423a8651078a50a465d83d5199233445dd86ef2ffd18ae3c795412872333c1e286511992333465d8bbb182e05fc232834f2c4108de62d862b046e50e466783c508e908dea81862b078a08dc27dc3f1285211d6666867b08e908de31583c5046e2f7c23acccd08ea3342252c193094a13ec38c8c630ca23174632907b18b11c663c795410e3117662ec94ae8e3350e42f4cc61181231645d68ec50bb30964ca244fb98c618ac27d83f12c7650a436e8c61279e31942f48c5689f731946048bad0ed6318412c894b28da154c62b44a5832613ec38c85d919ea33042528cda8f0b113421c44a5878a154425291a68bb30f1432885d90dde64b447393950f0a0fc4a1488a1197e19ec41248a1941a21fec458cd8904b0f14377992d11ce4e5437d8651197a32fc2a885330bce567c27f85c88f0b0f14377992d11be4a0437d8785069e186c8ce8bbc8f0b19441e28c15141a30622ecc651078a330c5068cdc89f7064c38c85d90f0a58ec36e93cf078a209467a86ef0e8233b46608c1f19661a14213855930fa0d3c2a9924f2486445c90488e519ca0f4c47084fa8f0b0f143c248258e1e58ec3c2ccf51786307ca3680811965176638c876b0bb2005c3b588252c761b749e7887f078a1bbcc9688df2502239c43288e5279e625c2ac817909e251e42069435197e1e14658487f8ca20f146618cb50aa652fc47388650ab249b45a048258e120f141a786510e821ea4377992d11ca237cc4b928102f2186c1d0943517811ea66618bc519de0a941eb87a90c351e162a9891e8bb30f1460a8c1d18421bbcc45959b325908decab870f0ab261f426a89fd0bb208dc95b476b8e1e46a238cc78f2a8252741ea862b0e32330460f834f0f0a336a38cc0170f1e52741ea9439078a529c51785df07121c643b595a70596228c4af87a72192393a3b5c3c50ed60d3c3c28cd88ed719445068c448e330f1465f8c15125e2ee2315c78f07050e96b7085948327064c1d28cd488eb194423a43a58326334c0c983a50c561c646448c77190a194499a47198c560f1465d890b199118ae3158c5a8dff154c3b5462b8c56333c37f83c5312e05e452783db182d18ae1e28d67312e05e47078c3907b6293a165c4270d0a15a42328db7234d064e0c982cb19fd14262a89887094b1eac47494c685970e940c98cf918d20f1416584a50a1218ac3288a0d232a360a315c651141a35fa284c3c50596129428484270ab261f426a946d24861e6c916855313b23f722f4c553168514261e284a5312e1564c3e946d248634942a9879b23a512963288fb91aa2356423ac6ef0bce566439442cb85960f143288d57078a351c269855102fe217c01f88df26ba14dc31588a118690e0e2ac851b28da4a34174942e8597331c1e28cf3084e1d3408598970ab261f426a851b28da50bc92190072b9609841e9835f06d20b2ca49900b251a0ba61158a1c8597192431a974728da0b2cb4382e900f20cb4700825725ea228c97c87a711821d541c28d1e84c3482c903850121d5064e130819319ed0b5e93e91a683270e941308c671f72064c6a287012391064e6628575262623d4435939519e2109c50898dd25ea0e742ef8257032663048b3419385ae524cba08d1d1432064a16bc3d3241622b465b4261874a098416b838319ea1bbc6ea8c911a8235ec1e286890aea284438c96eb0bbe35dc32e93e51a210e0e7dc90010ca21c041e290c3070615d498996eb2b5223d46be86f310d6109c5088d79073a177c9f28d1287071c046a188d11a7d0b5e13083a505ae0e0c63e8cf526261bbc47887a711a631c21c1cc61070615d49898427142223d49c485df0bce21ac12b839d18e61e6c4568eda8707262c388987d09aa281a16bc3c505ae33d461886890aea4c4cb7588f10cba1e9ca63854b2e8e10ec23a946d1a410b5e1e28fb90ca20b5c2ba93132dd623c43d3885f0a96154cba3843b070611d6213879b245d0e0ea368d2285af0f143808cbf11a2330a130c701074a0e0c630826105ae324463e8c0d09a615442b58427310e60744448887272a21c464c92f485af1a0c74388f511e221ac9ca932d05ae15d4213988714220e74c6e85df18de4f9464742d79d0e23c43d38c790aa215ac29092f1289a) (ReplayFast.packedGroup 6 0x31246c2403fa51200fa040cb6911e900fe9518cff19a62f1c66f8cb707be153c4cb401b80e200fc25d84b50036185c04083f12c7650a437a8c6118c6319462b82370dde154c26b408180364a2430b8c6318b630246328c5718ba2eb400b86ef0aa64f9c26988e7158a21949ca928f18c250e4a148081040e083c2c384af2fc606a47b640818c2e31942a986ef27ce50e49448c5d18b6134c562817911ce21942c385932fc6084405895cb061d006e1e28617251212d404083f12c7650a437a801b19a21bbc66782691999006eb1d86f507e250a430b8193003509a6134992c83270f142e58553297e239c46f939526ba44b466d823719b1006e1e28cf50036217c46f935d196a44b466e4081878a064c6688c1717760204655419383261bbc1e285cb0cba154c3ad88df26ba4a048968bbd0c3630622e5c6fb0dde0f146598c13195a64b41a7919c832733d400d8651078a1d0465a8bc51842337489682a50d020f5c231888924d622d201fc071097600fc634803f144e064c03845c987261ce20c9ccd5251212d465c819319c10e9e9d39888807f01c401f8c632512307c1a783db19b60e9c667403f80e200fc62d92890cfa3174290855b896a315a01fd2890cfa00fc1e291cd0ca20f143ac85510aa612d4683403f8e02430c25a84fb007d142637b8701191509a64739395046f19ec2f385cb0b92095c2128642832715442698fc9311100fe1e2819319c232e42a884d302fe2b1401f86c90741064e1e291ad19b632b437f930280e3064c038879131c65504a1c86f5046e319c6698bc7198a308c6cb8cf10d1a09649a188a3265a49748cc91a3118908de3c8935707aa638c37a94392a82515c11b8c5b098a0f1465d8bbb0a12156c65542378f224d5c1ea94392a82515c11b86050bd2134c1e2817f04d211942b4896b0c3e4a42134c4c504d1181662e83c5197a2ef460c862b19b108de3c898e30dba50e4aa09457279e08dc62c8c61175a30246328c5704b21bbc2a992f509af608c4514237b1c61b749e7879126ae0f5437a94392a82515c26b83c50a121bbc11b859b0c0a304c5db862b84b2269c30d4605878a19742a993390eb62e8446f834f2502468c1d04237978208dc65845098e82308465a865d0f51135e9e78269878a2ee460a8cc319520a941a786ef121d01c60c9826900e2142467f860518cd0a7e213859b09a64ee44b384d71112033414f9395223a0caa302ccdf19a6351466295ab22a1142613486050c56325c6468c830aa2621c44487ab10ca23a4513897d0a1232746528f2d098a1034b808c748c57317462d855131623162302c6050c563354cd683770aa20f1466398870f5623a4c95897d170a19e4675462b8c0a09a46704605878a18ac2a8817f0d1e32ec3028c168d1f0f142a8817f0ad6068446783d507b622243d5886b325630545b2868908ca654233cc6032bcd18ae1348cbd19923bec27d983111e21e9c92e83c50e3e1d545bc8a2919ad18a646e8d7889f70f6c60c43a598163362038c07118ce01c40c98269074a301c6b98d5b1b0a469c0bf888d2732231462a43a5874a35146698701198a469c3d588f7189a2f1a1d2cd451ac62fe438091b7189901c60c98269074a01c427d8c97191a320c6528a270a1113ee62e855109f631dc5d8856f26624ccc738865718da2dbc5ae8c8689f715445d7945132aa31fa038c07109f618ac66a45378da21b2c36986290a6d18ae2a883c5198e52bc3d588e9325625f467e86ef27f262745c244fb80e209a48ee4071878a01c448584fb1a6e2f7437782a507be244227dc551078a1c042b5945124ee2f8a038c3c504d232f427d8be900e238fc32e86571722341c5ae8d5c89f72ef41e286890aea1c0462688f5054a0f7c478925d2ff224cc3d38e3f0eaa1c042ba84fb19ad09269319431049223ea27dc4fb16ba2de21d2c19304d20e943158bb5192e3234641868d0aa215a4232988711121eac43588e9144e25f464e8f2d0c661a3c6308427094118ae1d28c5b074a2ebc1348ff8874b09a41d28cd5078a18ac33c8551234e1eac474992b12fa2e145148cea8cf30f143cc8c4b17f6186c28d883d09924e542d58d7e8c57351c5f384d302fe18ac4628c348c5715441e2883f27321eac475988912fa3414a228d4a874b0f1413483a519761a24315856f1e5e0f1493b8bba8c572fa47048c36874b0e9433c87990a3613243158bbc8cf30f142a88707034118ae2ba86890e020f1415283df24ee313447a88f124ba186cbfc8c45126639a461446058ade0d3c1ed9476874b0f141d244fb995a49dc5db43a58e0232f4a848bb884d30e9463383a519fe0e9427d898f074a181427d8c810dca60c4478925d0dca1314c4b855930fa13540bc945d04d22d9c8b38355173909a632086490d2a1d3419c92e313fa09a41068679064918161d28c6707ea0e9467f84fb131e13ec3028cc50dca60c42ba88f51e2a18ac23098ad0c9a625cc3e86490e311dae611898d19e11c660bc85750e02118423d8c4d09ee23d41df9167317659341298ce88c5751b465b460597560d5460243a5898a0e94c4b855930fa18d4324860518d2316c62b855310423162302c3bf1e9a59344c38e18874b0e9427d860508eb305c1aa8cd0874b0e9427d837684d3353c1348fa6874b0e9427d83c50ab261f426a946d08ea)) (q (ReplayFast.packedGroup 6 0xba61978bba8577147c5e2418f831e6234664418fb11a063c9f182bb19ba328431484fb24c90aee9eb92e90ce65c8c6fe86352cda4f8c2b2988d0a36346c25e957d09720e6cafd83932d5a4904057873d0d66081ccb3918b057613ec5ab8c2d18961e4c5fd42bb9f6e06dc892418f8f2a623477d400d803600340c7878b2a8250e463082bb05d20ca463e8c8917663034342842708ca15a412c85f925e90ba6b998c5c85771a8c00b878b0aca2cd49eb86dd05d1063e006801b0652318c00d800d18b20d7c0c782bb27ae11d215dc01b001a31640c7835f08ea31a40068c5b001a14242b7867f0eda23c499688f5115e227c00d856708ca15943a484d30a7205e463283d108da2dac15d8c5e88db2e8c4ab86dd0b2211b215dc6550de217ac15d8f30858f195419782a1058d0f461e8856688eb119433f8475194a31d4646854f295e2224457847f12ba327223ac67f0ade14243b688f508ea22bc232867f18da322c2a7895d08fe321a23ac5090ade19fc3b688f1265a134c5f98c5688af23c40dc8884831f317462c845730fa18f4324845f311e063ca3684d50aca31a462d867f262615d447a886b115e315cabc83850946318419680cd25c60abc4f8445798b2316c5d68c6928da61f422f867f0e864c4c2ba88f510d622bc1fa98f91e2a315c329927f11690d7e19485650f2a146cb358d490ec655f426f82e8801b006c006878b28725504b99856524d20ca47508b3527ae59b4317864d0dba0efc3c183d505d2005cc4a8cdb02fe0d7c1d1883d107e36243d591a71acd0d7e15182a516bd0ba627882e90b2901c633287970ebd003600d8329001a01c40858475189d01c619485652bd201c49eb93e325d2385431a847530fa33d437b8cc108ae15bc1af98c888af0d54623407186521e54038435f8d1223d4478932d06be45446f7854f1a110d7e6888b951aee166487240719d7633d2006c01b0aca01c408595e908ea0034974863530fa115a006c00d021611d42b295e906be115e8eb84c308ad11d619485650e921e54b358d4908ea1d8a261c4850cfe57a4650817f08ca256412d91a71881115e33f8d831ae22e7c0bf846504b6469a1afc7950aca1d2426184d519fa12141af858d09e50d7e085835f06d21bb44c187112f6a27f219ec79506ed01c600d833d08ae59b42b28e1527c64f5caf483290e9201c423ac51b2afa137c279835f06ca139c39e870d3306287222bc5652bd21e54038c071197633240bf84650ade19f46688b77309623d4478925d127901c60388575262623c499691511df50cf6c4793a102f21e546d5847500e261f422f867d262623d4478925d127a3ef216bc6f70e0630f2038d8fd198500362b28329001a01c4a368cf9178610bc16b40718aca0ca4006842f00e20cf467c442f877e0f04a9a8b7e867b39ac16b8beb17aa18945fa42d79982333c78684f680e30ca4c4784c3274205e41df879519ea313c73586f71ede2f0a006c565128e01c4b35946d05ae15946638cd519c205fc23291a72bd22224446800d17090b5e4a3833d177a2ee416b8bba867b159c1df8947054a0f7c3b788bd085e444c0bf95e932ce2de432a86a880e31594038833d09ae115c29b8be717e22f6c5fd84d30ad249c4af48b608a6f159465c95e90705135e1df83c12df654d45b98b7517022d643048b7a88af251c22b8bb7177211845de98b31775115e15283df2c6210bc889817f0ede204c6568653305261d45c5442f91da49e40bf8cdc867b01c419e8376870720645c2433db0fa117c26183bf311e05e44a385652bd20e0cc3e845f128e0cf45e2848517724c4c47a88f124ba24f45aa433da22613dc19e865517190e0e5dd9113067a194c685433d854a0f7ca8b4071865215943a481d132c61e541c1851b1a921d8c31886732afa0d141fa84df09e6572c1af813706ca139c39e870d08ae660c702957f2e4a00a405780e900e2366465c8ce102fe153c89340718e0e3f5201fc6c50a6d006e00d8c6700e200fc21795412c761b74c6883f1285212d407184bd097216342c98587067910be00d842f00e112968be8fcd035244c219ec69d1e42031419e967d034611be08d84f2885f4a2425a92a319a62f1c66f8cb7094a44b2157c2af1fcd0cf63d0830e84d33f8c90b81c7214d0996a6189d2807f01c400d803e83271c3430082652cfd026e4fa89a0807f4a2401f8ca7032605fc04d8cd2807f00fc25a851b085e09a411582290b120cf431a846f137616242c984b90a3637fc2fa84f12bf6181cb2a873c867b49049d4982485ab572cab086dd09e909a601f842f0d42038c94484b91e4209a40288021067909a601f851b085e135c25a84bd01c61a8425c8f21018a4a2416a846f0c8218d425c84bd0a3612d4071821104d2572c36f86dd09ea1964afd83d304a60e4c1b742d588de190432486450c6a1a84a6b89c12f8a611436f811b09ea57ec99e95f9072641d41b782d507a5135e07192892482609495a80af080e0844ae584f4885f00fc35084b5085e1c34bf384d7142a172c35097e70b46038c92091cf1e0a18ecb56952f04d1172e38697e71bfe10c42e58587072a384a2e5c51b0b9657ec1ca91088b9704dc27c44d784ce1804bc442698c8a1a8425a80e30422572c09295611372615c0418de72f1a19620c9c1931b0100fe25a803e8327) (q (ReplayFast.packedGroup 6 0x19ec22b869f05624d940bc83a51989115e2f3894907de50a43c88cdf068a4f2c1f28569084e47acaa291de87cb179c5f28b8f1576230497c928f18650f469d4843a874b11942b483a5111214e201ec01900360fbca1489490f6200f4b1d954126c24d9437a8791077e05e4a2483d10aa20f946689503298e239c45786511976333433f838287cb15441f294c711be4d74c438cc10dde134c2a894c711ca1d0446f935d0b2e189c7789887113a239c9ca8cbf30d230521f2c45719e90f4666487912852336c1df8cdd0dde64b4473939510fe32f21c1c5e70d4900f600c801b07de50a43d8803d28920f949ab83d12892154423a944907050f961f794290f620f943c8855107de50a43d8838308eb2dfc6608bc30ad239c21c1c5510ca20e0c22bc65119862e041e38a0c87a30f4466743e5aa060f462a88cd119761bbcc3688e7115e19445dd8ccd12963a246c443838dde160c32886ef0ea6239c9ca8bb9197e4a3c60a403d929233241f794291292512401e827b26ae06341a28cdb002e659c8f291ed0a0213fc87091e1028e022c21c403d92921e4466d894907de5124057803d285219fccb383830d76179c66c438392921ec466e40af878e2de201ec9491979006601e8cff015e006c00c803d19a60d44bb181790a4635142699031198902be01e8019015e006c67f83e507a20e0a1f2c5231a8a334c5e384d30e0233141f283452796119467b8b830caa0a84766925287cb1194a2497a507aa05e479943838706334a1e8c54f098a32da1c1d7c132aa331219fcbc707ca308a163c6ef30d900f600c801b07a213dc00d4019803611d400d82c719c20d440ca956b2f4a331cc108cb917922e1419f837708c20e0c34682a119f200644b1823b007a33aa1d2c42710d64e54253983f25e90b1e00d80af058e251465e868908f633242ba931311e21e9c22b8b79078e13043aa91b5074a335a22bd4490796232cbd2820109bd0b1e00d80af128a32f4163845709f732b45bc855329c5115e00d894508ad0b1ea2483cb11965e941ea8201058e23c43d3988509bf48648cb81c5289a335a26bc65d16e50cfe1df83c709f50b1e344931309be4c02057c01b067e135c0578cfe853f15a43a28685053d02be2918d450e8a0d446698cc5015e134c98984650d1223d447898b3283a205c9968cb70a7205e40db97a52ec62e0c5e392e7058e33a467b97d30ed5135e19f801b09ae13de2a88cc719aa621c3d588e9289a33ac46594e31709135e19f801b07a315441e884f716ea32ec1e384d689ef1544232890b0d120f1ca0e8b7687a31544a2497a507aa0fac0bc83d10ade41749ac43d19976265c5dc433f803611d400d833f06a233844df81952ad660844f397a519722f241bb83bf0706363219fc01b06a20cfc1e844df8e0630da1e8c3d109ee137c1df83c716f213ee49d89e689ef251466444df8d1215d426f89450981137e98988f10f4e1d544a28b7919ae53842a98cad236a0e92260cb79306a337219fc01b28925e94100818d03220654a2483d511960f2c4cf8cc9197a335c38085750d12195c37995a92942152c2a981cd038a072c656907d1f4204dc06084c10a32146c047879b067e0934b9f44c18cea3d5426097411e12510226bd4e109a61c042b58da4815f148c6a28cd3198a134c98984650d1202ba261c51b0ac6498c2108a4a88ff06544e289e688eb251466f445791be492c9898cc887a3251465e40af88ae507200dc01b001a02bc0c78ea106521e2c34e954728721e0c1ea95410c2e5ccc934966d0c9a0efc6308c6518c631746048b6b18ae2eb47a8874508c60a84459418f815e31a40578c5b031e006c00680af2c624f5c62b8b6b016662342b28c5d0ad6153c23a418f815e316c0578c6900361e5c057800d311a12d46318c5d1f6a315a057c00d003602bcb99878b2a82551c0c78ea1065233245bb8bbb1956333c1e0832f0679063e3c5869d2a8e1e0c1ea94392a82185c7508329031e05fc1e883c116fe2e045ac8b6530b62df21e8c17f07a211fc896888d27322ea4a3c8b6488ff32cc6098bb72eb632c21e8cb81196a10bc67a418f8f1650e4aa086172e660f4460c8bbd19b23374194975b19b502be00684bb015e063c66a433d85465eac409935d250249320c7c0af0036003419e818f2c1a4f5c67c8b85085e32e219ec01b015e0cf2217c655225a153c23180b310c102be00d83290036003421780ae88eb5c8c7ef442f831e58c421784b502fe333c6558b770cfa153c236c4631bc60f0401f442fac6212d42b2818f0ad612140bf846d196610bc5bf854f0166451cbb0875c88db19f46fa854f18250aee15d8bc2815f006c006818f08da006c006818f08fe11d40bf852303a259ac261856525d24f8cb36851b1a3618d46fe84bd2afa08a4a6f84b9073657ec6ff839330f25ab492080af04ea1cf4ae582070d661c1c89990b105223bd47c59135224a110407c8002898705fc291856b2cd6159497493e32cda146c68d86352afa0e6cafd96ad248202bc1038707227111fe0c7867325d211d63ca846d99ea19f425a8cd11bea153c65a418f831e4a24236818f065211d41948b951abe15943ca851b2cd6346c6a487632afa3444a6f84b9073602ccc3c95cb144111b6236832908eb33d42428c4688db19cccb143d187822de21afc3c130c5) (ReplayFast.packedGroup 6 0x3bfc21384610dad1d762c386e88e8b52ac58047439cfa28c238fca7514f228c4539886d14e11c6e24a81092c5a217238cc51b0dc21ba438386db0c7216842d1858727de1cd439c95ed0216177c14e816d0aca22a425d84cd098a2794110801d007a3c7c2ac892d138e277499989ea8e0f1b9c003840d1d710cf61e0833c8adf15bc3b243cf879e39cc71b81b91ccd1b963728ab08dff171c4f746e59f363dcc7e246d99e2e6102309c07900ee184a35dd49506dd1ace1e9907106a25d8c7f846a1a92a3a02347c17d02f63172300c46328a504c6a6d813086f30de41bd86008ccf198c33395fa8cf306a47d84677934a13ca0f0cf172155075e81681e103ae4062338cf1b160919168628f7b035242c2321ce6120b518eeb9b826e8c5717d47b281e103e627fc55845f59e0617d44c9462982fe2bfa313c6690d220424bc6460582fe2bd22dfd1b90b7e43e20d8d0d7036218148404319a1fe0c6483c81c91f39057e0af90451fea45b22d9c9270b6624aa252c11b143d06ae0d584a48c4b2b2c589461f99ea307c5a7835515e50dce1b9819100611796b4c8ed484fb09f42f2460785ae0dda300c381235d06ae0d5987b223d06ae0d581c11f2109a61348607039a072c7b841c7838e18040dc81cb20dd181e7e681c92131071e89890990366485a070c2ef01c106c686c81b1223d038607091911f4a071c8404605835641ba300d0a7229606c490b45ffa11e45ac0df91e88bf3441c8de91fd23d2415482945f5838606fc7a4452f821214ba29ec53d30f917a67d79085037645622e5cec919e9000e02480028b63027c41b41b5836a3e248458f988adf19cc33897608a2b1c5c28a415f82be412a29bcc591986121460a430386065e2211cc8511b4208e2181c5ff060514b6ae494d68a3f483c28190ee8a13469400d44fb8e1e088a1e8c2e307a1006600d801907de1e2cb4844f7b2ce336a1bfc68106fd137e27f850721d9136e32785b08983134c7d142c5858a15bc2b58cba88eb11d48e244a7894e13040e181ad1f09130689381a91f75129e8879165036e3e5219fd793067e070c0d68f86867f0cfc8884475a2be06fc84343a5874a42448b781bb1f810e9629681bf03863d8219fc1b71f2d0b16c428cbc80ff0c3c1d58f648033006c00c803d0c2e0fbcb4894290f2251241d2807f04f7546c6118cf119f62e0c5e380818bce381a03fc01b003200f41f796910f2251241d295a10dea50a44a4874128925a443c8861700fe15440408b5917862f145dd8ba117820f1ca7085e712961bbc26988e52962227438d40818aa25124b4887910c2e020425a86870b3615445c382c50dde1d4c4739395115e0cfc5bf827b19650cfe2f3928f15762d92162c74119ea2e0465a83c708e902066778ced16fa19441e3832f054253844b088e719c6205c16298750476498c658407f99b633740578cd90bce19eccb386ba807b006425d801b003200f403f84a7074a0d149e5808113da0cfc67f40818f36129c1d293cb068a47b467f83d5074a4f2c6698bc709be15ac0408cdf0dba563a253d44911960f5467f8cf719f64994674407f8036006401e807f074a0d149e584a709b6006c00c803d00fe0e9425384c107aa137e67b8c2319e22f1c5c197e125c223d49a644c180fe0e949e583450982136e4f6833f99a60cfc66f856b23a91306386807f074a4a2425a84c117de2fe46018fb517b113061d293cb01031a2c1ea85a31aca1a64bf38cd319ee2e0c38086550542130466f856b01021dd2260cb8319ee0f541a8874f032a11c4ab584db08fe27ec65b9723077e454c32587d3013619dc12b9786894f00f467f44758166118c49c407fa89201fc1f58cff17fa383ca2483d511964c0447a939519ee308c6748cf12d762f1a0c9c59b0d0e2a9201ec019007a064c25d801b003211d41d284df098111d616b801b2892232cbd283d507d605e40ca84750aa2129ca43856b1775129ec0f88f10f4e265c7a3447599b6335c9328cdc83270ddc01ec019032612ec00c801b08ea006400d84a7007a13064a284c08327006425d801b08ea064c3a08cf917922e143288681078e0a849448ce10aa213dc409881711ce1d6c36288b1096a66aa27bd87509ed064e00d88cb2f4a01fc0ca817919aa338467c8bc909a6064c451932d2f1e13de25a8cb889bf154426f8bc528a22eea26fc2d70d16137c6688b77182e1bbcc7a44df8aa215aca289371078e2e021d2c3eb01c64bf41d285cc807b00f4345867d178500f601e8ccf16fe1c042b583c726e100f62a88651007a23c43d38759078e2ddc29084b516e500f6c23803c898330645de934d11e21e9c25a84fa894f512446597a507aa0fac0bc807f1c1e2ff425393010aa223c4c2487a71e8d01fea2483eb00fd129ebd2819528920fac1ea88cb18322ef466d8cd72b6a23d403f93952d76336223ac3eb01c64bf42e69449074b183c14698c31fdd064e6128cf32d7633aa03fc6990e1a5f9cbd2818d032201fc2ee9741074901fe1e586990e1a5f9c1a8952b325201fc0c983951bfd115e25a8cb685af1c0416b43a5886200c213dc2a1154900f660b934d1775006600d80190f620fbc4a49429007a51241d2954104f64d5c0bc8cd307cb33dc67d8cf119be134c36c83e4874b334c3c88cf712920fbca1494490f6233ec66f84d319e2)))) (q (q (ReplayFast.packedGroup 6 0x161c1bb84bd097612e41c9873d1c261c345eb8b0b1972212666a8b8509a615b493845138a9605f42b985a110921af48a2911b1f1e1eac2779495038223a489e90b9103e25f428990bb228106f627289c905de06f24afd951149125666fc8a5a8e3b1c747734081998602045dc495595fa2b7c56685ab160524ee49d8b20929b109c5fb4947919623b247dc17d0ae623ec9a994b5184114ce1e28532904305f4410493f94e629d4518856d14de4f8453e4911883a29ea487c911150a62c4541488b8f4e4cb4487888b0dde4f9a065c3d3019524f60a58149004a020c07342cb967e0b2c57b493b963e2c8c58c837515c524e65948ae716722cec1ba8b3c85972ccc59282cb169524ae4958ace91a361b44698b1088db05fc23647ed96262bd459e912d16611b9e3738b4c8d3738d434d8b4d16761fb460f469b8d361b9a459c1d1116633842b68cd48f27337c6788c2319a605f434187928dff1bfc468492fa89a52fc46983c70dde2e5c4658d78925b177c38f46d582fa5ec464a41898daa0622495cadb15aa4f8456949278d1e18a63148aea923f29f4489ca65090a296a488ca75266629c23b4c769146e15ac51c488b91162a1a3b8c5a70ee1243e5458aab27aa2a8a485cde9166e2a5a1b9d5c906e5241e32e83e71fb124167528cc491f715cc37b86ef24aa4c5a312cb310c4a14047bc48ed958e0f1c58448e596ee0f1c66948e1823606f246ec669054e0ce481794ac91a335cc2b68d848a6b05f429a48cf966615ac59f48b38dd238d2458c2c5164d14d629a88cf08c63432456d35112e5228609b817690eb53c443a489987de50a453c488b951e5144542488591fe307a439c87310ff15b46674873999e4f84659486182764d4486643758dde61b4472889d0e8219ec2f3837512952146377986d11be4d740be8e4d19561bbcc3688df26ba05f472692812f1e13445a1885118b623fc60b4851800e33343878d64909305f472698f70a6a118c680483f8d02194c2f3917f251d20de6cd8d2b0ae6118c29a87ab11ee52d4628482d8ae63da4c258d0d11e2118cc484825814a4aea1c1c67b070520862b98e4a8dcf2d4c33e86e68b4752542d1481982fa507cc7b48139026307a0d0c3e10341180660f8cf90e06336c4098b4d1a4e1bfc1f3817d0c01204e3f688018ad615cc59747ed960a63ac65947d38d1e39523dbca5515f11ea60038d648f270f9c4aa40c9819206aa3bac03d0f62006a3b7d0952f511dae3b48aa70ada2aba3b4c5730af22a723aecb0d15de622459446ff8ae66282374c5730af2332234dc85f0d36237c925936f31261c0c57246e7967e2ccc52a8b148dc319ecc2646db8db640940f181df20091b6e827918c8db34a947a290088daf23c43d3944d14ed1b36539857514e11b0e1e28c628d7b168477c469b90be237c925939d296a305a174c2e916ed191685081d903be42ba24ed035093a42b44b490b08c8340d4856896903ca191231cd0b91efe06a486646318dee639a309c1e5215907b630981ed03e207940fc900e83db184c80b911b03da40a2309c6130c62391488a463183b2078c8084613a02e460a064d7a50191168e74096990b45169e51883e714b516962bd857915211686b4c85a1103d168e3b485a1829258240a541d787aa075a260c56b0981130e33a84c28023054400840238052008a298c1232ea9099635e8264893b076485a443b869e519a157c69b055d10762a6930526de1b0c23186cd113214c21a5c3511411088628087ec802307740084023804629620c4c70510e5042e2208ea8818719b44fc40b987b224fa02bc5691cb9001e02b8006802b21243d240078db2030c003840d002a014c02a86130dc2163405c810b08f6425c73d81890eba0d9c36b410b802a1b841a582210b1a001c085847d1b920054370858d0186184c318863900e60154320804f096601e426785a70d810d2e31c80550c82013c25980c30c2601447188deb1e52253479f42218186184c02a805300a21b642d18f3b1d563c9471586fe8217030c2d085a313aa273c2f189cc802b1b6400a8e150b1a1b8200ac6e10b1a39ec00a841d0c721b842c684590c620d2c26684bb0d82088428e87b71e1218e436d877d0216190437386d90a82001c20685a10b463d04cd48e93100235d21a5c5a30b4a0d2c25a843b0696131c003840d0db2425c23d858d0c821b9c2a084590b42168c05c851d2bc627a413a875d06ce26747a099a91cb23a4c374434b8b1a190422c8007069611f46e48a252d323b5a1a5c0c30696610200ac6e10b1a39ec061849d0b46168430686e10b1a12ec1108dd332e20a5c13a8639098a362c20e86db0efa042c32086e70db2150400385a530ce1d7423e80151a8a154c48c4015802a1b640038f271d1e3b846e2843f105a578cb0e475d802a001c79590611dc91076370858d0eb90d2e06185a30b420d2c68c841d1a411ba62938d748dc31b8436c86e88ebb1b6479e45a780a616842d394e90dad1c66087845911151c1e6308a4d07862af236cc5870c721b6425d86db0efa042c2ac82c51e811b662c380c30b46168436c46d7800e10342d085a31d26283a0b6c01714f5030e28d86db02da1ce42c380c282db1c1c0b686e10eba1c6436d85a10b461cd4af685df053a22a425d84cd098a2794110801d1226242448389050e0a) (q (ReplayFast.packedGroup 6 0x168406480af000e158c0a140a7a7b6039c05396fe8287067c3a5858702861334348935712c60fcc74081ab11ba0f4a065c19f292a052c06593911091050e2c3909f09c64f6c0cf94390a96050a271c5c927d1001e2b185a10192161c9ba93db015e50e43a5854b09c61334265869131c64d5c21c89630dbe1b7437a8007039e207c57f93db103e3a042a584ef09ca16cc57d856915f916ce58385b332de4af41b283ba8b67177c57d8afd160665a48ab44e59c3e1adcc35927309ca16cc2f4856915ca2cac59689e315a517a65718b1f15a2278c58e45b3964615a459844e5a57a2c1a0e7d495029613d432c802d2722108c1d486630c81001e9ed817926465cdc4bf935122060ecc13986af1d8260cc003864113221934331866709ea04b415988ed0b6613940e785e91679073e377875b11d21fbc0e791b3243648448b491d104f2372a2f4cb4916462cc4312886889cb410449544e38b0e4dd49ed94390a96427c2718149103e24e449d84e50bd2621a271c58726ea50e42a5817909c624e449d846509ca165c2f4c889272a2552272cb0d16621ac459744e38b0e4dd49ed909f0d7902be2c380c9293a4fbc9648563015d06f6371959d0292048c39e8d3d2bbd02be2c380c927e250e44bc85a127b64fbc31794570e161d2c84f94a7145e052422d8e1f0e3622a41a887a91196138c27285c306c606f47af80af11da3c6c2f48c1f15b209645a340af9b4e02bc2b688e48287052440f8939127611940a186ef11a2237c9ae94af0eba2bbc5698b0d0da24ce20a1c74119ea19440a145a18ab21682300c2b31611168606485872d22185c25a84bb0972172466f969107aa1a74a1c85a10c020fb40cf85a3161118065848cf70c0234346b48bef107e30fa300c56d0c02168a3f6c13b1845180617793232e6e440c1a688e1006116865a88c511ade04ec2b686010b4117261ea94390a96172466e8cdb199233645a1837518551726a1c854b0fda067c41085c910a22cbc5968b43161917262a585c916062c145a1837515c120862d18b068fdb50e42a593750fda21844288821165d2146428887290c31fb42a585c9160a208637786511eb661b447388af20261a922e4c54b10a215b460f86010b911fb65838cd109a615b465a8c2124e21804bd28b808d632d0c59646ab8ada453a0a1cb490fda2b6c57a859b11120a947ad88b4819303240a1855919bd180609d82ef26a221847bf90f50382440c87742d7a81a0aca0a1c559028505de87186ae828705dc0a184c5097603242a582d7007a2a745578a9312321c04344888b26f90b5e26284bb0a960b5c5438aaf1556246452f890714710b5e26284bb0b0e0b5cace8aff0b4618e415942d7898a12ec2c382d70c02168c4879351114118065948b3d1636266495e45c98276168216bc4c5099613342c386b10d560b5c3a78efa85af0b5c2d18afe85af4c8c9a885cf1142067408d8a4685a329c4539898d14f1090e9ed831f12d505de0a185870996133412184c5104217241c995cb0dbe1b7439e836f06da3ae4355860316e25a1c16841438ac6050c064855914e9050e064803d0286156457f41438286244401e80c90b0e15642a582d70b4663ec0cf8601260623c43d3892f1959050e01e858702ee427c0a14177807a12f425c85870ab2168c9919351056602940ce811b02ed168e2d18086933f037c1594143921e021ca4a814292230324488417787261cf40bb8a4692231564670414382865b14740490f8c721af69d782b28c73040c9f945a18b421af4a4a86388193032453f80c90a96244425d84c50a46243c54049118192158c5408a6f0a4616e448848978b360a9444b40c98ac603224cec17d02fe2bda003c0072a9d14be003852e8c4f001c31342d5800e0b524cbc0072145264e003971c931f001c81c498b800e3b724c4c0072b85095600382548257001c0954987800e45724c1c0072ac10b4600382d092fb001c729496b800e3792169c00705a516b600385ac85bf001c16f4969800e5af24b3c0073199035e00380d692c7001cca44961800e34ea482c007268123ee00393668b9f001c2e748e3800e605a424c0072e7520de003974489cf001c27340a1800e0282416c0072ccd0c36003830c9027001ca9746af800e1aba092c00702490476003811c8f27001caaf46ed800e54ca373c00724b11a6e00388e289c7001c271464b800e4b3a320c0070c95173600386ec819300f4064453587d6173497e94493301032632080c90a961a6c58485231a8a14d43d588f712091a6e32080c90a9612ec34d85230dce05f441b882d19ed1a6e25d86410a46032437385730b0e148c25c84bd0a961e4c3868e130e6a502c35e82ef1e31190667f80c98ac60322289c6512ae90e9e0be98f6819300f406443a1878a3192064c0c90a26148c0cf854b07ee19048318af915be2bac32e834f02fe54141ed83a10d8e0e9a320c17d0ae639f489c45138b0e148c0cf83f7161607b4b4c86a10c810326409869b0a96032447d8af926662bea064c8130d36161c2a580c9099a132c26485130a4638d4cb48afd16062beca5786831b71144e389851326a22082409c69b102520861c9873d1142282a409c523164e32e4585817d28d621244658cea8d37161c2a584bb12c2032629188130ca2208433e869b077e032471a935e92c3) (ReplayFast.packedGroup 6 0x45ac0e2912923d247b4084845902a2003c25d80bd018e00a404896a10fd6478205ed1e922d60714894845923da003c08480bd044e216c8f0851d1405089e8b580f32d3240ea05ec669097647b4894916b0272089c437821305c654648f0903b01e6216a007c527144a126c007885b130a4784257903a801f045c0a880f320760cdc8f085070fd6003c05e4227a3da12ec334886f05c6478442d850701e608c4655903b044e61ba14ed129052307141c581c505221adc0ba91ed071a423c1b2836706ba13b428d8ea721c205442d4820d207620e43fb92a9072e649414e908917fd16a610d82171c4e17048448a76871b47b40ab812d0d6e116414881c5047a3a9c870933b10fa141c3e891e10fee20e481d84af1d5d0e2e11e8a3085230a448e5815d038a08f410d8a31041a082c81d90e123da03cc41c87f70fa2165443e908f09da476c28d8a7d14e6141c8f0890111fa057411e8a5b06fa0e2c8d593812586111c8f74291838a08f410d8a31052208242ca81691fdd0a460e28a3514b507168f4823d043617fc0e281ad038647448948fbf06ca046c1489495117628d456f4291a3d207148e881ad2252070c7df821b0bfe0d948e58291071a438474681631fdd0e3610d85ff23d206b489481c523a20d948e583691cf2070c7df8291207603cc1c683ab00350e3609c91cb02ba08f451a829b871a20c4ae742919d9e1e4c39b9629041208348cf82b921c200448ec423d847a43840ef91ec847b07448f681e303b2079481d912923b252540909405014a066c1d59464846303cc81d84b1063e5522113c47b0536089c8ed847d0479089e14d847b05221af411384ed04624792148c1c3047b5a647df423185360a748e5815d052e467c01c82912356012c13a96991f7e070c07b86af0d6216a48f0422788f60a6c14e91cb02ba0a5c8cf8291235608c410d854b0bfe423c35e9731047a1f4415c87f729a63efc07b82268d7b0a6c14e91cb0a96200c3ea86b709da5cc484746b784361652358c29b052e467c14891ab046209d412046af8882042c9c090e103a25252350ccab0ada2c5a339c3df14c5199e77183e707b231a2284c58b00361424a67803c8cc714240c74661a0660df4806464b8d3a61c49334627802e189600385948297464c9474125824a052a309c4a310d61dca302d29729722dea300c78b2a81063e0c7803c8bd31bdc2eccbd12bb917260e2875481db0804bd240a9a89602a407645b3b12e1564094c129200d168e1a997d08b431f344a145258cbe1ca20b6c5650b1a1d8c1e685650b1a1d7c31a93eb0aca16343af867327ae5c8c0b6801b033e15942c6858f00f505b6194816d0aca16343af863527c60ca428d850f30fa2a042dc8a7b14fa53b453b418f9bae063a0e6c1cd038a5e9a28fc019007913d6a14843685530ab415444e589ca41f47f681ef20cd13962728ff303aa41b2272c1e303b23faa247c48f090e1902271c1550a4903a6108821307e203a226fcc5d18b64f8462b44d7916638d224ec65f09ad12568ff917303be43a2249c581000d0c86147832085af0b5c043448d8a36001a244c56d0aee3502185d223230e077c87c42cba06a184c24e4057884e015a130c6690c9507864249369276106f66328c6318c22d0c62b40a9815219020d8c6530cc22dfa003c565000d050e313972281c350e453c40af82fa1812053c0e10361001e2c380c92872001caa080a7015e12ec262801b14a629fc3a08a5b14e2299453c8a6f028629ca057c0c9000e161caa094390a96078405785630b0e032400381e10a9650e405381bd213e0984385874b294e28bc4c18ad710b909862c3954102f2161ca1c94a70bbe294c52d8a6530b229e20f0c0c9000e029c00d41bdaa82185c00c80ae82ef0294b8640a78b0e5504a1c854b0f620fbc8d2969126ae0bbc0c8970d1a2e3fbcae5808b0112427c30a848d2fb6029c057c0cb14a5029e04580890c2a0782003c0c9000e09840bb80a71462638c2c3935707e61b7425d9439099610e4262874b14e602bca4a814b0ab200b4348943909ea4e44211866306161222057c81f26d221241e98f4d015d050e2cd8685054a197423092b30b55029e0bb8261000e161c06494390a96029c0a18a43147a28fc5208b430ac628ca0a1c54b0b0e06f405382cb02860522165c4b52f2a29cc49f8aad14da5ec435541bda87206f40438a4320d228f451f8a41298e19ec32892c6837b185c9f893db059505de13080070b0e0324a1c874b26ea06f4266869131c612ec26286dd27b60b2ca4a8149029602242ac802d272205dc27a8667091324b436042cb903e28c20dec0070192161c9ba8a532872152c06585870192001c13094391462021c3a5870b037909861308559033d0986003858701924dd406f9351039f0acc51840cb94fe296c53c8a7b1cde29f2003c559000d02be13084df0a3d029e38596e8800f1684064874b0b0e152c00380a7099a132c34898e3098a4d5c4b186dd015e073c1f980cb16121b5440f936910920f4c7a68645225d073e9ab869128721d2c9ba81cf27b6207c59f8add16962c9457485d9166502be31c93510c01029e2c384e3015e131c2448493092a029c58486a1103d02be27185872872427c05785a3059502be9ba93db015e2c22271c5871612243c0a1c563213d02be0a4881e800f))) (q (ReplayFast.packedGroup 6 0x32ac4e187010d121db447887a700a616a43d44053920601c42a98557092e05e40298971139a17245e945a988961c422bec3b31315155e22589be8aab112c0388751007a240a272c1df2041125e027805109ca125a225c903009e01443c884bb26ae00346fd890309761e449ab844b001b0fbc006450980ea01cc010801f009e014403b8079033a345c5004071937600846d7801f00e2066c0398075045a013c0288497903e246a038c4970ac201c224bc49700e11396028804f0421125e027807300ea01dc6d7807914020144108850912050b3633e82cc866b0fb419a405380aa014c24b449d80aa014481b44978bee61da228c2f9001d0cd6228833511c5112e03a80730459049e09390f703350e8653e83a119f50e5e0c984b70326551c050419387860e5c2aa844b1e9a0fc41ea855508960f0ca2b84e503262f1c5e28bad176e2d6424e86ef069e0a8cc1e854b2ad2125a0c9d2890aaa112c1e184e50032064c2be855714fd15f6a2b8a7c8327239c46f92810c36319c62b8b6b18ba12743c882a12872064c6304557893a598a2aac3290787147c1e145359e2e28ea28fc6a30142147c294c78b2871147e35180a10c02147c35180a10f161a8c050878709ca1a743c1876307de0efc00c8a5314ca29f4bad8a788a3f1a8c2b280a088db02843c89540882330241e28a5a814302841e1c01914f50e7e4ef85cc8143185c05040cb85460f0c80a839e814311b4272834f08961a743a5853501961c3ca14963b07aa1044328851f14fa294c37786fd0d024a2453a8a7309a608c41df8f4d168a047425a8a6f086e64fc49b88e714ee22bca3180a12905032e20880cb0a3e29f2065c4e50aaa11b41a780cb178229e41eb823c8197179c33d84e508da155432887470032294c065985b112e4a242948a748aab5504b3284b50dba0064c688a7314fa29e421b83748a6b147c48144e58032296a271c5cb058911b6225851f14c908de33d85e722fe08da225c3ef2d221e441f784b5097a14d434e80190822294c98894291292032c21bc99514dd104628f8a7e872f1e44b48438d8966013c52b438b8d1664e21b0c57b0d120344309433782ba03ec6df431f850a0a24353431ba30e3c4489d40a188360aa2020c0a100810b161a2800e858743bc0e99178853b207ca4a84e4847b194437783c50463645439442218a9e11b20e2c463098106b61b084e6831706b46f94187905e04ba0a6c31d04665082012c37d02a253fa009c86f0871003e00790e10026053401291e502b6575484740258026163c8b5800f21c2055c8478119029a051a009c013046245ac14e8013046245ac0e2823d001e43848f4817923da149c110829120760b0c10791d9004a5f5407182c503161fd43f38891030e2e9c2be4025858608c48b5823d002607148f682210522009481d42c5a2d603dc46b8fbe858708c48b5823d002607148f68221052240ec8f4852702f20b0a148c0f31d4620e2110c01323d208848f291ed0a4e05e4118916b038a08f400790e105220b0c81d809710721fd43f387bf02220612161c10312b628e2148c49b0522009600790e1002608848f291ed23d2149c0b48051028e00ac01289fd2e1a55041628ce08523126c11091e523da003c870903b093e5e5c8f042318442163c8f24221801e438411095cb211d089e22d8e048443143c0098595044247b400991e9001e4384769912903665b3c08a85270f9e1f9cace81d10406061404b903a8443004c8f482212d9e44a4113800f1da64382113c0130a1e1652110c50f002616548e582211f7e003c870801323d21f6444787cf0fce3b4c89481b3022a004c8f491ed0a4e155423d96991d3240ea110c7d9110210443e887f7111e1f5440187c3001e4384110806701ee03c4288916b2076080c85d91ed09fe4782110d1ef08b6004c8f481c9001e43840c5916b02ca04344f08ed31c0a47b414b91292356149c8cf85552c7a155cb2b847d0586361a0c5c23d043d004e009858123c9036600d95af0079004e00790e100a2143c2c48006801f04e4009916b001e08f42c091ed23ca140406c8007009e007cb1c89231f7e006c0e08e9123a10366009800f0b0247948f685011212001a009c10d0b1e16248f691e523d2055428080d923b611141138099211e44a411887db00265a0c23d847d2d6a3efa06cd1ed0b1e4794280858923d23b3c06c83ff0316423cb2982272252112414891ef1f7e554c25681c90b9e138c0e881f508e640ea0c5c0d907fe5b3408691ed046205ac2c791e50a0205542c491e92076088489481170a4e025c0218c010fba08b43f4818b0732006a110c0d9021a05ac225827507fe0154229858f23ca47b476782911f7e00d40788221089247bcaa984ad0b9e277c27385d1086d0a4624896b481b347b42c791e50a0205542c491e9021a47842208227211e08c406c81ff20761f6c288849f0026666443b40d9821a47b42c791e50b1247a48f08441044e423c118850101b244a20ffc11b03fe029444d819c84630744b7e42278a023b3c089965b211a4b7489481f5039240ec4b48fbe801f45ac11e85950522003a063c3ff2d99003e894811722d607148f491ed0a4e003c7df87b5012a2362007d1e9225247b429381391d9e003c92484c5096a02f459d8017116102f610982112a920c6c18f86ec801f) (q (ReplayFast.packedGroup 6 0x21ac457889d142e1284251895d0a26013422180f50bbe17c4a498a6106aa29a44a297a5146205e41aec71d0fe10d260cc8030860b00cc54042ed8af615dc5534189806606245404223a66629d20c4c6b10d9a29fc53881890dea118433f936f11ea21ac250870d0cc629ca0c4ca732666146c989957911ea22bc28985df0e6a1cec2c3818915521a6c1ae900683134ccc111863d30fa29d2019c033002e28bca53878f0c96125a08ec829027615dc2138188806729c4358803314fa1be408e842714e5047632985e70dc25dfcbe54033806629e43878697069228c453e811d0ae2088c2af8a7e823b1c3c53a80b189aa1b02019c46114ca00cc529869f14f21c3ca1c963b0b0e28c453985770446222423c801f14e900ce53c82f10e961184329870f0d2e50a41ea811d065a41fc53f8a7d0dde182453b94632926094c20685df2f9622fc43187a7090264b40588032823b0a943a384610cfe194c1c28b69117e22f441e886324a2206c2cc97f9060a29dc1df8f4d04ae19bca3182530bba10341ff811d09020aa417646c187ae61f235ec595213e1f7a35bc78b2cd91ac62b285298d6229c42308a7d0d6e1af42948a790f5e29ca35eca710d621adc35e973314e91af62b48a728d6f2a0435b857514e51ade53e8a812e7a23d4457895d14ee19aca2f891e8d631594351847b0f2a146c68d810d099e287422d901e8d5f3d4c53246a7b0fa01d4c4b468f839221f20fec16503f919ee7c08f5703b63e9233bc69d12090dce1db837286974d6c1a5466394e2109c53c464b8b12001a27dc339054e60da23cc56d322111b6204812488cf12d44584409a8ea5254aa141bd82fa50f2057c0af0d3e11ec3c5878f0f2231946318c6718b6299437785530036234c57588e708ce31749448c59037a15dc27d4401880211e420484f0815f1a7c9f79541015e319c2b2846c8c5748e48868501247d178e2f185e7193511b662d8aeb1812299409d86252e66067c62e868f0a9e42da057cc650ea211b40578c590c4f192c26fc589092511b662d846d09361a7c3be870f18c2109c917843905c65514a7892bc88db316c2bb954115d502be62d8627015e32542368c792a822bc42bb847b09bd189e6338c5b08da550431393e1015d189e2b4856d15d902be62d8c0f08da550457a813b1926328c2a68c7f295e1eac474819f14d602bc331446d98b611b43138c0f19462bd464998d9110e21c44a7850f0c55198e2a694bf217a0efc298462b992611b40cf862a8c4f11b462d8c5d0cc6067c313466398ba11b462d86ef08ce2baa315c5c915d6302453294dd0ada04ec0be90b88c4f30445368af70276153c4ce856d126a42e428794dd0b911896a4a94752079186e0be85511c9912ae3c7812688ab066408f412d88aa12ac096829c8397072c6d346139002336a176c0b105d904ae081812a8c0305c4cb74525878e1492162c4f70589048609080308bff18fc31b81030dcd17de0b484188b9b1614246401f8e9a5d1c49893eb09aa1734056801e84630d3c11841278ab216541a19006803f007c093439f803e0e7a124c01f0491174600f86268b93007c31242a9803e0aa2064c01f0191124e00f8492800f007c003448d803e12321b9c01f06e5170600f871882e3007c0b845a9803e19da181c01f0605026e00f809a88ff007c23f44c3803e130a132c01f04c9155e00f8a148aab007c4e541a5803e06922a3c01f13790e4e00f83928a7f007c2a3433b803e0cea1a0c01f06810ee600f83b88a7b007c8b0452b803e295a284c01f1f59127600f897c892f007c727446b803e37fa225c01f1529106600f89748827007ca05434b803e0d2a1ebc01f140d0dd600f89fc8187007c0614347803e27da19ac01f13e108f600f84188433007c4f2419b803e277a08fc01f13b5029e00f9668811f007c4eb4081803e274a03cc01f13a101de00f852a80eb007c4d94073803e26aa029c01f134900c600f803080a3007c047404f80a61a8c3c580a1009e58ec385801b1292331465f8c151976330c65e855106e9013e02986a30f16028402883ef289232fc60a878f009d0146351878b014231645dc8c1507ae0142029d42907e20fbc1ea86a30f160284028c78f198a330c62c8bb9182a0d3c11e404f872e02045ba401f803e246c02780511206006cad785872df1013e02780a700a2014c481807500e601dc03c97770432164c08f8a01007a512419a834712a6003a053c053003e24a44818a2b00a25ddc10c858f0b12164c08f8a0513e6154424e4071814e3c72028c04f00e20144029890300ea01cc03b8079023e280428483ab0336133c2b3803c8337240c6fe819b0b0e1d8401e419b920637f43b2803c823f240c0ca801a80e3014403a80732f8d0146481807500e6125c2c485930cc608b2027c01f123500861878f63075618aa00fc07128da074403a80730042007c0278051033a08b440f407180e201d403996c680e307440278051103e3cd4944811f00a7014c03a80730aaa08b202ac0d706d9014e24b890300a6007c010819d089601c43a8803c80a7066c2a593eb120601c402a819b0aae125c22587510a7e11ac01e841300a61e64946405580aa013c34984710965066e0cd844b00e21d44481803d1235066e24b804f00a214f455a4053920601c42a98021092e007c0cd8557123a) (ReplayFast.packedGroup 6 0xd9c742411180023884024805910aa00ec0378275002a3bcc0698e0302de1062069c01d1cc621543ec80011c42016405bc1bb2a5901ae0008e21009201640e981db03ba39046ee8ee902023af407d806f04f20a1c13f8e9b1e02053474240698a0625da032c59f0b32019407d80f71d7a36d4b768917057208fc742405d8a023bf200ec85310220074023c0011c42166c2228447087e3bcc7808eef02e604341138171257e3a6c76882771d09007615e80159dfa213443c80011c42016428085108003017400a8ed31c820004776803b0b3e167408a801d0406377402380970f3a212c0ad82bc803b537400ac05d002a01ac7208efd041237740008eed003a3bcc2228e6300b201a442687f7037620e2035c0011dda007477984451cc6572c70180692a7e552a00ecefd02d25a6c7208e632b96380c0d38147022200b400a81d100023bb402c801d1dde5e5c227849b0522377410780e31dd20edc27a8e0c803b01642cc8186802b398ca4a8e03002a3bcca9d8e411dfa069c0ea4015a92a380c0008eed088a01a442a87d92a964d44720400180023bcc00a858f1cc5005600e8ebd01f6000477981692bae13a4088811902923bdc70181d12b01000600e8ebd08a602dc03580d30002058c0b38ed1050a398c07d8059035a3bbc026801509fe3bf20d6c1ad1bba02dc731845300d6034c00094951c0606ec2398efd014a39040eac1d9146106b622980b700d6034c0008e63292a380c0dd8efd03c628c200ac59d0b36110400a41639cc6525470181bb00a24ebc0818e4103aa3772069c037006a380c6da816302120142000c0011e02112400e8ebd050e074405b8e6301f6081477783ff00b2572cb668e031bba06ec0239380800302dc731801d1d7a367c06980011d36037477781ad040a0a1413f8ed11d0a059c1648982835b367c2cd80370072268c7018e850ba606b2102c04d03a203ec02c937f0ff6572c70181838376087206ec3ff095a554c06e400184f20002069c1d1003a3af405b8e6301f601646cf806d08823bbc1ff84ad2aa6037474d804b01a50376b5c85d5046a12a432040d38b3e166c069406b803a3af405b8e6301f601642cf859b010a022413a80dd03a201ac78082271d3608943fa880901a7097417b82f91dd2083c6ee406b84ea167c2cc844900023a6c147828b1da23a1403588ab25520902000c1d101f601642cf859b000237741078ee905ee0974025c80f04490006025859f0b360be412e8809101a1e943e4800101a503760448148816f114c4f0810d29ba3b4c720827502ca007475e859f0b3608141018ee91bba03d417e81830f922034427825d1d360a3c82f8ed100d63c0200ec453003a3b4405b8e6302ca2784040827505263c04742858f1de601ac45592a902ad02de00e8ed12b96380c0dd80b71de617dc6c7827505263904742965f2a42055a05bd5cb1c0606ec02c822108f612446da80f701ba02dc72081d126a1088600e8ed12b96380c0dd821b04aa3bdc1578e85021e3c1c35f8efd143a126c177889300d63c0411095290e260a22177d5cb1c0601643fe87d710725b3c6ee8e4104124d42157c28102ae5484b9842218442380a144c0590b3a166c28b887710f6215c3fc842b10723bbc063c0c71bb909562878006803b0a6400e42219b3e167c2cc84411dde0884a918e8484430ffc25685b72cf6121c12a41bb8376069c0df8db51c820bbc77b41d583aa28c200ec453021e00720adc44500d1055e2cf8599048101ae2cd85990e2e0a2422485f280d316742cc841480c703ec75e828d0831016602c8e6302a238840ab805dab96380a02cc06b00d216742cc80591da638840a781531c063b44110880710aa0aba02cce4105fe380c0a78e2102b63bcc08a806300ba0164034859f0b3a1664a3a81d1040a080c7748ddd012e1e7c3d187c7100a060cb3c824105e23a6ca958e8485ff0bfcae58e2085ff055415ecef30b223c1a157c155082a3bcc2768eec8443167c2cc836703630904742417f8496112a01fc22302fe153c0d88463007e0f045ac82211b325cd41ef86d10d8a1b2c36997b88443088c01f83c116fe2d641cc8f4d077e0abc3c58604807f088c01f8221085e0ba2110c223007e088415180b308c606c42a7817f17860bfc1d18483107900fe2a7846302fe00fc0d88b7f06fe2d62157c2a50d02118c0bf8747305e20f44628b64844741fc53d40cf84462a0433f86ef0ca21d440668a6f1492033c35288bf117a1e9c433992d077e3d341a8980d14a60a84a3d97cf113228c2067c5df0bd6033a111c0cd0446177c2f5949314ed088e33f86ef0ca21a9446088bf0f4e61b4c96854b077e29bc5ae8a7703121bec5394189913a2254ab986eb1795033e9f28a76819b29c43588033019a29fc1118a80819b1ac453f818914fa0e1418286f70dde13543588033031229c4230867f0ca611ec24088f511e623c4432886b115e22743d38a170a261aa492793e70bce17c42f7832d077e152cc168497055e25742a39799019a28c40bc8a9f121a29842bd80cf06b90abe5338a450aea0b0415e8dc31265033626a83510a8e5e649ad8a31032e0d842bd8a530942128c21280cd055e01d401885090896102a24bc7110f521c1a240ca710d9a5cf21c2c30514e21bbc37b84610cfe194c539857526260b3447a88f310ca))))) (q (q (q (ReplayFast.packedGroup 6 0x43c400a90990226053c22284490882481490d920d00e205c48f8803b0262050201dc04521e23c2c1be80dd2365009601d802f2422011487880152132044c0a78f0b25ba04bc99d84450892110401287cf03a2481490d920d2aa61cfc2568b9901ba46cc1c0837d240647c4095817122c500ee017804522d100be017858f22fa011c02290f1002a426408985812b02485a017c58f22fa011487881df24310056017802d002a44c4022858f0c9659b48b4921700760804539801b1a62036201dca31166615442a98cab28da2ca2017c02d002a44c402281ff3021005602290f1002a07ac90c4015808a43c408b802d002a163c02290f100b2484200ac0152422163c01640158fba1fa40179043002a48142228045009643c200ac04521e2045c00a8fcd012a00ec90b81b7030a149c90c403b8b1200b2017c04521e2045c016816b012e00ec02d80f101ea3f348e88081005e481422984912d92537c0149493084500be016816b0102486c3f188350fba0114878805d236600bc906844d00ee47c41be838e805f171c017405d805a04340b5804521e201247858f09051a113490683fd005e1e7c2e2822f04da0c4c18486ed05bd00ee04b804521e205543f087cb0fba045c016810d02d60124b2782f100ba4744040921b29924684149805108a61134902920d00760ff4017827d0f3e17148d9822f04d9017602290f102aa1f2c016810d02d60124b3b91b3044e486c22482872992594419891a1240a093c7e64059a2d2010a026c105014638ea025c099243100b68be85c9008a43c490c81df02a20134025802d02365b34b5091312182410c24d8290809748642e4917d009a13ac2769205008a43c40ef80592d9a5a84821849b096a12f402e804b0bca4304518405da42e3f34321971080b3485c02290f122fa48640ef815100525d1c02c8fcd0c861ed423e8a310fee5f744b691312db6068c821909d00f90166ba380292cda042406284b507a250e40018466809b1724275921709da4814270917d008e486402290f1241a141c0c591310236013480184690097027c0cd804a809b485c02290f122fa077c0a88fcd0c861ed423e8df68097027c0849783200600c4051867505521314296823928810116026804b22fa016402e95cb1b1e4264022913080bb012c8be921903a20764a9d913080b3012c6c790c0808f03dc0238fcc809b1724025d4dd1da6163c90c82032b9648440e891312086025c2c491312132045490b81c72d9e149cb7140479e1603ec07991d120865a64b14867509160b3c416830d2a9100deb6f95fa804b1104222920d07fe481200ec04d08820cda00ac4912d31000e01e89188003009477980470002388401b8e030226000c00a8eed0092167c2ce801d00861f743cf804b01225b246da401d80ba009477980470002388402c8efd03ea07ac6ee8e41003a02942398eee809700940008e21006e380c3e8804a80bb009477980470002388401b8e030226000c00a8eed0092167c2ce81d100861f743e8879f01225b246da804b8d1e192c77b4025804a005477684e91dee00dc70180011c42163c7318efd0a0e5a7477780f3018d009601b8e03000238842c78e63004a06ec99d4037802a3bb42768ef3008e005477680011c4201642cf859909de3bdc01b8db50096398c01280f703860074714821f1dde01b422487f71bee0ffc78092a908f659ec0d8404b802a3bb401b8db5008e114c0008e2100b2167c2cd8599021a05ac028827500963a1412087ff100e2024440851108923c040b8905f1da209dc74d404b84ea011c00180011c42012402c8297052a0a4c7808ed11d7a03e428a4037802a3bb42778ef7008e000c22980011c4201242cf859d0b3212448018e41022e00dc731816b049e029cb6494df1d0a09d404882b92f7900de0c580671cb5007622095db0039000e00a8eed0002388401b8039006a017c030805b1c063a146da824f1cc600942768ef300ba000a023c00100ba388200ec59d0b36140c21640158b3a166400a801d1de6111420a402facc21f94034401d802a16742cc841508b200747318173021a014413a8447087e011c7808eef10164afc95481571d0900760008e21003a380c08980150b3a166401285811dee56040338414804b00040128e20803b00542ce8599003a3c042238414803b00542ce8599082a05bc2cf859900da019c21f8eef003a398c023810d10164afc95481b0803b0004710801d004b077c77e401d88ba016400e8ddd0206012c031401d82de020475e845d0002388400e84131c0a3b4482a8e9a803b167c2cd81091b6a007474d82f90b42097200ec5d5003a12fc3dd872d1e0d0076b8d802f2d71005601d80011c42214c425884d10221f143fb801d1cc6005421e806d00ce1114223843f1de63c0477780251d7a01947018063020604246ee8db503b6250cb5482f105f2126c0468e9a80cb000471080490b3e167408981830f3a07440ed809108e63772031c0011c42167c2cd816f08263814768825f1d35009600a84471e021114779801d1cc621543ec80011c420164040816f016e380a00ac01d1cc6212c39f8853100a215401d80011c420054779806b01a6380c0b7806f01de03ec03180651d7a3a6c72085c1004a3b42037c0d31c0600ec42a80011c42012402c806f02223af4142827f1da2) (ReplayFast.packedGroup 6 0x3c4079d09d2a5503be07280dd01720aacc19963120365654172874f0bbe03bcc6785d704665e941a887a91026101c018819101e301543cd83430b9103beaca82ab30663c5a074d27b023e14ecba340e581ba5192071c859156633d206ec55d28d20aacc1980b90aba58c43cd80dc81730aacc1990cf2056406c05c83ef01821b7c3bb870f0776038c9b089412046163c26f90a531321af2071c2ab3066030438595950e1e183480d80b90eee038c78b94650b9213ac00b8a3b14f5038e2ae80ddad6e1722060d01b01720aac1a883bb07de030406cce8d01ab501ca3240c1a0361df42c980c0818f033453740c5b0fa41aa060d01b0efa02e415598330182161c172959506a20eec1f7936104760bac3a780c528ca035c06f80c7049a2d14b61853481a72ad40e68da6818f28c452986db1ff6580453e8a770d021c5438b84da818b406c3be80b9055603042c383ef2b2a433c1a883bb214a1574ae694f1177e108c27c40c1a036657a05fd7a91d3e3fa40ef876e817b1d1458440b9b04e516205bc6ff119e2d4a053ccab0af215ac587406d8eea01b414140a39bbe0eea04cc099013b133426583928133146c2a587991c264fb4aa1860b043205ac2e44097886e29fa046ca8105a2294a040d46d14e901fe5408a7b14ee29e45398663103901de32d8f3680e31c04269943711be1d6430c861d2839014e20b86752882014c15682a9026a16a2029c67528820b9c175824d017e0304029834680df2a340668ac080d72bfc60c813b199100fe037806b0ebe19943178763077e0f349fb95e9283232cc672803f00e2336a01fcc6316fe153c19e803f00ee33e4631801b199e068458240778b326584aa08cf5183e333c58286f1017101be3af863530fa01ba03ac3770cfa315cc318c1280df01bca0c93f70ec60f3403580750ebe19941df801b124e01dc57c8c57195a32ac2b6807f19720204a1c86170c1a3c5c8a64081b2d232a423c867f04b501fe33e87010d9d01de0358763079a006c493806f00ea1d24af4875f0c5e263c0598f8d00ee153c62e407780d61d8c1e6801b124e01bc03a8da915fe332403b8ddb19c101de0b6875f0c5e1df42ca83432a8501be0358763077e0f349fb95e916e62dac5bc806f158e2ddc896888d2732420c5b240758036067a038d74727ee50640b695fb285d01be035876300db0f3400d406ba7ee29bc03687630a5257a41df83cd14922994151806b150219f4ac88a5a80d701b43b3861700d501b63af866514f501ae3b183bf079a4fdcaf4941914de29dc5408a6514fa14a42cc86f12e660e5c53a8a7314b602e45184069868a088c007406781d61a4c37340658e8e436a031c2e9199d01863a5814280bb0f6c6d9405b80fe3d8a02cc9271cfd006603a8454801b006400640418b9e0102025c4e10f51012632385fe80771e2c13d403981f20352017c2d3131d00a6330903e80230de42df4005805200143c98f39000a00a43c980111e2639440f8874d0e9e18a2014c005002203f40174011800a58a4b4c809d01fa00e4103820f2bd25e9401483f500220014b4c8039040e083c07180bc80230014b4c80fd013a00e410396292bd2083c01497a503a20f3c46a8e731c5a0b6c1b28ec71dbe00441be83f5063a3ab201ccf430f2500a607484b7014100460a880fb050a0a6a002c011000a019c03240118072004488c803b000a06d41b2912b02ba0da489082811f1a03dc0e8913705360decae590b68023001410380ff005d001601d8ebf007200eca4a90b71f1a44640da836906ca44848958029000a012425382bf002244dc18e826a80930c449754005805200e401d81b506ca44ac1b491210502525485b8103095e451cbea800506f644dc18e80e5004e09ccae384d6800b42dc8a384af227e141c081849b1f1a446407b8151009600148a1844302de011c8a44029807200ec0da836522560da48909495005201248a14029a16e448c1be82811f1a446407b80350096040c073802900b1012e7c6911901ee012c85b405982165b3489f404b89362494257913e809316348a54039807601740da836500ba0cfc03086350c6e018c0348038808b22c4214403980ba00ec6e09495009601149ed831d00b60df408180e7012242cc76184a702a6045c02481b5020e0da409e803900b101a601d805d067e018ca4a804b02a601a4bea84d7085101a624d805d0096045c3b38429020e12bc03485070afe04fa034d18903523f5a031c06300cf00640c7406380ca0112030c04500c2018c032c00d031d00e614080390fba1f8439f896d0fea4dfc21e8065099e11ecb2e82251f3d01964c5807a80c7018402e8dc104860112030c04500ba370402f84b500c2064c25d95e90141018602e81b5008a370441683a92a15017e258896b0bfe20b202ec045007603fc0b58306808b01142c9805c808b011402f804b2b9600ea02fc1390425011601d81b506ca0cfc1b480590502525476c804b008a00ec7e881a91d7e460202ec03b00f605ac07f802f0459016e33c915a80b345540d48faa80973df40d490ca808f11747024045822e0dec0a98e8b12dd00be017948d003500ee187859322e100be00d818f2df25e9400c86b2804b03fc1019990802b00bc0229169004a00ec0179211008a43c400a9099029e144443c87d12e5d00ee0179211008a)) (q (ReplayFast.packedGroup 6 0x3cca3283ef2b9600a4077c3bb2aba044a014c00f03a20054bc182011492296c16090e700523f0c0778fb2822701a41a8836b022265bc2ef9927118e2a0452d8e3d14f10446087958c81e31abc540406192b22a0202ec1d7063500262228008807f28c408880fd00c200fc582805d15fe03c457e98b115f6044c2648b03096e1a0c3db4113807e2c143cc80f181fa2c1c088803f160a017457f8afd28a203c2088ca31007e2c1402e8aff0aa203c207ecb0b00f22bec01f8b0500ba2bfc3c88afd287215a458184270f0a48ba03cc03f09762c12030c03f160a017457f83290a362c2457e8b070dde018457c93df09762bea030c03f098a2c1201fc05d15fe00fc5848afd00c22c2c33e8fd311e24cb403c8afb01ef621c518407980c22c2c01f8b0900ba2bfc26b841d096a2be2030c079117a0184583803f16121944a5386170bbe5f2c57d4079807e01e402e8aff083e2c2203cd24b26ba0184583805d15fe2bf4c2394af1616185c57d4061807e03dc46f806125024d7447388af1612194402e8aff00f22bac518906900b215445b683d528520e0c581407981fa00fc584805d15fe28c4377865115fa160c03c40fd807e2c2402e8aff1462154407b88df00c24d74473881715f2118c57e859702f24d94bd28acd158e23b4c3a40f796121bbc328805d15fe107c3a940619616017492584d7309500fe2b280f700c2159401f878b1105018603085651bad03a62b2803e80c305e451880610d6e2c2c57e867d00ba2bfc52a84c115f2119403cc4b515f5018602e83cd033d017601c806100ba2c1400b84aa80c3625c02e8b0500721564ab484d5002e4f3cba393eb0c6a13cc08d8335285e2874afd808507ae092c387925680bb00e43c48b090ab255a457d84d52e8e51b49f585430c6a117c23b8afd31c61e443879357024e2c0c56f851d0a32166c3428047159a0fcc2d581970756228c0308965158e0d0403c40478f22192410c833b010a61fc07380471f5100e6088803902262bacc4b817901d22c1407e8b0b20d20172089c0e925122bec5828b0b09aa2bf42ba931311ea21ac3d4870d1606109c508839d0bbe17849f28af8807303a458280fd161219445858b070f361bdc00a8a3120d223b41a8894731a600e2088c3bf01d22c1407e8b0925122bec5858a3115fa4c4c47887a710be51b42a98af881fb03f44418b0b01d22c1433e80fd160e05b48bb840d277a233458040fd8ac203de3ca803e81d303a4078c329161103a6074928901e22c1c3778b0b15f62bf4282985c81e315649448afb161613543a6851b09e650bc07884e70e1a102457e863315be2c0c2138099013a43f48fa837d06f625ea078c6df0f320274709405d80ba2b7a074d46d15f103763cc809d0e79010e2c4822901d205e40b580431c1628c2021c0e902d605cc07880430b263f8a021c0e901ba045c28080430fba1f440b596cf0b263dc206ec0e902ca05ac06e8a3081e33f6c7b581b3146103a607481eb0b263f92074c1650b263e02072c3f929ce58cc18a866912c103767be81b31eb1031667d8553196902f60db81b31ee102e60f390568147162c0d74093a796154427b406f810a0c82026d7a5289200b41008e23009a5192016c06f0a3600b2037c02d00de024c05185930e79028e17282ab012604341ad80a30769024e016806f05ca024cab780bd005a406c037978901720aac04997ed077612e41a6902b2ade001c2a09595219e0ed406280dc803b48ac8c7923323ce00748fd40dd88de0672062c20d0966001c1cd84f081730aac037802d01265fb41da83d5077602e4c1996312036565417280c507d600f4a95978900fd0316ab7863907f6620405ed2a50e1a1ea2049c2e52b2a0aac867802d000e0d6c2ca874f13120d9c82884f880df0b941559833005a565414b845b0c221c3480d874f0f521bac1da83bb102601bc0c883eb2a5652642038247006101be3a7802d2b2a0b9414b845b055660cc308870d2056433c04980070b2a1ea437583bb10260ed439785df047658c4123946501d23a340ce80a5026e11ac0378ab5017901be03780d3018901be21b806e812705c42c98738805b02e406e82ab01ca1b7c1da83bb012600b4a3283d50dea1b74175864d05ca08ecc1990cf2c6240acaca879b001e03c41a180390f360e648cb80f706ee465c981857301fa1504082c4eb000d03f666e8bd119ad03de67c89af0c2503c63cd8015050a0e6415c80fb02ba03c467b89a9196633944d687b30666103c4118dbb1086154c1e440f185561b7c1da83d50dea03c4981837681e323c43d380f119d232bc67386ef11a629da078c8f5113e2f444da8cfb136220cc2f6974c80732c2c5808b050bb22c1a016d465055660ccb1882e503a242741058201041a03cc3cd802d001e03c401c8f570052070452d40f1a1a2054c005403981de3ecc86a81c1007229ea077d05505f23e040e08a5281270374a3282ab01ca1b7c1dd83b5017260ccb1882e501de080410680f30f3600b48b9903f235e003c7e181c1012503be06e94650556039436f83b507aa02e4c1996312b2a52543cd8343092a0ddc5808b05102a2c1a053c0a70d423452072d44907aa0b94bd280ef01ca037405c82ab306658c480d95950f363a3407898cf0c1a480488691c106ee0df460d8c1f24ca3082078c3510e9e) (q (ReplayFast.packedGroup 6 0x36c1319774810b0234a14809327fa4fd49f982b10d3e0c8c042863a81270234a14809305621a7c071c32b01b65cdc2d740938b26019c04694490f22161c3c58093007d019e9a89495011a161c03383bd0dd651d42794067a6ca164c046804900cd013e538804f198101be2c9806e81b71a7c97d40c1a796018c27b90dd1b3902ae3a59543203a046c2478a1d01424eac0ce409b9b3a18b401f406f818200fc04694290156030404d83510f22161c3c780db014a01bc1b7811b033a4eac31c406f814a5124bbc8847281a039c158869f06464eacb9b806f04dd03761a886ba81b702ac060809b06a202343c885870f161e3c06d94070d75036ea248ab51ff6036c1a2862d2796037406b855328da367206ed4490125036e158869f2ef20c9a049c3451562024c31640ab8f22023404d80c10192161c3c7944901b618fc32483af302a4d44055952501be046c0d288472dda3d8c06b8a3081b751241a2874b25ae0d8c1b480db01ba0e9411191c3238e07948af40dd8f265bb47fd8083275d036e1a28a310ce211d2064c08d28921e44158869f2f02092c12894290d3e40241378f4481830234a24879128520304158869f0db20304a52869f05621e2c3c880a106a2161c3a5858d01920dbcae58eeb01b640742478a1c819316349b094a50b0e0d94aa140c1811a030410b809b03221e2c3c787912852063405094490b0e5e0c0648abf068a051cae5808b0112059c84f8615074a08f406aca530446038c3c640c9811a030410b809b031a0d44a24878b028e572c0b383ad06e103063c8878b014205dc04dc351011a1e443c594c1077a0adc04d80a12e1a085204dc08d06a20ef4a6094490f22161c04d804903d9026e31f835129820d143a58a310ce2263c253408d8b0e0fbc2c9808d0f1e1e443bc8777007e0eac1d983ef07da0f543a580c901be0eac1f780c101aa0eac1f783ed0e96035ca32809b10260372060c3b107560ecc1f783ed0e96525408d80c101ae037401695372986636c079846a81bb20dcb9b849c81af0d1411187c08193037c060805b292a034a060c6ed200502362c983ef07da161c3c5808d018204b406480d7025a03bc66f80dd03de07640758005204d03ae2a981b3195a0a7425a84c701d5037609680dd0aa632b425a93db197a0a7406881bf201d03be0be857101ba15442a78457198903760028a512231035e1f68bbd0ada2eea064d7d50a864f6c371881e81830fbc01f408d87de28c42c985870f1624c404684b50c4a025c083408d8b0e0fbc2c983ed27b6189404640938126088a04dc3ed108e5c641e597a52a4e0302046c81f042228c203ec2c11491019e0f6803e80ab1c8c398805480831a642388993314a0104218809a806f2bcc0688c7c805f0d4c5e640298a361722009c01b1b5e252401e400b9c76034a001c0030026192a001c0290006004c1a8803700160eec1008594801700dc0148547000656c43a7863f055600bc1d9898f00ce18040054067836a131404b90bf149100de014800300260d4496b802f0b2a65bc22d860106d60a5c2ab4029806e01f400195b1002600a406440378006004c2ca8029821a4b041a19464803b1fb466940038b261ad435c86bf00fa00a4009803728ca000ca4a801d007e3fec36d87bd0f821c5c67e89b5136233441c8857901f6023200ec74f26d2040c47d8066800712ec009803706a21d3c2c99465213a035c0bb95cb042e0ecc4c5800706a2164c01b9465213a035c23f80030d6a1afc03e801328be131401e84050039035e1dd82b701ad000e03e8daf000500de01b847f213a161c26284bb0b261ad435680130e9e03742e781771d4e10042be821681bb42741a883bb2aba0adc2d480d7ae1a1e8201bc07d00260d4401b9454811b03d481440378b0e131435c808d2e8e401ca178367006d023635686b50e9e173c2c384c5097610044c582b51b5a16a203ec79100fa004c2e4407d80520d44698804b8686648a017c351021e03cc871401d812e23f400e400b8556002a014c029072a04dca3240298026086430580dc8047023452d401386a2008c009836d06e205d42e082951c7200a4399873132de16ec96b8981064a4fbc1fd402986a204cc009c16f04320d440b7802f005218dc32482b7056a004c09a84ed0a55004e22c84bb0b1a004a014c02906a213ac01192d70776163cca380df098a400c2c68643039d00a61a8816f005e00a4011980d28aa1a54275804b0976429438896a10bfa099c2ed402f81e61062014c04b06a21cac1b587230b761c9c385802902de008ccb7987f0776046c4c083fb064a029431c84731c720914276838c80530d443a7944925ae5d5c06b872b0e4e1c8c1b5811132dd008e84e802925ae0dcc32482b7005e05bc276802300fa163c7f7402f86a20db41b88175052a0862014c35108b2133401484bb0b1e4274077802e81e70a645e740ef856e0eccb868fc702320842017c58d06a20eec0ca83ef2b62137c25d84c5007a246404b923a80530db41b8829507265ada005c35107d60fbc0058a5300520834077400b86a20dac1f58111001e03cca3281d1002a00bc1dd97831d1a08041068e6109d6057c00581c11f863e047d990551ead00be1a8836b01e607443a780150c6e18fc1d9802f03560434b0c820709be17e40dc90d280530d441b583eb0222) (ReplayFast.packedGroup 6 0x305a0abc15727fa0ef20b1c70b0572057c031870f199a057c5dd82a10226197c3a08033182e286c262803f19561eb425d8cba82bf0fb401993e880c7024c031415d8d2a19a4153852f09f502ae3a680aa823b0964343811c81db03b4a2440b9a29e02e4885415ba17a07d480c40bd817a45c20acc1f509c9055e158944a82ab1ce40b8873482a70d441a541518c8a0b0c89740b7af4a0f2c801802c81631c940584041808202da04bc041012d0076020801c829f01041d0414d80821dd201ec0410079052602083e4828b0104170414380823e4a0a0c041212504fe0208a2681270104049413d808233a209cc04107a504ce0208c3e826301045e3412f808234e2095c04114fd04a60208c50823f01046cd41198082331208bc041169904560208d68822701046694111808235aa087c0411aa503ee0208c0281eb010467b40ef8082327a075c0411b2503a60208ab680630d6401840e78b4a0bb454d40e380823d3206fc04119f5036eba384d50a7a368c1258fe081af0bb43b592890b4a2a6a06ac14527fa0b2a067c2d71461032e20c85948193154467040c5877e398471d8f1c817b02f483781c91f2103061e580028143010425d80a080c70d1403140af815e296a02fc05f04850216109808481675e6c5cd40af87b65cac92f88c2815b148c0404041808203a2055c3f703c1026e0638a7a80eb033454540418f2e161c019879506ee010403a809b199e2324b1883cd1bae5be42b38b7f02f23a5c6598a7b0ade02cc7ba803f213a151c15d917b19b5026e03a80410f2a00cc30383770b0e58c41e68dd72df20d44466856702b205e474b83d5260602ac5e88b81196a33440e28cdd0a8e5d8404d8a7c815705e45bd8ccb195e071466b85472ec229dc04dcf83007d01d6019879506ee181c0208797183e30842c39631079a5be41a888cd02b20f542ec8c1a808300cc3ca8377015a00fc02085370af602bc33383f70e92026c3cb85872df60efc055835518b604ec23690f4808300cc05780ad007e1d243ca809b0cd61e5c2c396fb077e02ac75d95e91f7a195402088f1265a0ddc1aa8c5b0af24a2425a8efb00ea06f448f404186ee0d54c2595dd07aa383433380410a6e4c4c62d404186ee181c11b8c6100823bec2b58c5a815f1e5401987970b0e026cb7d83bf01563aecaf48fbd06ee302448f80c12bba0f8405740c198120ddc478925d24de02be00d803e81570ddc6328c2119ea19f4c3195e91701026e019879506ee02ac3cb8cf50cfa58c47de809b123d02ae019879506ee1e5c75d80ab015a00fc73e9264815b00cc3ca801b123d02ae62f84851835026e632835f1841015e3828056812700cc3cd408f8d4651b42ac801725121af2041c0832136465a041c1f703ca4342031c063001d01e624784f8809f154440c403b86a65d04123992506d500ce01d85870f161d2c019951b18ce005c027803f14fe05ec2368cd3003a01e40468cde80f3148c2b6819f2171013e3c580330076006c53f40338076020c019801b2c0100ce01d807901061e443c580a1009e006c0198a6f28da29d43b380ce810701e401d87910b0e020c60f8017182e1944604803f0dde296c0468c190ada14ca046c129312d020e3c8808d0b0e01e401f803b010629cc3779393069e0f6437e88ff284e20ec32e86510cae22745bf8cb304923392046c5870f2200ec03c8083069e00fc1ec86fd0dde1d04046946d0112336c53a8651284d02261a783d90111023603c85870f2200ec041803f07b20d3c3778625011a32cc328942714dd023603c83d902760d3c37785870e961974310808d0eee509c53a9747312e13549f580ad073d023687a90f30aee154c7238a70810700fc0418c5d312e51b4944935118ae316462d80af0aee04ec1f98e8321e9020e631803f01060fcc0578c57002e316c2b6813b011e13e4a4a808d2209023e206842118be17ac27e808d8aa22992041d42918b6318c6308523007e15b49f0855b010502262698e3308f2134cc2740798f1e00ec632878b19f630843c88cf50b0e01e4661808d196a023c01f808919ba625c9a88cd10aee04ec88280c50065023e65a8cf5003600ca046c78f18421e2c67d803b18ca01e4661946d19ba022401f801b14f902261a7857107b2022203cc4b50f1e1e2c67d8791014201e401d8c65251233740c08c2107b21a741a78cf50b0e32d42a680cb170202342b68cd0811b33742a6874b28d648848a38ce70eee261a044d49f14f9020e2f386ef0ca2020c62d853314e5020e328803f10da3164299871e80df21b42ef93e50bc5019e23284270ad236dcadb403b811a1e3c037803b00ce51242c9878b0b0e1e440c681910142013c0418d170b1a05dc08182b10d3e02aca524083a85202841c482092d36572c04580890106183c21c86151c36133c9568eb1047a035483b85f5093e0c62033c78b011a1e4401d859301420854a24948d02061aca01dc593011a019c01d8085859600fa01dc08d00ce164c3c885870f161e3c01d93ab010a029406f835100de0e24064819d02360dba042c69d275650a40bc84b5010a0ac40714085a8920d1404287c1007d021606085ca80770234a2480670b26021431c808f0f220d142c394290f1e00fc01d8ab501ae154ca36809a811f021431c808d0b0e5d1c00c8197011e51243c8869f0656)))) (q (q (ReplayFast.packedGroup 6 0x294c532801115021c0462688f124ba1a2c339854b013a16642cd86c50da6545453b8a7926da0efca498253236205e42ef853f14fa0e247e5409d811229d40088a810e0200045298a65189a23d434582a502560274537893301434a24538409d810202260008a5314ca04ac0088a810e023134478932d11ea4f545378b5d14ee166432b895100cb12d4538400180222a040958a65011229d42dc84d3013a29ecc23841d11e629bc0008b5d14ee1664379806514b50006008809d011229d45408a7b308e23c43d3925d11ea19f42dc812b14ca038c09c8a4900e20004c5488a4813b004404485b9013a004404485b914ea2a0409580ab014201c2055c12b00222a040448a750672134c2dc8701077e614c53b86f32696028604c891e813b2a0453280e3015e2922044c089251202b453d408980222a0404484c5015629bc38680f114f21a0c9448a710cc615d423095773061022648f80118142033c53d8011011216cc25d987d0a3a146423b8046811329d40678a7b025602845188a650e8e00cc04e8a5b14fa1c24044401181420042067c033002e028451885b3033e29d402c86aa815b02b406340898dde0222050c03301421c2c3c08a6514b60d3c1ea80f714f6005c01980a10e161dfc5298a2d0e6a0e242ef948f01c1028607b80a10256299401b83d507e229ec53e8a5b14a6194437780cf046103de01980a1025629943a384c514e2296c537865d08c25504a1c8a5314f20a9434685ab0b364aca077c03315010276385809c81571e6404ec12b097613145388a6f0156173404e87388157197453984c5013229940778a770b321bcc07b83bf01c619a4c5580ab14ea52bc444889f12a25d4452940ab94ca038c23098e306ea04fc518874301561a24c9c993514a503de230865d0eb6239c46f98e310d6492cc1d8a813062294c344857507aa43944af40ef8c06236a06fc13b1b8d03561fb90f8819f194406783bf01c6104437e8a65090a29c42b18b5d002e29dc02985eb065a062446097d6819f031c489851f077e1c4c351809325da174436f804a80f729f403d80cf01aa037cbf940eb8b0e0aca06fc0df01aa017403d82ab0e9e033c19697a50796232c3d481791026339c2688153033a1bcc66e809f158a433c65a40d5978a033c01f807b01aa3194075812920ca314a075c17b054a1a0421d88ef2732047c47583c510be1d542a98d9116ba34b206ac0cf00230fcc00840cf978a033c03d81130035033e03d80cf31aa232ca2483d518420ddc06f8cdd20e6339a067cc65029e33f472f80de80f71a8c08a406f87de00de01993e9002300cc01b878100224d5c08c801b14f500de0199357007e00dc08c8033274a05a403780fd00f6307a037c03302d2033c2c280d5122900de019803700ba1e0201bc11900664e940b480eb006e2b645a38b21165e01bc45185ab183d01be99680f6806f05a401981190a4600dc5f08d3518fa12241ee9222806f04645e1816900664e9408c80eb0d1a03440778c61191200dc436854d0bbe315c03794a719e903be1ee818120924ff489d40eb822e043c08880fb01d603bc232894d27b211e201bcbad18c200dc63e8b63191101ee03d8b3a823b28c454c8ab91542047452941198066005c0b4874b02321e042e480110452006c5398a651cda488c90f84ff0a02487487c863305a9046601f8017019d03f601987812ee21e0a067c03302d207449ed8781025e00442d9819e80f7357c5fa8d41023a35ea00ec119003a641c098405d80ba1d2c008877b098a13344b183ef07da00cc0a485c90b0251d4067807b0756000a031c81f0756034a02ec033002205242e483ef28ea005c1f680f500ba28c44cf808680bb00cc00881490b92005c1f785810a1e0fb4031870f0dba1d9c07e8c1f00ba12d49338cb319b6154c49a414980220fbc36e858f0b1204ce1a184f280bb307c5e18ced023a330202bc8ad00b900460199375026605249a8803f006605a49fe897300ae0e2438793572db25e44138800f002238bc5d04149826605e40b4803300c61c3c3858949143634c41df944900d20b140a484e3068a1544377800f0eae237c9ae98871ece330202bc13302d200cc031870f0e16057c0a5894914361e0c0ab85c90a1e005c07a8ced14f6330466d855100ad055e0a5822b03fa055c87491ff0a02141c8fc82e323ed055e317946910ea595478b858f0c55052e9a893fd007e25ccbce91f3207e07cc874413382d200cc36f8767298246940ab80fd025f0174a6e8e10822b024c271411387de5122031c03326ea2eec019806307de059c3a5877b0e1e058c5bb81130cd202a41309243029604cc22f812f022904ce81991bb237e127c65d412f825e0994666825915ca034482685c720b104be6998259185d0456019870f0dea003c262986f1956177c09782fb05f20bcc6f88ded02da04cc12c811482db19743dc92f9182e229c666412f9d6e40cc8dd91bf1d660bd4180849f025e34cc32e92aa82976144950987e82271c2c387816300662ddc5dd8113182e33346688ccf0ca2005c0a585c9065a0f2c026416797761c3c019870b02c62ddc25d86771956044c60b8ccd19a2333c12c894b0c4e153466440638066058c36f816900c6059c0ab944916b62b24a198b8880c700cc3858a1b2892018a0b4c0332d21059e57e8bbb07c6) (q (ReplayFast.packedGroup 6 0x21a024c2b1009101ee09f80e91ffe078c862407181c2000a026c14b208d00ee0e58ab4805b00fc09681350aa6029a001c3cb01360f2c00180ed005a3654bbe816b28c900b61e5804d00070f2c001803b001e232c15592d72f4a1d3c03883eb005a1e4c03d403b80760f2c00182ab25ae5e94080807b07d60424a3284eb0b9101ee01f80d9056500ee1e5835100f603cc00182ab25ae5e9401d974305b2033408280ca819b04043a783eb062e00fc85285cf02420aca03dc3cb0006232c15592d72f4a1d3c007802d007601c41f5803f214a1e4c00c8dcd056501c600a83d506a20fec03d819500e20ddc0a185e919ae306c071813c80e301c454085e914ed01d6066807100ea2a242f48a8e829b0534000414f9ffa00020a5c8b71e4504c609885c881fb017400a80fc829327fc787413f81d207940fc8ff6826f19445408a5b0e0616e41664135ab120102098c09300cd00e6c4d8038802b1a8c00a412f943600e2094c15d0071030606080388133026401c406d80da00e2009c0130071000e001803880ff1a8c03f4047808e00e2034c6a300d1049e351909e824b078401c411f91ba00e208ed6e700710466be98038822f1a8cbba41158bf600e2089c5bb007104464b38038821f12dc01c41098d465c62082c6a3298503f69b5803881271a8c04940e18f3200e2068c6b9007102ee35a8038815f1a5401c409d8d2200e2048c669007101ce19c803880df1afc01c406b898a00e2033c4bb0071013e265803880630174c718014803b0d5c018401580ba00dc04e8109002a0fb4529801d002a294c02e874f0072013c035806f007e05f40398889111a21ac3f98bb9006e19fc232857107aa2e8400b8bbb024a4f6c09d81fb0942019c10d84251782001cae3973705b901ce00a8a53074e186c5ee406b802a2ef2027c015026100765de85510261005601980150072005c02e81550b91005601c82f100ba1d3c1cc80af00e64f6c07e87a906a2049400e8069019a0ae41e597a500760054409992901c2067445c8091079221143e180bb0cf63ecc7ab979108a100763a780af00ba04943d480fd00e600e417893db020a003c197807b003a1bbc087804f01a2403403584dd20ae03842bb8b76821f00e41a882f119763d9c60a83cb007604ecc948eca820b00e400b80af2f22172207ec0af007d023e019808e81eb00cc09340e983ee0562070c3cb02a5019e342806681bf0fa41c5400d801a00f206ac0332dc902ce019877c80e700cc97640578a3615648039747285e51b4afd8595021a4a242299557099d00e653d80730166015c01c80f50aa205f406a8c6325362212039c07319f2027406f994b00ad037e02b81d10072148c0598033002a00dc8818c1f02be0274a1c811d02fa453a059c03901ea02cc2a88a7a816729ec05980d580ae21fc01c40b381ea0f1c02b803902fa01cc0598cf916fe017446587a919ca1344c0040b38d8603d2039ca7b00ae307c38183e7007215cc07a85512911015e01f8a7b007a00fc07e803f00e602cc01b80af00ad02ce01e8a7a80e700cc01c80f519f24ccc659807314f633942a89422815f0174c634057801a000201cccdb00ae251401f8a7b00ae02bc1cc89af0ab2135407a803919ea1bbc60f8cf9296a23c43d3852511a62dfc65988372ee21ea2057c05d0211015e04480b300ae156401c8c1f0c3e02bc09d8f5d0e9a11b406a40b38072024a057c03919ea307c64483551ad9015e9448559183e0424387840907a200fc6678cc1142633b201cc03900ae074466d84d50f52017460f870d0dea0e644d7874d01ea156428d928908da401ca17813501be0efc1b483cb16fe197c0708073083660b4667813b01d2152412b80af158634a405985531ef902be07a83e7020a02bca16882b0d920e1a074c3490771038601c80df07962dfc66d83bf09aa1ea4386805d0dea0e644d780f519da33e4672868300ed037e66d855909aa00e43d4870d25120f443a68c1f00ae074423680df0162333c09d910101d233b206fc03919b613543d4805d06a24d6c2ac851b285e1034803836b047605fc02b8cdb00720e644d78c1f01be52d467c40df81ea23d444f843519c9015e01f8039128a336a01cc0390e16042466d40398112336c01c8ccf0112307c1fb8f5d19b604ec02b80df26a24a2407090f481bf161c04483f71eba336cbea80e121ea161c044862480af04ec06f90f900ae12349a897d512790426019994d0ef9041634486831a9903f61e18cc080e7158c028d26304964f9414b84210cda03f4ab384f909b2117403984990212147402840fd826e030a07dc3ff2e0d03de3c981510cb23afc0828ebf077e1e4c0da80a5023606749b493ea813b00cc04e40f1a446415c0f9910a81c3654c07040e9999e109c66040e38dde1544a27408381060c2a070cb4f1ada15dc6aa40cfa20e48ec0f5914a815f23ac47c926081571ea409c40a18756005204ec05d25d9026e00180928113006c000c00114e501c6328864f01d100462b5807080030044532812b1502000452980891c7e2922044c011150202242dc8575014102260088a810e0200045298a65189a23c43d3812b013a513453b808914ea02ac3778a7d098628a4944809a815704ac0088a810e0200045298a65189a23c43d3809d289a29dc9f38b5d14dd02760448a750002) (ReplayFast.packedGroup 6 0xa400f865f002a1d9c0088a7314ea29bc53884d327aa607444383d500c221c4057829f022a29e2014c5b50029008e53e8027002a197c0038001002229cca28809700520efc84e8a53269a23d40878a53002a1d9c3a0801114e2008c23292e7023229da014c0150ece001c2dc96eb096a1a245384027800e29d200fc01100cd006e0bc8004802b00440128a808023000400f801b00220fac034800301da00a2008c12b000251245398001002a2a0400d801f00d25d5c1a897f1077e60840bc8a750b721074008862314de152c46f802c803704ac0008015150229cc328803f0af2624c47887a7004e00bc01583bf0eaa1d6453b854b00a2006a017c03f003e048c52d85a72c7d00ae000801f28b22104034402794e600fc2bc989311e21e9c1ea80270a96006c01683bf005500b63aa805114ed00ae539803f14b604ec2bc801f0a62442a013c579312623c43d388f310e2209c47a88af0e0219f43288753058e1b1c3648a5b0276142ca5e850d08820c7c9bc401f806629cc2c3801f007e000409580d7004e5e94524802b00a203bc33e870114ee01dc1df94e48057007c01f80d70256031c53792891502107453a4027804e006c0bc8a7301de0204260846500c9009e00f803f01ae29cc2c3812b004e014407786d73125009e0bc801f007e035c09580c725122a047258a74803f2a040138a5d0b0e024c33e800106a21d3c0958651003e427402a8061260223d4457802b0d520cb402980b6805704ac83f8136803f161c049867d000204ac1df83cb14e6292428d8a750b72148400f895714dd007e52e867d025601dc53b401b818e4a2404b4019800e5352009c007033d00261d58018800f004c00480070ab21354c4b80390b1e04ca009c01b0026007c2ac851b0119007e003801b204651b400d80130ab24fac28d86a700ae50bc00f97470c6a108c390824b0b79009e94480ac8037004c4a2814c80274a240098031003600f4ab580c68037001c944803f000a5374b77801b0126006200dc013000a0ec41d5804b000d00660788e1d00324122009d289000e000400d80052dde537401f8093002600dc74a8dce803307d487c40138002006c04783f6800f001c0098024800f001c00c8005251218e200cc039312d001e01580130086001c01f401380661742003c02701d6009c007881f03a2516cba38007004e003c1ea881f00564a2400983b1003200b401784e109da4f3c2a0982d0a3618d406980750496170a017c027103e5d1c00980190332036a016c027005a004e40f81d1000200bc0204007804e003c40f81d10056001c2e4945b002500be01d84a5017d004eba3881f012602c402280190b4600bc08b87c12f06369c00980d300f90116b23800e8057009c0048043007e00ac0074043804e00e4108402b8012009c0e8881f09be01ac801802b0b2a01bc3e0945b0026369c06982c1000201c4524402b804e00aa020c81f03a23994000918509c2046c19a402b8b1a0aca013c041004e45d404440278082137c1ba8fcf00824a241ba8595004e00ccb86802b00720852015c041006600f41ba802b2e8e4a2410592490a861b740a3808b024e10cc068811d004501069a88004807300f40ca8000806b0244153812900e6049402f803907ee044c0014017833e005a012c025006604bc01b800d000100960188009033e0012009d7a71d3a077c0f18f4a801f01ec0264009801200dc3bb805d013a1d2cc4b855901aa4a24c3e85cf009e003c28e8013008e0fca009c00900ba004c000400f8ab2625c2ca820101e9002604e80b2800b01640028017007e010400481eb03de1f7c0b2900c800b0014004c01729ba00fc0208009002e003c0f485932445003e2c9910a8013002400b803f0b2602e2004c017004a1e4c75f80090146382a004c01709be164c0208017004a1e4c07f822d0086025401a80451bb23afc0b096d901ca00fc8ff800f2152442c067805f050a03e405a80090216600c91380fb245d011600b80450b2648da022c58f002d010600b8593229e005cb6c902313c2001402c815b007d001602c84df002e3afc0128793000a02f40224005802e03fc4ad803f0092010400240598b26005a020c03f00821ba406440498ed65f540734045806603f400040259e8601143a7874d007e1f4c00b803f009207c40f781eb1c4a00946f04049802e00fc72481f703f2385c0128dd0808b1d3c3a6874b007e29d454080590ae6395200bc03f002e1d3c3a583f71241005e0228007007e005c312881e808b00fc00b9475103d005e01f8079292a021c00b402d8a36000a00bc017009200b41a883ba805b00fc03c9495000e1654042805f0176026c31793690a8a00cc081810707aa1e4c1b2802d008a4f6c063831d1142030c181807e805b12d40168096802f01e4a4a80850f2600fc00080f70272005c00381070b2a4da402f80330a8a19d40168044802f01e4a4a803f000203dc09c80850f260fdc00b809d00ce047c04880a8810f163404340798f26029c1878001312e032c2ca80cd00f2265c06e84f301b2017c2aa40d989e613e4201970680f31e4c187803f010a041c02f862f0c6e01e404b40cd814e032c2ca803f019a021402f809b0175033606581311279032ea3a80a70f26146c1879897007e041c04d806b012d029e2c3803f010e51d4003409b8126))) (q (ReplayFast.packedGroup 4 0xebc0a08015007d006e00980032f060012009c00d002500262c98008802f00140048593001200cc01e80170036001c71d401b801200cc01e8017023600640048587006600f401f801b26a2008a00dc01b001200cc01e803f26a2161c1fb8e95029e1b9200dc009006600f4a2d8017023600fc9a88007033a029400740178012164c00485870066003401f8005000e005c00d8f6300b6516c1d78015802a004200dc009001a001c00b801f0b0e0014852899b007e027c3c98dcd033a007400d800f0b5a051200fc0930011001600680048013137c006803f003e163c0868013000a3b4c960834300524d8caa187390006648c00488250155002600482688053007c0068343000a163c2d840278022016a00fc00d0026001400384df003e0314050400d801a00dc01e402380c6003a00fc03f0b9251d4041401b807602fa009c013000900569a894ca802341dc0f281f702910006095801f002a001c3b480010022008c01486310ee223c49968027260a29cc53784d30222117c00d85388053001c53a801100d6038400f8015000e1da4539870109a629bc9ea88870f5621c447b8067022a169c48540238022294c035802714e6007c01f801501be23c499698d914dd007e0008011003e0304524401f94b6001c00a80110e06008c070806b0132) (q (ReplayFast.packedGroup 2 0x46c00780190009001e0028003023600641fb8003000a525401f83ab000e002a001c005002e004c3a7800300da03840358099007e4d44008802115625d8401a83fa8023001400b806d26a200fc3a78793004d000e00980050006005442396ed00b6003401f94070021005600680130036016c002800328ca) (ReplayFast.packedGroup 0 0x2002400180170049000e249800d007e001c0028003292a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36567 : (runProg 6 (evenMask 217) (s36567,get4 s36567 0) p36567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h91 h96 h104 h106 h107 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s36567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6909,(R u1 Z4 1)⟩,⟨Z734,Z4632,(R Z7732 u64 64),Z734⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2701,Z6126,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z167 68),Z3732,(R Z7081 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1947 u40 40),Z5540,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2810 53),Z6354,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7277 u64 64),(R u68 Z366 68)⟩,⟨Z1139,(R (R Z4985 u32 32) u96 96),Z1139,Z1139⟩,⟨Z2196,(R Z5654 u107 107),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6561,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z615,(R Z4362 u91 91),Z7457,Z615⟩,⟨Z1358,(R (R Z5124 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u112 (R u104 Z2491 104) 112),Z5835,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R Z3260 u111 111),(R Z6763 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3543,Z6937,(R u65 Z25 65)⟩,⟨(R (R Z781 u32 32) u48 48),Z4697,(R Z7791 u111 111),(R (R Z781 u32 32) u48 48)⟩,⟨(R u106 Z1755 106),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2726 53),Z6193,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3784,Z7154,(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R (R Z4872 u78 78) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u40 40),Z5583,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2848 117),Z6414,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4086 u107 107),Z7316,(R u65 Z424 65)⟩,⟨Z1176,Z5008,Z1176,Z1176⟩,⟨(R u112 Z2287 112),Z5698,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3083,(R Z6628 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4446 u32 32) u96 96),(R Z7530 u64 64),(R Z649 u78 78)⟩,⟨Z1470,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5947,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,(R Z6790 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R Z6998 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z888 u26 26),(R Z4748 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1827 4),(R (R Z5480 u91 91) u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z6253,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3828,Z7191,Z270⟩,⟨Z1090,(R Z4899 u78 78),Z1090,Z1090⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R Z5604 u32 32) u96 96),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z2907,Z6466,Z2907,Z2907⟩⟩,⟨⟨Z517,Z4158,(R Z7380 u111 111),Z517⟩,⟨Z1224,Z5035,Z1224,Z1224⟩,⟨(R Z2342 u111 111),Z5728,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6706 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,Z4470,(R Z7632 u64 64),Z666⟩,⟨Z1508,(R (R Z5242 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2610 u122 122),Z6016,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3671,Z7049,(R u4 Z151 4)⟩,⟨Z942,(R (R Z4807 u78 78) u91 91),Z942,Z942⟩,⟨(R u53 Z1874 53),(R (R Z5516 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6306,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z323,Z3874,(R Z7237 u64 64),Z323⟩,⟨Z1119,(R Z4954 u91 91),Z1119,Z1119⟩,⟨(R u106 Z2166 106),(R (R Z5631 u32 32) u96 96),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2939 121),(R Z6522 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4230,Z7424,(R u4 Z566 4)⟩,⟨(R u90 Z1322 90),Z5072,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u106 Z2380 106),(R Z5793 u107 107),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3206 u122 122),Z6737,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z713,Z4530,(R Z7672 u64 64),Z713⟩,⟨Z1569,Z5264,Z1569,Z1569⟩,⟨Z2667,Z6068,Z2667,Z2667⟩,⟨Z3427,Z6879,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z6914 u111 111),(R u1 Z11 1)⟩,⟨Z742,Z4642,Z7750,Z742⟩,⟨(R u65 Z1703 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2709,Z6142,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z171 68),Z3738,Z7108,(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R Z4843 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z1952 104),(R Z5555 u107 107),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2820 53),Z6374,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4016 u78 78) u107 107),(R Z7290 u111 111),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1156,(R (R Z4989 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2210,(R Z5676 u107 107),Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z6566 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z623,Z4374,Z7470,Z623⟩,⟨Z1394,(R Z5139 u107 107),Z1394,Z1394⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5855,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3292,Z6769,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R Z6943 u111 111),(R u65 Z30 65)⟩,⟨(R u112 Z791 112),Z4714,(R Z7817 u64 64),(R u112 Z791 112)⟩,⟨Z1787,(R (R Z5445 u91 91) u107 107),Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z6214,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3791,(R (R Z7171 u64 64) u111 111),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R Z4878 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2004 104),(R (R Z5587 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6430,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4108,(R Z7342 u64 64),(R u65 Z431 65)⟩,⟨Z1180,(R Z5021 u107 107),Z1180,Z1180⟩,⟨Z2304,Z5704,Z2304,Z2304⟩,⟨Z3087,Z6646,Z3087,Z3087⟩⟩,⟨⟨Z654,(R (R Z4453 u32 32) u96 96),Z7576,Z654⟩,⟨Z1475,(R Z5217 u91 91),Z1475,Z1475⟩,⟨Z2560,Z5966,Z2560,Z2560⟩,⟨Z3335,Z6798,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R Z7008 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,(R (R (R Z4755 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z5486 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6260,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3833,Z7197,(R Z279 u78 78)⟩,⟨Z1101,(R Z4912 u107 107),Z1101,Z1101⟩,⟨(R u104 Z2072 104),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2918 57),(R Z6482 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4182,Z7393,(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1232 u96 96),Z5048,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2347 u111 111),Z5738,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6713,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z670,Z4482,Z7641,Z670⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5246 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2634,(R Z6026 u64 64),Z2634,Z2634⟩,⟨Z3385,(R Z6845 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3683,Z7058,(R u4 Z155 4)⟩,⟨Z956,(R Z4820 u78 78),Z956,Z956⟩,⟨(R u117 Z1903 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),Z6314,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z330,Z3878,(R Z7247 u64 64),Z330⟩,⟨Z1125,(R Z4964 u91 91),Z1125,Z1125⟩,⟨(R u106 Z2173 106),(R (R Z5641 u32 32) u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),Z6533,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4314 u91 91),Z7432,(R u68 Z581 68)⟩,⟨(R u90 Z1331 90),(R Z5101 u91 91),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2412,(R Z5809 u107 107),Z2412,Z2412⟩,⟨Z3230,Z6741,Z3230,Z3230⟩⟩,⟨⟨Z717,(R Z4590 u107 107),(R Z7684 u64 64),Z717⟩,⟨Z1573,(R Z5277 u107 107),Z1573,Z1573⟩,⟨Z2672,(R Z6090 u111 111),Z2672,Z2672⟩,⟨Z3443,Z6884,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z6923,(R u1 Z15 1)⟩,⟨(R Z753 u111 111),Z4678,(R Z7762 u64 64),(R Z753 u111 111)⟩,⟨(R Z1734 u42 42),(R Z5429 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2715,Z6162,Z2715,Z2715⟩⟩,⟨⟨Z175,Z3750,Z7124,Z175⟩,⟨(R u68 Z1006 68),(R (R Z4850 u78 78) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 Z1963 104),Z5562,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2834 117),Z6394,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R Z4031 u78 78),Z7296,Z387⟩,⟨Z1161,Z4998,Z1161,Z1161⟩,⟨(R (R Z2264 u42 42) u48 48),Z5683,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R Z3050 u91 91) u107 107),Z6586,(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨Z639,Z4398,Z7484,Z639⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5157 u107 107),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 Z2499 112),Z5861,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3298 112),(R Z6778 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,Z6967,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z7832 u64 64),(R u1 Z814 1)⟩,⟨Z1803,(R Z5460 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6226,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3801,Z7179,Z228⟩,⟨(R u117 Z1064 117),(R Z4889 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2013 104),(R (R Z5593 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2897 104),Z6442,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4120,(R Z7361 u64 64),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1203 u32 32),(R Z5026 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2316,(R Z5719 u107 107),Z2316,Z2316⟩,⟨Z3097,(R Z6678 u111 111),Z3097,Z3097⟩⟩,⟨⟨Z658,(R (R Z4457 u32 32) u96 96),(R Z7594 u111 111),Z658⟩,⟨Z1485,(R Z5226 u107 107),Z1485,Z1485⟩,⟨Z2582,Z5982,Z2582,Z2582⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z7031 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z905 90),(R Z4765 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1854 68),(R Z5506 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z6280,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z301,Z3854,(R Z7201 u64 64),Z301⟩,⟨Z1107,Z4926,Z1107,Z1107⟩,⟨Z2083,(R (R (R Z5622 u32 32) u96 96) u107 107),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6493,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4202 u32 32) u96 96),(R Z7397 u64 64),(R u4 Z551 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5054,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2358,Z5746,Z2358,Z2358⟩,⟨Z3158,Z6719,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4498,(R Z7651 u64 64),Z705⟩,⟨(R u90 Z1544 90),Z5252,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2647,Z6040,Z2647,Z2647⟩,⟨Z3413,Z6852,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3719,Z7070,(R u68 Z159 68)⟩,⟨(R Z968 u91 91),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1911 117),Z5528,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),Z6334,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R Z7256 u64 64),(R u4 Z335 4)⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z5645 u32 32) u96 96),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2948 57),Z6544,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4324 u91 91),(R Z7441 u111 111),(R u68 Z589 68)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5114,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2416,(R Z5815 u107 107),Z2416,Z2416⟩,⟨(R Z3234 u64 64),(R Z6747 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z721,(R Z4606 u107 107),(R Z7696 u64 64),Z721⟩,⟨Z1599,(R Z5284 u107 107),Z1599,Z1599⟩,⟨Z2684,(R Z6099 u64 64),Z2684,Z2684⟩,⟨Z3465,Z6897,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z6931 u64 64),(R u65 Z21 65)⟩,⟨(R Z757 u111 111),Z4688,(R (R Z7767 u64 64) u111 111),(R Z757 u111 111)⟩,⟨Z1744,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6174,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3775,(R Z7136 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1013 68),(R Z4855 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z5572,Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6406,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4070 u32 32) u96 96),Z7303,(R u65 Z415 65)⟩,⟨Z1165,(R Z5003 u107 107),Z1165,Z1165⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5694,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3073 u64 64),(R Z6592 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z645,(R (R Z4426 u32 32) u96 96),(R Z7488 u64 64),Z645⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5867,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3307 112),Z6783,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,Z6980,(R u4 (R u1 Z38 1) 4)⟩,⟨Z859,(R Z4743 u78 78),(R Z7848 u64 64),Z859⟩,⟨(R Z1816 u107 107),(R (R Z5476 u91 91) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2742 117),Z6238,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,Z3809,(R Z7185 u111 111),Z251⟩,⟨Z1076,(R Z4894 u78 78),Z1076,Z1076⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z5597 u32 32) u96 96),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u104 Z2902 104),(R Z6448 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z493,(R (R Z4138 u32 32) u96 96),(R Z7367 u111 111),Z493⟩,⟨Z1212,Z5031,Z1212,Z1212⟩,⟨Z2321,(R Z5723 u107 107),Z2321,Z2321⟩,⟨(R Z3101 u122 122),(R Z6692 u111 111),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z662,(R (R Z4462 u32 32) u96 96),(R Z7604 u64 64),Z662⟩,⟨Z1497,(R (R Z5236 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2605,Z5994,Z2605,Z2605⟩,⟨Z3357,Z6822,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,(R Z7036 u64 64),(R u4 Z145 4)⟩,⟨Z935,(R Z4780 u78 78),Z935,Z935⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5510 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2759 53),(R Z6290 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z307,Z3861,Z7231,Z307⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5627 u32 32) u96 96),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),Z6506,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4218 u107 107),Z7413,(R u4 Z560 4)⟩,⟨(R u121 Z1280 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5751,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R Z3182 u64 64),Z6731,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z709,Z4512,(R Z7659 u64 64),Z709⟩,⟨Z1565,Z5256,Z1565,Z1565⟩,⟨Z2661,Z6054,Z2661,Z2661⟩,⟨Z3420,(R Z6868 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7075,(R u68 Z163 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,Z5534,Z1919,Z1919⟩,⟨Z2806,Z6342,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R Z7264 u64 64),(R u4 Z346 4)⟩,⟨Z1135,(R (R Z4979 u32 32) u96 96),Z1135,Z1135⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5649 u32 32) u96 96),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3001 57),Z6554,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R Z4346 u91 91),(R Z7450 u111 111),Z599⟩,⟨Z1346,(R (R Z5119 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2420,Z5825,Z2420,Z2420⟩,⟨Z3246,Z6754,Z3246,Z3246⟩⟩,⟨⟨Z725,(R Z4616 u107 107),(R Z7726 u64 64),Z725⟩,⟨(R Z1603 u96 96),Z5290,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2694,Z6110,Z2694,Z2694⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z6910,(R u1 Z5 1)⟩,⟨Z736,Z4634,(R Z7740 u64 64),Z736⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2703,Z6129,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z168 68),Z3733,Z7086,(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R Z4838 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u40 40),Z5541,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7284 u111 111),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1146,(R (R Z4986 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2198,Z5660,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6562,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,(R Z4368 u91 91),(R Z7458 u111 111),Z619⟩,⟨Z1363,(R (R Z5125 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u112 Z2492 112),Z5836,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R Z3261 u111 111),Z6764,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,Z6938,(R u65 Z27 65)⟩,⟨(R (R Z782 u32 32) u48 48),Z4702,(R (R Z7795 u64 64) u111 111),(R (R Z782 u32 32) u48 48)⟩,⟨Z1761,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2728 53),Z6194,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R Z7167 u111 111),(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R (R Z4873 u78 78) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u40 40),Z5584,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4088 u107 107),Z7328,(R u65 Z427 65)⟩,⟨Z1177,Z5009,Z1177,Z1177⟩,⟨Z2295,Z5699,Z2295,Z2295⟩,⟨Z3084,Z6634,Z3084,Z3084⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4449 u32 32) u96 96),(R (R Z7565 u64 64) u111 111),(R Z650 u78 78)⟩,⟨Z1471,(R Z5210 u91 91),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3325,Z6791,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3599,(R Z7000 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z890 u26 26),(R Z4749 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1828 4),(R Z5482 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z6254,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3829,Z7192,(R Z275 u78 78)⟩,⟨Z1093,(R Z4900 u78 78),Z1093,Z1093⟩,⟨(R u104 Z2068 104),(R (R Z5605 u32 32) u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2914 57),Z6474,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4166,Z7388,(R Z540 u91 91)⟩,⟨(R Z1229 u96 96),Z5042,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2344 u111 111),Z5729,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6708 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z667,Z4472,Z7634,Z667⟩,⟨Z1509,(R (R Z5243 u32 32) u96 96),Z1509,Z1509⟩,⟨(R Z2611 u122 122),(R Z6017 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3376,(R Z6838 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3672,(R Z7050 u111 111),(R u4 Z152 4)⟩,⟨Z944,(R (R Z4812 u78 78) u91 91),Z944,Z944⟩,⟨(R u53 Z1879 53),(R (R Z5517 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z6309,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z327,Z3875,Z7243,Z327⟩,⟨Z1120,(R Z4955 u91 91),Z1120,Z1120⟩,⟨(R u106 Z2167 106),(R (R Z5638 u32 32) u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2940 121),Z6526,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4236,Z7425,(R u68 Z574 68)⟩,⟨(R u90 Z1325 90),(R Z5088 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z5794 u107 107),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3207 u122 122),Z6738,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z714,Z4546,Z7678,Z714⟩,⟨Z1570,Z5265,Z1570,Z1570⟩,⟨Z2668,Z6074,Z2668,Z2668⟩,⟨Z3428,(R Z6880 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z6915,(R u1 Z12 1)⟩,⟨Z743,Z4644,(R Z7751 u111 111),Z743⟩,⟨Z1706,(R (R Z5422 u91 91) u107 107),Z1706,Z1706⟩,⟨Z2710,Z6154,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z172 68),Z3739,Z7114,(R u68 Z172 68)⟩,⟨(R u68 Z999 68),(R Z4846 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z1954 104),(R Z5556 u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2821 53),Z6382,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4018 u78 78),(R (R Z7291 u64 64) u111 111),(R u68 Z377 68)⟩,⟨Z1157,(R (R Z4990 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2212,(R Z5677 u107 107),Z2212,Z2212⟩,⟨(R u121 Z3026 121),(R Z6568 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z625,Z4380,Z7479,Z625⟩,⟨Z1403,Z5140,Z1403,Z1403⟩,⟨(R u112 Z2496 112),Z5856,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u112 Z3293 112),Z6770,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z6944,(R u65 Z31 65)⟩,⟨(R u112 Z793 112),Z4716,(R Z7827 u111 111),(R u112 Z793 112)⟩,⟨Z1788,(R Z5446 u91 91),Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6218,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3794,(R Z7172 u64 64),(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R Z4880 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2007 104),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2891 104),Z6434,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z436,Z4113,Z7349,Z436⟩,⟨Z1181,(R Z5023 u107 107),Z1181,Z1181⟩,⟨Z2306,Z5705,Z2306,Z2306⟩,⟨Z3088,(R Z6650 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z655,(R (R Z4454 u32 32) u96 96),(R Z7577 u64 64),Z655⟩,⟨Z1476,(R Z5220 u91 91),Z1476,Z1476⟩,⟨Z2576,Z5970,Z2576,Z2576⟩,⟨Z3337,Z6802,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,(R Z7015 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u90 Z899 90),(R Z4757 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1848 68),(R Z5487 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6266,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3835,Z7198,(R Z280 u78 78)⟩,⟨Z1103,Z4918,Z1103,Z1103⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z2920 57),Z6486,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4194 u91 91),(R Z7394 u64 64),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1233 u96 96),Z5049,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2348,Z5742,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6714,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z671,Z4490,(R Z7642 u64 64),Z671⟩,⟨(R u90 Z1531 90),Z5247,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2635,(R Z6028 u64 64),Z2635,Z2635⟩,⟨Z3386,Z6846,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3684,Z7064,(R u4 Z156 4)⟩,⟨(R Z964 u91 91),(R Z4823 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1905 117),Z5521,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),Z6316,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z332,Z3879,Z7250,Z332⟩,⟨Z1126,(R (R Z4966 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u106 Z2175 106),(R (R Z5642 u32 32) u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2944 121),Z6534,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7433 u64 64),(R u68 Z583 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5102 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2413,(R Z5812 u107 107),Z2413,Z2413⟩,⟨Z3231,Z6743,Z3231,Z3231⟩⟩,⟨⟨Z718,(R Z4592 u107 107),(R Z7685 u111 111),Z718⟩,⟨Z1593,(R Z5281 u107 107),Z1593,Z1593⟩,⟨Z2677,Z6094,Z2677,Z2677⟩,⟨Z3445,Z6885,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z6924,(R u1 Z16 1)⟩,⟨(R Z754 u111 111),Z4681,(R Z7763 u111 111),(R Z754 u111 111)⟩,⟨Z1735,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2716,(R Z6168 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),Z3756,Z7133,(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R Z4851 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z1964 104),Z5563,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2835 117),(R Z6398 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),Z7297,(R u1 Z389 1)⟩,⟨Z1162,Z4999,Z1162,Z1162⟩,⟨(R Z2266 u42 42),Z5684,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3052,Z6588,Z3052,Z3052⟩⟩,⟨⟨Z640,Z4406,(R Z7485 u64 64),Z640⟩,⟨(R u90 Z1435 90),Z5167,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z5864,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3301,Z6780,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z6970 u64 64),Z35⟩,⟨(R u65 Z840 65),(R Z4739 u78 78),(R Z7843 u111 111),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z5462 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2739 117),(R Z6232 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z248,Z3803,Z7180,Z248⟩,⟨(R u117 Z1065 117),(R Z4890 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2029 u111 111),(R (R Z5594 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2898,(R Z6445 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4122,Z7363,(R (R Z466 u26 26) u42 42)⟩,⟨(R Z1208 u32 32),(R Z5027 u107 107),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2318,(R Z5720 u107 107),Z2318,Z2318⟩,⟨Z3098,Z6682,Z3098,Z3098⟩⟩,⟨⟨Z659,(R (R Z4458 u32 32) u96 96),(R Z7596 u64 64),Z659⟩,⟨Z1487,Z5231,Z1487,Z1487⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3352,(R Z6817 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R Z7033 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z908 90),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5507 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2756 53),(R Z6282 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z302,Z3858,Z7220,Z302⟩,⟨Z1108,(R Z4928 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6494,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4204 u32 32) u96 96),Z7402,(R u4 Z554 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5056,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2368,Z5748,Z2368,Z2368⟩,⟨(R Z3179 u64 64),Z6727,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z706,Z4502,Z7656,Z706⟩,⟨(R (R Z1550 u78 78) u96 96),Z5253,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2648,Z6042,Z2648,Z2648⟩,⟨Z3415,Z6854,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3721,Z7071,(R u68 Z160 68)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),Z5529,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z6336,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,Z7261,(R u4 Z339 4)⟩,⟨Z1130,Z4975,Z1130,Z1130⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z5646 u32 32) u96 96),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2951 57),Z6549,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4334 u91 91) u107 107),(R Z7443 u64 64),(R u68 Z590 68)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5115 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2417,(R Z5816 u107 107),Z2417,Z2417⟩,⟨(R Z3235 u64 64),Z6749,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,(R Z4608 u107 107),(R Z7704 u64 64),Z722⟩,⟨(R (R Z1600 u91 91) u96 96),Z5286,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2690,(R Z6100 u64 64),Z2690,Z2690⟩,⟨Z3467,(R Z6898 u111 111),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z6934,(R u65 Z22 65)⟩,⟨Z758,Z4690,(R Z7768 u64 64),Z758⟩,⟨(R u106 Z1746 106),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2722 53),Z6178,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3776,Z7137,(R u1 Z193 1)⟩,⟨(R u68 Z1015 68),(R Z4858 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6409,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4072 u32 32) u96 96),(R Z7304 u111 111),(R u65 Z418 65)⟩,⟨Z1169,Z5004,Z1169,Z1169⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5695,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3074 u64 64),Z6594,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4434 u32 32) u96 96) u107 107),Z7492,(R Z646 u78 78)⟩,⟨Z1450,Z5189,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5872,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3312 u96 96),Z6784,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R Z6981 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,(R Z4745 u78 78),(R (R Z7850 u64 64) u111 111),Z864⟩,⟨(R Z1817 u107 107),(R (R Z5477 u91 91) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2743 117),Z6242,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z253,Z3823,Z7186,Z253⟩,⟨Z1077,(R Z4895 u78 78),Z1077,Z1077⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z2903,Z6450,Z2903,Z2903⟩⟩,⟨⟨Z512,(R (R Z4140 u32 32) u96 96),(R Z7369 u64 64),Z512⟩,⟨Z1215,Z5032,Z1215,Z1215⟩,⟨Z2328,(R Z5724 u107 107),Z2328,Z2328⟩,⟨(R Z3102 u122 122),Z6694,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z663,(R (R Z4464 u32 32) u96 96),(R Z7617 u64 64),Z663⟩,⟨Z1498,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1498,Z1498⟩,⟨(R Z2607 u122 122),Z6002,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3359,Z6825,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3647,Z7037,(R u4 Z148 4)⟩,⟨Z938,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z938,Z938⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2760 53),Z6294,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z315,Z3866,Z7234,Z315⟩,⟨Z1116,Z4934,Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R (R Z5628 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z6514,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4220 u107 107),Z7419,(R u4 Z561 4)⟩,⟨(R u90 Z1316 90),(R Z5064 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2376 112),Z5752,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3183,Z6732,Z3183,Z3183⟩⟩,⟨⟨Z710,(R Z4518 u107 107),(R Z7666 u64 64),Z710⟩,⟨Z1566,Z5257,Z1566,Z1566⟩,⟨Z2662,Z6058,Z2662,Z2662⟩,⟨Z3422,Z6874,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,Z7078,(R u68 Z164 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z6346 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3994 u78 78),(R Z7271 u64 64),(R u4 Z351 4)⟩,⟨Z1136,(R (R Z4980 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2191,(R (R Z5650 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u57 Z3002 57),Z6556,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z602,(R Z4350 u91 91),Z7451,Z602⟩,⟨Z1347,(R (R Z5121 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2421,Z5828,Z2421,Z2421⟩,⟨Z3255,Z6755,Z3255,Z3255⟩⟩,⟨⟨Z728,(R Z4618 u107 107),(R Z7727 u111 111),Z728⟩,⟨(R (R Z1604 u91 91) u96 96),Z5291,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2697,Z6114,Z2697,Z2697⟩,⟨Z3472,Z6906,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z6912,(R u1 Z7 1)⟩,⟨Z737,Z4636,(R Z7747 u64 64),Z737⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,Z6130,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z169 68),Z3735,Z7097,(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R (R Z4840 u78 78) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1949,(R Z5551 u107 107),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6361,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4004 u78 78),(R Z7287 u111 111),(R u68 Z371 68)⟩,⟨Z1151,(R (R Z4987 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2200,Z5662,Z2200,Z2200⟩,⟨(R u57 Z3013 57),Z6564,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z621,(R (R Z4370 u32 32) u96 96),Z7459,Z621⟩,⟨Z1364,(R (R Z5126 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u112 Z2493 112),Z5837,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R Z3263 u111 111),Z6767,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,Z6941,(R u65 Z28 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z4704,(R Z7802 u64 64),(R (R Z783 u32 32) u48 48)⟩,⟨Z1765,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6200,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3787,Z7168,(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R (R Z4874 u78 78) u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2002 u40 40),Z5585,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6418,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4090,Z7334,(R u65 Z428 65)⟩,⟨Z1178,Z5010,Z1178,Z1178⟩,⟨Z2296,Z5701,Z2296,Z2296⟩,⟨Z3085,Z6638,Z3085,Z3085⟩⟩,⟨⟨Z651,(R (R Z4450 u32 32) u96 96),Z7567,Z651⟩,⟨Z1472,(R (R Z5213 u91 91) u107 107),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3327,(R Z6792 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3602,Z7005,Z88⟩,⟨(R u90 Z892 90),(R (R Z4753 u78 78) u91 91),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1833 4),(R Z5483 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z6256,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3830,Z7193,(R Z276 u78 78)⟩,⟨Z1098,(R Z4901 u78 78),Z1098,Z1098⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z5606 u32 32) u96 96),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2916 57),Z6478,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4170,(R Z7389 u111 111),(R Z541 u107 107)⟩,⟨(R Z1230 u96 96),Z5044,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2345 u111 111),Z5730,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z668,(R Z4478 u107 107),Z7639,Z668⟩,⟨Z1510,(R (R Z5244 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2613,(R Z6018 u111 111),Z2613,Z2613⟩,⟨Z3382,Z6839,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,(R Z7052 u64 64),(R u4 Z153 4)⟩,⟨Z947,(R (R (R Z4813 u32 32) u78 78) u96 96),Z947,Z947⟩,⟨(R u53 Z1885 53),(R (R Z5518 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6310,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z328,Z3876,(R Z7245 u111 111),Z328⟩,⟨Z1123,(R (R Z4957 u91 91) u107 107),Z1123,Z1123⟩,⟨(R u106 Z2169 106),(R (R Z5639 u32 32) u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2941 121),(R Z6530 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4238,Z7430,(R u68 Z577 68)⟩,⟨(R u90 Z1326 90),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5795 u107 107),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3209 u122 122),Z6739,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z715,Z4548,(R Z7681 u64 64),Z715⟩,⟨Z1571,Z5266,Z1571,Z1571⟩,⟨Z2670,Z6082,Z2670,Z2670⟩,⟨Z3430,(R (R Z6882 u64 64) u111 111),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z6916 u64 64),(R u1 Z13 1)⟩,⟨Z745,Z4674,(R Z7753 u64 64),Z745⟩,⟨Z1712,(R Z5427 u91 91),Z1712,Z1712⟩,⟨Z2713,Z6156,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z173 68),Z3741,Z7116,(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R Z4847 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z1961 104),(R Z5558 u107 107),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2822 53),Z6386,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4027 u78 78),(R Z7292 u64 64),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1158,(R Z4993 u107 107),Z1158,Z1158⟩,⟨Z2215,(R Z5678 u107 107),Z2215,Z2215⟩,⟨(R u121 Z3027 121),Z6574,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z637,(R Z4386 u107 107),(R Z7480 u111 111),Z637⟩,⟨(R (R Z1415 u26 26) u32 32),Z5145,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z5859,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3295,Z6775,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R Z6945 u64 64),(R u65 Z32 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4722,(R Z7829 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨Z1789,(R Z5453 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6220,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3795,Z7173,(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R Z4881 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2009 104),(R (R Z5590 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2893 104),Z6436,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z440,Z4116,Z7358,Z440⟩,⟨Z1182,(R Z5024 u107 107),Z1182,Z1182⟩,⟨Z2308,Z5706,Z2308,Z2308⟩,⟨Z3095,(R Z6652 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z656,(R (R Z4455 u32 32) u96 96),Z7586,Z656⟩,⟨Z1479,(R (R Z5222 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2580,Z5974,Z2580,Z2580⟩,⟨Z3339,Z6806,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,(R Z7021 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u90 Z901 90),(R Z4763 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5494 u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2753,Z6274,Z2753,Z2753⟩⟩,⟨⟨Z281,Z3837,(R Z7199 u111 111),Z281⟩,⟨Z1104,(R (R Z4924 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z2921 57),(R Z6489 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R Z4196 u91 91),(R Z7395 u111 111),Z546⟩,⟨(R Z1234 u96 96),Z5052,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2356,Z5743,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6716,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z672,Z4492,Z7648,Z672⟩,⟨(R u90 Z1533 90),(R Z5249 u107 107),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2639,Z6030,Z2639,Z2639⟩,⟨Z3388,(R Z6847 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3686,(R Z7065 u111 111),(R u4 Z157 4)⟩,⟨Z966,(R Z4824 u78 78),Z966,Z966⟩,⟨(R u117 Z1907 117),(R Z5523 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z6322,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z333,Z3880,Z7252,Z333⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨(R u106 Z2177 106),(R (R Z5643 u32 32) u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6537,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7439,(R u68 Z586 68)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5104,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2414,(R Z5813 u107 107),Z2414,Z2414⟩,⟨(R Z3232 u64 64),Z6744,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z719,(R Z4598 u107 107),(R (R Z7686 u64 64) u111 111),Z719⟩,⟨Z1594,(R Z5282 u107 107),Z1594,Z1594⟩,⟨Z2678,(R Z6097 u64 64),Z2678,Z2678⟩,⟨Z3446,Z6886,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z6928,(R u1 Z18 1)⟩,⟨(R Z755 u111 111),Z4682,Z7764,(R Z755 u111 111)⟩,⟨(R Z1736 u42 42),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2717,Z6170,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z180 1),Z3757,(R Z7134 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R Z4853 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z1965 104),Z5564,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2836 117),(R Z6400 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4035 u78 78),Z7298,(R u1 Z392 1)⟩,⟨Z1163,Z5000,Z1163,Z1163⟩,⟨(R Z2267 u48 48),Z5686,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3068,(R Z6589 u111 111),Z3068,Z3068⟩⟩,⟨⟨Z641,Z4410,(R Z7486 u111 111),Z641⟩,⟨(R u90 Z1436 90),Z5168,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5865,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u112 Z3302 112),Z6781,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,Z6978,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z4740 u78 78),(R Z7845 u64 64),(R u65 Z849 65)⟩,⟨Z1814,(R Z5463 u91 91),Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6234,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,Z3805,Z7181,Z249⟩,⟨(R u117 Z1067 117),(R Z4891 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z5595 u32 32) u96 96),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u104 Z2899 104),(R Z6446 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4130 u91 91),Z7365,(R u106 (R u90 Z476 90) 106)⟩,⟨Z1209,(R Z5028 u107 107),Z1209,Z1209⟩,⟨Z2319,(R Z5721 u107 107),Z2319,Z2319⟩,⟨(R Z3099 u122 122),(R Z6688 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z660,(R (R Z4459 u32 32) u96 96),Z7597,Z660⟩,⟨Z1495,Z5234,Z1495,Z1495⟩,⟨Z2598,Z5989,Z2598,Z2598⟩,⟨Z3353,Z6819,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z7034 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z913,(R Z4778 u78 78),Z913,Z913⟩,⟨(R u68 Z1859 68),(R Z5508 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z6284 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z303,Z3859,(R Z7226 u64 64),Z303⟩,⟨Z1113,Z4929,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),Z6498,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,Z7407,(R u4 Z555 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5058 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2370 u42 42) u48 48),Z5749,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R Z3180 u64 64),(R Z6728 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z707,Z4504,(R Z7657 u111 111),Z707⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨Z2649,Z6046,Z2649,Z2649⟩,⟨Z3417,(R Z6855 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,Z7072,(R u68 Z161 68)⟩,⟨Z970,(R (R (R Z4830 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨(R u117 Z1914 117),Z5531,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),(R Z6338 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R Z7262 u111 111),(R u4 Z340 4)⟩,⟨Z1132,Z4976,Z1132,Z1132⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5647 u32 32) u96 96),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R Z4338 u91 91),Z7444,(R u68 Z592 68)⟩,⟨Z1343,(R (R Z5116 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2418,Z5823,Z2418,Z2418⟩,⟨Z3237,Z6751,Z3237,Z3237⟩⟩,⟨⟨Z723,(R Z4610 u107 107),Z7714,Z723⟩,⟨(R (R Z1601 u91 91) u96 96),Z5288,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2692,Z6102,Z2692,Z2692⟩,⟨Z3469,Z6901,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z6935,(R u65 Z23 65)⟩,⟨(R Z779 u32 32),Z4692,(R Z7781 u64 64),(R Z779 u32 32)⟩,⟨(R u106 Z1749 106),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2724 53),Z6182,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3778,Z7141,(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R (R Z4868 u78 78) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,Z5576,Z1990,Z1990⟩,⟨(R u117 Z2846 117),Z6410,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4076,Z7305,(R u65 Z421 65)⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5696,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3075 u64 64),Z6602,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4438 u32 32) u96 96),Z7503,(R Z647 u78 78)⟩,⟨Z1459,Z5190,Z1459,Z1459⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5903,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,Z6786,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R Z6989 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z885 u26 26),(R Z4746 u78 78),(R Z7851 u64 64),(R Z885 u26 26)⟩,⟨Z1818,(R (R Z5478 u91 91) u107 107),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6246,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z254,Z3826,(R Z7187 u64 64),Z254⟩,⟨Z1078,(R Z4896 u78 78),Z1078,Z1078⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z5600 u32 32) u96 96),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u104 Z2904 104),Z6453,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z514,Z4142,(R Z7374 u111 111),Z514⟩,⟨Z1218,Z5033,Z1218,Z1218⟩,⟨Z2330,Z5726,Z2330,Z2330⟩,⟨(R Z3104 u122 122),(R Z6698 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z664,(R (R Z4466 u32 32) u96 96),(R Z7629 u64 64),Z664⟩,⟨Z1499,(R (R Z5239 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2608 u122 122),Z6010,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3372,(R Z6826 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3649,Z7038,(R u4 Z149 4)⟩,⟨Z940,(R (R (R Z4804 u78 78) u91 91) u107 107),Z940,Z940⟩,⟨(R u68 Z1864 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6298,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z321,Z3868,(R Z7235 u111 111),Z321⟩,⟨Z1117,Z4935,Z1117,Z1117⟩,⟨(R u121 Z2128 121),(R (R Z5629 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z6518,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4222,(R Z7422 u64 64),(R u4 Z563 4)⟩,⟨(R u90 Z1317 90),Z5065,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2377 112),(R Z5790 u107 107),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3200,Z6733,Z3200,Z3200⟩⟩,⟨⟨Z711,(R Z4520 u107 107),Z7669,Z711⟩,⟨Z1567,(R Z5259 u107 107),Z1567,Z1567⟩,⟨Z2665,Z6061,Z2665,Z2665⟩,⟨Z3424,(R Z6877 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R Z7079 u111 111),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z5538,Z1942,Z1942⟩,⟨(R u53 Z2808 53),(R Z6348 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7274,(R u68 Z361 68)⟩,⟨Z1137,(R (R (R Z4982 u32 32) u96 96) u107 107),Z1137,Z1137⟩,⟨Z2193,(R (R Z5651 u32 32) u96 96),Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z6557 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z603,(R Z4354 u91 91),(R Z7452 u64 64),Z603⟩,⟨Z1349,(R (R Z5122 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2425 u48 48),Z5829,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨(R Z3258 u111 111),Z6760,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z732,(R Z4620 u107 107),(R Z7729 u64 64),Z732⟩,⟨(R u1 Z1663 1),Z5303,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2699,Z6118,Z2699,Z2699⟩,⟨Z3473,Z6907,Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z6913,(R u1 Z8 1)⟩,⟨Z739,Z4638,Z7749,Z739⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2707,Z6134,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z170 68),Z3737,Z7107,(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R Z4841 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z1951 104),(R Z5553 u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2819 53),Z6366,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4008 u78 78),(R Z7289 u64 64),(R u68 Z372 68)⟩,⟨Z1155,(R (R Z4988 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2207,(R Z5672 u107 107),Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z6565 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z622,(R (R Z4372 u32 32) u96 96),(R Z7460 u64 64),Z622⟩,⟨Z1367,Z5134,Z1367,Z1367⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5854,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3291,Z6768,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z6942,(R u65 Z29 65)⟩,⟨(R (R Z784 u32 32) u48 48),Z4708,(R (R Z7816 u64 64) u111 111),(R (R Z784 u32 32) u48 48)⟩,⟨Z1782,(R Z5443 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z6206,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R Z7169 u64 64),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R (R Z4875 u78 78) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,Z5586,Z2003,Z2003⟩,⟨(R Z2881 u64 64),Z6422,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4097,Z7339,(R u65 Z430 65)⟩,⟨Z1179,Z5011,Z1179,Z1179⟩,⟨Z2299,Z5703,Z2299,Z2299⟩,⟨Z3086,(R Z6642 u111 111),Z3086,Z3086⟩⟩,⟨⟨Z653,(R (R Z4452 u32 32) u96 96),Z7574,Z653⟩,⟨Z1473,(R Z5214 u91 91),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,Z6797,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R Z7006 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u90 Z895 90),(R Z4754 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1834 4),(R Z5484 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z6258,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z3832,Z7194,Z277⟩,⟨Z1100,(R (R Z4908 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z5607 u32 32) u96 96),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2917 57),Z6480,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4174,(R Z7392 u111 111),(R (R Z543 u91 91) u107 107)⟩,⟨Z1231,Z5047,Z1231,Z1231⟩,⟨Z2346,Z5731,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6712 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z669,(R Z4480 u107 107),(R Z7640 u111 111),Z669⟩,⟨Z1520,(R (R Z5245 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2623,Z6022,Z2623,Z2623⟩,⟨Z3384,Z6844,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3680,Z7053,(R u4 Z154 4)⟩,⟨Z950,(R (R Z4817 u78 78) u107 107),Z950,Z950⟩,⟨(R u117 Z1900 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z6312,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z329,Z3877,Z7246,Z329⟩,⟨Z1124,(R Z4958 u91 91),Z1124,Z1124⟩,⟨(R u106 Z2171 106),(R (R Z5640 u32 32) u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2942 121),(R Z6532 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4252,(R Z7431 u111 111),(R u68 Z580 68)⟩,⟨(R u90 Z1328 90),(R Z5100 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2391 106),(R Z5807 u107 107),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,Z6740,Z3211,Z3211⟩⟩,⟨⟨Z716,Z4550,(R Z7682 u111 111),Z716⟩,⟨Z1572,Z5267,Z1572,Z1572⟩,⟨Z2671,Z6086,Z2671,Z2671⟩,⟨Z3441,(R Z6883 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,Z6917,(R u1 Z14 1)⟩,⟨Z748,Z4676,(R Z7760 u111 111),Z748⟩,⟨Z1724,(R Z5428 u91 91),Z1724,Z1724⟩,⟨Z2714,(R Z6158 u111 111),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z174 68),Z3749,(R Z7117 u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R Z4848 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z1962 104),Z5560,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2833 117),(R Z6390 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4028 u78 78),Z7295,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1160,Z4994,Z1160,Z1160⟩,⟨Z2242,Z5682,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z6582,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z638,(R Z4388 u107 107),(R Z7483 u111 111),Z638⟩,⟨(R Z1419 u32 32),Z5146,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z5860,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u112 Z3296 112),(R Z6776 u111 111),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3582,Z6964,(R u65 Z33 65)⟩,⟨Z811,(R Z4737 u78 78),(R (R Z7831 u64 64) u111 111),Z811⟩,⟨Z1797,(R (R Z5455 u91 91) u107 107),Z1797,Z1797⟩,⟨(R u117 Z2737 117),(R Z6222 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3799,Z7178,Z225⟩,⟨(R u117 Z1062 117),(R Z4882 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2010 104),(R (R Z5592 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2895 104),(R Z6438 u111 111),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z462 u42 42),Z4118,(R Z7359 u111 111),(R Z462 u42 42)⟩,⟨Z1186,(R Z5025 u107 107),Z1186,Z1186⟩,⟨Z2313,(R Z5717 u107 107),Z2313,Z2313⟩,⟨Z3096,Z6674,Z3096,Z3096⟩⟩,⟨⟨Z657,(R (R Z4456 u32 32) u96 96),(R Z7587 u64 64),Z657⟩,⟨Z1481,Z5224,Z1481,Z1481⟩,⟨Z2581,Z5978,Z2581,Z2581⟩,⟨Z3341,Z6808,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R Z7028 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z903,(R Z4764 u78 78),Z903,Z903⟩,⟨(R u68 Z1853 68),(R Z5505 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6278,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z290,Z3839,Z7200,Z290⟩,⟨Z1105,Z4925,Z1105,Z1105⟩,⟨(R u104 Z2079 104),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2922 57),(R Z6492 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4198,(R (R Z7396 u64 64) u111 111),(R u4 Z548 4)⟩,⟨(R u57 Z1248 57),Z5053,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2357,Z5745,Z2357,Z2357⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6718,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z675,Z4496,(R Z7649 u111 111),Z675⟩,⟨Z1535,Z5250,Z1535,Z1535⟩,⟨Z2645,Z6034,Z2645,Z2645⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3716,(R Z7067 u64 64),(R u4 Z158 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),Z5524,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),Z6330,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,Z3881,(R Z7254 u111 111),Z334⟩,⟨Z1128,(R Z4970 u107 107),Z1128,Z1128⟩,⟨(R u106 Z2180 106),(R (R Z5644 u32 32) u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2947 57),Z6541,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4322 u91 91),Z7440,(R u68 Z587 68)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5106 u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2415,(R Z5814 u107 107),Z2415,Z2415⟩,⟨(R Z3233 u64 64),(R Z6745 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z720,(R Z4604 u107 107),(R Z7687 u64 64),Z720⟩,⟨Z1595,(R Z5283 u107 107),Z1595,Z1595⟩,⟨Z2683,(R Z6098 u64 64),Z2683,Z2683⟩,⟨Z3456,Z6889,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z6929 u111 111),(R u65 Z20 65)⟩,⟨(R Z756 u111 111),Z4686,(R Z7765 u64 64),(R Z756 u111 111)⟩,⟨(R u106 Z1743 106),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2718,Z6172,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z186 1),Z3763,Z7135,(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),(R Z4854 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1966 104),Z5565,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2843 117),Z6402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u78 78),Z7299,(R u1 Z398 1)⟩,⟨Z1164,Z5001,Z1164,Z1164⟩,⟨(R (R Z2268 u42 42) u48 48),Z5693,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3072,(R Z6590 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z644,(R (R Z4422 u32 32) u96 96),(R (R Z7487 u64 64) u111 111),Z644⟩,⟨(R (R Z1445 u91 91) u96 96),Z5169,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2507,Z5866,Z2507,Z2507⟩,⟨(R u112 Z3304 112),Z6782,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R Z6979 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),(R (R Z4742 u78 78) u107 107),(R (R Z7847 u64 64) u111 111),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R (R Z5473 u91 91) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2741 117),Z6236,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,Z3806,Z7184,Z250⟩,⟨(R u117 Z1069 117),(R Z4892 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2059 104),(R (R Z5596 u32 32) u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2901 104),(R Z6447 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4134,Z7366,(R u106 (R u90 Z482 90) 106)⟩,⟨Z1211,Z5030,Z1211,Z1211⟩,⟨Z2320,(R Z5722 u107 107),Z2320,Z2320⟩,⟨(R Z3100 u122 122),(R Z6690 u111 111),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z661,(R (R Z4460 u32 32) u96 96),Z7601,Z661⟩,⟨Z1496,(R (R Z5235 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2602,Z5990,Z2602,Z2602⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,(R (R Z7035 u64 64) u111 111),(R u4 Z144 4)⟩,⟨Z917,(R Z4779 u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6286,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,Z3860,Z7229,Z304⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5626 u32 32) u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2929 57),Z6502,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4208,(R Z7410 u64 64),(R u4 Z557 4)⟩,⟨(R u121 Z1279 121),Z5059,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2371 u42 42) u48 48),Z5750,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R Z3181 u64 64),(R Z6730 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z708,Z4506,Z7658,Z708⟩,⟨Z1564,Z5255,Z1564,Z1564⟩,⟨Z2660,Z6050,Z2660,Z2660⟩,⟨Z3418,Z6865,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,Z7073,(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),(R Z5533 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2805,(R Z6340 u111 111),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z345 4),Z3885,Z7263,(R u4 Z345 4)⟩,⟨Z1134,Z4977,Z1134,Z1134⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5648 u32 32) u96 96),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3000 57),Z6553,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R Z4340 u91 91),Z7449,Z595⟩,⟨Z1344,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1344,Z1344⟩,⟨Z2419,Z5824,Z2419,Z2419⟩,⟨Z3244,Z6752,Z3244,Z3244⟩⟩,⟨⟨Z724,(R Z4614 u107 107),(R Z7717 u64 64),Z724⟩,⟨(R (R Z1602 u91 91) u96 96),Z5289,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2693,Z6106,Z2693,Z2693⟩,⟨Z3470,Z6902,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z6936,(R u65 Z24 65)⟩,⟨(R Z780 u48 48),Z4694,(R Z7790 u64 64),(R Z780 u48 48)⟩,⟨(R u106 Z1752 106),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2725 53),Z6186,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3780,Z7143,(R u65 Z206 65)⟩,⟨Z1023,(R (R Z4870 u78 78) u107 107),Z1023,Z1023⟩,⟨Z1995,Z5582,Z1995,Z1995⟩,⟨(R u117 Z2847 117),Z6412,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4080,(R Z7306 u64 64),(R u65 Z422 65)⟩,⟨Z1175,Z5007,Z1175,Z1175⟩,⟨(R u106 Z2284 106),Z5697,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3077 u64 64),(R Z6626 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4440 u32 32) u96 96),(R Z7511 u64 64),(R Z648 u78 78)⟩,⟨Z1469,Z5191,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5914,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,Z6789,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R Z6991 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,(R Z4747 u78 78),(R (R Z7852 u64 64) u111 111),Z887⟩,⟨(R u4 Z1822 4),(R (R Z5479 u91 91) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6250,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3827,Z7190,Z264⟩,⟨Z1088,(R Z4898 u78 78),Z1088,Z1088⟩,⟨(R u104 Z2066 104),(R (R Z5603 u32 32) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2905 104),Z6458,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z515,(R Z4154 u107 107),Z7379,Z515⟩,⟨Z1221,Z5034,Z1221,Z1221⟩,⟨Z2339,Z5727,Z2339,Z2339⟩,⟨Z3105,(R Z6702 u111 111),Z3105,Z3105⟩⟩,⟨⟨Z665,(R (R Z4468 u32 32) u96 96),(R (R Z7631 u64 64) u111 111),Z665⟩,⟨Z1500,(R (R Z5241 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2609,Z6014,Z2609,Z2609⟩,⟨Z3373,(R Z6828 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3651,Z7042,(R u4 Z150 4)⟩,⟨Z941,(R (R Z4805 u78 78) u91 91),Z941,Z941⟩,⟨Z1871,(R (R Z5515 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6302,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z322,Z3873,Z7236,Z322⟩,⟨Z1118,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R u106 Z2164 106),(R (R Z5630 u32 32) u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),Z6520,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4224,Z7423,(R u4 Z564 4)⟩,⟨(R u90 Z1320 90),Z5069,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2379 106),(R Z5792 u107 107),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3205 u122 122),Z6736,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z712,Z4522,(R Z7670 u111 111),Z712⟩,⟨Z1568,Z5263,Z1568,Z1568⟩,⟨Z2666,Z6062,Z2666,Z2666⟩,⟨Z3425,(R Z6878 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,Z7080,(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u40 40),Z5539,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2809 53),Z6350,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7275 u111 111),(R u68 Z365 68)⟩,⟨Z1138,(R (R Z4983 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2194,(R (R Z5652 u32 32) u96 96),Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z6558 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z609,(R Z4358 u91 91),Z7453,Z609⟩,⟨Z1353,(R (R Z5123 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2426 u48 48),Z5831,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3259,(R Z6761 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z733,Z4626,(R (R Z7731 u64 64) u111 111),Z733⟩,⟨(R u65 Z1689 65),Z5304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,Z6122,Z2700,Z2700⟩,⟨Z3488,Z6908,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36567 ok36567)
