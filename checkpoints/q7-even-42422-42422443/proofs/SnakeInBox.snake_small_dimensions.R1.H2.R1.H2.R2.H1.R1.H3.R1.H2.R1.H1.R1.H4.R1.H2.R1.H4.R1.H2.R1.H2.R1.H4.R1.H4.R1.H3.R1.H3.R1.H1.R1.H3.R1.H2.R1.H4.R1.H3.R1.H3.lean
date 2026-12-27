import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s38066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 7231979442191768993812) (lf 90117)) (node (lf 55528894308389) (lf 113258758045774) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 9298086853637220974644) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491))) (node (node (lf 1253521) (lf 3490135) (lf 6789194540624220913696) (lf 1253521)) (node (lf 11879620749) (lf 1026943869269082208) (lf 11879620749) (lf 11879620749)) (node (lf 5436448781) (lf 927853679062138956) (lf 5436448781) (lf 5436448781)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812111379) (lf 131950321729543) (lf 7010609521500759752752) (lf 1812111379)) (node (lf 12148170899) (lf 102260219002908) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 1035945568885194836) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 666609716973174796) (lf 974899) (lf 974899))) (node (node (lf 10404369013426366930954) (lf 1144009971790233646) (lf 1153035866970128452) (lf 10404369013426366930954)) (node (lf 9224227824150619963546) (lf 8264952088618760306734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 9298240002412830916708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887615) (lf 1153018271159943182) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1138823) (lf 3408175) (lf 693636812295585814) (lf 1138823)) (node (lf 11342766243) (lf 1144027563976278094) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 9371927873127721943092) (lf 118211393151171) (lf 118211393151171)) (node (lf 1099008066820260036) (lf 124804905369626) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11476787339) (lf 3277151) (lf 7674692299359418548256) (lf 11476787339)) (node (lf 26941189349415) (lf 1080989262411497479) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 8486466156383682871372) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 124807186989116) (lf 2072813) (lf 2072813))) (node (node (lf 83417800140907063963435012) (lf 113258623778844) (lf 96764003336240) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 1080976068271767580) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 1135032458745249876) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7231844329804901122060) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 1135006070465789957) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 8043708253324154880046) (lf 16980091067) (lf 16980091067)) (node (lf 8389353501) (lf 1022421578413490188) (lf 8389353501) (lf 8389353501)) (node (lf 1157564759124345056) (lf 140747018665998) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1155205) (lf 3375425) (lf 7674692293861860409366) (lf 1155205)) (node (lf 3825541157) (lf 138546787287045) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 8265060181606887161914) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022413883442593828) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 1153035864554209312) (lf 9961593089371192508422)) (node (lf 131404458762415) (lf 1144046255808168048) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 140754334285892) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237139) (lf 126450682527749) (lf 101162049847352) (lf 1237139)) (node (lf 12416508055) (lf 126450682986524) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 9298167937122211463254) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 828739303558807564) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805764239) (lf 1026922978548154426) (lf 10805764239) (lf 10805764239)) (node (lf 2089151) (lf 9298122879135705120814) (lf 2089151) (lf 2089151)) (node (lf 53332690001999) (lf 1022424877082640398) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 6936696429023057936404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335879) (lf 3457357) (lf 720660609754202138) (lf 335879)) (node (lf 1433771) (lf 1080981567239487574) (lf 1433771) (lf 1433771)) (node (lf 6107553867) (lf 8043744288718243676218) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3219847) (lf 7305793448880598712356) (lf 5435957261)) (node (lf 7583703081) (lf 1135002771930857500) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434513) (lf 8855419053356566134862) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363537) (lf 17181728872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416393367) (lf 927837189676056622) (lf 103361073102908) (lf 12416393367)) (node (lf 1515673) (lf 1144034160575987740) (lf 1515673) (lf 1515673)) (node (lf 53332287348809) (lf 9298194960918998990938) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 6493920524759159963662) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 963882479369502796) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 9372080992216517935150) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1022425976996937748) (lf 6510288977) (lf 6510288977)) (node (lf 3178773) (lf 7231916391796985692180) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 1153025968144105492) (lf 286727)) (node (lf 125905424130211) (lf 981897977524863054) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026930679425286276) (lf 1026919677798547508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 124804636934166) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3277145) (lf 7674638256163890004000) (lf 1646745)) (node (lf 15906250893) (lf 1035951068523839584) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082829) (lf 9298086866831360507980) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 140754334122032) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 95660598853637) (lf 855780692532379696) (lf 10403094675)) (node (lf 12550824099) (lf 1026922976333217820) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 1008926169741606996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 6936651388628737638412) (lf 2056437) (lf 2056437))) (node (node (lf 14698111115) (lf 918833288956182580) (lf 140750776680518) (lf 14698111115)) (node (lf 4094124085) (lf 837765193840148526) (lf 4094124085) (lf 4094124085)) (node (lf 137453651968154) (lf 9372081023002843512934) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153061709118554302) (lf 7010609502809062080526) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7674566193072293806102) (lf 1204363)) (node (lf 15503532199) (lf 117653516222471) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 9298167918430513791028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1022413883174158368) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1153024869437767712) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 1144039658604183652) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 8265123241897275113548) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 140752723607612) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 8926167068) (lf 7674692312553558081592) (lf 810731505810817156)) (node (lf 134702591025301) (lf 963883575726948380) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 1144040757645852756) (lf 5704933445) (lf 5704933445)) (node (lf 7852433461) (lf 720652913172807692) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477269) (lf 1144013270459334708) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 9371873826633658515502) (lf 4228341807) (lf 4228341807)) (node (lf 8389402701) (lf 1022435872064864268) (lf 8389402701) (lf 8389402701)) (node (lf 3227907) (lf 675621314274443284) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1153024868766679062) (lf 1105927)) (node (lf 7046897705) (lf 139646903238740) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 927843783457488954) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 1022424878559035428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198713999) (lf 3375473) (lf 140748226543648) (lf 113811198713999)) (node (lf 105015105872015) (lf 1144052852877934716) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656582) (lf 1008919572671791182) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718415) (lf 124807858159686) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 131950321729564) (lf 855787289602146364) (lf 1677910037)) (node (lf 12819161239) (lf 981902372551442460) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038389123694614) (lf 9371972927815693402198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753864687800) (lf 855760901323079692) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12819062935) (lf 1080966174076698682) (lf 12819062935) (lf 12819062935)) (node (lf 4228358177) (lf 9371927869829187059758) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 1022435872199081998) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 720657310548230164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598041) (lf 3178833) (lf 7969840201240773361690) (lf 598041)) (node (lf 11745452195) (lf 1135024762902249558) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 9298140900131284402234) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 1022431475763118118) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3441021) (lf 1153030367264423972) (lf 9731956877)) (node (lf 11879702673) (lf 927840484519739420) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 9298167932724164952142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837136) (lf 7674485122781442850828) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 891817186132803646) (lf 14563877013)) (node (lf 34638710399003) (lf 1135030259721961500) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438467608) (lf 9372081016405773746266) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609606975724) (lf 7305586271203111387150) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813457) (lf 1008918475777507404) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9297996781644673400884) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 124804502634516) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293461) (lf 792714904586289172) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 891794097059708948) (lf 548875)) (node (lf 12148088997) (lf 1035941172919189582) (lf 12148088997) (lf 12148088997)) (node (lf 56630687899719) (lf 1144013269855010868) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1022413882771505178) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 3391835) (lf 1153018272367902752) (lf 1006739467)) (node (lf 15906349197) (lf 1080987063388209159) (lf 15906349197) (lf 15906349197)) (node (lf 130306155323533) (lf 1008918473160163404) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 124806918635576) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 98964972404764) (lf 1153029268558086192) (lf 12013723795)) (node (lf 33538930286613) (lf 1144016568389681180) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 1135026961187029076) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 6936669403027247153164) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 981883683739484212) (lf 140751447769168) (lf 981886983751221386)) (node (lf 68723570860085) (lf 7600977388355065577518) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305357) (lf 1022399588180606988) (lf 6510305357) (lf 6510305357)) (node (lf 141304359002337) (lf 7674728318260832927758) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597587) (lf 3309881) (lf 738672808569372694) (lf 1597587)) (node (lf 15503581351) (lf 123154228576340) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 9371972909123995729972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1022425977802244128) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797105876965343236) (lf 3424613) (lf 1153025968949411872) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 1135033558861054054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 8486511192379956658252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 140752723623998) (lf 7449927759) (lf 7449927759))) (node (node (lf 98966248267908) (lf 117656804573212) (lf 7674701319752812838968) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 1035941170838618140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 8265123247394833252438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 7674584201973245181964) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093911069) (lf 102260219002885) (lf 4093911069) (lf 4093911069)) (node (lf 12819325103) (lf 1035923578652622894) (lf 12819325103) (lf 12819325103)) (node (lf 5704884253) (lf 140754333827084) (lf 5704884253) (lf 5704884253)) (node (lf 3416479) (lf 7674539170375017906196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3293509) (lf 936831192174034966) (lf 581639)) (node (lf 11879653541) (lf 981902375437156438) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 963872580610719802) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960214593576) (lf 936838890701586468) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 1153018272636338212) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 927837185984806940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416623758) (lf 8043744299713359953998) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 124808529166416) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 138546786828295) (lf 1153029269363392572) (lf 2214797333)) (node (lf 104465954029718) (lf 1080981565829988380) (lf 104465954029718) (lf 104465954029718)) (node (lf 118211661586583) (lf 8412724223781565628506) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 1153029266142167052) (lf 1024123) (lf 1024123))) (node (node (lf 87971266216078) (lf 1135009369739460666) (lf 87971266216078) (lf 87971266216078)) (node (lf 4094107697) (lf 9371954891426951331886) (lf 4094107697) (lf 4094107697)) (node (lf 12913288357932669026382) (lf 1022399588717477908) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293453) (lf 6789140490831622602772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3342673) (lf 1153030366593335322) (lf 1187975)) (node (lf 12550758539) (lf 1026940570734198874) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 9298167921729048674362) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 140752723427366) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 3383707) (lf 1153022670817132582) (lf 10805715085)) (node (lf 1080961229026295952) (lf 1008905279020367900) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 9371972923417646891086) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153054011731607728) (lf 6051198665889813790732) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7969822190145161576596) (lf 1008901982968873006) (lf 104460584730686) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 1135032458745249820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 8855473106447699329120) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054703804) (lf 7674566188674247294990) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8043699249423435006004) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1022405086409916438) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227927) (lf 828743702276407316) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 81370840547348) (lf 1138821)) (node (lf 1368103) (lf 1135020364117164037) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678058756990325784612) (lf 1022425977399590938) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403029131) (lf 3539291) (lf 828750298675085344) (lf 10403029131)) (node (lf 1062952877965000844) (lf 1144037459715145824) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707800064226900869260) (lf 1135019264605585484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1022425979681292348) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 102263641554972) (lf 936845486496284720) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 981896874993221660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1080987063388209236) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6493974566855176880140) (lf 1728691) (lf 1728691))) (node (node (lf 2214830107) (lf 1026919680013271092) (lf 2214830107) (lf 2214830107)) (node (lf 8389107741) (lf 8265060175009817395246) (lf 8389107741) (lf 8389107741)) (node (lf 8389353557) (lf 1022408384273760268) (lf 8389353557) (lf 8389353557)) (node (lf 17249050865) (lf 936826794127523854) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3473723) (lf 7674674279463350894614) (lf 106501)) (node (lf 3288670247) (lf 126450682986501) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 127008761233574) (lf 124805308022816) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 918813498284261508) (lf 3424615) (lf 1153030366995988512) (lf 918813498284261508)) (node (lf 97318524510351) (lf 1135039055815114757) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 9298185946023162839116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 1022435875822960708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1252047977019793414) (lf 123154362794012) (lf 7674728341350577111096) (lf 1252047977019793414)) (node (lf 12819308723) (lf 117653516222492) (lf 12819308723) (lf 12819308723)) (node (lf 52232775721043) (lf 9298140915524447191126) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800663) (lf 792710506539778060) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093878285) (lf 963872583899070522) (lf 4093878285) (lf 4093878285)) (node (lf 140200551866543) (lf 8043744282121173909550) (lf 140200551866543) (lf 140200551866543)) (node (lf 12839492374438240419868) (lf 1022405085873045518) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 3547567) (lf 6051252713483388846100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3260743) (lf 6493974574551758274586) (lf 1630343)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1035930175722389562) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 140752723410980) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3539315) (lf 1153024869706203172) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 1008901980485435420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 8855401038958056620110) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 124809066037336) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 139647037456412) (lf 936852082894962748) (lf 5972959257)) (node (lf 3825639449) (lf 1026940568519524380) (lf 3825639449) (lf 3825639449)) (node (lf 118761685827734) (lf 8486529214475047567450) (lf 118761685827734) (lf 118761685827734)) (node (lf 2072827) (lf 1153035863212032012) (lf 2072827) (lf 2072827))) (node (node (lf 104463940632718) (lf 112155823800325) (lf 104463940632718) (lf 104463940632718)) (node (lf 1441185969646010416) (lf 9298194936729743179822) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6510338081) (lf 1022413882368851988) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 738671709728833556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3359063) (lf 6789140497428692369440) (lf 1187973)) (node (lf 12684976293) (lf 1135026961791287386) (lf 12684976293) (lf 12684976293)) (node (lf 1679437) (lf 9371972912422530613306) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1022421580829409328) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 3506559) (lf 7674674293757002055728) (lf 14027071633)) (node (lf 3959840787) (lf 1135006070465789980) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 9372081009808703979598) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 6936642381429482881036) (lf 958547) (lf 958547))) (node (node (lf 50031738707987) (lf 1080959575597105159) (lf 891820484667686980) (lf 50031738707987)) (node (lf 103916399648923) (lf 1135039055815114780) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 9372026976508780085344) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529086) (lf 1153012773601722382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 1135019265344110668) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 9371864822732938641460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589553824) (lf 1022420479572934678) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162395) (lf 7969840197942238478356) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 7674701299961603538964) (lf 155653)) (node (lf 10773132748219717271556) (lf 963883578881130574) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907840344261) (lf 963869282075836468) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1022435872735952918) (lf 843875) (lf 843875))) (node (node (lf 1384593) (lf 3178841) (lf 6936768493214165762080) (lf 1384593)) (node (lf 15906250917) (lf 1026943867054456839) (lf 15906250917) (lf 15906250917)) (node (lf 5167947789) (lf 7896134317226884448332) (lf 5167947789) (lf 5167947789)) (node (lf 1941613) (lf 124806381682736) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 138547525812229) (lf 7674692308155511570480) (lf 5570207763)) (node (lf 1532083) (lf 963872580610506780) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 1080981565829988436) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 1144009971319816199) (lf 972885277960503364) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 9297969756748374245422) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 9372081021903331885156) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754603163886) (lf 7674674275065304383502) (lf 140754603163886) (lf 140754603163886)))) (node (node (node (lf 1204359) (lf 3457327) (lf 6493974572352735019030) (lf 1204359)) (node (lf 127004935774371) (lf 1144027564110495822) (lf 127004935774371) (lf 127004935774371)) (node (lf 127007486173379) (lf 8412724202890844700724) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099008066820260004) (lf 140752723329050) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13624270987) (lf 3318163) (lf 7969840204539308245024) (lf 13624270987)) (node (lf 26941189349391) (lf 1135032458745249797) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784587) (lf 8855401037858544992332) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941709) (lf 124807187071036) (lf 1941709) (lf 1941709))) (node (node (lf 83418980732527781374738436) (lf 113254932381703) (lf 140749300285488) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1135019264605519900) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1144039658134208596) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 7674566187574735667212) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378253) (lf 1135006071070359604) (lf 1946378253) (lf 1946378253)) (node (lf 16980091061) (lf 8265069182209072152622) (lf 16980091061) (lf 16980091061)) (node (lf 6510256205) (lf 1022424876948422668) (lf 6510256205) (lf 6510256205)) (node (lf 3162371) (lf 5903633724897170210836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3408193) (lf 7969840199041750106134) (lf 1220741)) (node (lf 7046766629) (lf 138547391594580) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 8486421110491804434490) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1022418281489170468) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961593105863934074886) (lf 3359083) (lf 972865486751203360) (lf 9961593105863934074886)) (node (lf 131403519221903) (lf 1144052852273938437) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 9372081008709192351820) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 1022431477910601798) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 126452763508764) (lf 140749837156408) (lf 14429642899)) (node (lf 12819259559) (lf 131948912214044) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 9371954913417183887446) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248755897) (lf 7010609501709550452748) (lf 17248755897) (lf 17248755897))) (node (node (lf 12819112087) (lf 1026922978682372154) (lf 12819112087) (lf 12819112087)) (node (lf 17114325167) (lf 8265123225404600696878) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 1022425976594284558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 7010483405318030360596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3440975) (lf 1153009475872096282) (lf 204817)) (node (lf 1400995) (lf 1080981565829988359) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 8265105217603160948794) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3375485) (lf 7674728330355460833316) (lf 3288604689)) (node (lf 7583703057) (lf 1144009971319816220) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 9298140911126400680014) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 17181925480) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877015) (lf 95663149137925) (lf 140750105591868) (lf 14563877015)) (node (lf 12416622761) (lf 1026943867054456860) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 9371981937213971415130) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 1153002877996924942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830169) (lf 981896877879017548) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 837768492375031860) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 936830092997951508) (lf 6510288929) (lf 6510288929)) (node (lf 3195157) (lf 7305703368091958116372) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 7674728321559367811092) (lf 548871)) (node (lf 12148056227) (lf 1008919575154917454) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1035926877187506228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3293529) (lf 7969786161343779700768) (lf 1646761)) (node (lf 12684927117) (lf 1035951066443415559) (lf 12684927117) (lf 12684927117)) (node (lf 112713566560397) (lf 9371873843126332932172) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 95666437472284) (lf 855780693203468336) (lf 12013707411)) (node (lf 12550824083) (lf 1035930175722176540) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1026940568519524436) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 675616916227932172) (lf 2007267) (lf 2007267))) (node (node (lf 14698373275) (lf 98961684070405) (lf 972891875030270032) (lf 14698373275)) (node (lf 4094124061) (lf 8043618181331607306286) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 9372081028500401651824) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204511707326) (lf 1153024868229808142) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1335435) (lf 3424565) (lf 7969714098252183502870) (lf 1335435)) (node (lf 11745419427) (lf 117656804573268) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 9371954894725486215220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1022418281220735008) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3514795) (lf 7674701306558673305632) (lf 1155085)) (node (lf 34637770711055) (lf 1144039658738401380) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 9298140910026889052236) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 140754334220348) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572884127876) (lf 9060384796) (lf 846777891324133432) (lf 83572884127876)) (node (lf 103915996881045) (lf 981897974504865820) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933397) (lf 1135039055815114836) (lf 5704933397) (lf 5704933397)) (node (lf 2072821) (lf 1153009474932572172) (lf 2072821) (lf 2072821))) (node (node (lf 2214830101) (lf 918836587491065914) (lf 2214830101) (lf 2214830101)) (node (lf 8523341883) (lf 963865983540953134) (lf 8523341883) (lf 8523341883)) (node (lf 6510190621) (lf 124803965763596) (lf 6510190621) (lf 6510190621)) (node (lf 3260675) (lf 5903651739295679725588) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3547567) (lf 855766398881218582) (lf 122887)) (node (lf 11342766245) (lf 139646433132551) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 8265069188806141919290) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040680) (lf 1022425978070679588) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11745222795) (lf 3408241) (lf 140748226625568) (lf 11745222795)) (node (lf 131404458746023) (lf 810743593928343580) (lf 131404458746023) (lf 131404458746023)) (node (lf 936862535504150670) (lf 1080977167783460942) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718383) (lf 140752723689542) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 131950455947292) (lf 855787290273235004) (lf 2214797335)) (node (lf 104465954128038) (lf 1008923970718318620) (lf 104465954128038) (lf 104465954128038)) (node (lf 119311441748167) (lf 9298194958719975735382) (lf 119311441748167) (lf 119311441748167)) (node (lf 16376332472) (lf 1153025967607234572) (lf 16376332472) (lf 16376332472))) (node (node (lf 12819062927) (lf 1080966172666970119) (lf 12819062927) (lf 12819062927)) (node (lf 4228325425) (lf 8486511175887282241582) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 124804099981326) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 720657311219318804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3211601) (lf 1153024869035114522) (lf 598057)) (node (lf 12550791339) (lf 1144031962022789206) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 8412724206189379584058) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 3473789) (lf 936838888755429412) (lf 10805715087)) (node (lf 16174686383) (lf 98961684070428) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 9371954909019137376334) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011731837104) (lf 5534689831825006821388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416458905) (lf 981880382318559237) (lf 936853182406590526) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1144037459110920220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210304249880) (lf 8486529217773582450784) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445872513900345131196) (lf 675618015739559950) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123156108083344) (lf 1026932874152804428) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 9371783757939645825076) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 124804502716436) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326229) (lf 792714905257377812) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 1153030366190682132) (lf 286739)) (node (lf 15369314469) (lf 1035941173053407310) (lf 15369314469) (lf 15369314469)) (node (lf 56630687948871) (lf 8043744285419708792884) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1022420479841370138) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3440987) (lf 6936804522011184791584) (lf 1812045835)) (node (lf 846773498378748044) (lf 1080987064931844192) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130305886822541) (lf 1026932871938080844) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 140752723574840) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 98965106622492) (lf 891809489551409200) (lf 14161207443)) (node (lf 31339638464533) (lf 927853678659469340) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 1144034160575987796) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 7674539165976971395084) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 1008905279020367877) (lf 140751984640088) (lf 18143888236565)) (node (lf 68723570860061) (lf 918829987132964910) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402715) (lf 1022401787203895308) (lf 8389402715) (lf 8389402715)) (node (lf 17249067249) (lf 882783598598979598) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597603) (lf 3359035) (lf 747680007824130070) (lf 1597603)) (node (lf 8486285992611741450374) (lf 123154362794068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 9298194940028278063156) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1022431475360464928) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797112474236461060) (lf 3457381) (lf 7674728328156437577760) (lf 9887797112474236461060)) (node (lf 91277957943850287122137102) (lf 1135033558995271782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 8855446073854818779212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 140754334236734) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 119852807454725) (lf 855785090578890808) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1080977167783411740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 8412697199984778100822) (lf 5704818709) (lf 5704818709)) (node (lf 16980549813) (lf 1153011673955860492) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 102263507550266) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1080959575597416494) (lf 1564859) (lf 1564859)) (node (lf 8389304349) (lf 1022398488803180558) (lf 8389304349) (lf 8389304349)) (node (lf 3449251) (lf 693635712783958036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3342661) (lf 972859989193064470) (lf 1171591)) (node (lf 12416524453) (lf 981902372551442439) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 981886979388637242) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022435873675477028) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3359091) (lf 7010591500505180471332) (lf 1187857)) (node (lf 8781505959783715651750) (lf 95663149137948) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 8265105228598277226574) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695761) (lf 124808529248336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 138547525812252) (lf 7969885255928744820796) (lf 3825410069)) (node (lf 104465551376534) (lf 1135024762163740700) (lf 104465551376534) (lf 104465551376534)) (node (lf 118761685926086) (lf 8855446081551400173658) (lf 118761685926086) (lf 118761685926086)) (node (lf 1040507) (lf 7674737324360576057356) (lf 1040507) (lf 1040507))) (node (node (lf 104464343318678) (lf 1144016568860000314) (lf 104464343318678) (lf 104464343318678)) (node (lf 4094107681) (lf 8486529190285791756334) (lf 4094107681) (lf 4094107681)) (node (lf 1843297) (lf 1022401787740766228) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7010501419716539875348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3375445) (lf 1153035864151556122) (lf 1253511)) (node (lf 11879669925) (lf 1035947769988956250) (lf 11879669925) (lf 11879669925)) (node (lf 14698504387) (lf 9371954898024021098554) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 140754334040102) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3408255) (lf 1153024869840420902) (lf 11879456909)) (node (lf 1466419) (lf 1026919677798285340) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 9298194954321929224270) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011597390000) (lf 6124985642184786214924) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 1026916381478387758) (lf 140750239809598) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1080990361923141660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 9298194964217533874272) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7674584203072756809742) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 1080976068271767559) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 8265060178308352278580) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589619408) (lf 1022407285433204758) (lf 140752589619408) (lf 140752589619408)) (node (lf 3277079) (lf 7010609506107596963860) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 140747421237268) (lf 1204357)) (node (lf 10846892702916925472774) (lf 1135020364721520718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393167559) (lf 8265123228703135580212) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 1022431474957811738) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3195229) (lf 828750299346173984) (lf 11476770955)) (node (lf 1062952877562298508) (lf 1035953267547095140) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1062963875027697804) (lf 1144026463994544204) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 1130512370738184252) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 112155286536197) (lf 1153035865627951152) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1008918473160097820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 1135030259721961556) (lf 6107619411) (lf 6107619411)) (node (lf 1126034062429536434) (lf 6789122472035066576908) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 15944730714125) (lf 1026919677798285319) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 9298077843139431333934) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107602973) (lf 1022413881831981068) (lf 6107602973) (lf 6107602973)) (node (lf 17249050849) (lf 1153035863346249742) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 172037) (lf 3506491) (lf 828744801116946454) (lf 172037)) (node (lf 3825541159) (lf 126452763508820) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 7600977394952135344186) (lf 7047028807) (lf 7047028807)) (node (lf 1071983720075411622) (lf 140752723378208) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1171471) (lf 3457383) (lf 7969930276531855818784) (lf 1171471)) (node (lf 105015240155303) (lf 1135039056419192944) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 9298194953222417596492) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 124807723860036) (lf 16175194343) (lf 16175194343))) (node (node (lf 1252047976952643590) (lf 125351036682245) (lf 891813887597920312) (lf 1252047976952643590)) (node (lf 12416606359) (lf 119852807913500) (lf 12416606359) (lf 12416606359)) (node (lf 52232775721031) (lf 9371927891819419615318) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 792710507210866700) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797015) (lf 981886982274367546) (lf 10805797015) (lf 10805797015)) (node (lf 17114325179) (lf 8265105211006091182126) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1022407284896333838) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 6125039689778361270292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 57349) (lf 3293511) (lf 6936696432321592819738) (lf 57349)) (node (lf 3959808043) (lf 1026938371710943318) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 1080966172667183162) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 140754334023716) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3252619) (lf 7674701308757696561188) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 1026916379263352860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 9298122896727891165262) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 124809066119256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 810743599364210734) (lf 1153035866433257532) (lf 5973155865)) (node (lf 1405154423310975000) (lf 1035947767908483100) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211594469526) (lf 8855464095949909688410) (lf 118211594469526) (lf 118211594469526)) (node (lf 2089211) (lf 140746884448268) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 112159112200268) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010400) (lf 9371981913024715604014) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332690018385) (lf 1022418280415428628) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 1153011674492731412) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253509) (lf 3408215) (lf 6936714450018637217824) (lf 1253509)) (node (lf 11476967565) (lf 1135026961925505114) (lf 11476967565) (lf 11476967565)) (node (lf 5167996997) (lf 9298194943326812946490) (lf 5167996997) (lf 5167996997)) (node (lf 2056395) (lf 1022424879364341808) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 3539327) (lf 828759094768107568) (lf 14027202705)) (node (lf 1482931) (lf 1144013269854748700) (lf 1482931) (lf 1482931)) (node (lf 123709085556937) (lf 981902372551442516) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 7010429357724455305228) (lf 958515) (lf 958515))) (node (node (lf 50031738707979) (lf 1135002771930857477) (lf 891820485338775620) (lf 50031738707979)) (node (lf 103916399583387) (lf 1144046255204073500) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 9372081019704308629600) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902398014) (lf 6936768483318561112078) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 927840484922605620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 1130506870629826582) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195163) (lf 846758100114833428) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 855765299369590804) (lf 90119)) (node (lf 10773348921001831055364) (lf 963883579015348302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 918844288368394372) (lf 981883680853753908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 124804636852246) (lf 1876195) (lf 1876195))) (node (node (lf 1646737) (lf 3211609) (lf 7010555469509138186272) (lf 1646737)) (node (lf 12685025421) (lf 1026943869403299936) (lf 12685025421) (lf 12685025421)) (node (lf 100344827885064449117683724) (lf 8043708269816829296716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 124806381764656) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 138547391594503) (lf 846773493277622320) (lf 1812127763)) (node (lf 1466531) (lf 981886979388424220) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 1135024762163740756) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 1153002877862707212) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 140750642544708) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9371756733043346669614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137453652033738) (lf 9298240003512342544486) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153061709118554302) (lf 828740403070435342) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1335431) (lf 3211569) (lf 6789122477532624715798) (lf 1335431)) (node (lf 11745435815) (lf 117653516222469) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044291) (lf 8486511179185817124916) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 1022407286104293408) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11476885643) (lf 3342687) (lf 846764697184600096) (lf 11476885643)) (node (lf 26941189316623) (lf 1135032459349426276) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 9298122895628379537484) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 138001326604348) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 113258757996572) (lf 140749300367408) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 1144026463994478620) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1080990361923141716) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 7969714092754625363980) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878299) (lf 1135006071204577332) (lf 4093878299) (lf 4093878299)) (node (lf 138551150198964) (lf 8855364992568851546158) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389402709) (lf 1022425976460066828) (lf 8389402709) (lf 8389402709)) (node (lf 3187075) (lf 6789077440436839301140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 3440961) (lf 846759199626461206) (lf 1351813)) (node (lf 3825606697) (lf 138547525812308) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 8855355991966666555450) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 1022420480512458788) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3457387) (lf 1153040262600785952) (lf 11745239183)) (node (lf 96218744414351) (lf 1144052852743716988) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 963883575726997582) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1022435875957178438) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 126452897726492) (lf 7231979464182001549372) (lf 14429642899)) (node (lf 12819259543) (lf 138546787287068) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 8486529212276024311894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17181868248) (lf 7969840193544191967244) (lf 17181868248) (lf 17181868248))) (node (node (lf 12819112079) (lf 1035930177802911802) (lf 12819112079) (lf 12819112079)) (node (lf 4228358201) (lf 8855419035764380090414) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701903) (lf 936826794463068174) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 7674566191972782178324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3457359) (lf 7674638252865355120666) (lf 335889)) (node (lf 1532075) (lf 1135024762163740677) (lf 1532075) (lf 1532075)) (node (lf 13893214411) (lf 9298122885732774887482) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3391869) (lf 882795693897973796) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 837768490630152220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 9371927887421373104206) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 5460875833932270125068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780629) (lf 95666437783598) (lf 140750105673788) (lf 10805780629)) (node (lf 12416622745) (lf 1035951066443415580) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 9298239996915272777818) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719037) (lf 6124994650483552600078) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625756950164750401552) (lf 981896878013235276) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 1022431474555158548) (lf 6510223393) (lf 6510223393)) (node (lf 3227925) (lf 7674638249566820237332) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 1153029266679037972) (lf 155659)) (node (lf 15369281699) (lf 1008919575289135182) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878649892996) (lf 1080962874132299828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 1022407285701640218) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 792721501656055840) (lf 7379454317793767374980)) (node (lf 15906349221) (lf 1035951068658057312) (lf 15906349221) (lf 15906349221)) (node (lf 130306155323589) (lf 963882476215369804) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1022424879901212728) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 95666571690012) (lf 1153025970023153712) (lf 14161191059)) (node (lf 1482805) (lf 1080966172666970140) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 1035947767908483156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 5903651734897633214476) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 98964972666932) (lf 1153040265822011472) (lf 120409073868947)) (node (lf 8389107771) (lf 8264979110216524578862) (lf 8389107771) (lf 8389107771)) (node (lf 1126020317460381850) (lf 1022395190134030348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067261) (lf 855762000834707470) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597579) (lf 3211577) (lf 720658410059857942) (lf 1597579)) (node (lf 127005338427555) (lf 119852807913477) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 8855464075059188760628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1022420480244023328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887580933094851559428) (lf 3375461) (lf 7969849211738563002400) (lf 9887580933094851559428)) (node (lf 91276186993368266130636814) (lf 1080990361923141639) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104534031) (lf 9371927886321861476428) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584210991) (lf 1022424880303865918) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 117653515763717) (lf 846777891995222072) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1008919572671741980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385285) (lf 1144046255204073556) (lf 5973385285) (lf 5973385285)) (node (lf 2007269) (lf 6493992581253686394892) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477261) (lf 927843786745823290) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341871) (lf 981880382318870574) (lf 8523341871) (lf 8523341871)) (node (lf 8389402653) (lf 124803965845516) (lf 8389402653) (lf 8389402653)) (node (lf 3293443) (lf 6493947549655459119124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3227973) (lf 882787996645490710) (lf 188423)) (node (lf 11879653543) (lf 139647037456468) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8855364999165921312826) (lf 14564270279) (lf 14564270279)) (node (lf 13282128667113555558440) (lf 936838889090973732) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892706443) (lf 3441009) (lf 7231871364596804927524) (lf 13892706443)) (node (lf 131403384938639) (lf 837765192095219740) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 1135020364117213262) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 140754334302278) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 138546786828293) (lf 1153025970828460092) (lf 3825410071)) (node (lf 104465954128022) (lf 1026938369496236060) (lf 104465954128022) (lf 104465954128022)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181638840) (lf 882782499087351820) (lf 17181638840) (lf 17181638840))) (node (node (lf 12819030159) (lf 1135009369000722437) (lf 12819030159) (lf 12819030159)) (node (lf 4228325409) (lf 8855446057362144362542) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 124804100063246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 1153009475469443092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 855768597904474138) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1144031962157006934) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 8486511182484352008250) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 124805710594086) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 3539325) (lf 972867686445547556) (lf 11879456911)) (node (lf 16174686377) (lf 963869282075574300) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298454544) (lf 8486529207877977800782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 5682263784414951669772) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942553) (lf 981880385204600878) (lf 1153035866567475262) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 1035953265466703900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 8855464099248444571744) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606975676) (lf 1153003977508569102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2617548835) (lf 1035940071326973957) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 7600977391653600460852) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 140752723279892) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 1153018271562596372) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 936830092662407188) (lf 548883)) (node (lf 15369412773) (lf 1080977169192976462) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 1022421579353014298) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3473755) (lf 7010591498306157215776) (lf 1812062219)) (node (lf 1062952877965000868) (lf 1135030260326170720) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1062963875027697860) (lf 1035940071327039564) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 1022421581634715708) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 102258473926661) (lf 1153030368069730352) (lf 12013756563)) (node (lf 33538661720085) (lf 112155823800348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1026943867054456916) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 693631315408535564) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1008905281503756340) (lf 17180721246) (lf 18143888236557)) (node (lf 4094074909) (lf 7896125293534955274286) (lf 4094074909) (lf 4094074909)) (node (lf 6510305309) (lf 1022405085738827788) (lf 6510305309) (lf 6510305309)) (node (lf 17249067233) (lf 1153029266276384782) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 792716004097916950) (lf 7158066364012550996100)) (node (lf 1384489) (lf 125351037140997) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9298239976024551850036) (lf 4899528773) (lf 4899528773)) (node (lf 130857387704518) (lf 1022435873407041568) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 13758472331) (lf 3359079) (lf 882793494874718240) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 1144040758115811430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 9298167931624653324364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252013892092182534) (lf 119855827861532) (lf 855785091249979448) (lf 1252013892092182534)) (node (lf 9002857884217955877012) (lf 1135020364117164060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 8486484176279750525014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 7231916387398939181068) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 102263641767994) (lf 1946329101) (lf 1946329101)) (node (lf 17114325179) (lf 1135002771931168814) (lf 17114325179) (lf 17114325179)) (node (lf 8389238813) (lf 1022399588314824718) (lf 8389238813) (lf 8389238813)) (node (lf 3482023) (lf 693635713455046676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3162439) (lf 82470352175126) (lf 1237127)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 972891882211819716) (lf 1008908577555513402) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 893003) (lf 124805576376356) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3391859) (lf 828752498369429540) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 963865983540641820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 8412679181188222074958) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 140751447810128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 139646432673797) (lf 891816086621175868) (lf 5972893717)) (node (lf 1515577) (lf 1144031961552699420) (lf 1515577) (lf 1515577)) (node (lf 118761685926038) (lf 9298167939321234718810) (lf 118761685926038) (lf 118761685926038)) (node (lf 1007707) (lf 1153030365653811212) (lf 1007707) (lf 1007707))) (node (node (lf 104464343318670) (lf 1144016568389681159) (lf 104464343318670) (lf 104464343318670)) (node (lf 4094042145) (lf 9371972905825460846638) (lf 4094042145) (lf 4094042145)) (node (lf 6510338137) (lf 1022405086275698708) (lf 6510338137) (lf 6510338137)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3424597) (lf 140747823890458) (lf 1384583)) (node (lf 12685025451) (lf 1080983766262743130) (lf 12685025451) (lf 12685025451)) (node (lf 14698504331) (lf 8486529196882861523002) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1022418282294476848) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3441023) (lf 6936804530807277813808) (lf 14026940557)) (node (lf 3959857203) (lf 1035926877187244060) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 9371981930616901648462) (lf 123709085573321) (lf 123709085573321)) (node (lf 974965) (lf 6493920523659648335884) (lf 974965) (lf 974965))) (node (node (lf 32437539397643) (lf 1035923580733145134) (lf 140750239891518) (lf 32437539397643)) (node (lf 105016045559987) (lf 1135033558256893980) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384921) (lf 9371981940512506298464) (lf 14564384921) (lf 14564384921)) (node (lf 69826975096895) (lf 1153011674090078222) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013838499) (lf 1135019264605519877) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8855355988668131672116) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709555343520) (lf 1022408384944848918) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293463) (lf 7231970434992514236436) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 140747421319188) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1135020364117164039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 8855419039062914973748) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 1022435873004388378) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624254603) (lf 3342685) (lf 1153022670414479392) (lf 13624254603)) (node (lf 1062952877964951692) (lf 1035953267681312868) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1062962225558880396) (lf 8043744298613848326220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941733) (lf 1022431477239513148) (lf 1941733) (lf 1941733))) (node (node (lf 46732801155093) (lf 112159246352412) (lf 972874282844225584) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 1026932871938015260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698602707) (lf 1144037459110920276) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 6936696424625011425292) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 1035926879268028468) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 9371864819434403758126) (lf 12685107381) (lf 12685107381)) (node (lf 8389353549) (lf 1022418279878557708) (lf 8389353549) (lf 8389353549)) (node (lf 141304224686305) (lf 78072305664014) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 303109) (lf 3522875) (lf 7231970436092025864214) (lf 303109)) (node (lf 7046766631) (lf 131948912214021) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 918836584202731578) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 140754333990944) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863553039) (lf 3211625) (lf 936836689732173856) (lf 43433863553039)) (node (lf 97318524477583) (lf 1144046255673950320) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 9371981929517390020684) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 124807723941956) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 125353251864604) (lf 936849883871707192) (lf 118207768879251)) (node (lf 12819308711) (lf 123151745450012) (lf 12819308711) (lf 12819308711)) (node (lf 65427317923927) (lf 8486511197877514797142) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248985305) (lf 1153018271025725452) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805797007) (lf 1008908580038639674) (lf 10805797007) (lf 10805797007)) (node (lf 1564847) (lf 8486466139891008454702) (lf 1564847) (lf 1564847)) (node (lf 53332690034767) (lf 1022408384407977998) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 6493974571253223391252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3342663) (lf 7674566195271317061658) (lf 139271)) (node (lf 3959775267) (lf 1035945570965700694) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 1135009369000935482) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1022420480646676518) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3449251) (lf 855774095462613028) (lf 2214731789)) (node (lf 1450033) (lf 1035923578652311580) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 9371909873022863589454) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 140752723837016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 972880879913992252) (lf 10268893333)) (node (lf 1515701) (lf 1080983764853276700) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 9298185953719744233562) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 5903624714399380570126) (lf 2056411) (lf 2056411))) (node (node (lf 2214830105) (lf 112155823800327) (lf 2214830105) (lf 2214830105)) (node (lf 1441185969645944864) (lf 9298239972726016966702) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018337) (lf 1022420479438716948) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 6789194534027151147028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384581) (lf 3424599) (lf 1153011675298037792) (lf 1384581)) (node (lf 12684976269) (lf 1144034161046044762) (lf 12684976269) (lf 12684976269)) (node (lf 5436448837) (lf 9298239979323086733370) (lf 5436448837) (lf 5436448837)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 1204243) (lf 9059926021) (lf 828759095439196208) (lf 1204243)) (node (lf 12550840499) (lf 918836583665713180) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 1008923970718318676) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 10404368996933625331722) (lf 1135002772535476270) (lf 936856480941473860) (lf 10404368996933625331722)) (node (lf 9224227824150620029098) (lf 1144052852273938460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 9298194966416557129828) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 7674638246268285353998) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8338730055520019054755) (lf 113255335444485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 8265069185507607035956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214162190496) (lf 1022424877619511318) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244315) (lf 846758100785922068) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 855765300040679444) (lf 155655)) (node (lf 11342749859) (lf 981897977390645326) (lf 11342749859) (lf 11342749859)) (node (lf 8412634141899923931268) (lf 1008905279020630068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 137998776385558) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3227993) (lf 7231916398394055458848) (lf 1384601)) (node (lf 15906349233) (lf 1035951066443415557) (lf 15906349233) (lf 15906349233)) (node (lf 114912724082885) (lf 8265069198701746569292) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 140752723509296) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 139646903238663) (lf 1153024870511509552) (lf 10134659219)) (node (lf 1466515) (lf 1008908577555300380) (lf 1466515) (lf 1466515)) (node (lf 132506252353681) (lf 1144031961552699476) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 5903633720499123699724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 837768495797583924) (lf 1153035867104346182) (lf 12550627467)) (node (lf 1548349) (lf 7600896323561772761134) (lf 1548349) (lf 1548349)) (node (lf 137453652033690) (lf 9372026979807314968678) (lf 137453652033690) (lf 137453652033690)) (node (lf 140754603163838) (lf 1153022669206519822) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 1597575) (lf 3309873) (lf 6936696430122569564182) (lf 1597575)) (node (lf 127005338443943) (lf 117656670355540) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 8855446060660679245876) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022408385615937568) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3375457) (lf 846764697855688736) (lf 13624369291)) (node (lf 34637904994319) (lf 1135032459483644004) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 9371909871923351961676) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 140750105632828) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371656237060) (lf 5637373957) (lf 7010609525898806263864) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 113255335444508) (lf 101716973625493) (lf 101716973625493)) (node (lf 981902380672499858) (lf 1135033558256894036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564533) (lf 720652912501719052) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 1144013270325116980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 6510256157) (lf 1022431474018287628) (lf 6510256157) (lf 6510256157)) (node (lf 3195139) (lf 6936651393026784149524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3473729) (lf 846759200297549846) (lf 1613957)) (node (lf 7046832169) (lf 139646433132549) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 9298077849736501100602) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 1022421580024102948) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892722831) (lf 3285391) (lf 87967910314016) (lf 13892722831)) (node (lf 105015105904783) (lf 1144052852273938439) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 981897974504915022) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 124807858077766) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 131948911755269) (lf 7674701321951836094524) (lf 1761431)) (node (lf 12013854871) (lf 139646433132572) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 9298185951520720978006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181868216) (lf 1153024868095590412) (lf 17181868216) (lf 17181868216))) (node (node (lf 10403111055) (lf 1035930177937129530) (lf 10403111055) (lf 10403111055)) (node (lf 4228358193) (lf 9298140893534214635566) (lf 4228358193) (lf 4228358193)) (node (lf 52232909938767) (lf 1022431474152505358) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 7969714097152671875092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3490127) (lf 1153018271965249562) (lf 598033)) (node (lf 1400971) (lf 1135024762768031830) (lf 1400971) (lf 1400971)) (node (lf 13758980291) (lf 8265123232001670463546) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 936839988602601510) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3416479) (lf 1153029267752779812) (lf 5436219409)) (node (lf 11879702697) (lf 918833285130780700) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 8855446074954330406990) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419117745) (lf 5903597691702104670220) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393365) (lf 963865986695086126) (lf 1153029269497610302) (lf 12416393365)) (node (lf 1531963) (lf 1080987063388209180) (lf 1531963) (lf 1531963)) (node (lf 12691760790363645214744) (lf 9372026973210245202010) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224653501) (lf 6936651389728249266190) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813465) (lf 1008918475643289676) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8412553066105004310580) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1022435872601735188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 7969786154746709934100) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 7674737328758622568468) (lf 286731)) (node (lf 125906229436579) (lf 1026933973664432206) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1135006070466052148) (lf 1630279) (lf 1630279)) (node (lf 64328477483045) (lf 1022408385213284378) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1138699) (lf 3359067) (lf 792721502327144480) (lf 1138699)) (node (lf 15906152589) (lf 1080987064797626464) (lf 15906152589) (lf 15906152589)) (node (lf 114912724033677) (lf 981896874993287244) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 936849884207251512) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 98959536390149) (lf 7674728336952530599984) (lf 10403111059)) (node (lf 33538930286629) (lf 1135009369000722460) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 1080983764853276756) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007219) (lf 6493947545257412608012) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868939) (lf 98961684070407) (lf 114356189380688) (lf 120409073868939)) (node (lf 33539064504349) (lf 9297996778346138517550) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305365) (lf 1022398488668962828) (lf 6510305365) (lf 6510305365)) (node (lf 141304359002353) (lf 7305793436785970806798) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335443) (lf 3277113) (lf 720658410730946582) (lf 1335443)) (node (lf 15503515811) (lf 119855693643860) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 9298185932829023305780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1022424878290599968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 855771896439357472) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 1135033558256893957) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 8412724216084984234060) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 936853182742134846) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966046916740) (lf 117656670355484) (lf 1153024871048380472) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1026933971449659420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385237) (lf 1144052852273938516) (lf 5973385237) (lf 5973385237)) (node (lf 2007221) (lf 7231862344203410636812) (lf 2007221) (lf 2007221))) (node (node (lf 2214830093) (lf 927843786880041018) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705583) (lf 1008901980485746734) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389304397) (lf 140752723214348) (lf 8389304397) (lf 8389304397)) (node (lf 3326211) (lf 6936669407425293664276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3260741) (lf 891795195900248086) (lf 319495)) (node (lf 12416524455) (lf 981902372551442437) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 9298086856935755857978) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960348811304) (lf 1022431475628900388) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892968591) (lf 3457393) (lf 7674638258362913259556) (lf 13892968591)) (node (lf 131404458745999) (lf 918829986595848220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656526) (lf 1144027563506171982) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372026984762097385646) (lf 1022435876628267088) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972893719) (lf 138547391594524) (lf 7969876248729490063420) (lf 5972893719)) (node (lf 101167016493206) (lf 1035945568885194780) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441649815) (lf 9372081014206750490710) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 882782499758440460) (lf 2056315) (lf 2056315))) (node (node (lf 855771900466610318) (lf 1135009369605242938) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228259873) (lf 9298167915131978907694) (lf 4228259873) (lf 4228259873)) (node (lf 12913153249393756520526) (lf 140752723230734) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260685) (lf 6125057704176870785044) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1106053) (lf 3260753) (lf 1153025968546758682) (lf 1106053)) (node (lf 12550758563) (lf 1008926172224684122) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 8855446063959214129210) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 124805710676006) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 3359103) (lf 1153018272770555942) (lf 14026940559)) (node (lf 16174686353) (lf 981883680853491740) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 9298185947122674466894) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107209818288) (lf 5903624713299868942348) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139161) (lf 981880382318559239) (lf 972881979425620030) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1080989262411497500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 9371972933313251541088) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606910140) (lf 6493974567954688507918) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2885984291) (lf 1035940073407561804) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 918833285667848244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441441) (lf 1022401787874983958) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 7010591491709087449108) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1153035863748902932) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1080977167783411719) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1022424877887946778) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9597722763) (lf 3490139) (lf 7674674284960909033504) (lf 9597722763)) (node (lf 1062946280492531852) (lf 1144037459580928096) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 936861435992506508) (lf 1080976068271833164) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974509) (lf 1022424880169648188) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 102263507337244) (lf 936845485825196080) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 963882476215304220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1035951066443415636) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 6125039685380314759180) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 1008905279020367879) (lf 33537319477275) (lf 33537319477275)) (node (lf 8389107765) (lf 8043699246124900122670) (lf 8389107765) (lf 8389107765)) (node (lf 6107603021) (lf 1022407284762116108) (lf 6107603021) (lf 6107603021)) (node (lf 141304358904033) (lf 1153030365788028942) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1153018271696814102) (lf 1089541)) (node (lf 2751782949) (lf 125353251864660) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9372026952319524274228) (lf 5436416071) (lf 5436416071)) (node (lf 130857387704486) (lf 124805307940896) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 13758505101) (lf 3408231) (lf 891800693458386976) (lf 13758505101)) (node (lf 105015240155307) (lf 1144040758250029158) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929432590) (lf 9371954907919625748556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 1022431477776384068) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777027746147745798) (lf 123151744991239) (lf 1153025970560024632) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 1144027563506122780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7674638245168773726220) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093878293) (lf 963872583764852794) (lf 4093878293) (lf 4093878293)) (node (lf 12819325103) (lf 1144009971320127534) (lf 12819325103) (lf 12819325103)) (node (lf 12839366270349736509468) (lf 1022401787338113038) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3514795) (lf 1153006176934510612) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3211591) (lf 140747555454998) (lf 1368199)) (node (lf 828759099802173604) (lf 1008923973201428566) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663051) (lf 1026922976333430842) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 124805576458276) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3424627) (lf 7010609514903689986084) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 981880382318559260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 8486466157483194499150) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 140752723771472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 139646903238684) (lf 1153030368875036732) (lf 3825475609)) (node (lf 3825639465) (lf 1008926169741606940) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 9371954915616207143002) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 936825694615896076) (lf 1007675) (lf 1007675))) (node (node (lf 104464343285902) (lf 927853682350473292) (lf 104464343285902) (lf 104464343285902)) (node (lf 3825606689) (lf 8855473078959908634670) (lf 3825606689) (lf 3825606689)) (node (lf 6510338129) (lf 1022407285298987028) (lf 6510338129) (lf 6510338129)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3473749) (lf 140747823972378) (lf 1646727)) (node (lf 11879669901) (lf 1135026961187028997) (lf 11879669901) (lf 11879669901)) (node (lf 8043708269824413548682) (lf 9298185936127558189114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 1022420481317765168) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3473791) (lf 7010591507102250238000) (lf 11879587985)) (node (lf 3959840803) (lf 1080962874132037660) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 9298239990318203011150) (lf 132506252353743) (lf 132506252353743)) (node (lf 958563) (lf 6789068428839538032652) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 1080959577006932014) (lf 7674737355146901635140) (lf 50031738724379)) (node (lf 105016045559963) (lf 1144040757645852700) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272265) (lf 9298240000213807661152) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 7674593210272011567118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476983971) (lf 1135019265209892940) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 9298077846437966217268) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589619360) (lf 1022413882503069718) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326231) (lf 7305757411287486660628) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 6936669408524805292054) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1135020364855738446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 9298140896832749518900) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 124804905287706) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403045515) (lf 3244383) (lf 7010609512704666730528) (lf 10403045515)) (node (lf 1433647) (lf 1080989263820882020) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 8265105227498765598796) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 1022435875286089788) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801187861) (lf 113254932381701) (lf 1153040263674527792) (lf 46732801187861)) (node (lf 103916265447603) (lf 1035940071326973980) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1035953265466703956) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7010483400919983849484) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378261) (lf 1080962875541815348) (lf 1946378261) (lf 1946378261)) (node (lf 139100906021045) (lf 927837186387722286) (lf 139100906021045) (lf 139100906021045)) (node (lf 6107537437) (lf 1022420478901846028) (lf 6107537437) (lf 6107537437)) (node (lf 17248952545) (lf 140747018584078) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 565253) (lf 3350935) (lf 7305757412386998288406) (lf 565253)) (node (lf 3288670245) (lf 131950321729620) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 8043699252721969889338) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022408385884373028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961448974183116652550) (lf 3228009) (lf 936836690403262496) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 1144046255204073479) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 9298239989218691383372) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 140752723673156) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253527) (lf 125353386082332) (lf 1153035866164822072) (lf 1253527)) (node (lf 12819308695) (lf 125351037141020) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 8855446079352376918102) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248985273) (lf 7674674273965792755724) (lf 17248985273) (lf 17248985273))) (node (node (lf 12819112091) (lf 1008908580172857402) (lf 12819112091) (lf 12819112091)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 1022413881966198798) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 6789122476433113088020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204807) (lf 3440973) (lf 720660609083113498) (lf 204807)) (node (lf 3959775243) (lf 1035945571099918422) (lf 3959775243) (lf 3959775243)) (node (lf 5167996939) (lf 1144016568389894202) (lf 5167996939) (lf 5167996939)) (node (lf 811051) (lf 1130506871703568422) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3187075) (lf 1153025969217847332) (lf 3288473613)) (node (lf 7583703087) (lf 1080959575597105180) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192783) (lf 8265123242996786741326) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 15234564190) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 1153040264479834172) (lf 10805780631)) (node (lf 1515689) (lf 1135026961187029020) (lf 1515689) (lf 1515689)) (node (lf 53332287348821) (lf 9371972930014716657754) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 6051198666989325418510) (lf 2056379) (lf 2056379))) (node (node (lf 2214830097) (lf 112159246417996) (lf 2214830097) (lf 2214830097)) (node (lf 1441184869865881632) (lf 9372026949020989390894) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332689952801) (lf 1022424877485293588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 7010555462912068419604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646725) (lf 3473751) (lf 747685505382268960) (lf 1646725)) (node (lf 12685025445) (lf 1144034161180262490) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 9372080998813587701818) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 126452763508743) (lf 1153022671488221232) (lf 1543675923)) (node (lf 12148170915) (lf 927843783054671900) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1026938369496236116) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 10404369013426366930962) (lf 1135002772669693998) (lf 936856481612562500) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 810743596075876398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 9371981942711529554020) (lf 6376087579) (lf 6376087579)) (node (lf 115457101795695841518534718) (lf 792711606051405838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 113258623828046) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 8855364995867386429492) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 1153024868632461332) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p38066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261a4d2c6710e2218dc02c875f1566274472f8389042a269272fcea51cbe18ac74d49c3a5f619c497c89c304aa1baa97dc6710e121ba471ec4530e89270e97b880d0cfa19c497d86ef13862a94553808d01ea0a624e1c75f1d563a241c683d51386270471e80f901194bee97b880d0ebe4bec755838d138627046d852fba5ee2a945538db0a5f31c243a34be7872e0e345f352f78e121d140b78746901b1c244068746a5eb1f2c47087eea5e72a04542808ca5e347c43df52ef8b322d623e1c06d0f862222973d2e70f814bb622181590bce15ac277888725cf236c4364db185de0232406d2e70eb619c438486d10dd61ba43a2825501f6114c0b792e91dc60bac142827f1b62396c01c824325da194445e88e1101a08140f68e73067a47f475983ad12e54bb621d84411d9a3b0402c804701194bae02982da901f236c40752e995522aac04652e78e2219c438486eb04fe188a972c0ef01194b8e8d183d8a5c305bc04652df8e2615bc2aa52dd8b96336a96dc2eb25b31b0416b52d7829a056c2a352cd86de4b342c052d58a3a0fac21452d3847e080a968c75d0b1219cc3c552cfa56e162c34085250a46099c1318034a59b20f44258898a58b1d542df92c4a597237443e52c99156219a963c0fb011948ce425883c9177234445d46638cc648cc41c52c587561df2961c4270c694b0647788330ef31d4c3bc870106d54afe8ef88e2a57b0b7416952bb8cd219941e0878a8f6b180c3da52b98e6e1abc3bb52b78cee1c542c552b5882618b2959c63d0db149b62328494a33b1d7c9568383233a0c24185926ca56320043fcc8df0ff14abe3e1806ca55b1d7c33f826f04e2466a418c8a310614aae28d8546a55304fc04652a78d2a1ba2952c6a90eed23164628662a5471af43c152a18d2e11bc93e52698ea21ce43bd458d8ebe1c64184830b24d2163294fc52300694a763af85870e320e123d8c7b111c94a6e26c86daa5330c0c920525f84d6497a3ddc7bb11c61d8a94bc0cf099d49ee93d887c911f23c444752958ea61df2949c75f04e2063c1c15291884e4662947c6b50ef94a3647288e7108522a635f92028f6f1edc45451af8ebe46ba945c271030e495e1d9925686ff1d7c18183b306fd4a2633a9284a50f051c0e9481fa452207a942c75f076a1e2a941c75f0316469a940c14706a549fe0a38558a4fb1afc340527b91ba23d293cc47108da00d293bd23f24eb1d4c39b86af0ef118c63018630a4e71e3c3c252718496188a937c6070c1608ca461c7bb1186198a44bc7b7112d497e18181730ebe497a448c8e7112149b623a9268a4d7029c0c6926988e600d2933c26524631d7c1819230a4cb11ac23380348a1f143c4485263814e0fb408b8034a4c30e843508294a4bf0edc1c2525d8c7a18ba92dd23b11e94966304860b0069495e3af83030709495639c85cd0eed21864688860a4a71a7c3b747a58f4a1f540605251a3422322927c6a324054936354924b8ea61de2924c6050e621a643115247a16240240d38f4aa48b033c13583b705ad490e302869d240549060a3834ca47f48a4477523d8e32156a91dc8dd117148e612d82ae8f6b104c31847b38c061a94339877911de23d447b87bb0f661ed446488b9104618c415782b3081e195c05d84cb246f135436d523581e60bc2919c8d1118948c61d9837ca3a7474c3bf522f8a2e1512916c51d028e156a3bbc7530eed48ae12d82df055d48a647888e2a44f234441152258ea6096c1d782b50efe208c46888f68253010408581288f87231c3e15223860e1c6c089834ca4430f8c2154337808a092c0f88216865b0cb43878336a43f03dc0f5521d8fc6486e4708802830314742c3417f830200340bf410b821a042c38d521985fa0df290bc2fb06994856021872f0261484e90990810492423a909c245048e426a908c04302ce0232907c6070c661a02906c72f0661482e02c83e908ca10a2904c05704c2098c1195207849a092c14a50bfa40e42d421e90bea40f111422090b2a40b11242258494a4071d7c1328680a4031b148ffc4650d0147f602b824f011947ee0848128a3f304240b38128a3ef098435191f588d21a02865d0cb0daa43028f9c0b90d460a528f8c8e1101947be0078001040521560088005000201b420a87bd11be21528f6c4fb011947ae46b88dd106d47a6083812ea37f1d748df51e7810215ea8f2c5170abe15128f1c6cd09a547860c28189006946a628e875d23521634239842aa3bf23c441951dd838e0d4a287c7b111e5142628480850a1d476e0a381d8a3b3108401a51d796e6169c69251d58ea60ebc35b825b0efa474e8db836ea3a3051c2aa51cf85fa0cd28e6c1d3057e07428e5c6050c4147263f888db0fb1471e3ae84690b15212647d83dd0f731ee442451c586061c6a453d1a1114d470e2008034a3831d7428e91bf88de16128dec75d235146ee3af830306f946e63a991b8a3671d4c8d987bb11c646b441a87b111e646e63bd877d0dea194c3b151ad86da1bec8d651b791e646d64738834a3671d4c41988ef06da1c043bd51b185ea0daa8d7c30304d60df28d6c36f0cae1d8a8d5c7d511be21a28d4c46f234f14742c651a587c611243968408a34721048d0c8f111dd467e3db88f8a33b162c38c8382a337162c29185250069466630386c7046218ea8cbc3e90861) (ReplayFast.packedGroup 6 0x11c98e9167075a242c0c585a112d9459e8ba861122cd4c76132931986060e143c2931890cb234443250d5872e1e143458723263a4c8486a87d4a643460c98fc3ad0756257286ac3970d1618043a880471302274c1d490d508f609d48a2c61122894c76345830304ca0e1498c88ef860601f4037801d0c5208cc3a887370d5e460c3b183ad11c623c4940818b11de259c4b6931b8b921dda98cc9570316168453e52ff8cc63c740cd905a8cc7064c0d38f1088f71a2c30087230ea2010402389d30cc6260412d82f506d6115c41988f1115a184c23d849d13f54bf605e92ff0c221f5416e83a70d16010c1cb87230ea24bf480e47bb86d61eec41952ff8faa0b741d3868b0086011c1cb87230ea2403497ec763062649de47687b907b147ae4e98ab51302096c17a836b0d7618d498b920f10721ba425d821911a2288441186b9055d460e3a892770ec5435602080470cc6115c34086bf0dc6288424c90d4a1cb14c497f50e18a961c6a86ac45913f5198e4e9898104b60bd41b586b30cc5401e47d9274a0030c0c132835303760e127fec041008a0bac13082969fab268c43ec72f10f93f3e91388389ebf0e9414d4f2fa3d61c1a43ec043008a0bec43e490587660d2a43ec35d066502f605e80451cb202f40238621154a3afc3088ee08efb08dc73743f5a5fa01b205ed0cd0179047615c82bf070902f638480470c422a9443e872f14861df486a8ffd13463d7c4be811d0082011402380db01aa02f47988f2f14360fdc872411d80fa01bc00e82331562007c03f811d07ee27dc8708fcf200210aa08ec07d00de00741198ab107ea24140218041003e0114023807f1faa3cbc803811f012210ac08e84a101813d7e3be8ab100fa01bc00e8233008e1884552887d14861c243978ffd1ebe268a876c6bf09ee1ba27afd0e11ebd439627989f6a1c3047c4a750d58efa2ac443e872f1346290c0238621154a010c022864104023f64872853121da1d041ab90d4a19b1b0417586ea9ebf01e4021801900de01147af8fcf01a2131c26086e89ffb268c3ea82eb12fa253c08f8ffca00f011402390cd21ca18ac87050018d7e13cc3744ffd929e268c1ca8ffd074e0eb456287858d7a1e127fec043008e3ff4308900123063fd27fed0071ffa460e1d983a48fab010402286eb0f8319d414b411d8086010401b8045008e1f643ea88db11be1f043e4806d023a3bc47ea83f7015d0fd602280470c7e0fd4872477d9486011c3108aa500f601fc38486bb0c6a1ba43be84f309ee109c95189f7152a299c2bd8ac507ee170c2af91828efb21f498b86bb0dd218d4386807900de007c03f870908524c6428592a30efa2b1298cc56f0e9a0d042aa53178d7618da43ec70910fa4a8c5625313a3be210243ec87d14361afc37484f709e627dc54a85a3148521f643e85c50b9a2a545338fd78ade1d1243ecfd7152a1ad43a993170d761b04558897d0e6e0eb43bf88f511ba21f43a2856f26264c6298bcfd7152a1ad437484d509fe27dc22c93170962218c46e887d0e8a4c662ae856f14ce290c39c922ea62f103c3a286350ade2ac4989c41314cd3f5e25085d326261b047eb86e8a62725f42e984a10ea60104022874706aa0eb494788ef11e221047eb86e90de619d416e829b070e0f627ebc07900fe1df42854fcf808601147ec8fd70c563f3a310c6050c4122e645c88dd10c51df654a84f31436171435a84d5008e4c5422b867f0ce619dc3be8ab1257223bc47b88f111a2210443284b501764c4c55286218e5a1882989c041008a4c5c4be83ad052e010402282dd05360e1c98983dca62f0ef4022804705ae4c5c8ba91670c22437a98bc3ad05d625f23bec6b50ea618d431b840f0962219c45588f90efa0eb4118897ca62b0104023849ca62707844a7531191a222ca3d2c04b0f494c3e357862ca5cf236c3e0806c901321c40f2883f101113b627692e700d94bc603692f104054c3638f868b0c020ccc19881ff070e18543b1930b91622374474530982c2023215dc2bb04654c1e2a781d6a60b220c3f6c8df0fd94c0e2bc808c901b05ac40648d591ce2354383530186c2023272fc1e51cbe1fc297fd2ff0246221644287e391c21f8a97fc43f0ad54bf64e187bea5f7164c97d4ca99a1216bc65452fb8b3a166464852f981fe04da66ed2f90b7616f42df8cdca5f34be467585c71a854be62e485cb19a54bde66f85cd1a61339669d85c119c9486e2e185c519a132d690d92f7196a165c68d52f78b1e164464c521b9aaa32ac2d18d108f97486c3e552dd8af23b8e283808c9d9b0eac1d48be09d83015402b835291af237446b8706910f1f6446d88869d4b200474dc8df0fa939ce0f288871cbf236c4024e5b9cb64b7469c4e5b8b9217346714ab79ad234bc4e3c58f1af521ae43589c391c21f2a4d2c147069d261e0b6880d81ee02323a7c05500ae0d3a384c80d25f61c4433887090dd61ba43a392f704aa03ec3a789a5011a47f402c8637130e2aca3a7c74f134b01140238ee31cb61844760474f81f61c243a3825505ba4bdc04691fd0ce21c4431b80590e3e1a2c384874706aa1d6c3a7875f130e271c55b838d07560f649468762930f3b8c739862b1d99203697d87110ce21c2440692f713861bac37486210e8e188c12a80fb008e02348fe89a50ebe3aac1cb838d042a)) (q (ReplayFast.packedGroup 6 0x1ef63df806c8f5f1ef403640178f5e005a3d5c7ab002d1eb63d680168f531ea400b47a78f4e005a425c3af0d6e1d4c0bb825b23a520f641e884b11f61dfa92ec6a70c064972947c753251d0dae3ab836a86e71d5c1b9436d8eae0db21b8c75706e11dfe3a9877e8b031d542c046158c02185230cc6010c31185e30086168c37180430d532f80b24cba25dc05909751e163ad8784a28b1a548a2406f8d2a01ba384c7590e114b5602c92d4a5b7098496d52a38eb64a8a938c60524e1488602c9220a4c3099493052458d9a4912929c75924a5495635a9254a34f1d748d341818eba060290cc75f243147e602191f8a3f7010c8fd423380ae08ca216c059085910c602c843088570164215442980b210a2217c059085d465e02c91968f0f1d6c3c347898eb61e223c1c75b0f051e2e3ad878a8b131d742c445878eba161a1c2c75f070916163ae85848b171d742c5476d8eb21db205cc041017107f630581fc87df18241f7412f808604ba095c0430255034602980d08c77181c31d51e9808647a2096c043025904c602181308c47181431146258c0a189231cc6070c7118de30386368c6b181c31a4217808a085a203c047080d101602384048817011c2054409808e1022206c04708190df63af837c87031d7c1c043838ebe0e0a313c6050c4d1dc63ac87708edf1d643b7476b8eb21daa3b4c7590ed100960228024a67f1a443104ffd8d2e3ff295bc75d256d49be02b926ea34b011c8d247a38f46005a99ec0a30d014cee216860907d61c6a99cc71b02324cca99bc67904e209bc38d93358a3e148401a53338cf24cca872c155007e4392999c67701524962998d0a9225e0f5c883519f8d5e18ba433c7530d6a12d43bf919f10cd12ee25d932f87d210aa996c70b0e894c5e3038231262d4cae3968744a6530c0c1d99280a64f1afc961c60725854bf697e932580b21562991c60b0cf2085c14b5143a2860f5c86453218e6e1ce46a551eb86c247aa98ed31d0b8a170c66d531d99d217346a05319a0ce065479e53038d6e1abc5ec52fd8ab215541f5842aa58305b40f552478aee4c0a8b3d167164632642cd8caaa4533b04017810f04660d4a8f5c35f011946c60d581af1e01468e1af8746804b01d40128216a2eb3c7c0da8fc29f1b3e348b584a922d1459e8b385b10b3e34428b3cb450b2e2d7a8a2c6bf09e61bba873c361027e0d32803c83d1096401a4d5c5b3149123be38f825b075e1adc472c75122cd20d64d585af136520ce38f868b0ec71d443b1447b8c0e4c5a01bcffd006d02f686c8fff062644ba037c041008e13fc24f4037817a011c310870900de00dc43e9145106500de05e872300de00dc30380470c421c241cb847b12e625d434593212546260223dc0bd072e01bc01b8607008e18840228709106a1e144728ab513a60ea47238ead1552184423d48e5875a3ac241ac0370cf20114020806f017a0e5c14b82dd0e461d44023862100860e9c6f68e5906260f6442188e711ca20d43b184770d1627023eac041008a0a6a037c0370cf2181c05e870900de011c3108041008a21f43ea899912b626744d3868b0e3e0eb48c18387053501be05e83970e4600dc33c87170c0e011c31087090faa01bc87383a7075a0e144b989750d1623ba873c3b31d6101be037807d24de19bc33b86790e2e181c00f807f156a0ecc1a983852502071c0c58a6b085a29f42698a210b8e40062098ec6806f02f402386210e1200dc80090e710fa451698f87511332256c4c2868b0e3e1adc1c691eaa1cf40043a880470c420104037801f008a01fc43e83031332256c345871f075a439c4ce86bb116618d437482dd04ca480c14d84bb070e10a43b188e511ce210c1ec835507664902873d00110fa256c1d680470c42266438f868b23060e64488500190fa20ce95189a690471afc27b84d08f77468c1ed447784b646c201bc30d017a1d440238621006e1eec23b883312e627045f3931f104520ce0ed80bd0d161c8c3a88041008a0e5c98f93210ec6238c47288f111ce20cc42183dd05ba0a5c45982592362271223bc0370e1211da3ddc7092546011c3108aa90e124a8c3dd48bf84ea1a023ddc0bd072e1c2401b84770d161c8c3a8898113a6096c17a83a90f7511de181807b00f20064037801d003e01f413283b320020e1411981eb0d76062c374920309fe13dc23b4037817a1d4402386210e1200dc4b9839725462aa41d68823117e2702411c6b7008e188412d82f506d620e441e88d11096208c47d927515364c5c86fc8b321ab086416e82ae917f010c020893d0766491a459c6bb0dd51f561da8784806f02f438490d521be451498f868b0c021c8c3a88043008200dc02280470da20e5c990907d21ce3f6c799876302a203740d388eb11ca234447388b31086185422087d505ba0f641ab864f117e230446d88a30f9a1f14056800500d9451638480bd21aa437c8ba87851302274c1cb83a9228945d61d38709017a435486f83970782451634586010e461d444c089d304b60bd41b5883311e222b4414861b063614cc52450df84ca0ecc98c80430082011483e90df1fb63ccc1d681a71215435605e870925fa43548ba9144a3d7096c8b3c76324524b028a2c3970ea2011c8a2931f22cd45163ea82dd0f0a011c4c089d3075247ac13a9145229545d61328303070a) (q (ReplayFast.packedGroup 6 0x4040c98122a8ef0c9c09654758e6a189a268c85d0fed132e26584d0a09f0144026904ea8e71b0c3c548278f7e209c172547181f6144aa37c0f50a2151b604580870af54ed604393b4a8d704d4009821aa8d30bc412a874ca8cf05ac0f55465810a07aaa31c6650ce6126aa30c6a32711517e42987eaa32b1b548ca545d8116020c28847a5812a1e92a2dc1070255516607b82f1010e07aaa2bc3c10f0d515607892c0a8a74f44095872f0215514621d92e6a89f03ec288808b05e151363438723072e1d8aa25c2fb069548f60a3923d2501512636382310c6d511e1ef86d9114a211aa22c66b0cfe0a52a21c6a128831ccc3b8543f89121244340543d848200f4026814d255d50ee0aa80ff0a8204daa1cc9ff0b9628baa1bc4c101a150d608a809906f20642a19c57f165550c608a871aa85f03fc091542d85f61c6a3e8c1f5042d01ae034806700d6080c40987e90fa250ae090800d015950a6202869b284f1cb43115425821204aa19dc33b0e354ee69dc8122a8471f6c4505421813202e2a0fc1230fc21fb4463541d8f8e202aa0dc091018202bca0cc9c30fad09ee34e868104f6188aa0bc121278a04da97ad2f5015d50561838034a7db4fb43ec5413820a05f409b87f10ff9504604980ad281f05f4a06c7f90f911de68d091df0ef1502e4218841236a46843bc54098e2e0d3aa03c7570dfa22c441c88f70ef11bf637e8703280b492ca01d1b706d55006237858aa3b34cd49f18553028647629ffc251042d4ff60a593f1020a1f643f88136a7f714742aa4f2f9e5e11da9fcc70106d54fde19e847aa7eb041409a53f381b2035c84453f1812a03029f7c0e501b63dba9f6c7f10269212e1c5884aa7d71adc12d88e4a7d3110c76953e783da087a735cec51cd618ac76d53e58a5e048a41fc83f0fed4f8e99a8554a7c31cdc93a925b11894f7e38c8554a7bb096c15851f3889247ca9edc2630d014f660f68202a7af37ac18a8e56a7ab472c20191f2a7a7011c0208498a38b1d7c8e253d182d204c29e7c26507014f363878382a7970c0c9d953c987a24272966d2cd05ad4f1e362822f0c754f163f187eea7871b1434053c18d6e1dfa9dfc11f0631328e26b8ca2a77b0c0c1a653bb8d1a4e129dcc7cf0fcd4ede17a838906d94ed604082f0a7670ec41358384a7631adc5e653af9112159a9d6c72b0e894eae99b837ca7531a841d0876aa74f1ce43bd53a584620d4a435c86b016131361ae9396988b313426b8c44a7470e3446e538f8e5e4e3a616c729185a30329d0c1ff0c294b0e36292c2985b1c94616539f8cc20dca9cec7010efd4e6e1c88476a7331adc94a539785f648329cac7330ed54e4e3958748a7230c14119538f86ba1d229c6c26105314e2e13082d6a7130984340538789aa12629c2c3f70c352ffe10a833497eb2fd426b8bfea7070de438d5381a4f64aaa991c73526454dfe99b8382a6c71b149b1537d812e00d25ebc6b717ad4dee10a8622a6f31f144715377a5ce1f629bac67f05314dce0788498a6e3108c01a536f851a1a029b6c69b08114dae3668680a6d309941be536784ca48629b2c4690b094d8e21384c8a6c30f9c202535f8d861e0a9aed27b0a8d4d6e2078634a6b348fc3b1535781de0b5a9aac3e308514d4e3b192bf06d93fee08f8ffaa6a30fe4429806ca69f1a64398876888071a6c20191caa69b2354479530f8d324c3a9a5c23d25cd4d260b3812ca68f09ac1be534585ea0db29a1c10b025949ce3469272a68313c42fc5323842a0cba987c73123954c363358768a5f313c423284c8a5db1cec47a92cb0a8a15743a652dd8d961e0a969c69f0ed14b3e17a88d6a59b03ac04652b58a3a1612939c3f70c2548a612d8372a44b1b243c144cb8ce6132a8f9c3e30859474e3d187ae8f671d4c3d951ad8ea24c328d4c75d259d467e3ab92cca337181499148f1860e48a2473c50525b904a60b2812891c31d748cd48df808247ca46ec7512359236e07292ec91b31cec95a48d38d6e4892468c0592351233e301919e823b1d7c08e46638352198a23bc75708ed231e02692f8918b180c98742bb80ae0aea406c2551019230601e92d2916b1d6c939436f8eae0dba309c6010c25048601d81208c5b180c3164205807a0812101c03d04050fee01f83fa87f300fc1fc43fd807e0ff2058c039016102b601c80ac815f00e405740b3807202ca09bc04d026d04ee026813a8273013409c4135809a04d2092c03b024902fe02580be8183012c06040c38096030a10ec04f0439087e027821e8437013c10d41278076049a1ffc03f07fd048e01d8122882f014420b441980a2106220ac05108291dee3a9877a8c5f180c31748af91ce22ba3e2c8f10f8922ae47888b490f323c443c47ab918e1eaa427c8c7109d206e463881a9023231c40847cf918e1f3a3edc8c70fb521be463886e90b3231c42c47a991b61ea2426c8db1099206646d88188fe3236c3f847e591b61f92440c8ab110122c646888c4914b2344467482b91ba20aa43ac8dd10e9228e46e88b0907f20fc452489d907e2272429c83f10a5223641f888c90e320fc438485d907e217244dc8a31181209e4518826903b228c40e48139146204a3d3c8e10f4d2056470889a8ff723843fd47a391be1e8a3e3c8df10291c1e46c87068f8b234c383406d8f8e01b23dfc7c500d9) (ReplayFast.packedGroup 6 0x120c75e4a83aa2205ac03c81ea908b18143038c6d18d618f4637464986aa181c3248d9507b6210c42091b5234249d46368c2516ca068c9db460f86aa0e1c303804105160a14a888a8b21ca35443248e2507b6183c4228843108220ac8da91a124ea31b46128b6505ea5462324cd5115060d54303864918de309c5b38d7105ea1c9c93a88f511e620ac8da9519863235ae0cf93b69aa319dc38a86050c0e31ac6118b631ad649d447991b5276e05cc0bb858b1aa1192635485ff0c0e18f4323864918da2a1c6128b6505ea1c9c0ee81df255e2224a8c8199035638748fc8de6aa331d4c2b4856b0e72145c9a6924aa1cb38e476d89bf0206283454841038ea617fc302860716ca2d8c5788b670e6e49d417a87270d0a23dc47a93111056235c3098319020643924dfcb07137e2a460cc95189517181430383ab18da31ac637863d1c720f3c7424a838c0a181c5418a8b0c7a2a42a91c16f011a09541298296a93303d42854e3d84660d3a546c70b1c7929660c4818524b1283633786770e2a181c02a805300b22a342ad84d314b25264506552184a6085a97bc77319ba4bdaa8fce2b1c4a0c4c6ea551d8e1652f2a8dcec71db215047025511aa26519aa5bc66f2a2252dc5b555118cde52dca8855199c4206ac0d78deb1b5a545e084951581324962a88c6770e2a1614a885513810603dc078919aaa23355c2cd8d1caa1b020c0f554998b9a40027d0c0fb0a213e5639887709f0f1b243c54f6d8e6a52624cdc04d13363db23e1c7c30ac93de642c88889ec71a748e5499baa1a1cbc0278f7906823e1ca8680511f2e47a47b191a50e5a3e5419b899b1f41543e1f184089eeb213c444499b9eea0c4c308899aaa1b013c7bc83410e8d542e23784ce8aa3154438d4309861209bc1be550982ca04b25c8c4e509be2e42a83c16923f5541607980fb0931540e39f871aa6e703e49b946e581e2126a371c6e50dc61a02a7fc05500a60762a6ac18b0b1a53fa412d4d5104954062348588a9ab52fc570890b121a0c0c1d994ff29a92096485890d15b220941d9830329fe2b5c2c993a915c153fe0c592ad0709163638c858ca9fb03dc96054fb8a361602a7cc6930f32538a9d4c72b27515106349839f288153d63ed87fea9e70e7c9ca54e38e561da2a70c17329bf160444b88f924a953669ac8776904b209456f94d90f322b82379d4e315ad1bc637986650de1525e34a84ff0dd1236630188d8904b209457183b5292e537456b8719104a2b8c3c5867503160e12a68c6c9250952c63d8944ca92f525c56b94d1297e2b64a4b94e115ad42ae84490ab0796425aa4bd4970ce653caa4bc825250a2b8a568c7950f0d16362c584750b192096354949715b252fc570868729622b44a6f8ad708de53d4412871929e553d639b873915ba2b5421392938ade473e28e8552904b11bca5f8ae10e3a20941c3876311c6468492583a729e6242c48682718a4614940c5838504de09c401a482588de52fc570871d1216243494994f30a46149401a882524964d641cb8acb0416473aa79c18b0b15537ea4b8ad929a752fca68d4d315c14c6e39c931a95a3525c56c94bf15c21a1c56894f329be52fc570871d0a3a2b5492a88f30f621d8ca688397159553cea4b8ad929622b44a7994f9257253d456e54f995a6525c56c94bf15c21a1ca58871d1216243447987b10ec616641c38ad7233a06340c79259238953de22c84b0a9eb181c8e254f3a97e2b842e685cb15aa2b5c28e9365299b2b3c2d78ad2a9632b4c386949729622b62941d283031619fc1c254b1a97e2b842d794cd29622b3aa78c56f23a1525ea4b8ae129df1caca76c3a129d71a843b854e98e560e84a73c69f0ee1539639591c4a9c72b64a70c58f15a5537e56b94dda99a2b4a900c6072401536e57094d98b4a2b4aa6bd23311f6492a8d3c469234d535656b94d38b322b4a45ac6bd078222d2a68c39d05fa4a4c486890b233a0634a67d2590ebe1cbc8e7820b006a148c38d54cd8b32163c56c94cba97e2b82a64c7cd015920961d594c715990b9641282e4a98f062c1bf482593862092a5fc72b297d5316925865d06d5530e08b8526a9831aec37454bf8f3652f63508768a9771aa41d59406a973104c92a85cd11ee219425854b78f1a1e0aa5ac78d28ad52ce98983d8a6f71d6ca164adb87821e2a38ec71d15b61c94569471d8e3a52cc565471da96a2b8434c871d26f552d63908ad2a9671ca456954b1a6ca2b5a936c4f124d952b634386a9295a16cc2d085b517122eb45c9839308d21d8c37a83ab249623cc8da88dd295f05cc2c454a3a94623daa56c5b30b4216d45d68b93295711a40c58588a39f0bf48e7832f02ce04aaa54c2150d3a0a52457c8af1195529e34d91caa94b18f430954a3914a1b62a50c35d242d527e39183910ec552769288776a93705a42bd54978b4a525aa4cc69d26f5525e2d68ad2a3af475c6b854958346506a09ec02f005204f49f153c3885a10a490593c2a927044c088871aa92311943669460a91f21743ef548d8d8e0b4aa45d47f0f5d522607f8124893f19943398498892f127c33584969013039440484e8a8bf10d41f0812328be0fe2a43c165025552161669460843b18ac10e54838d3a188aa40c80503c947fe20484050d3647faa3fc7ed026951f6336867f093551ee0d380b2a8f3)))) (q (q (ReplayFast.packedGroup 6 0x10f406d847f012221ac27544bd897a130c34055cd88a617ac28955cb87120ea423b54438746510a97dc3e7081532a697d8ca8996b1a448764ca9996a32a42d285a9191d4bee97d8cb4a2cf459cae495cb0b6616bc58c55cbab922cec2da8c8eab9316842cc859d1629571e26284c70d010ae615c82c30d01571608083130241570e027843b0c561efcae0c81d043d56fe0428083081256f60198216ab77052c0828e5f026956e6080819f02aa14bc442c123110a1592adbc02d01a156d60b4812aa3cf02148f355b384a6188aad8c14901fe067ca0f55afa78a048aad6c5110a1656ae34a849cab53028415c80d0ab4f079490e8122ab4b0af4119802b01a1568e04a80be86530ca43dd46638cc63bb40cb8ef8ab430a5414d80f30171567e2a08e089cef0f3c1e48e76ab3b481c15d834ca8f70374a3d559b86ba1eeaaccc7e10ff205f2acbc38915f95656097812b064e05a43a55579813e4962aaec7152801183e3078b62a7fb035c9fe551596d62d8c5b2860f27c13a2eaae95149c87014c03882db05e1376eabc8e431d160c546ed559381ae371aac8c6d51c65563e1ae9520ab1b05746f8558b9baa055471a55898292561e07f8134aad71c5c0e281c106a5559eab38ebd087a3b4a3bed56b0efa395aac2c31527b1560e0ac81511bcd560695787e7024555fe06e957d812602b2abdd57b1d160f5473a557b87a60f5c73b53ff8c0a182c9ff546581125192a2dc331069a05760ae945aaaf355e46ee830f1bad55e618883131c8955de957882f06b555d60b280f103d555ce0438211026155c67158e2d07a238a2081c6a10e16040c3b8556f82824962ab6ce9d0bce3a7aab5c243047a38faab4c03f007a3922ab3c44508823adaab2c1ed25e1384e70981a9032e374a709cddd0326384aab1c1672849558630286090815557e06e80e51b4d50ae3f1942aaabb008403880b8aab70c9ca905559809e012c6de5557812e0342aaac3bd05a5554e1de82da9d0b1b547425551a55e201c0f2554f8fe604daaa6ce2f0326385aaa5cde10a823742aa4c4a70a763312aa3c5f10ed15516337867709aa132438a85851c0a37fc253853b19a215fc6f75543837e06ec1a6554182ca04c2a9fc14f0a7e54f609b93050ac954ee084812e8f971f2c0f2410382061e6ca8e5539889e528aa90c6050c165482a9bd1df105154d6260842aaa6718447175531866e5022a97c14b026d213e42787f2aa5b01440268dfeaa57165c5755529817200a409655278a66379aa8fc7150aa926fea8c89bf1c6954662f285e31d9d545e75f85311db9544e71785311c69528e30286090811401e8038e26a59f226c3df50078c5638c2742c2a5104d35ae4888913011930b6485890d0119302631e8ee082071c2c35087690f32040a3a7c7170e9d26fe2f08e3290a7010ca8b484583d6021c0af85ff8e2e181c305834d069e0ef4119452b80f201ec0f541038e161a843b4810307420e8c33b86790f1a14ac0238045008201e403d8297093a07ac16e80470c0a010402283870bfe38bc7128d95090627ac3088e388bff07842ec85e512ae245c4a48911075617fa295c52b02051eee0b381308c93181430387bb168514ae35083a307421c2c3b4878d137e14aa1ffc06d10a60ffa2ffc6a9252a23dc47988a5236a1b6c32b868516120bd41b5452b908a14ac0f085e30bca17fc32486770c0a182476d8ed30e86114c6358409200d192630286071d0a19242c787bb968218f459f46498c0a181c5ad863d16b117fe4a58b430b1e528c5ae452b8ea617fc30286070f761d0c9e88e2b1c723754a898e29079619248eb873724ea23d447991b5181230b42d3852b296e4b3c5864c099686316c6b58c0c8c934f446ea86050c121b547198453081238bc2999519167e3024324828b2a3d5466303863d0c222d04712828b0c91544e142827f0c92547ca5b47bb870e38d42ea95130b2a169ca8c87bb075626d4a518c528f771aa41c3870b0f7654961aa874aaa33181c8eb8c5b181a343c95c83ab256e23cc0b991b5276d544e303870b1c721d2c1aa9513161a475c1d586af0f75544e30286070d521eec1d58b0b0c7a2c223ddc7bb252952de302860715ee2bd431e8af2908b21144ac8b470b1e2d84a51ca59256d401e142849d28e121162d38a8b10893a4622780f5091e144a545c6050c0e348c696863d1a510db647991b506d92a0e1d7900708ed211671c819903562a447108deb00e647ea081c3a107461a84a5b951d0f32211408149bf950626fa422c0411515040e08186050c0e211474889bf1c7231ac16e951316ca2d8c5838b670e6e1abc1d586852946492aa89c70b0c921d2aa83c1ab035e363a748c103108a0a146358e39137f1c2c4df874a9d0b19dc38a85849aa307041a645298a52184a635ce9107ae3a12422c6070e1621143a583ab1aa2183c4df864905160a14a8381ab2a2235c463583d702d23762a88c6050c124392a83c6050c1238943088e2f21cb11442044c6b833206ac1eb8c6a9ae3390c3088e8c98d737648fd8e10937f544c96046498c9236540cc81ab1b26541c6c74649835e068c0da8e0b2a0e3752307cb650c7a2d9a081c38706aa1d0c3078a831516040c42283ab0c91040e71c8edb1b5a26fc0d783ab02052a2e33b86050c0e011c5448a81151e127431e89e71b5a) (q (ReplayFast.packedGroup 6 0x55fe0ca957ea8ef059ca3b568d86ba512a46cc6b111b14fce34894c0a7df036c9f94acd81ce4fba467c737119d231e0a488c6918b1cdc46242bb849a0aea412c82515995a2e3cd92d2ad130594a12499b8096266aa87c4492a1d555e0749556ad0f0f047c3535588924d5225dc44b09751c263348708a443112491056838d9a033c16d568187120b7cb3f567b872e0b7c93b944ca3530ed48dd461f8602187a7cad1a91a321a1468a86871a364d3c7ca878d1a393e568d48d190d0e346ca218c070d0a34547ca83a118aa0bd41c386891922194c32b83ab2cfa0dac39b87392466345c67e88fb258659ea442c155110959fe1d494b32b954e36175938cacef477c1b551a9a352597468e539587464e528d4cb3d23520e641ca8d1b2886301a8d4cb3d0ca6195cb3f8c552d065a1c38082f529ae301c68484692d020eac32b86532d0e1c0492588f3236a0dbc0b98683146628c4b3b8baf0d8246a2b43c3ab0ca61a0c32b836b2cfa20e439b92271a2e11ec98b8219175e0abcb3b82dd1a361e644595683acfe31541d58c910d1a3454b418c0705ea59f439b8d172d0b4cfc35d95ff0c695a0e648868f2d03510c68d567facfe324434794ef1a3559fea77963329563422a6bc3ab02ee535c1b7567d8ca6195ca0256778d6e0eb412d838d0ef2238cb3b86f50e021cdc39c876306d6345c67e868f24664b0c64888fb2cf7332494a85cb1a1259e623492b4acef0e341d686b704b61de447188331a2a492c47991b52b963db460352e184aa4b82194c167065154de202961f08113de61c4953686530ca4af345658a76176cb3b8f790ac959de29d84a7082959d6045808505e159ce026814f25cd56a611e861103da081299ec0ed01a256a499e56718d7e1bb4b37c66b099d59b62b78558a7cb04040aa819f27c959ae2ed84ab09d1056e0ad92e6acd31a5c3765667a35613a2b32c6750cfe134a000c001000605f2b31c0f903d5411e4e19620a07b120ca0d41f383e640f42209046ac2705a4b0c812aac1b199433a8294a92b0f942025041808e03d4247808d004e101a813d63316ae2cec2d28b5e83e707cc81f843b208d123607c92c083e741040f98433208e111c82195ff091a4124a87873d0c45407e24795fe9f4f03bc0684f67814e02943404f0981f2144a6fdc0f52c19187e17f80348ae358cc5ab41f3a082598c78483e300b2011c03384331bf637e4b3295ff08f2121ca87861f208e111c821904503e64d54910854b0e3607d42b8803501fa042c08b8fa7203e06d4b0380930afe503a2b8d047088e410c23c8f0900d2019c2198dfb1bf2023c2b88f6701de028404f8681203e1aec0d18511015e174c2f689c32c26409a2b8cdf91bf6411c2239043086602ec05480a50d021aeca4a829901f614442b88020a92b5174ad982510bda17ac99841f387c610cca87861f2bfe11e4b318f0900b2011c0338dfb1bf2128425f84c123fe3d9c0f99667006a0294a4a901eaccf37ec6fc810b1f4e06d4a0d5665891a1874203566387c610cc202848f2083411c2229040acc303bc285565f8d7e119434a8680aa6f0bd4ae5953706313dd67ba83f8acbb1e4c951565b85fe0c0493c565985be1b62969c72b25a5595e3868748acab182430387150aa6594e225842a85b33a6c3f680c1001a04d2168c2d90cea0b42b28c6ad05613e5634c8f94ac9f19b43b8564d91f64a52b25c6a30929592610681fcac8f4db424d54a58d0a5292453d2a5114e17a2b22c16502565094086858aac6758cc2c785950b262d12b21cb571a1235562d98d5484e31c6413856418d0e527a054c0b504ce02a2b1fd63b167a58f62d78b1aac7716d42d98c90ac731aec31a558781fe561ab1bc1bf0b1158ceb198b692c6b166459e56338b42166c68d55f1887a0f8425395f0a85f0524a175631a55e22242b4562f899647ccaff920b0d8a133ab16c4052bfe0f94264562b8d22188ab14c57f1691589e21495db0859589624081b52c430244b1056238be207aaa86c0872a19588606a80aeac3f1a6c311561d8bae15fc2e7561b83da086ab0cc023003605a4229808cac2f113404655d3812a574ab0ac74102151f2e3e580aeac27200c0f2561188961304214541f8a5e507ab07c47909d1159e2b38122ac1b123c05c560383260792a18d4510fb24fc214ed6030241045e08b943085270a4c336829ca87714dc09b484f89a210621fec53107c250ec42783fcac17106442e87f7026d58260b6886a8acf1fac44685669eeb3dd42b25607833656bab02cf63042d580ea3f87e0ac0303c405c55ff87c6112420255fd891e142aa11c4510af5174606d84ab0bae15fc06094230ba156be04980ae9cbf052c72f8136ab0f0524ad79586abf70244afcc0d501811e163c98784abef113421455f5812e03a405c55f387c257c62a18414abdf0ce438d55ed8d921e22af5c1092b6951460289450abd3006c011808c80430064010808ca42b485409555e7821604aaaf2c437094e13a2a15c9c32855578e24180aeabc3114c07c850a825b04b490ad2150215577e02883e126a1577627c9246abb71b1431b55d9864a4d22a3cc15128f1575e19291f88137026c04e8680abab12ac06055d389520302ae8c2a5017d573e0168404ab0300ecac04af396122bcc1c88b70882f0f84315841690d70104078808c89d7) (ReplayFast.packedGroup 6 0x2fe41d48cbc97f30dbc1b5817305ea54045fc4b9d840e1c84343973f071a1d8cba688eb11761e5439794af074e0ea49c2835d10fa0becb4694a11d82057419981f1042a4a7c5ce9766a70b5cfca5783a9074e081c3ca872f0e421a1c1c687632e9a23ac45d931106ba0beca50815d06663db40ff93852ecd52be10387210d0e5cfc1c6876311c6477c8d6866108ae5d34a57836ea35b5d3410387210d0e5cfc1c6876311c6477c47488eb0f2a1d44bb197312d3632f62d98afb15c62d5417a975d28922dda5ced1ad173a18f465e576797aa0ef4b4682312d3635246bf86a70e760ef4b46823104325a6c6a48d7f0c62104cbaa8cf10bd65c82b98c2070f2a5cfc3908687071a1d8c47191df2e9a1d4447597632e615d962ae9754ae6316bc2d9895712b22b8cb988b24aec70ea412d86ad0e0622c2bb0c6c50c695d7e30f871aaebb1c843a8975b8a2e5c02381c65f0e060daa8b8c6d522e14fee2b793faaeb304cc10c8352aeaf0574a5057558e5e5d4e1ae874a87f718441fd57518e1a1d2aba7c44525cd5d3610387952e9716642d98b60ae9316bc10349a7823e269aba3c26b2e8b062c92b51cb87e2472aba1c44509d15d060b99256adb313c4b6c47a589d21e94434573f840e1e542d785990b662d8458894ab16495cf635c88b0ae7705cc9db573980ae016431d57378cfe0a5a40dc21b10361fcab9ac08b04655cce590967916a15cbe2cc85b316b95cae8f984c8ae3f07c41a7571d83e208cab6ec18b25115ad62d785b315f93a9675281e48f97024c06e81950f95487690e81e4a5130c0c94456ab878251ca956c7cd2afd081e3cf87950f365cacb6e96b51ad259e46a7851708d21d745be92ad2e3a1d5cb978c390e520bd408f97332e3e081c41b97011b12181c3639460840f1e6cb838ac9158a4edc1d3929f060a08aca8096ab21ce0d2c1a982070e8606ec28085f4ae670bd4b3c8d4f07162b2456287572b9620dc4159701253e0c6c6c48263060a07fcb52572fae3a1e6c5be972f2e3e1e6c5648ac52e635abc94f572f87162b2456283a904b60b7c356929f2d3e540410c8173055e3f3cb8b56b58f2a1e6cb5a572d8d561b62b80c6032e015cae3cd8d8aae53042c0975727860a5aaab92c46f0b115b763cd96dcae4709b41348034ae4311bc94b48af8e4a1a244579272ae3f1e6c5f0571d8f3631fab8dc1772e2d5c661de93a4ae2f0ea412d836ea553051c0e840c583aa074c06292a8adbb1e54b6e57158a3a1c6ab89c3bd2d8d5c46330836eae1f1b342378680ae1b02640c8570b8812125ab84c3bd06a15c1e0b99500a14f0f441eb90a6997b08c465e5705822e0642b81c3a922015c0639d88d6adff489c15782190c6d1eb640987aca53f54049b28189030a4a7ab4fc2ff2d3d5bf63618636a96752cc9db56fb88a21012b4fc2632d3d5be6335867f05355b8e23296e2adef01140208292adeb1b2c1df878a89f713ec20456f38d121a1465c56f189e25bbe232849a97ff1cd45ff51f58d2a47d2b76c39d235d5bae1d996e6a55b1e5495656e984ca0bf41ce8382adcf0e749b356e588c2160294dc6ab25355b8e27884ceadc3161c2c487190cfe0e0a8e1c73523854a261da928907095b7e1329256adbb2df4b6dc5b1198543de04d80b8a12b449c87b83d5212922be45786d8adb3119494b52ad8f362df45648ac52db25adc9569256adb3166c0c58d68ada319943398494ac9f593c1c156cfad9e06acb6856d78d5a1b621c0c26b076e0e028e1c69b2396470c31156d5841e00d28d7c3b1235d01b6036887109d15b4e311862508920f8c34d8404ada35b3c0cf9058a2eb45d40d581af1df55b3e7d681991f795b3602c842500694af610c92bcad9719cc2c556c9810a4bf2b63c231291947b68f68584ad8b029c04c849aad87015402981d6ad830fb4293529d83164a7433f8588ad7f00cc93856bd84560b42938d27104655aee24b849b008e4992b5cc7550a3223528e1c20f23855ade6b496b58b362df2b59c8bb0c614a5e3669296ad631a5c37750d58d761bb486a847aad5f0bec10596aaad5b031c26556ab84d208ac0fe53539066238c8ef91a10e3e1a2c9a9836f0e02197492556598d5a5962b54c5870b121494b53c47500695a9611781fcad47148c2398584ad4311a4927569f841607f29b1c147084e4d8c2ad93c70a4249e28f6c7150d01140628091ecad3b1b0413082eb0d2e0b4c19b8294acef238c32e9676ad3715bcb4cc51d23a146ee13291baa1bf437c23d569784c21a5c34052b385be4acab4ac6b30c7a5962454c69708de22a2b49c6b705be212494a56918d5a1adc69655a18056098cad05359a6b2492a771c5051dc55a3ea4f92bf2735535e1c594d6a6ff1d7c9bf53ab8ebe4eaa7bac43f1ee9569e0a895a68acf05542b355df886a577aae1c23d2b85390e03a8e4284f7181413d53378ebe4cda99dc059267559fe1c4967eacd7110cb35503d81aa40f2b2cc6872cb1397e0828e5e8ba302542e843fd88720ff2b01c0952ba152e60a59602827b01ec09e53d58d6a52e237ec69b27a9196632c86fca337199c8cd5041889e4102ae2c1532b89574e06d95d2abab036caea44178882105ab1dc5ad2c75561611b95849d17010474555a581da5692a0dc0d52835087611e821c815311ac05455e18bda57829ecc23727b1))) (q (ReplayFast.packedGroup 6 0xf7411e80db094a191c9f8815726ed4dc6362822f099e13240669370b013051cc0458698e1a4742c33c40f043218c2c32d7b5236e5c5ac2bc6b50b961dda967c3bb0f0d2ea635586ad175131ee47588a52cb1193e967864e98db132462cc44d0859310e16f929a961731645858c6d18f6615cb458c42b0c711bcc17585f8b861ce49525693875a5a4a585cc590b4e2c2a63dd85f18f56186067929723c613d4216585f98b216cc585585d8f321da2c2dc2692e1d5f6616f83dca503051c36680cf077a476c0eb97d9250208ac112985b27c649fc2aa80a508361c6416b880d0699616e0b6808d089a616622984caa5030ef491e92812d0610841369414afb3033c36680f901ee5f62c2bc5b11615615620d84cab0a700ac0178190aacb08dcab2546b8fe22064a355851812202fac27c451008e014c07692e0b09b1d042a6871ab097447c7f68531222161260b291faa77f0f3c89b528da51a20ca78dcf1b036a3efa953c395277d13ce27986bf254d4dae135936a87eb0fd4abf5847914a20e2c1ec6953079601e07f95808e671d6439943fb88820fea8fbc75d23ed5c3e3ae970ea3eb1d748fa566b81b659aab01c0d92c0504f6039813ca7a71ce4c03406f80de4f4a9ddc725277518c639b8630aefb1a54bbe4b9d8cf22e72939c72524e55bce34396f2ad4b0c14b5258458bde53f2a45c04f29151ece39b87b2a3632f045ec8413174d3c9e8d88fc9036a3c9ac21c6730f0561062258428b07f114c28557f588d21a7cbfa583d89fe1bbac1dc4f3099160e6c1c85b10b5e2be2c1ccae70b662fda5f8cbf10b2e16c45774bf197e2166c5735837b06e16cc2d78b16b06f2d4c2d88ca4b06b169c81358339a72166c5a946998d325daac18c0810a1560be06791e2b05b1aac26f86d6b0571a9c36b5829812a504aa0bc0ff282d609e12d836aa5371a2494d582587160e345be582385d659a2c10c38b07122baac0fc38b07122bbac0ec38b07122be2c0dc3e3080d4e7e8da8891273d433634b90ccb033137c36d581789ca1a2436d58158d521b5ac09c75d0c0e1b1c8fb581189be32faa7bc4d729ed54f60a7953c89c3138425851cba39612129cfd39f0b01603e300868d301b1d5c35b825b11615fc6bf88836b017168c2d38b2097db13945f653898eb24e229cac6a1272920ee366938a8cb748cc47d883b112e146c2e4877f0cb61602c04c4270ab54c362c385890e1a4c32c03c6b50b9a1dfac00c6b73001601633586730dd5600e3638636b0031ad45d357ff89fe1bc2bfec4ff0bf15fee2d985af16415fe638c81fcadab1a6c93280350802125293dd27b0ef51cd639a96d4afef59f49ac53898d9a4e22bfad6b30ed15fce08f838f06315fc64158316a7a71a5402380412efa4f4abf7c66528c61274227851087df10841f757ed823e4022673c6a90d6a339abf5c46929ce5ace3868584a6b711649ad84b090ff5acc43f57e984b6230aa54c261295102ce4e180b2a9e70e7c90c866d29e55f9e0b98180afcb143c98d57e38d524c6abf0cf6703215f7e04c9600afbb0bd418d4347868e156aa02c3af0d6e096ca0257db8a3a4712becd2970cfe0b5a461c6b908b2230ab9ec4612e795f5e33a8298afab135425a57d388020fbab53d6a32d4e1612a62d1a123be5312318c6af0c615f468d7830904654de617a9379293d5f3e34288b0ab4b0934ad257c5af8a2fcaa0ac30528295f363c5867325695f26bd797c9160d5f2e1d591b2af930e345b457c78cfe11cc23a87d500695f1661384d917f95f0e0c58180af8320fc2e757bfac7e2da2bdecb1b07ee2d8ab6ad76b2da90c86190871aaf7701140218334af731ad422c94068e671ccca1657b78d961e2abdac3ad2f455ece399876ca3b70ef48ed57b1877a2f3ab4ec3bd2d395ebe1cc838b18e15eb60789466af075e0c5f25781af0230a41ca8b68af57062c9d957a98d7e13cc37647078ea61c1ab91c757236a5c8abd3c59b18cd5e962cd8d52af471adc92555ada56e56b42c557a18b3634c2bcfc5b31af55e76354868726b15e6ebc1979987322c1abcbc75d0d8247da46bc1d7019e4bf232fc8370cbd1c1e32c870711ae48cc32fc8f52989196632f8658af175e2c63983ad17195e560eb81d3013e0342bc9c38918515e468a885311ffd5a5e36096969aab58cc6aa9026af1f1c342ad578daaae0742bc5c3ab07522f42bc4c18f031a4962bc3c75b0d9647dabc1c3892f05467e0bb919eaf0b11dc5e7578387162bc2946d28d07b55e061cc839715e15dfe1328384ae471c0c46a55ad8a461494b918680a7a701fc023804100f256b49e9577d89e65dee2328498aef30e848dd429d81fe052414e43c387863e1a194c32f06520cd2b82cf672e095dde0d98f0caeeb0f0492057738b462c621dcc3b9268d5dc63618634a7131a840819388adaf0b7cb6b576f88a21032bb6c2df0d5a1b6abb5c047008a189ab6ad6d50c455da61e09767828e075a103c79f040d5d8e234849aae9b0994ba257498b5e16cc592573f8c061ac423088b0828b05142908118ae630ef496d54af84160a5a5cec3030766495c0c38ec103064962103c207173a1e542d98b7a89f7126c27d849ca70b477c38151ad8cee1c6a65ec3b329a92fe62239630973b081c3ca87210d0e5cfc1c6876311d2238c8ef974d235a19845ce97492d36) (q (ReplayFast.packedGroup 6 0x3f340d78f0495c306ac5704d2588a64b92318d2b924b618c25d8d88d2c66409c2d38d1095c306d47954ab78b1e2daa1bdd6b71a5d09be46b932907664a641aa83031d824a0c0a394a106f6099492b8187156e09bc570856f20fa1e7c9f1822b0b3216ccb978ad731d22bba570cab704de0ecc18192832ef216cc813426f87664ca418192832532235c8738b9d06f65de43af826524ae2adc0c3826f1d822b84c1a8d2495c3051ca50812d049e15bc83e879f2cda4f8c39f840f045608bc0f896d32a1e35545708b7516f22ec45b84d55a2ce166c2808c1f1aca2f1c24b811f05be0eb41428fde9a4b0ecc18192832ef2355455bc30307664a0c0a394a111ae0dec13783872ef2099492b932925323b040c38ab7315e4ca41d9929906064a0c76088d7028e52841bd826f070e5de41329257030e623c55bc3550432051c2b7907d0f3e4f8cb36873f045608bc0f8840f2da6349455b8b4315a663a45754d259a562ed46938d2117630eb431e93e0956f2adc31888b70b421ec44198d0a956f34945d898e91815271e1d682df221909be46b830307663b0494c814706fe48c49d5826f0e1a1d042ab437b87665de499b8fdb07660c0c941837b20fa2ada1bdd3371fb634bc18183b3250635a410389c684df060c0c388d726520ecc94c824f06f609bcb6697d0a66f1d8446b8b9d07664a640a3830321ce4ca41278ec12506511c2b9874123d64cdc8e292570a3e152c0c39335045607c4a9b966f316e075caab80ef31dd62de43580f931dd59be06396ad01f2075aa23cfdb11ae0ecc94c81470606439c994824f1d8215542ac870d266e4eac92b8387030e4cd4115822f03e2511c20d91eb018e075c43580f9101a0a5ca68c6652cdd511e2aa870d0ab20d5497e80850e8a5b4cbca81db28ce081c3cf8d23199e2edc6948d2d0d161aac16f863d288d3f6e1d992990606439c0a394d12dea51cc3c387950e8662dc97e48d79fb6051c1d98303317a4e9403f929931e21d0c46b58f187664a64a77830300f20104023928328ce17c4c77c49722cd3f6ec5e94ef028e0ecc181826b00f24ca494c92831fb663b6a33907d8ade474438687449fb7010402291670d460a5c15e81d69e67010c02080451fb63ccc0d3907cb1d729f42cc8ac4b1d30eb4b3d58bd87665de41819283028e4a64994824f003a08cc13298bd0d46459ac5ec0790082011414b82f1264e00dc3cf98bcafab1a74a13518d8bca178c8c6507fafaa41fa8c4d4150e35461e27884ca9f373e6c25791869f3f46448c484a91f3d639e364846509a5639603b80730af5638e22c93d4b05f4a5cc66982eafab431c31590b6ad535a8c8f096a887370e6cc3f52db8d2e0bac96d86ef01765f52c70d8e10b8617246a958e19a7e16fc69b58df80aa01642ad58dd8d4649b2c6dc3050e35026e05c86970135636624084ab2835635e0a79412b1ab0f541e7914cac2f0164b0b58d3a79609ac3638231274a071c16d42b38dfe1602156c2b30cba0ab2472c6b711c9196e39c865aa79b1a841d08265279a1dc2c68c3770699633e1a581c9069d4e7e10c88bb0f691dfe0d38f4286e7172428d865b273e0dcc479865d0efd5b9628d96e4919f49d492d88ceb19b112c216478f8f1e4b723dac73b0f69632e05d84b8aebf1cbc3ae867708ea5d7a8d6c75d235a162ac64c5170e721c1ac63c7370efd1cd629185250cd61cd2b88c3ab0b921ce428d838b02ee160432d9710af9f1804be758c581da0bc29c2c7570ec623ac471938530f9500eae598472dad239647298c50df6500ac62d24b0dea2392c33d82f30ce5a0ac3fc6870ec55fc644b88f9113248ccc3f539b85ea4e6c1c887232fe1630e11896828f6b1ac43da58c1a34249325ffc39d2dd20bf45ff956326455c5604c8034a4531adc1d6877e907b1d74b8a47058e0a1bfc1d7883d245122e631888b9097162fe38286ff0df20e34bfbc3ab2cef59f4bfb96770ec562f603c852b2f2962ee0e9809f03ad6096c128b11073231fac5cc72f008a010c1994ce599ba3392194c72f06511cd623a8734b16f02140f59794b16b05cc1b7514f9ff214cc8a747a98fca1ea402f8120b167163c6b2583b88ca60eaab2c04f2ac95b2eb65878a8f2f1e5c96e58b18e0a1602c57d6331a214a361cc81e1251962b62d08d0eb15716845d658a9967616b468458a78b42344a359c6b30c594e3634b938cafd31d5cbf441ef847e07bc10158a58d2a13fcc35c46909290ac6356986b00960ac2c51d3651acd6286888861121a1627e2d08b46b13b170459b589b845e5a7ac4cc44b0bf5625e1c39358b12b0e341d59358b12716642d98b48b1232ac49408bd8b11f58cc684988d8b5a409ac45cc5d0b62311ab5ad6b5160162262d385a31645621e35a86b7170d62161cc8b14b10751245e05881875a4e62c3fc3ab27f148fe91f9294a7f34a543bd865d27f15d66bac8548b0fb096cb9e587b8f2e4a8ac3cc0e52aa161de2e5928ea73b13dcb9048b18ea61ad422c88b1107223dc9ce836ab0eb2044417487f8266086443f8548a6a70eac9a95873adb2459a40fc6a925290ac612d838d05be20cc40f82b0b0e318f446c586f8c7a45fac36d67501f61432c15c63d305561ae16f86ad0ea21a14300838d0752096c41988eb11c623b491388a51162477c3dc923927ba5db4b6b971707b2) (ReplayFast.packedGroup 6 0x355c27f86ec8c5f0decba5989e8a070f7c18c8cc10a061c2c38b832f23d2376c57d8c3907323a8a281c3df01921c5c142862f06960ecc38b80c907be140cc5c83a48a570324303860b0a5626a42958cc10e2e63ca295c0c9306a1f0c38b882d069a057c29581eb010a020c380482d869254342ff47c38cde199c37585f10dd91c063a7983506924b321efc3df008a1d3c064866f0cce1c2c3a386ed0f3e4ffc13f8a8a87bf115441683de88ab1c2c3a543df81920c6471c870b0e8e1b9c6354319819219dc38a86070e1611541ef87470f3e1f0c5468ac70e02161418c482d808a114c3a7871701f205b4046824b2d991c06064870b0e961d1c3cf86e70e0201143a7864117aa0c34545832b051612347158e291baa36540a980df06b620b40da942a97ab114c38b8605066e0d2c1a78aab0386401a380c70b01921d1c373860517aa0cdc38b834f0696076c022874f2ae20a2cc51870097ab1c2c3a5845301921d1c3cf82110bfe051c0b1857a958f2b1c1ef870b0e9603243a38a8d0f3e1232563c0c90e160f7c3a38a8d0dce1f0c3a595111ae230241eb8e410c2239ea54cc48f080d2a363e180c90e160f7c3a5874f0cde199c3768cc102c62a345558ac72a222a62563c04504a236c254cc66f0cce032437686d10c0e182c54c89a9849a26a254ccd712ace330438b834b03862a62555c6070c12153c2164a8d87be1c2c3a5866f0cce03243768cc10f861b44303860b00fe022c2198451089a2a3415d81c315562a646b84aab8c0e182c15d8cc10e9e1c5c38593ff04fe0a041988107039a633c9994a99849255a460481571532013c5558e4f1c960394315864e955718440f68eb71d6a0394ae14a999c7e18447314a8d8cde199c06486ed0e2e181c305834b13530bac11948ed8b4a16a464d47c381921c2c1ef88ed0e8d140e3a7871705d60bb4142926f0f860d2a1efc66707be563c33c850300820a5a281caab0cce032433783df0dd61e7c4d486ed06aa115454c91eb0a062a3254cc667019219bc375879f0e2e3b0454c83a7251a2562555c667019219bc1ef86eb0f3e1bb422a84fd151b58ecba48b469353199c064866f07be1bac476c4550c0a1e7c6b785a51a450f7e16e835508aa0324333835d11da0f7c01b879f152e169452448ed8e2e18144d48aab1d820e5c1d3927710650f7e1ae80c905ba0d5430282eb07be30c45ea967f15190f7e064845506ba18fc3cf87430dce0d54345871f173a032417582dd07be30ac639967f17a10f7e16e88ed17d60e5c1ef48ed85ba0e341efc76311da1ee41ef83a52ad92a365ce8c788c7f19bc33386e9151a03ec8f54455819219bc333870b15922b1422a86e90dd6468c3a38a8d01f64c0222ac0c90c0a360c3038d890c8218fc5628ac90cde199c3cf8d7b08aa30e41ae9755151633c43768cf5091a2b1c0f08b7c958f30e438b870b06662b1c5618e291c5637540a9835b105e4abc06f828b1b2933d633786670dda35ec3028d83065612345be951103c23022678c0c915922b14385879f08aa30e4545975506ba1c5c13f83331982041cada4cc18e2e181c305834d05765022604d5331c492a2ebaa835d0e161c5c303860b06620cbc545825105020bacabd8233020e63ba545c66f0cce1bb4246957088ab19e4333830d08aa2a2c1aa9521052a2b1406482dd173a31fcb3f82eb17c12a2e186870b0e962a2c9ff93d11bb52a2e5628ac9019219bc33c87170cce1bb4229957102da63c407c808d25ca2e745f08c7f07520e2474a92072cdd1f0e33c87170cce0a5c31782eb05da0d3cbe88701828263a2317c6790cce0a5c17582ed24dd11561868ac5173a0e9218ccd750b26358a100c6a70d5633d2064d32906c2563c1ae835f1812174c1aa8cc10e16032467887450f36081c342866f0cf2199c3038a8b1a5e29245268c11149634a45238e571db60e5c38f944d0d4e080447588e9262222ec452882b0c265a5436b86d907e210fc5db84d505ba0b8c14b83190c5e18b410c840f05aa1154074808c86331c0439d831902aa1f0a678c74331ee3b82064c35f0cde19dc38b87110c0a181c3858aa9155635fc69182071dc24cb42bb856f248e4cec6a48ecb0c56104c7388cf124de13e406484cc9813302408187a0b1f337642988e7a98133304302860731f235bc6048d74b1f34ca4770932d0c0a63dc0818d830b4a2a2ac7bd58f1cb21844a888ebeb1eb081c69758f383860d2ac78c7171aa307146a858b78daa3a1a994c66f0cee1c5438b87110c0e1c2c08187470e9662dc3d085770bd64cec2c284c931e24ca476f58f1840e63c2457c63d115d63c66838ccf0b8e344ac77c34b314663a60e69332b16f1c2cc57c7470e9615bc3d058a38e2e633abe8c7170c0e182c11998ceaaf719e438b86670c0e182cbe85571aaf655c2c47c7150bde154ac46d26f0cde19e41de85ff03820b5ac1ac7172d99564671c95911c513a4e7548e9307a638eabe8d59d28115b361a5966f83860d3aabcc5ef2581330638a81031b162dec2da85a131463302a23c6770c0a199c304844f2757126c20543f59c5e368c70b80dd02a20fd299bc10f2af14b363378679259a49ba994c20715154b963378679044a0b5296dc4530a214a6636092da934f269c4ab52838ade4eb27edcc3916fa047c6974d558cda19d43754ae195c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1041428053266e376c75d8dfd27d2505a035c23f1d1a054c01d86070c160f4c1e683d71d2e3ab473d827f050a0aec7248da31cc60c4c0f6806b2ac90fd61248ebc847f4ccc2818e7b047e38bc0d5815107ea47c43f183cf07aa3ab474b83771afe0a2c0818e49074a0c344608013024135fe2818e7b047e38bc07181ab26661f8c4e186790cce368c056800d200e0a5a61cc0f501de35fc6d1423f847e03e461c4503847e03ec28181ab1c5e30e60b581eb0c7f17c475f4503847e3af408d87170e16140c6d18281050a392474b8335062a199c142870b0ee252dc489863e8a074ccc4e18c390a0635fe6e080910159140e61c850307ea4ccc0de8e2f02a250aa61ccc3907e9140e1fa85031873037406a8e2f037a3702281d333138602b400685030e863afa281c30d2a42392475e824326023ae461c81550a5e56021fac5032666270c70b83f51b46066c08087e31afe0482281d3331386385c1fa8da30336209c2818e7a9aff018cabe482781be55f2281c5031c5e0c34a90823f01f2385c1fa8da303364ccc4e186790cce0954abe80d51b82014c081863f05e24f2c7af463f8dce18fa281ce1707ea368c99989c32afd0fd670b810126024ccc3f185031c5e55340a88121061a548472488272ad20fd2413c23f0c0e182421980671d7a4a3421d95331d6a1fcc21587db094213049f88dc08a0708fc07a93330fc6519c2f693e51d710fd670b810126661f8c717954d02a2048418695211c920c5474b83f5050a39ea1fac03b1c5e054407192e7100a553475d81e50bba3afc3a18eb8847f4ccc8f8811b00761c5438b860b0c1208fc731804f27ae51ec73d82390a0638bc0a883cf1d5a209c1528dc100a6544c1fa8041012e35fc01a43f5aa26140c11f8e6328f639ec11c804f2ace00ec1fa5513a8f639ec11f8e630076013c99991f127ae08e42818e2f02a20f3c7568827054a072c6e048279d6e544cab388268a07140c0b586770e2a199c0f584950b0a52fc8b35377833e06d470b94211b45140e11f8e6326ee4ccc8f893d713861c5c07880eb1b46370404880ad0336140c70b5377847e398ca3d8e7b04724ccc8f893d7009e559c01d81bf1c2e070c0e28dfd1b8205249bb9602a8f751ec6e0956d1b46024499991f1047e398c9eb89c3036a02b2ab6c2850502392411f8e63266647c4ac28e96a8f74ccc8f8823f1cc64f5c3f180532af63924ab68e2f02a251ec020809724b203f41428e97062a06a4090547ba66655b471789c31b460f7ca3d557b80a64ccc4e180452a420a04191830d1b463a5c0d9942b2afa052470b93371bf955b611f956aa7af3adc07380e11cf6368c14282811d2e5614724423faace3adc127926f047e039c06d8e7b057a370211fc23f068237f40a4930100764abc3f99588847f093c937829f27ae1fcc3ed823f1cf60af46e098511b460a04724956984863af211fc33d1d5a181411f8e49066e0c8c1e38e96a6671fbc9eb9332aa6737f4303860908663af421d8eb5085a545e29b88c69d2b10cc38b87110c0e1c2c75c84392a3e3a52a89c6d51d794cce731881726660cfc75e823d2a26086c0f6958f1c91544e756866f0f160eb4064540981ca0792999c7ef26654fa629b86070c1214fc2a18eb918b23ad29ebc341266756246fe5329809e08f43de5301809e013473183411bf94bae10c835530694b961ad987504054b3675e928d886630e421d927795563ad2198c7170e1609fc19893fea40f17bc75f5041838a3ab2803d55b2a42377c18681a702a20482765c0910c0e1824aea95f91d6e128425796531d693a5699d8eb49ce30f5c7174849909249d2729c0d701c636fa720c05300ae0b6a71fc70b0e8d26ae4d580570cde19e41db92eb1355375e9bb95a293571c5c4d54db18086182c304809f021200d26bfc1cd023135c66fa8e090c5637fa6b7cd6f0c7a35e267accf51d8531e663c8e309a93352422384451d9d35269f48eda99eb3b4c3158e6899e305ac90f4c799c4e18ac71c4a8b95163b8261cc441088e3ae2618cc31168e2df42d28b6a986330c4bcf8d1c986316b45f5c5a71a5d2f5695b8ca8958f184472985311bad2a366d18da90a62363a545ce710c563b2a4d5c62f276526a6a898dd491db0c943dd48459dc23afc3088e58905b302471c462f8306061c92c4319b1f23a02064c0c906321e64a8e44fda8ce21121efcda309023ada18cc8ed07be0d7461c836106be563c3178319019219bc302866709fa37ac9eb8ea3050a1bb437590410e863af44168eda89fb23b41ef835d18720d841af8ac90c5e0c64064866f0cce214c4d495d9050a00a437684fd01ea57a227ec08509fa02e24d4c6790e2e3a8c1c1838918fd23b61ef959b11da18bc1ef80c90c0a0d7c1b0904113560a144d449ab8cde199c37648ed8c5e01041ef8319019219bc3338deb1d7a26a414286eb0dda1d0c3cf80f51db614c45268d1d23d613f447649a987be0c64751839707320d7457d482d8a6234ba3e1d5171bd918be31783df06ba199c33c958f1ebd18fe33380370c7d18be5ce852b958a26ac4ab450383760d4a1efc6790cce0f7c28182970a56140c1ef95710c5e01043a787170c161824385885301320ccc01a83a5021e6342317c5030c5e0322380c2071a2518be33786770e2a199c2c5862f1ad22d842da85ad195a) (ReplayFast.packedGroup 6 0x1c5c38591ad0cee19bc05d84cd1c3a386429d8cd10b363312745d6672ba538be70f8e2f033e37a2717ce1f034a3a847638a991da210dc06d8e172a223b642f08e850fbe21c427484791c5d3a1606d93f09c5f03c438580b9005257643a54e179532181c250922107bd2a663028609089e2a626fec0bb004a19bc33b86071bfa02646fd84cf24420f7c6fe8cdf0e2a181c012866f0cee02ec04c8dfb099e48842ad81031c2e181c01292212a22368a70bc66f0cee02ec26787150b0a33442d08cda9c070ebc0644dfd804a377ea2394a29b8317b42464db1a4364bda1efc3df1da212a47634da3aa36368c29d853f1bfd368e76285431c05337e02a810f104d321e6ea81b51b290fd6643859f19bd0f7e25584af1d8508fe30480250c0a102a055d4190159009611f80ab1c2e0094af58dde815708fc05583f51b4638bc0cc83df1b823aec2bf87150cee05cc2c5866f1d6e133c2558b2a9b4708fc90380aa8a0753d40be43df9d760f7c33386771b46125402980251bbe36c470b81a30a050f7e02980251bbe36c470b857f0cce19dc6d184950e2a162cafa83df1631368e11f80ab07eb17ac75f423f9d7200946ef815d1bfa368c11f83f501fa3a54742423f8a6e150411f4e85829e02ac2e98e71826e1d3e3fb888d0ad10fd638a80251bbe05746d18dfd1d7219dca438e2f2a3e01ac75a854107ea385c2c58199169215fc75d43f59d7200946ef815d1bfa368c095951f00d63ad42a081671d1a0fd4a438e2f1d2a053c02680ab0ba61f3c3a78dc1125a035cb184da39d7200946ef815d1bfa053c05585d30cee199c75b84951ce238bc0728e8502121f3c3a78e8b1b8207946d183df208e200a742c7151ce202ac2fe86670cee12542c58e7b8f36459a738c6670cee12540128ddf2c8a040c8b34e6380a64df2724c4530af50d6e11d835a8e9f00946ef81b1035e3a5c6d195d70e9e214a6bfc10724b130e618691e88c7f16ac2d68caa815719dc38a86671d7616140558e170afe18fc6d1849d03462d5c58c85d50bb20f7c75c848d1c5d18fe75d80ab1c2e15fc33b87150b0a00946ef80430cce181c30586090c7e014c04b95f5006a040c24a81071bfa4fa461c855b089654d261ccd31169216b469c463f804a377c0ae80ab004a377caba81d0815719dc38a85851d7600946ef866f02121f3c0558da310a6026402a805931be06446fe84d3250a4fa466e8a54815700946ef87cf015618fc33b8667093a370475d866f1d6e133c1ef85d70956321a31fc0251bbe1f3c6e080d51d7618fc07c8e2f035e3b2c3eb89c3187118fe0128ddf0c7e05a422986770cce02ac24e87cf1b8203540488ebb0cde142c25084d3155637f40608e9b100223040f58e2e918317640d7814b03c918fe75d80251bbe1c5475c863f0baa5a240ae8e2f0aaa06bc5a5482f82ca598a3e7c0531b6118fe29b853b047f3ad4035c6070c126332012c23f1d1a1f3c73d8e71118220bc6d180f100d6009433b86670c7e12549bb48c1905e368c07884fc905f08fc03580250336385c0d38e2f0e2e550a3e7c06b004a1f3c0da8da28f9f08fc746804101e620bc9758e6300ae09343e78cc11afe057c75b808d0c7e5192417c06b004a38bc0d482851d2d1f3e3e7823f1d1a046c1988e49062601ac0a9803b19824b34abb47cf809e012c460406b847e3a3408d8245048239ec1988e48804b009475b823f1d1a054c0358dfd01fe20bc6d18e8502421f3c0738cc11cf53a1611f8e8d06260c44724828b1d2d20be0358dfd01fe009475b823f1d1a054c30280e10f9e048418683132a6239223e7c0ff009a3adc11f8e8d02a600ec30386090fc21f9c3f692af086610dc75a943b085901ae11f8e8d02a61f3c417806b1c920c4c1ad48278c161824020971480d7009475b8d7f007601ac11f8e8d02a6209c6e0804b0f7a270c3e787e700aa182c30480451d0a0c3409080fd001a040401a8e17013202b46d14e85847e046c1988e7b00963a340a9803b0c0a0cdc7318e851d79209e0128eb71afe1f3c3f3806b00aa08fc7468153007618147568e7b1ebe392402293371c2e0404090830d06220cdc74b8e631d7a0a2c9948da31386209a7afc7cf0fce009475b8d7f00d608fc746815300760c4c090800700264bc2756c23f1d1a046c1988e492b8a071c70b4d7f81b603946e081c11c5d1f3e0128eb710221f3c07380db27ae39ec460cdc11cc61fa612682bd24dd1f3e0128eb700d608fc746815300761c2c95780511d6a1f3c226874a8f9f00ec0128eb700d608fc7468153255e012c6e080511d6a00143e7886f0c0e18242158aab09423ae475d85db09d211e40568503abea368a035c433088610dc93b8eb8804b08fc7468153023600ec38b870b07ea01ac70b8101004a0c34199812106621f9c73d85031b82012c06c92af07ae38bc75f80f90be207ac0b6815f1d29140e11f811b0e2e1c2c0128333066239ec74683d707964104717402580d6385c080823f1d1a054c01281210fd220c41fa835a804b01ac70b823f1d1a0fd40a9811b00761c5438b87110c0a181c30586090e160c4c1888e491d2e01141988217004a0cdc1458e7b01163af47318da301be013cabe87cd25ce51449468eb52a6a4ce2035c06b1c5e03e431f84fc80d708fc7468153023601ac07180dd01ae39ec6d18dc10662)) (q (ReplayFast.packedGroup 6 0x2c9a2abc7152a32076c66f85570206368c302860716721efc5a78b4d169618f42fe879f2e652a460128c39294601dc302950f153208fc0238a911aa206640d58dd29aa33544ac187151a925464302860719be155ca9681031afe33fc2d98d471a96299432096309aff35440d5954a9aa306ac6f34cff8c0a181c3858d0119fe33f431e87450f3e340a61ccc392eaa04c2642c0551afd30e6642802490e3038c06e8d9a8fbf01440278e648acb1204b1044ed81ca564a192cedb2b3e3b2211fc02510e213b411f80eb0e2e0c942f794671aa10c9619280eb0cee1c543038585038a07040de855523e61f7ca3385d30be23524333870b0ee215946d187150aaa1efc61c8e9f1db20694b144c3989de551470045659b461c542aa8e1d1c3237bc70f8e1b0f7e053ca9e80150ac91f7e38b834c8dcb1fa4ab543258cf21c5c0758c85038a06f41c281eb0bde014c023870b0e961e6c1d28363064a02343ef9446847f009411f887109da30e43728c8503d655846d9866f0c0a17c42f78dc71b92372cb71852f2a1e370cc47954898733734a888dc9088e54446e481650cee1c5430294a32a1e04ac0ae9645089e370c07e8db50aae371c2a085e1020654f43dfd89330651b963028609010a1b92277c1052a7913b611f80251b7254e471c8de11c4a090c01e8e33088a13b4a888e350f7e38a4ac88e2f01ce13bc40796731be20d047138c3927b113be073886d2a2238d42f084ef08f21204afa8d948f7f13b47198053008e182c30487bf01c2365404b8035020e330427680530c12182c0238e330f7e03846ca8097006a041c6f895111c6a17843f480ed0e2a181c12a9211089238c463c85570a8217d469e4e2b87562c2a3dfcde10fd213b4713804f1c7238cc2228e25048600f471587bf103a389c71c82430c0a543c63c93e69c57544471a814f2b1913b671c8e33088a37542768d9501c23a5c745815302aa38acc278e349d17378471287e91c4e013c71c8243007a011c30286090f7a270c7508e0b1d16581a750c7e91c4e014c3058609013e4cdc01a8df101fa522a74bc4ed1bc219e433382969d1711e420544ed9baa13b40aa8e8a89db014c304860b008e025c01a80fd1baa38cc71c8de11c4a181474b80e71c521fa471381ed1d420a7c15f8eb5266e382c0cf8eb702421f843e3821d09d93ade6ea8e25062a0a147164eb58fd21c5c1a94ea18fd2014c304860b008e025c01a87150e2e555c75081191d5b072c1a94ea18cde19dc30381432e553a5e71c8de11c4a090c01e8e33088a3a5c95788892a2237542228e350bc214bc2b54e978c0a01442764e8baa2238d2717c70b0aba1d2a6f0cde10e1654443a54de1aa725484aad83231c5a544471a8dd51c7219bc33b86672ac214bc0db849b0c920a04b344871804a544499646e5880e19dc33380f90dc91f7e305860900a6025c01a83df8e2a1c5c0e081bd023108fe0128607047e128491094a3089e0f7a3e9c149282d1e9625085c525ed13366d284af1b5508fe11f80250f4a133430284edaa1e38c2266c0252a72009405d866f0cee1814333860709da059471784cd1d922cc4597863d16661ba43ef86ec89db02ec33786771c5e133476484ed01e219bc30286670c0e32145988b2f0c7a2ccc3e986e889db02ec7178de100763b2433b866f099a21c406d804b0c0a1824745840708a23b140aa84450c0a181c5988b2f0c7a1904a3285d309d93a2e6d2803b10e2111433b866f0176133406d804b0c0a181c23c96212a222cc459787cd1d8a19040aa92e690e31814a878ec28f4b08fc05d8025008e19bc33b86050cce181c385840f0f4a21c4a9c84cd1da654445988b2f124a18f459986e90e961e7c37694651019385e0a498068fbb20743ee4dfd8afe150ca09415b8872056a438d5391c651f7e07b87d38f3e07aa3d2c40f086e08fc01287a50fa619dc207866f0176135426680250c0a199c3038609165e2cc43ef849b080e2c4c22884811b5a36a431e85e116662cb43cf86e88fbf00946428677081e19bc05d84d5099a1f7c6fe8871165937f60788e1690e31c5433b858b16561814304840b164e1664b458b348fbf19dc207866f0176133438a8cdf0fbe155c6d18b288fbf544401247d38cee19bc05d84d5099a382c3e9892510a654446ea8e350a5e2c9a3e9c0db09aa19dc30286670c12126c6ca84070122120405784510fa638d443885e109d11e9638a867702e6162c207866f017613542668b2b0f4a163c33b840f0cde02ec26a84cd164d1e9638a867702e6162c207866f0176135426687a5165616740818b348f4b10dc06d8e8a847f009433b87151bfa08fc7058ddf153238cc06d858b2a2238d42f084430fbe11e43d28e3109523a2a74ac68b0e3e460a3d2c0db0c0e488425087a48fbf2a6471980bb0cde19dc3028609080e11242668e3102061f7a6efce0b0346365211fc025047e377a746cee1316e3b5a742c07303d538be302950e8fbf12a43ef4e178ba607aa11fc0bb004a19bc33b8607153208fc2679220847f37f411f4c858112528a3efc7df1912168464247df8b3e16d4671423f804a2a6470b8e2f2a223a343ef8479047d1f7e38a85530e2e1c2c8d686770cde02ec26687df1d863b1474291ab2cd51f7e3ef8ecf0a7615fc66847df81b6574c3ef88710bae5792746c7150aa6) (q (ReplayFast.packedGroup 6 0x12846d5855b235a00941f886770cce1274af0857f1b5214b467d401780ce009406e80d710e20474aaf8d8d0fd236b46cc82bf1b4a0f8431580171b22073c6c9810506d21064268952e86d30afc6d282058a8636aa0e7c025057e36941f087cf1b1e36ac2a1884f118d005e06e811d10e2557c6d680d71b1a1fa46cc82bf1b4a18ac0e78053266e005a0e7c0250c0a181c02281cf1535005e08e80dd10e2035c6c687e91b32557c6d682bf1b4a18ac33c87170c0e364c00b8d9f07062c2c1b483fa839f18446cb4017802e010c642811d01ba21c406b8d8d0fd23664aaf8dad057e3694315802504fe365c30881cd0cde19e438b86050c0e36841c28b0b01961e2c7018bd2802f037408e8d9310e2035c6c687e91b32557c6d682bf1b4a18ac02980250c0a181c0e7827f1b2e184400b8a9b2add005e08e80dd10e2035c6c687e91b32365c0f680252abe36b46c7810103260afc6d2862b07c20174033803f011e005c3d5885d0ffe105c20c817d0b8e36aa0e7cd931b1e064c3f48d991b5a19e438b8d9f0706073c10283fb839a3682102c60706d22c2c31580cd102636920e7c7e91b3236b40298607039a36841b4891716164964315814300d6369208ec0e5023a21c401282811c9e073c3088ed2839f03944388281023a393c27687e91cd2014c020809724b203f41428e9d00c6073c40588110fce08147008cdf190a384c6f2831502410816031947e839f07b40328204823b182c438828101ae0094303870b023a37346dd86110f4e0fec32680570576073c1a0874a839f37246e181db004a36d41fe8db310a6073a326c0d7023a1e9c6e1802510e237341408dbb0c22019c0328dbd0c56193445e91f12b510fee06b811d0f4e370c01288711b9a18141408dbb0c220104069860708a60fec40e8dbd0c562a743d143fb88a62a6401280d7023a1e9c6e183e110e2373430282811b761844020806701a6181c02a8163011a09346de862b19da2aac42883fb08f25264286987b10b6372c06485cd08312aae0f680652b812a6608e87a70cde19dc269481d80ae1e8a40bc06300ce2a623d3c02510e2035c08e8dcd050236ec30880d300d6112c4098dcb00b2009430291c10f4e337c5558db71b9215fc2968d0a8f4f010438a85550f474b8466042bf8982204a08ec11d19be21c40bdc7170fd23ab208ec0530082025c92c88710fd20a0402e80d30e2e0afc3d180d1053e04743d38813028203f401286770e2a181c6f78df31bea37fc6b881ed07c20874585858b02f6205a409c6070c12594a3d3c871012e034c3d180d1053e0afc029804124b203f43f4828100c601947048e6f1c42395c6428deb0326204c09087e10f8e586a3d1c2bf00a6010404b925901fa21c43f4828100ba018c0328025007e13043d38ec91c1239bc7108e5707c232140f68deb0326204c09087e10fce1e8c40891ee902737ac1408e57062a0a1475147a790e20a0415f84a109821e9c3f480250cde19e438b86071c1e38346f78e19082e07b40e6862b10b61e2c1c28e151616207406483af04391e9e4388281012e014c020925901fa0afc25084c110261c5c3858715235a1fa463a81cd0f4d31d601286050c0e37cc6b886110afe35623d3c09700a6010492c81db0282074a0bdc025007e181430381ed0c221e9c0bd8d5890271c5c3858715235a21c43f4805d004a00fc33c86050c0e39b472a8e1f1c0a3b1c76f81ed07c2184431584171ab2215c0e687a7070a05ec63a42bf90e2025c029804124b20a1414080fd0fd2018c03380d3004a0afc06884a10982204c7368e6507c2150c54cca99026d204e07e8063026a019c03287f50fde1fcc40987fb10b234c40cc8d491d8e392c74c857f03da05fc1c482029a9300941f08415082e150c76f4d31804a387caf98e1898730f8420a42bf812e014c0209259057e03f40318134857f21c415f829f050a1fa414080650fea207461c83c91c8e586c7304c399cba586c722481b903604d254cc7f310b21052438c0e31ca621c40728e7f1532014c020809724b203f40318025187214cc6ec88531c2234c425084c11d0639f42ec857f0a865f0409b4d3181c6039473f8025187214b474084530a6637644388e5300a6214c54c86070c1210ac7418e7d0e2a19dc2c58e11026617642bf85430ab634c42f58e869873038c72988711532077c33b8715187239e40e58e110b163a0c2bf8b3a98730f3473b8e752b0e23b46ec4a9980a6010404b9259028237da11fc1012b4d00960129511047d2a460ca8e5e8f7b1ef44e18885832a56ba3efc7df068254b23f2c1930202560211fc0252a7208fa127c66f0cf2181c305824f046647f419e80fb26ad155e6cb955b1b3908fe01286050c12199c11f8677275508fe11f80250e2e1c2c54c855701ca038c2768ecf1cfe0a041428e4f1d3a06c43f28de5066a14bc18a8aea8fcb2a6408187e90cee1c5430286070f9e162ca878cf51ba5155e11f80251532546430286071a9230e4ab084792946543c03b8a910aae3b6c7698ec91bd614bc5a08885064a104c66f84e91c4221b43f29478910b14bc44295b901fa209c71045579522181401287152a1e558423c823f153254640ed86770aae162c2fa8d7e9ba72dd45a0859916b535fe30286670c0e1c2c813985d0c1d354659f92ef16e117f659c8b410826) (ReplayFast.packedGroup 6 0x10aa02fc04b1ed6013c819904f1c0e381416282bd059a571c81a868120aa017c1fd86ed289212ea1fdd04f08ae285c1fd84192892465a185c18306164eca20cc04b009e014420f96f5155a2afc35888b887f75124997405f80963dac0279033209e002c02f8e071c0a1b4436a905120ae112c260850d0a2211e42e985eb20a60fec16282cd0d02482c2438537209a14b47ba43fb89820fec068863308d6028434044178da2013c819804b1ed60af412698c487bf112c141c4c10a1909ce139828307bd0fee077844b098256dc2154203809e40cc82780091c0e38141fd83df04ea09cc10143fb850e0a0c101d04520620c3c10143df857a571cad2863326790da63ac875f0749073e58081cf160e1cac18cc5a5161d073e3978ae50e561cb41d28b0f16022c241cb8319161a513447588bb06d22c44103922526be073c57f8b0b30e22c0a1b4c319161a1cbc572872b161e513447191a116021c341b48b030b32495458291bf15fd0da638694f086330c6457f84f70e5a2c243978ae50e562c3c1cb987b162220cc47191a10f3e2c048b181cf1606172439c8b052f6a5c8441241cf8e5e1c340e743198e5a2c243978ae50e562c3c1cb987b162220cc47191a10f3e2c0438692551606073e2b785530aaa457c8d291e92f2105ee2cc8b00823b04748be84a922f1047625784ab22ed019608e8065004a0fc433b866707be05ec00b811d1be2034c960811d02f6005c6f880d30e160c640e7874a82f7005c08e8df10cee1c542e981031c1205ec1b485ed2a3e368c2c287bf19fd0f7e70080db1b6a1254afa42058b0a459a08ec11d02f608141ef85f10bda1c2c3a443df81a613f408e43198cee1c542c282bf976258ccb214205823a05ec10285f10bda4cb2102c0d328cd073e333870b2a8e519a0bdc06501a600941f886770e2a199c24a94210206162c8b3411d80ca005c38a871702f6382c082811d002e05ec70581cf0ec2019433b87150b16081471480d91b720afc00b802507e220b418c42bf857e0a2c71681a51c621c5471b855b0a8658a218cc7150cee162c30283190b66168468543198ec218146a842058e2a19dc2c58e0b004a0fc43028281050a20b471681a51aa105ee0328017004a0fc4302860702f6209c033805700b236e406c8e29050220b463c8a9c82f7005c032810902f636e406c8e29050208120bdc025002e01940bd8e3302123754299871501fa034ca108479039e018c33b82bf1c6238dc2c2855b28be150c2d08cfa840b00946ea853307e218141428e2d105a06dc59f417b802e036c0738db902f638a20e7c065039e040c00b802507e2181410281091baa14cc6908b45036e38b4145882c840b005c303882700ae016463c8ab2839f01940e7806703a1073e0e780171c16019401283f10cee1c5438b81190206162c18c882d04090c6600b80d30206009414595731c5a58640d28e350a5a2d12102c6051aba15fc71b41cf802e382c08280650e2a1c5c08ece3301b6039c6dc8e2900ce0a0408c811d002e38943f48e2700c60c349ec947f101504763dd8cc080cf010430586091cc5019608e80df07be0fec0e7951f00d6019473e8df701be3a042a0802507c203546df80171c5219bc38a87170e16019c3e78e11020a071440b82051d05019e06f80d51b7e005c714802507e2376418c8b39033606f4708406599820f7c08e80d5002e034c03287e928ce36e2032ccc1039e0feca8f806b07be047406a801700c6019c03280d3004a105c2668e351c4e31e471883e10a821064b05885b00265702266c4cd2ad6373a266c2550dce0bc408196f50f41105e08e80d5002e1c5c6f88db5038a0d4a1fdc11d01c20fec76b80e1002e38cc06f98451cfd0fee1ef80d32582047406f80d5002e36e471482bf002e1fa463c8e391c62014c6f8845301a600941f887150c0a181c71b855b0a86351452e8c0925c2094419881691a490f7e08e80df01aa038400b802507e219dc333860707be105c1fd85ed00d637c46dc8e291c6238dc3f48543090631e424e8ca087f7038400b83fa882f0fec38a85ed1b720afc2ad43fb9c6617bc76b43df8e2a155408e80df01aa00941ef841707f600943038dc91d021fa46d18e6b0906328220bc02507e20ff633b866709390fee6d183fa839f047406f80d501c2005c0e743fb890614b464643df823a037c06a80e1002e01ac0e7ce331b8e1b9473f411d802e365408e8da5039e0da46d380db01ce36343728d9a86d317b4a8f806a839f04746d280171b2a1c54303860907f615540e7844d08560da46c680d91b3661146d7436980b2005c6ca860b0c120f7c06680cf006a01f41b443fb8cde19dc38b87110c0e1824385806b08624cec267929701160da6937956a839f005c6ca816501a607aa08ecd910e2a103c08e8d8f01fe36ac2ad81cf0a8600941f0840f002e365433787150e2e1c2c40b84cd1b1a07140de82058f1646b43d280c8839f150c6c780ff004a0f8420780171b2a0fc440b84a7099a369c6c685ed037a2a34ad88d92823b3644102802507c2364408e8da701b636343e78d93020a36ac2538816823b04746c680d91b3636ac6d68d8d081e009433786770e2a181430384af0ab6134c66a8cd70c2218f42ab8cd906aa1b9c71f411d802e365401283e1081e364438a87170e161f3c6c98105102e)))) (q (q (ReplayFast.packedGroup 6 0x1f403d807900fe002c1ef8ffd147e1aa434394d90e6e080a326c87d131a0e1c1c891af136518ae03e807b00f201fc00583df00820114315864d13b61a341308ffd0d4202ac14b8a3f13660b7435483ab252a23dc45286d90c7a080a326c4fd2d1628c45178595125118ae0308a368c4f0b749224557809a385a295c5b5125113f634f8041008e11a424e44eda89227ba266c2610d420a5a262c0ab139112ee13598c2859b0b3424e44199ffa2a7a20bd079062a424a1fdc38d30390f7eb7a8a490a560b964ab86a129c61e6c2d38a9685af1cb431242cd88ca1442147cef91f8206547d74225938201844e74203a89228ea055c3a100b5008604880d501566142005d6f5001602341128a49051e0894005808d0042080c51785c9144d080e1de801f0405008614780cf0016023401095e923b6470416b428f844a002c046828f2872002c046801f059a48b4a24842a859b0a3c112800b011a27fc2e68a26851f0894005808d2dea2922112c00b011a007cb7a8225059a0b94a24842b245a0a3c5108a970b7a29f2147c28f14de171450342e58ade0a0a16bc8d703210b36005808d044a235c01095e9019e476c8e08190851f16fc2e58a0a8507051c2aa92fd0e325c62112c00b011a010402396f5044a0b5c14182cd2efa0a3c1728a2114fa1704c528a9685cb0104023977d0b86173450398a514150b364fd85c30b9217344f389e3273a275a141c00b011a089416b83bd003e5bd414189fb0b9217344f189d70407618c101842c8507002c046822505060b5c00f96f5059a5124214828f05ca0f7c1fd85cd142218f450a43fb957a18f455a43df8086011c1ef8a21156a104c808853322f50f7e02080470b9a281c2348921093a1a7c2d98a1a85cb4ba42e68a0e859b0ef4005808d003e119416642d7adea2784a24801f05ae1194c1742d78082011c1478a5108d224bc24e869f0b66299a162ca6b0082011cbbe828f140629442e298a514ad0a0e112800b011a0a0c13989e08507002c046822505061734a24801f008a011c39686270cd61a6cc1789d685075bd44fd82738d3609ca112c3bd0016023400f822505060b1423782cdb05e080e1188202858b018416285af14cd0b1600f8429289211e402196f5058a288455a8413059a143455e84d9201e21f44d342cd808e4cfa162c0610b9a16bc50d428f851e17242e38a20851f0a3c5354283858a0184b7a98eb00c217242d78a7884e71cb4bb54225877a002c046801f2dea51242168225050609cc36680cf2cca0b5c16e82c50b8617245378a7114e6208c35788af14e90b162cb8a5084e70a0cb7a800b011a5124112827314a20a3e2e58a028507002c0469449003e10b4c31827314b60fdc7fe8a5d14b6280c23c80470a1a298426c986e84e75bd4005808d2892089423c8041008e17345088a0f07ee3ff450a850d0c7a45fc2408f4e844b007c2168a6b156a2aa41fb859714fa618c51084131ffa288423c80470a1a2af426c917684070984b4140b18f36538a050c72f05f620f2030c7310d31017e39782fb2f75016e13086a10fa9002eb7a805300b2002c02f8a2323c60ef402d405f80b25bd40058057077a48f453685c714fe016c2c2805d80ae015438c835280b7015c029867f0ce60b6a005c0592332015c02980550016016c1de82d103ae53fc16e81db00be284c50285c91412062c492805d135d017e0ed85cd0b96297c52a818b126226e402ec38b0756212202dc05900ae01542ad8719077a0d4a005c05900ae014c36696652aa5001e07783de800b00147858007209e1a8c34b90550016112c02f9051082e27ca005c0070d3a1a5c351804b1ed6413cc0d904d0016414407782828017001c34b90550d460014785841708fe27ca002c005000e012c7b5904f2aae130482886a3051e1a5c34e903120aa105c0058aa080931794404400580b6001c00282911e1500160279033044a08c4b7a804b1ed60b2482582bd206a0a7c827800500ba018402483cf079640b481d80eb02d60284046844b00be415482880b1082e0b92050c04f00a2241c31888fe80bf112c224905108fe413202dc04f2066012c7b582c920960af481a83c72089002e308904d00131124c0d400780963dac00380eb205a03b481a804f2066002419e83d7207500260258f6b000e03ac81680ed206a0f3c825400780963dac0279033209e01247038e0500be028c26084c52b8e41440fb82c5059a109c82a83fb082e106400389791202298c9b8808d0e72234c4e583b3277a060c0b581d2800f013c819904f1c0e012c7b58e0500be028cae381f707f60b3421182c5098e130403086ed000e412c19e81cb038a40ec810902d04ee080c785880f2559001e0279033209e012c7b580a10092381c70283a700123ea4139827704ea40c47858007208900260219211282a0d32003c05b00160024003800500ba0c540d987a929911066827804b1ed6381c027903300be028c260905120aa105c70284c72b8e5a1c2628983157e1bb420c904b24060ea44ea441980963dac0279033067a071481d902d04ea0f4c8224417882e1b5481a43fb809e40cc11482cda09e013c819805f1c0e012c7b580a31c0a571c0fb84c7098241440288233049a5a1c81a86ed20aa1b545568631157d0b16045841d0465028e068802d00560284051920f2e6a) (q (ReplayFast.packedGroup 6 0x18963d480ab00b601e4020804500fa1f5417890d10c4a3cb23eac05f01562aec16f801a8f53017c0558abb00360b7c3d4805f01562aec00d805b00f2010c022804700fa0bc41d68fed10fa268c18a831307b218ac4238aa5114a1a14c5085288f9f066c83347a98f52189602f80ab1576006c3b9805b00f201f417887a105be1f3c521804700863f84312852d1fcd1f3e02f87cf10fa268c08f8a428f9f017c4a7462580820114023873d0bd6189424b8aa513ee0fdc3d5c481221d1ea602f80ab1576006c02d80790082011c03e82f105be3cd43158aa50c223cea3d3c2f5280902ae055805f0d325bdc34b80370faa1b9c3d38265139d1e9e34c805f1faa006c12d83af0d6e017c17a83892b96501441c8737244e435455846998d261cac34c40ab80361adc02f838729f21a5c01b879f152a0eb4055887d13460bd423b940524661ce439b88fb14ce2ac494a93270b8a286a055c01b075a0e1c02f8041008a273c1328297129e0b740f083dd10824684bd1873901551e9602181db07ae3ccc1898fec8d331e643b5401b90fa006a32fc05b00f201f41d182f12ded006e02f805b12fa256c32f89770d26006c3d2890a8037016c32f897712b6017c4be8043003625943cc86991ffd006e02d805f12fa0e844b2805b00f201fc03e807b185a257432f897712b6017c4be806112e6010c00d8019008e047c3cc900d07ee257c27e896d032205dc7db465f80b6197c4b247a580b60e1c1c787d504ca257232fc05b12b601e403e86d105e2017c4be806112e61a14354872700f60104022804700fe1a8493096f7052e257498f838704b219fc17a836b0ef230b4919872b115a20a443988c92fe6047c47d83550636493437f852b24e660549c3895e8a5718443a5855d0a69017e02f86d10a561a3432f4699823e242a32fc65f0a56017c34387a50d3226cc3d384690b3226ea3d3c52b0d464c52372c6a30082011402386e48f4b21f43d1c07b00f201f403f898d0b6635aa372d6f909391a661c882c48cbf016c32f887d12b5197e02d895d00be590447191df05ea0e4429586a30da201e4020804500fa1a641b582590cbd1a6602d931e8d1b016c03c8041008a01f435182650cbf0bc414b452b8d1a0eb432f805f00b621f429589890d3223cc9268739317a278234cd4b100bd14ae2d7852a8d1b016c346465f80b6197c346c95f0b5e259232fc05f0d0e20d4262c38d058b0ebc34c405f8d1a21f402f868f058a131437287a30cbe0e349f5465f8d2e197c1c387d504ca0e5c4c2465f858a1e8c37286b7098a017c347876326b2238c39c8a2704de197a3d1c72313191b96162805b12c9131616284c480df1ce42e194d880bf0b1402f868d13b601bc262c05b075a2592037c04700de1a2c99f8a3680df263402080450e461b9426288f30f621d8c1c396f900dd1b963b0805b0e6e0e743cf8965146228ecb4785930c0e1aec4d996a1145d0e7634b803680bf0b143468045008e1a5ca3a805f070e0e74372868b146d1b9602d8965146e23bc4d9469984b62392346c2c5147d131602d8041008e5e8c925895f0d6a5df44b042c5898a0b1443e84cd11c6477c8d087210ec2016c98f92750cbe25744ad8975071a4fe417a98c90d2e259c01b93270f3e25842e289708cbf468402d931f24ea1d8435b97b5252a1ce432f825b071a1de232fc9c5136e4c9c4d686970b8a00dc3cf89bc858b016c020804710fa133447191a1058a197c4b0977d0b5e257a32fc05b24aa62f44b344cd808e4cfc3b08697006e1e7c26683971066169454044cd8b4a2652162c6b70ee6235c1d697b5252a1ce416285af13c113162d98948883312bca0d43df828e0d42169c54f0af5016e43e805a84074b8c94a405b9ffa106402d868b04061c941ef8041008a011c130865f05a613341cb86a3092e1d8c14b849d09aa23ac16e8469114a131435486da898b1314101465f80b616bc10144ed933e047c4a444cd899a27c431e84ec899b1a2c101872507be01ec03c807d00fe16bc16983970ec623ac47188a523421334351800b28924ae44f744cd9ffa098410183df0082011414b82dd0a5213344f845298d521b62266c041008e125c24e846909aa1b7c262c59914e90b4e1018041008e2624351849d08d216644c840ab94ce09bc4e7405ba892080c02d8ab10d42250ca71879b0b4e2a2202dc3df00f601e4020804500fa01fc16989a304c21a84055805b1ad6538c14b8985070e1e6c16e83ab132a078442442d385a613141c48395122d131616983df0e6e3ff410184190e4a131455d89cf0d0a18f41d582f50e0e197c4518528898b0f7c3578737083201ec03c8041008a01f403f800b257223dc47988a5098a1a1431e86d905ba1332262c2030e4a180426282f52d72252453a85b109fa27c2169cffd04d60f7c35787370832080c03d80790082011c03e807f00160ec495c88f7262222ec45280ab15761a1431e925d0db21b5c939821905ba13544fb849f05a5106620c862b1331106610183df00f601e40218041008a01f403f862b08320984354868d154a016c05586a1070e24f44e08297023e0eac16e800b252a23cc47d91b50f724edc1ee81951e011a361ef807b00f201f403f944d11c6468400592b928922a6a326d11108fe3cf2315c045008e0b5a101c62b1486193443e898d0e46) (ReplayFast.packedGroup 6 0x4b1a09ac14d02690ac61d482b090b71cbc42d47ff88861ffa460c0dd1181056e028815a920f2b1c01243738e720dca480c5d319c923fe3aa987c91df5d2cb5b46a78d0a1a9a11fc193047d239638982ba854f136415348d78ebe4daa31fc5950c7d234e30598da87371c8c1cd47058d6e1c12461c5a53111213e394884e9017052440548b9886a30e225dc3b1097508de11b961a915f035cad143ef8a3e0fba442c6a9175121f606a9850828b0c1c0a2432f8e5e0cba19ac72f06690016026800490e3059c0b4874c90b70beca2d48538ce65fba353c6a725652146a5191fe89c31aac270484f85ea5fca41ac66b2f8d20b63aa973c904f1d748f6481d807e577a408c0571c85203eaea85df1d49202e07f81209013052407f85430c4a553a3ffc5db00811fa685483cd225d1f9e3d891b505ea527c32b836a8fab1ce4bfb47c18d3e48023dec0192f124ada3d2c72b0ee11e8e02c80550a3a156a37fc5e121791b9688990b707ae44ea35cd36508d24b54351920486671cbc19946919ce615a2346c49d0936113c07785108cbf1ad42e2851b08c215142f084b08c9b150c72f462b80721ef211fc0d7047d18963ed88590182004420a452b807203543d744cd8e36471417d83a4873b0d449c8834c867b1cfc08b430181ba221216bc03b00723bba15dc16928a50aa6355886509b24d6a153c4590d5612c2150c02d00620642139c22521620f2c84e422587ae4efa08ec0ef286d01fe3518267016a0a5a03ec72f06020cd203cc14f026d018627284d91895016e3cf97fe808b00640224047803203ec022d2e10e8d010e34894268083055429f8569260a231a01bc34d05760d3a00fc01900aa4c2200dc795259d006643e82250032010400c8045008e007c00d82d713d5006e00c801f04e6275c01b89f100b6257c343839d289a23ac452976d09be279c16f801b00f201f41788061008a011c3ca98a0803700dc00c801b003e27c200dc01b00320e74112801d008327dc00fc05b00f201f401b82f1044a1a34266401d98f6513200dc05b006e0064112895f0d1a0e943724019803a09cc02d801912c200dc50a86ad044a286c347839d0036513416f88eb114a1b6c2728a0b040e27fa00ec03700b601e4020804700fa007400f82f10c99007e1398019006e285402d82df12c100761398019006e285402d896105be01e401b805b00fa0bc4139803700f201fc23c850d2235006603096ab00b600dc00e897709b201e403f827308f2143400c80d10082007c023842b023a0a8402184af09063d5a021c05b006e00744bb84d900f2010a150c04109063d4a021c07f04e611e4286801901a20a8200ec01d006e089455d85b51291007603c807f006e09cc23c850d00c2006402d80d1008a136400e80431c9a39447b982a70782436a153c689054e0aa494d88c31191010e0218037044a016c03c807d05e20b7c3158aa50c224462021c03700b601e4023807d05e20b7c887401d89b21a2403c807f006e09cc23c850d073a010c02280470ea21c8c00e8763067a120c871831520150cf60218041008a3bfc18a8f30854301040238f9109063ba200ec4d90d121ae422c807900fe00dc13984790a1a018400c805b01a20e7400e807d11d6238c43288a50db60cf42598dc5081e230cbb882a104663dda19ec4d90d12010c02282a705460a944618e671d5e378c726833d06263a3a139d68700c3006c01b8abd044a2b1402d8981073a513447588a52cb21a1cbb68273152e01e403e82f1008a011c03082d71551018600d805b13020894562944d11d62294b2c82df008a011c03098a084e7006c55e822500b6260416f807900fa0bc402280470ba613943d089fb314209cc55444fd8f2a4892266c3a52ded00de01b839d844a1e8c4d14037844a006c01b8ac50f260e7201bc047044a006c02d80412cba03244c08a490b5e27ec34a80370f3e133454b88e30b1e477c53e95cb08d2274c90186e1093113b63c692ce844b08943c6805b00f20104022807d07824a8c3c482f10cca1f02172cfbd036a3c62112c01b1492006c172411d823a3e447c984a71f1d02ae39594bc80f71cbc9bd4061840e292202fc3af04b6467a00dc05b00f201f405582f10c4a018400d86b700f601fc1d684ed05be017c12d865f2dee0e1ca0583dd07b208944cc893d03c21e943cd92f2844b006c02f825b075a1adc02d807900fa02ac1788041008a189435082970cea197c27682df0f52089447b88f32dfe46d4ae5899c844b189400d84ed05be016c03c807d01560bc4022804700be096c1d686b72dee0e1c3bc88c90d0a5b5cc50879b2eda52ec3d4940b07ba5ed440f87390946177c5058a892586295a02fc87d003613b416f83ad00b601e403e80ab05e2189435b805f0082011435096f724c20a5c1c384fd044a096433a89170f522c2cb7f884707ba0f640f087a50f3626f227ec01b09da0b7c1d6805b00f201f405582f10c4a010c0208985122213f47f68f3d138e066c1bb906689fb01ec03c804300821e6c0f5917506ee5b3a276c05b00f201f405582f10c4a01142769261139113b6312806101562a7c395801b0d6e21f44cf87272b960e2417a8839106e48cc3d3931110ea20ac47d86ff129228fc27692a706360d54295927313e213f4b458a75258a2a3a3d4c685075a1adc959925124e9))) (q (ReplayFast.packedGroup 6 0x21d61aa8219319d206e1818ec10e5626748e282711a6a16542cf8d3d2d163282007c23928d61f6405f800d001e206a42fc169284509b6362863b0846033c1de82db04da09a44d7803502825c623eec3af2781197e3ee88812592104c32f47dd8b7e23e43bd85bf11f24a5439c85bf11f2207c2c9885f0ba61f748eb86b510ea1654599929116a121d62e985bf11f21f7440f859310be475c35a86b70e7221d2451c44b0982598242fc5bf11f24a3c42f487990ca4a6242fc87929f216fc47c87dd19e64c5c42f487990f2228ca7c88f90b7e22b49d39882915b228ca7c85bf11f24c843bd48a3a9f216fc47c87dd264e2accc4888798b7e23e49cc48778e5622cca6097390e8a011e229804690eb2e949618bbe90e70ef4b46485fb0024a523eec6af318d002600492fb2ede154a30dc3a90c351af612d838d0d5a0b7cb7f883911d6609c311c6fb30fd186e1c693848c2f092cb8e4535845211ea286c3dd262611da10dc8af0fba086a18ec0fb08061442127c7231281063618e824f03191336357931a849f16642d08926831f113c286418d863a093c1cc8387126623f41c68397122a243cb74818f05fa06344e0424f863a093c01f803b099a12843588617124e24cc39085af123659e4496873b0a2e104c31185cd24aa186ca6c88f512761a1c43a89470a6a1e7c2ae932a8c4700e401e8955040e61ec96e86b9128e242416f90e91eaa0a0488a4617899a16cc2da8a2d13b2093cb3c8a250826128401e803b0c3628d43968617148e1e549b286b90a4a43a4aca90128c2f186c51a869b0e5a093cb3c8a2508261d742e686310432188c37e872d082600fc012803900762784b948efd05163fda266c4cd0b6616d451689fd13b213f4b9291c109e2291c30d8a350d3661ac4e791f30f3e618c51e818b12c61a1c16289b0899b249c499891f0b5e13f4b9291c112362554278861b12761a6cc3589cf23e61e7cc3189470316242434382c512290c76a5f831d099a2ae43cf824f0ade299439d857712061a5c4558a19085e104c866897b0c2e258417686eb0de2016c35e84d513ea2b0c22c85cd075a219c88982a5125d185e28382ef0de11336520856f14ca145c2ae824f007e00ec26688f711ea4c4430b44cd8ade2994520855d049e228c42f84cd118a2862266c24f0ade299439d8a410aba240c01f8413090a27d435184cd139621dc439931110f2274c9178aa30b8e509c53b820d1329133652087250999228e28b803f0076228c30bc87513a614d4266caa30e523db44d0431d849e185c52084fd15860c7455184cd157222ae3cf86198d2e43b2266c6af0e6e00fc4e9863d0d0a1ea445688a312f6468445588cd0d9a098493a925d0db20e9c95e431d863a299401f8025099a028430c44cd8e5a253426696790b3629da266c9a1129a0e544fa84cd0b3e29da266c03f004a00ec3ae91cf0a3a5ca4aff84cd1fe90c7601f88c511ee23d4988882b139a2ae44e9831d154527861ae82fb042a0d3c0ae8332863b1cb401e803b2eaa1d2c4d083550639274e39294a4939b00f43cf8cb50d7e2a8c9dd949713e9231627e8ac312064ae42e4927514ee0eac4cf89cc8c2f28641278617118a299401e803b2eaa26844e9872d0e8a1d2c3ca83551586495447a882b14820c76394831c93a75d544d08aa30c7a2ae43cf874d06aa274cc3d92551585274e5518727007a00ec4e948c5918a2ae43cf89e093a723d4415831d863a0e544a648c5849e286431e8aa30e5a3f5c3ca8ac30e6e278c47b8861090a27d4b3c8a410c33274c53b4485807200fc22c868909b2121230bca19049e00f401f86191572231455186850c2e22b48d088ab11b229944ea8ac30e6e278a462c24f14321cb43a2879515861cdc4eb8a6513c623dc45d88c5081e051cb3649e3b0ae5a6c53b46198f3e18649958aa28c331e7c30c88ad1156236453289e1b0d23f5a30cc03d007e18643928a4093b7079c0f4808c93af236492d925493ab1e54a2b49d38b3625324e7c4f12cf261ac8f993412a0206f48c349cb807e00ec2ae856f0a6a145c5324941807a00ec1c897dc849f093c557894113962a1cb4589ed0b6228e24e5c9410b4e28e230dc68b10664c2c30d49c98d461d7423493db1329186e01e803f0e3e186a127ca390b66250200cc019049d271e00c8d24938b006499b49ab803226aa317c0190c5d270600c94ce937b0064baf49bb8032585a4dcc019231126de00c96a893670064b6a49af803250524d6c01923c1269e00c96a693470064ad6499f803232f24cec0191739266600c91c2932b006494f499180325352062c0190189140600c8500931b00649b1498980323b8a4c3c0192cb5187e00c861e930b0064970498380325772138c01904e1260600c8a5892fb0064a91458d803216324bcc01923b125de00c937e92eb00649f1497380324cd24b8c019233525b600c933892cf00649314965803247aa4b0c019248d257e00c8986901b006440648e78032239a4aec0192339256e00c927892af0064935494f803249924a4c01924b1238600c88e0928700648fe4035803200d2046c01901191eae4a184830f55250e79b847d1e6924f61bb83a491a315bc9fd91cf0392070cc4c88d0925f1ed492d93d29253006494049218a4614742184917a47e61fa488c6cb0d8608ca485c01908a6) (q (ReplayFast.packedGroup 6 0xa3c15297771f552efe1cb8b0e8c3f0e9430f87170cde46b41bb878a8c3f1d6c38d8bbf06f25b2a03fc71b18ea01fc30f4d71835e06647884d59836a3c8a5b6cacf09ca2b62323c6470c862db24add22312b5354690c8216981306bc77f46118c22302203dc78d00f647141d2429b8cce19e414d4d4984a21f4419b834a9a8b045c1bb97e0876b52841da83a49a6309dc14486809a4b199c33c82989a43592c05c4cff8cd64dd2676c6652fad2b366768acd036e06e47774ced836206ac0d78ef8959b3c740da8fc0955f2abc0d581991f692abe55c819f20c127ce5578acc93e31b444f889f309be2c4a672c44d085d31d613c936e956331d45584cdd8d46126a66bc1ab035e3c0a66ac6d51e2932f60da8f28996b29b43f04cb199620f2c1eb90ae996344241e6908c84031aa410043b5876a4ef2657c66b2e6d3286b7a83c10739143616f850c97af2f5c8554c7985be0e24b814bd798f244c41e4912886230c447dc8fbf061e3f025e9cbd717a532167f290f90626433a3f2c1510fc931ee391987e988b296ca404ba9ac0a1f445d44abd957a311263cc3cd07a6451a547c051151d2b365668fa3029a3efa5f6c6d12f8a137c5f64c75879e0f5c89a4abd81c62af2622cabd01ce037c791403d807600f401c8ef0987317647cc4c2d8bca17648c7494988a60b3208cc119129130661e081d6951b03a404b8a8c94fb29f455c4b99809a2e625d2c6d5214e2e92308c61122520f5487c4b9da0b23dbc2e8908c94fb42fc9098a7d17393026844909707a2428236fc0e30dbd2ae655c8fc495372a6c36f4bd787ae0f3c7f74aaf82a22aba5e9cfdf079a3f725dfc75b06ea1c6a54dc0e715352ec601f92e70f9a120caf1801126a12ea6305871a95733ef436a8fca94fb135453e86d515712e9684086d5213518461e983d722050ffe01e861108820ffa5d1c43b14e90a76189829c973b42fc2ab90289733013c0258f649407280c657441780ae09340464311882e0c44189907a97232e447f882431fa12e4612082491fb12b360a9815102924092563ce891d0e1c6a562c05701192afe7c387a0865b094412a832c957b2af406e80e51e6d2af678c80e121112aee55d8abd01c2036c7734abd9e4603547b84abb81ba039406b8ee88b6f15fc2db4ab9a112423c81184450aad2ad62ec9034956343f41e6910a955f055c0a58fa4955b17942ec91169557014c074808c8dbf4fbc5668f7c88333fa477a8f6108323f8a36ec6df0ca61b72554c5e522352a967c090911fda08fc83342cd859a144a550c2dd15424cc2551c6c72e712a861ea93c8953f44fc1eb90c09513054454449f58da22e444fa8b98953703647b84a99a0720f5c8144a9780b211240464a95820a54fa547c04b1ed1049e0a8921d024d2a36b7a80d0951305540a4902a950f02540be4a818bb2405253fc0f50a2529f67e58557205d1a7634e862094f31a84b00829694ef170c2dd8b6093f7296c3e649f793f627da53ac04d00761ebc539c7ed2a2e15ea538c8c7278a50ba537c16d284529b63f6958894d71d6c33886690eb21bb43d04a67918e06743f787d30ff60e440bf4a658cce19dc24c4a638952574ca4788b894c303843d792e71d361f34afd84d7015d08e6878823921fd297e188831521a529760b189ba94b70924ba74a59a1f644f436a91408cc70a3c0d68662854b06740d08eee851f4bfc147400f854a003a52bd1e72581202621b84a71011294679f80211f0529262998483036a2c52521ca43090211f47a84a43a302120c7ac4a419f3e12ac2538f96947f020c1ce47cf8f9e3cf251ec5bf169128ee0dc8f2a9473067c7e649c185c6270246bc9ab11ad28de4a7924e946b181434e868086431cbc19049c780a6271a518c14d01fe0c4409241fb83f61c6a484c10508862422517c2490076054ca284a2d81ea113cafe4a2781fe54ba2b3c54101fe159a511c16d0af528863a893788fab0bd41c487230fa9286ebf897108a1b0ea41c4850c942f11cc50ac475135d284e9ea86d513ad151e96b83db029605642a348d593fa17e21b9c17706e521ee20988d510f648ba508d0b309063c8a507cb4b0b922d5a505cbbb0b922f0a504d8bb0321281e02a805706a12816a7f81d903a603ac0464a038c7a32c24ffc72b0ed927f627c84f5011927ee4fd85bf0b86304a4fdcc1b0b9230524fbcc2b184216ec60c49478b92172c594477f8efe3c7c84f81b31f851dfe3bf81a9128d27d65e684d9174527ce27284d7166527c65b38b1b09b22cb230ac7250c2927be0308c4518dd01860308c4109be30ea4f6d06720e61b5483b49eb8cda1994720490199ba36c44808d5693cf1cbc17e839f2c9d278e1c787a6939f435c89383131fe51dfe3bf8ff2939b1cbc1ae87469397096c1d7836e9383229443284df305a0b8425a84b10876375a4d8c2f507120daa4d0c473137925ee16e820292c70bec1ae833292ab2dac5bd84e51649251e7e181ad1df5250639482f5319124eec1783bd0cfe24ce4ad822b2d0509b6118826c925b0eac92591b7276d249e35786a917ad246e1319648922b09541298292921f123c2024909829e39c23f3c3910fcd240e28e980891fb1e3491248c5820a05f2456c6050e5a1c6a40dc7370e7209bc4568d4b169e0ecc40d48ad8e721cdc1378265169e5d14440c5a11a69) (ReplayFast.packedGroup 6 0x23124fdcbb70b862eaa428d6ef28c619a44284565a22e44844fd85649c531794a044e2588ca5b442644e23a8422b82710c0ab057d387e0818759022e02641d08190988b055c5569117224224dc6224e1d86560aec334867d052d386e232964a9c3346448ca91229b8b4d3c2288dc52edd36b66d58a491b5937de6fb8e010b6616846634b9183562e4270bcf8500423d0270ac6d116c62c1c3078af115b21a14a014deb93e637ac0da8fa31f76003c7ae4de3a1320f448524cb1996243ec89983cf2131251e6f18947165617345a44de396aa2d842e38b36853b44f480a90eb053a4142294d24d24a214a2636c6090c0e19dc3378c6c99ab45ac8b8910894ef29dc7a6847d1ead29de240848322f928f6863908d0daa42f2508cde314210ba60cc81af19aa3c4a173c2e905ce02321a2c1d5068a0742507ca0f16d629dc5aa4a0f941e29dc51e4e138bde61146e094551c26385478981b51f61385666a81b51f5a1b547da4cd599aa3c3a709ce130346067c77f4e13833e068c77a86d51e0538467cc8f7f0daa3e726e3d03520a21b5482a4d919c22371c6c881a51f5538466e38d911f81383e7f490190daa4052706d10522c21b548ac4565a22e3dfc2b28f389c17382c82f819f1f91382e0cc81ab1f653826ad1887d1e2536ce89c903d1e7d35666d98d591e1a06d47d54d598346067c7774bd797ae35647e24c098e721e9a55cc2e5197a1b5455c8bd78356302255cc2e5197a1b546ac8ab880f701ec5eb421384265f52703d49d0db5381601581f711bd042608481909c0736648484a4194823e6c7cf4dd9874a0a2c1994dd79bae37647e64dd78356375a700cdf71bff33342cd8ce29bef2c9c59a85991655335e06d80e71f0132f666b8cbd1f95037e06f80e122350a9615291669beb52f41d24df38d0e1a245914defa3ce4b6a6f5cee71e0e003c78b4de79f9e4f72019c03328ad379622984969bc7120423e8f209bc3018412d89f49b97008c3a08dca9bb306c47ff4dd7836e42a26e7c16f0af537365218ae1162a230c58d41a7834e3cf26e5c1171b5e3a326e4c103022d0f9e1f385269b8f06dc6c8819f20b536c636a9180947336c451c81991f6d371624b869f269e126c23384089b871efc59c4dbf816a04646dd4dbd832606a48354dbb8d4609f43404db7a1220f3487f4db59c7606647114db3835606640d78eec9b6306ac51cca3920c5066e0cd819d1e8d2a6e35182988dbf1b7c54d4aa195424cc484883d321fd36be07980449b5b3cf47ad86d51eb136ae7f6901d0daa405a11fcf7d1fca41948878533047d366e7f6853322212f5e6cd8bd71f8936a622985129b4b4ac40be4da185be59426cfcfc51e4629248594d9d81da01126cdc1ab03323ec26cccfed0326419a6cbd0cb2121085610a89629b2306ac0d881991f5d35c638c834e90a3125ca3e846508a221441f184c89aa3119434f849a88d7125ca888451022e11ac0c897632d464db2528c2df07ae294263cd5110c3d2e7654d8a6e88d7125c016846b2c8d2ac60d88d70955f06940dc8f0c85cb0b940d781ab1de9187e3338677092918461e5908280f75b3c36a8aae8067187c63c80b700f61d6c3ca8743258200cc9e882bb0e2e0cbc1409570806700cc1e086108d97098c4db41198e2e1c5408c46118f2a1e343688abe80670f04019427b84c62382019c61f151a09ec3688c79016e1e5496d946d0e8601ec3b9878b28e619d433986cb246a5834308964b08a2102401996a31aa20a82308d46d0da248d405b92db25822ac430886d50da25b3c5ce8aad0c1d2f5e0cf905c84f7187c63c879531ca1cf43a180b50eb6181434e97d50802122c106827b006a1e049114ba58f022b6a558cbd715622e948474c7998f205a41e087950f1a50949688ca89b1f51142674c7980f6187c3ca87430f1a1b448f395cd078251b48f386d10f163e1c33986cb246a295c5eb8ca913ea508436893cf0b1627bc38c8c79241a2fb230fc7950c3d36362c3916694fb5a8cafb461fa3ce1b4403d946d15b61b2c1788cec8c1705a4a128bd480f71e5403d860b2a2219dc8f3946d0c3e05a409596130052348230fc07b0e86182c14587170666040c38a870b0c3e0afa305c79500f6040c3a1946d0c0e544433b87170cce182c6c6849908a615ec0b18a7c9b1b19bc33b86790cce209c6544d7fa56e459a03dc79500f52a3e0268a8e94fb5bd471e4a6f957229f429990b5210e1b5485948bf88a25252152d6dd136e0a941d282ff06650a96b6e89b704160e92146c58922cd01ee36891e70e7a22fc146828b04fa0a44a1082a50ce61b2496d807b1293592c331c45107ce54da152c75b0f161a042348d44851b5bd43ad88bf23ce1b4414686a3054a1b247c38465039631d4c7397d52a1e198a152c28d0da2479c96d946315b50a36a36875b117e0aec3c6873d12921e04152869d127a258c1468c750642160c6a24949a3ce1b44a3682f10eb61cf43a1878b28e6199433a829712921144bb7857b041a49c40b18350917f479c45f92c115b61b2c3c086c92aae075245fd46d0e7a1d0c8f3875b0da22b6c33286750d961e041788297117e252634e83210e320d2c488c1f1122122fe3c08a6f08a215ec0b181d28cc7252424b43e5850e22fa03dc73d00f50c861908ba8854b1144bb784052faa0f9463a428f8cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c49e8323195e0b2695a82be84af1d043a187592a3a1da496986650cd61424269854b2bde4c1a11fc181057e07543a187592a3a07ee19c984d03a1003e13e84bc800b003c0c082bf03f61d64a8e82bb000a515400781fb0da200142b992d314fe57d4399934f2ede28e44f88a9f21822aa411f41fb801e060415f851f03f61d640028257059257d45468c7908ca1b246dd42c984ae0014a2a976884af003c002945503f61d940c085730aea01ec2ff8aab2bea31e416480052bea31e42b985750eb2003c0c0854f0a96074c38d8aab04ae0ba470d42c9868e389412bd55705161b941648256868f15d42b98aab0eb20a2c3318257068e1c6a2ffc1fb000a5154007807b03021ccc36f867e85d30a2c05b9537004e02341a1825683f70014a2a86d1000a3a442298a7f091251bc1f787650ece1d6400782e900aa15342a78143068a075404b8067006a07ec25e4345839a0d14269866f0e350ba6002851f001e0ba40e8451f87464f42174c6d108a651bc261805314fe12243ac8dbe800b1e040078181195217fc28f80050f02214400781810da225b4ac882e90c0a181c63586490c1e163cbb9496d8eb20aea2ffc759000a25b4960815d010617fc15d496d801e214439980050eb21e0415d959105d227c45288e7e90a3001400786d108a61e047848da901de05740e847d18ce219ec2694781800a1e0470e93d08f0354441fe47338996153c0e846f38b5616545cb45658e5a1d1a20cc181057d00160078181000a38821bacdad1b6107e60fc8da8801310643a34005801e0024002856506ea147c323c4cb0a9e07621bac0090aca29ac00288510da21cf400781c50386132c02c854b2bfe25b41ba86470f421e0426789870749191e0e284cb00b229ac39e81c312da2e7498787330ece191c96080830fa1191e14b8caf0cea133a2b2cdc10011001600480050a3f03ac960446b829229d2002c147000a003c0ec4005801e060400282be81874394a87851f0ab50016a5a800f0012070c0c085370da211ac70992c101a602cc0028dc71c22383c52c81490076231c3e985650fe60d5c16f87db255e382426e80c288d7114c068c0f90a21002600792870da200241e087a0801311ac0e6800f01a2033c06680c700110466228962c8013014c08c87670eb235642b98575011a1bcc4288abd046a4b0c2ba857328860e84109800914de27cc70a8c2d155a1b543238a9914ea2a02379c053098212f42ad826312e503466ac81810da2034455e878d0cff02cc7078a59147a00ec1eb8c4488d74aa4007c46b001e188695a866b2d465f0c28e87a329c626f41d2446b801e388220cc70d234a156a139c2731b6e44320fcd2d3057d034607792da801f003c04f81c7039607e47c396f528e628fc06841f9801e071c02986d10e7a1e842b9875903f2027c1dac759074210621bcc115248107e60c2851d23824ad4b518981134e1c6c2ad842b0ce607e431b400f801e4b0403886d10e7a06fc1bc81850312147495a96792f9a26044d3867f0f4220f40fa8a7886f3003c0df81bb06f21e341da4379801e4b046e08a6b01061b4439e945503761e843b386f30e2e1c641bc97050ab611ac33a95ff0c420c8414b4bc389962e7487046f3837e4902213c5950b56169c647400fabd6003c95a86772d4614740c4875d0e7a0b363d189b8801f5d9c39e800f14d60b34265854b173a1c6ca1a84cb084e10843794b9d8cee19bc26746f38da2132c20784a103920e9c4288ab92df62e74379878d261e54546168aad0daa30e41eb8db28de7132c02c86d1054a1e82166c00f2ece29ac1bb82cd286a02646ec84199b920642166c2cd001e5d9c55c89f1077a0f0405986f3222d0b36007976714d60ddc63c81172e1a003cbb38a6b06ee11aa03fc75f2705003ebb381c9001e114c368873d178601d4041851308ca1064210854b097e0b343ad878d127a084403f871706650b361bb87a10eb21d9c70f82cd29465c1220cc4530106144c23284190cca134a5e1c00f0e7a5d9c0e486d1178612fc60c83770f421d643b381032e092f0e007976703924b0c2ad87190a4207241bb83bd069e08cc01581908833114c04180750ab61c641a7824b0442198c4b980990599003e00786d10e7a114ca3782bf0f1a1064372917505ca0f2c78d46e5816632c220cc6d10a120afc34f875925b6034c040845328de072420c855b0e2a351437282e51bd60b2c5d1c2df156b2ad42ca85a717592ad65e1859b175d1b964f9921301661b948638fc9174640b220cc37705421b4428482bf0d3e1d64a37842b1026351431986c7083237ac17244198de64234059c0b308322cdc2df8b2a883316f42e28b60801f1cf415f878d001e10640d58bd2883332c42ec80b396d62cb42e58b56801f1b44284847925b6034c229946f02e614dc1c38377039227cc007855b0a2a14840c8808f083202cc0d581af07ae3bda059c3d705be02cc2ec8e1688330b9420c80b3156a176446392f51e7102ce5b58b07165a2d5c2e584612fe21602007c37705421b4428482bf0d3e1d6423c92db01a6114ca3781730a6e0e1c21588131a8a18cc36380b30de606ac0d78eeb1dca003c77946f385be1bca059c2e50de638cc55a85d902723ce405987ee9c672dac5838b2d16ae172c8ea4db1a30a36c48884e2fa78607dcb1348c5812a) (ReplayFast.packedGroup 6 0x290c53545d78baa17642eb90ba9117178c2f2918a8653082c194465187f607e42d685a7072a303a2b5c6d1214a45740ac88db22b21b9c8829161079e091c22392690ad623cc44587b1113620cc3284a6ba192178c8c94a518baa17648514a49a14a178c8ae4a438baa17648624a3f81ae3a949f84a158a7e4122508cf6d1a2927d61c6838b16d127cebcd979318e127b662784d7188d27a68029133062643724e2c69724f919a633485a50b52325a334ccbf0b4634aa1ffc02507fe2074725449f8cd2127cb8246c395b6051c3618ca0937b41d40cc90c88dc31b84b6849a3804a120c23e8da69343051cb844987858a2eba4aad7851851245e63783ab1af1244622986ec910b114c378480f88a23792220c025088210d476442c994662a141fb89e8807b00f408182c88f0f35b41fb8cb2859300f433b82c88b9f48ccb26457580a6016426544c3845e00d2061c2ed05de023201ec26f0186597406194b5007a00145498d191aee16646a9851d074a268495a403d84de030ca5a80c3000a59742618d2b122e597401e44c3922e030c002965d0b4a62ca251c5b31659030e13780c286c71c8c60340c3818653e41b144738ea61cdc9a692b887eb1a3c1624363922e0afa1a2c6952f510b361d49826854b0d8c0464119877a051ca5040c381861e843ac873d0232147495a847508e60b3208cc00502322d9c14ed7a51a3109d62d3829c8233001408c8275053b16546874275800a169c08ccb430b1e2d72076cd190b6232ca061c0c304de1cac9ca8df481870afc0c0818b122d01865758b0116822a0c5694045a36e1f7201ec5931a1d001601e8103007a001433b8045256a32a2022c02507e2187a002c0050da2114c7d0806111fa0112030c005007a09fc081802507e21b443d088450c0a181c3858911008e01645458a9c807b018415288fd130e0a9439580610eb2030c01e86cd02320d1406786cd1786132c267871900b211c44dc403d8ae615d400280c3054a1d6403094fd0e560aec4c3828504fe0a1c3b48743249200f4076841704ea571c0a3880e807b2f0c265854f13e6103c55d976f258600f48e084a10a6e1e1c1d3834317320a7465e8bd71e4e11142138a0314222e4495788a10b3e173a14ec6d12a2a0a744aa8b6d09ca2c7c3d48b1c853b0a742ec8d9e847f0eb41d48b1080c30a9400280610f1a0a1ca714061854a1d6415d872b0ae60014a7e80c3070e261c14284c30ece0e8c1d0827f2faa10341fa80610946268a030d17517ae08fc1d5806087eb0fd4251c51d0f461614b518a1510790fd61d389a3197a2f5c6ac8f270da62fb4b8282c100c208fc44289f51bc21434a0385df09460fd24d1c9f101663d5c8be8a492029130e6e284c2930f15cc15280c3000a1a7c142827f2faa119a487d0e52da1119e233849a917f014c6ce44c39486130c5708b1a8eb719ecb8242a5818600143688987050a0a94b7a87a129fa32a40c095eb117d0a964c386d1121e1e843a1875b0576268c02982a493470014368890f0f425164bb4490f800a1b44a2c8987050a030c654875d057622fa11fc90f047e137c6454987acf20afa48bc0a10749119e233970a917f373415f88bf2569130e26190c10bb24642261c5d70bca4322061c0050da2114ca388fa108ca01143ac80c309860f92061c6d1000a114c7d0947108ca051c022869f122e03ec4c3890b04a2492406182850939261e03a805923c60bc24b6c55b0e32633c0e842b7856e0b043404917a7124ed243ec3ad10fa5622022c6d1000a114c7d089171f0e1e840a380451b82075a48bc6d1000a114c7d08917237a0afa48bc005127a57ac13f8962808b03ec229805309825e3c022491188a61c2c2ba80190e8d243e272823e90fb472443e4877828e28123e7c7cf1fd919a6334867b0931214604a86de844b089442841a7834e3fb2428d0ff079a4432407cd710ab51f46082952e8f0f4c1c2654781804a0fc4a3783fd0a111d5634d96ee8e6726bc1a646e581ae079236fc0e5101d1b2635489168cff1d54b9f462b81ba2a42310c69310ed14ae025852a8c1f0e349a945ff829252222a5c44f121d0fbe23397d286eb1afcc1d424b849624421a3c05313890d1623683ee863f1a248e543198d5a5bfa062c3bd01890ba606e862a8483090497242578eba268a11fcceb09b232da0fdcb0b0c7a31da0fccb0106322c1a03fd1432245001600288ed000a07ec03f80eb28cd01fe002823f03f607e46d58d9703561d0470c85d9167a01fc28e82bf16ae4b4c2cb8b1a80ff365c70c85d91d1a01fc6fa831f0e3620f43ac82be80ff3a34be1807f16ae15fc4f641f98da203bc1a381f8847f1d0c00241fb800a07ecbd68dc10e863a343a0946700e2095c15f875d0a3a636c4db41fb85d208fc00287431b56365c0d580050e86365c0fd8345260e1e1c2658375256a59e470c866b0bb2538cbdf43758e8602cc70c434581321d0c74687410ae60ddc19c883d057e06443ac8dca83f700143a18e8d0302075415f875903f50ba611f80050e8618843a182bf04af37149698374847f00140b786d108a61d0412b823f01ea3a4453f848928de250c1f792b505d20264a1a828b04fa07f41a281d72d86043c01a434586ba24f2174c1d503a215342a787d1068908fe368800504ae08fc0a382e8868f4704b3c850885d3)) (q (ReplayFast.packedGroup 6 0xd14507807e868b1bfc442857b02d2382c6ac834512011bfe3cc82be8cc74adc4c8451f813a03b48f397250b1211a4c1f8d96813b03b4a368a570aba198c04e8b6b16962cf45b38a0f16ae1aa439c85990eee2da447a88f325964aac09981d303a20e9c28f807f02de271c70c451f967a2d2c28b8a570e861bfc1d18af1279a1ca45488b06813b198c0768a57141628e496991e7013a147c4ff4a39a8da479c52b8ca9137a28e4480885f2c26386a505c7a102061e843ac866301da479c52b82bb013a5b3c705890108ca282a37fcd6d0dfd0276b678d591c1602e404e8a0a8cc703b4c7286630e562574549950123ce36a458d85870a465becb92858918f236cc53b4a938cc603b452b98e523ce1cac3ae895d057626466ac8db30b11257638a8dca8cc703b4c72866316d62d2c59e8b6716d21aa439c86870e426254583899112ba0e9cc4b46638f4203b452b8a391b6a23942c340ed81da198ca7c82be8cc703b40b9818b0cc62dac5a58949960e183c370d4f916d1198e07694f901da295cc7291e72bd62524506818b0cc622142bd816f15420e945498f6d0e32148c8728dd91bc9198e0768a5731ca479caf5894908d228343a1873d136e161438c98cf03e207dc33186e123e92a4e0c5875d18d925260c59421136e2b341d2869704c652ba076d5eb02e6295c4a480ed16d62d2c59e8b670e721874583818b141e2d5c2cb8b1b0d3e4b4c3d2874306ee32c230ec6a9125a2bc49ca83a30e864e5a076c94901da187452b8a92957350847934a938e5657ac7938e1f29d51876076894914ae1872505c901141633aa30ec90119d61cacaf591e70c3a1a7c23287a51c3e0b94505c2df2712282a30ed5eb284236a455c40ed929257ac8f38a5701da5fd471140ed941a06240c589490e561d64af591e731ca295c3a196a3136e03b4a73869f08d20e1c2c287190c3a114c6f7857b1c5e616c0b18ae12cca2a4c90098cf1b9a07c44b14ae18396281a549c69f0eb205cc0eb966509a60e9c90086a5319e08640f8924906662a4c16f8ae11a3a30ac6b7811f1fd52b863d98d3d161630246124a93971a2e045dd8a9317a11876234964b08a21872076d5eb284236a41728cbd17ae1b54076494992922dac5a58b3d16d22d9c35487390b321a1c3908b57312a062c5834949857e295c8f395eb0f42388cc72818b08d2375c5708585074a0a2c38687191bb20a9422989489bc751b46f14a81ac72104c5b2460f8faa183c5404a0d819228344c04345868a57d26f2c4692b55378e8f3857b137661626e3cc631b8e31ca6f0c2a10c66071c04f87328c3b11a4291866308120a2c30e849a9b9b34fc6bc91d718de2f34613873b0f4d372e38b89812359143e28797109b9308a4aed4c6d972e0e923adc66b0ce61ba2319c4cb089a31b4150962718b218cc267866b0eb5323e6478cfc9b8f17346254dc59aee36fe2d98d18942f162c50b91ac9b6f1c343a34d6f9ade35d26d9c75d0cd619cc23490f69adb35b489583d7220936b66d68508940f281c3994b918baa2e4211dc23b048a43ba532c02507e229926d8c245048e44b26d6d787289d36ae04480810a21369e02e89649b3f113c9b04d9d889e52523aac4090eaa4d826cbc66b0ce61bb24fccd97148a365c2d189f89b2f16942d489de9adb0f541e990fa9aa71e943d046118cda19d437643c5878a427c30890929a8b635488383c92219345637387a0918b2314a7a93f084f71d74237827b138931e663c8b6a99d763846bc4a0b94162f42659d63516ad042604c8108991f047c60a4c79969617345964c6b99ce1dda622cf1d0346416a61cc1af215110368a7852d0a5e3fd2205c40d0816022cade4c2d8dce3e8260cc46129bd2e4688e85e3211928ee0d88a3a942b2e4450a4bd38d3e5d8a18ec31d0a112f0e07a942097330c144564b978e5e50b25c8c5d50bb242b2536ca6d1001095e360825685ab08b416a4b6d9a4e32ec9dd8d7c86cb0d9438586670ee20afc1b28abd93024ada55dcedd0bc638ea54ec6a92fca1602549c73912590d96545836495230bd41c4972295171caca754a15a15e178c8b74365857e29ac54883650f420afc54e8a93215230c48af8a8b07562aec4798a15169616cc67e4a15a29a1ce450a8ce724952aee8da87b111ba06645b38b3d153f1c84c3f4a15ae4a458c0e48a14953b35046388d7b1aee2da439c83ab13ea1aa492590a911e606648da892d2e2e30a45e78a99ad5e26da549c9f52f312a461b287a111350d9615f8a6b06c929d63908b3c8ca30834021456b8e4253621b2c3650ca20afc4db826311b629d46318c7318e2312c2e69163160e16d42d9856a94eb0afc1b2865114ea30c44db826311b658fc23497970b12261c0b985b309465f2c2e68b4a94eb0afc4db826311b60d943288d411af633a41d5931d16d245249e990a511e606648da8a7495172c1c542c5b318a92a065788a799eda2d8a4c3cf95130d29d6b8b97b086cb1944be442a586ca0a9237fcde32119175e2eb86fe94df0224c184651857e1944535c18b12b9294613180348ca31944524ca511491290e12392ae878f0cec3a543c594860f1c1e29080948742541e890849117463486285e121811bfe44586ff2185236e3ae92a08ca30afc46d8697136e5684105865091b711a42c287190eba26dc19486509137) (q (ReplayFast.packedGroup 6 0x5cc5b5826506da597c60c8b2c86db1a8c5b48af10e462dac39c8b6706da1a1cbc094d8909f2604bcb482984362da458d87c5031616745ab47c584362da45788b6b16961f5458346e183165ba2331c8f311225d042c045398316557445444a3873e531a1b6cce70946119446b421b86da53bc10d452987662674a72827180ba09c222fcbaf1922310c664436d84365d3415f42c3a2be412429f916284370b0ca7c821b18aa5e9c10d82c306da0e54a218be486db0b0ca21821b18aa2f9408f87290586040c6378c730e56318c28b87390eb201fcb94836d0b62310422f8b8d077a52446e3900488bf493447d87b905be14a21b6c6a1020631cc63187390ea60e9cbc582612e1e51246e38c4b0cc62c2c20988f52e0218c496582f32eb1086e22f8d1d04360db222fc2c329f2086c37082c30436510c1c5829d08be14e2370d7a119f9117e1d586a90e72493449688f302ee264c684421b858653e410d8d1d058601fc6bc86e11a86145c3958757288630ac17a872908be2f44c098d750c061cec3e288292a4a213a370cd1d0b6232da22fd5252d01086e10d94f90585086e161845f043634fc67e86a9071624bc1d5981328861b8460a892d05ea1ca40b987070a2a471a497c72b1a7e0eac1c58759193e040c35082612e1e334c28484d9125e0e8c1de9146925f0eac64783bd2e52400a10dc45f05861cac4cb94e707160eac10d48498cc2284a10dc739020647dc352924b11ee22ec47994430eb25244c0984690d3e0ef410d8993184e30945fe87b530e20864611924904fe0a2c34682d084371ce492588f3236a23dc432829f1a3233246038d171466275c497892d1362104c11e866104ba12e410d884894730bd439483ab3191265e16186a10206117c130970f077a51244cb835d0746216a4cbc3ab19ce1ce492588f31472264c4cb8d18947330945f997c531c62ff24cbcc911992345c26c98e29327145c4c8445f858601fc251978b0e56117c69f8bbb05be0e2c12d940b0a5354941ec445f8e725e2c25182c308be492c4798529175e145c4c89443170114a639c84a32f16492c47991b507165c1c4e5445f8e725e2c251807f08be2ebc28b975524962e044c888f288bf5e2c251807f2eaa096c39c89e32496309c4cb89932f062fcc47b82df280a1964a058689114a0f7417b82f9301a0f64294976d03be077422f845b0492138c8e94a3399fa28cc2e689b72d46332401789f784da24ea4aac1772dc924ce6fa89fe8a7b0ef41308933271114e660a8c1b13ee286a161c2c30a7201fc29e8d411af6346c28b873912aa4c5c6b986af0756492c47989912eaa30a24aac739179e0ebcbd188f3236a5d544aa4375881e0dd24aac9f312a9261e35d9669089658e229ecc3100fe5d5429c853d262e1b841d583630726261c2d98f94930f59dc9ac82f50d5e309229ec3930b66261a29cc07f0a7228e463983bd1af235ec34383a717a25a3c29e8c2a94730b0cbd78539074e28e46bb8d410e72493447991b500fe0ef41d3853d12a928e652083930a720ef469f807f0a7a28e2520c3930a720e9c34382c5077a2902424cd1719fa3324509884894832eeca5687393182238a48bc0cf107514f63d0938e8a731e84bd7807f271e0e948b1914d22be3a9c48b8a411a8631cc6bd8c2b0a7214f43438a5694835ebc03f938f074a45347558ea914820d840968fff07562f9408f8c5494af1c8c5104a4180fe1d321b1c72106c528e66bc8c6f179a30246134a0dabb65d8411784231359282e396874a851f0e9414749918e522a424a4d3d1074a3642442c6c105d65ac2371cfff2152064c83546e18e721cdc69e4045875e011423b466398d64ae439c8d3c8c3b4c64848451f8b3e319a251c6a92761089e113948c86db166c6ab42c398aa16cc63842c187560db494a410fa9420e9204ecc391e8d01fe03f80332cba2d9ca5a8dc480ff295c2ae807f013a043c5a58a0f16ae0b048f3946d167a16645b494f916d61ce45b382f10d52473498d813327010b060878b4b013a2d5c0b98b3d2bd60b042cc86e085832dac39c8b670b322da4395861d29d60e84583410f80fe295c16191e728da043ca7c82f1239a05746ac82851b21043e16194f92bd651b48f398e505861cac3ac809d00fe295c08186a10582058c0e481c7021e15ec48597791bc61144b828191120219cc04c849915710b06161872b29d60b0c8f3807f28da0bc4395809d14ae0e8435081030eb20ed4b8282c131750b0e15f809d89460b0c59e809d0aba5c945a58b6b0e7231e4596925511ea4b2c917840f1501128e1618b4b16d602740b9818b12910b0e8f38a570586161c95b88e50cc50d160ea833f03a10b0e04e94f92bd628348f398e5013a1d7403f8a572d4626dc1618acd04ee50846d986510dc64394b2542c3936e062c1d280ed0646258a076c3a505fe082c199409d80fe295c2ae809d16d62d2c5b3873923ce51b459e82f10a2e03b48e6813314ba618c63c935d18d503b659e86a902e6062caf58b070c3a2da434380ab8e42625204ec07f14ae02748f3946d05e247340ae8662813b01fc52b8a0d013a02ac8f3946d05e257ac3ae8e23302647dca488ce5058637bc5208cc9094633a204ec07f0f421cf4c7291e728da0bc44db94eb04fe5c9a03fca5701da027428f86ff110a15ec0b1816f03a2) (ReplayFast.packedGroup 6 0x84c39a9215241228d487382cb0d9d09061d58d27128230cc92a88fb0f7223d496587390b9a145c2a38659156623dc988860d0d0a1c9425298c917b20bdc1de96af226626541208b6c8ad70e2c1d58cf3199a2504600856b27c2233c10c968d13c20ef467787a9236115ae31e8f6d19dd0ac601582b116161abc39c8a210d0e0e6452e85cd08264954a6c88f50df21c8439192cb17c65d942a242b180560ac42b585a1146515ae1c9873904021a1c2d082c50ad60ef449794a102ba08546fb85cd29b21c8438f8d0a8ad71ce45d6856b17410ac6158839313e617342d997cb0b6a2712158c201056121cea808c8085630e4c34382c50e720ac42e6925529b223cc390871f0f6252b41de96a308620eac8a49169074a104c7b68d1e85631a1c39c82b1015628041d58a9911510ac61d58788805700ac15888731a76353c2cc8d0690e721cc487cd390b363412439c87311af168469b487390e6168463048738d0e0e4c16294490b422ee2158c2b110cf353c273c5b31a0d0ac62738d4d18ca29a466d838b0756219c1588ca490cf1a24bdc825b3105139e27386358b66340a273c4e70c5f16cc62844e787321a1c1629449045b16cc5d5402b805660941168cf918fe362c35584e71ad2171c230887f112a226443292332e362f8436383bd233208c4130840f31960b6a273c22d159234bc2d882b1198508b611684e38b66317a116c22d08b512162d08d6688b716841b7c5b31a2508b611682f98b6634b2158c6b9132a08bc31c422d8b6a0aa435c85b32a0206249b285250d0e291c5268995045a2edc1d482b12d1e348c4cc8c10855316cc64d42598b66333a015c21b11ae00aa0bacc690b363172015c7390c0e05d44e88c4f18fa317435a85cd0eee23dc452859b18d21d7412c8c4726ca2654a8086b90e321494291802b045a2e3c1548387072a0ca45f442a993a20aa44cc82f8845b1b1c116863a85f35a4c0ed8c770d0a5db426a85f5121e18d2154cc5d074a2fa4a9d8ffa84b3229434484d905525db43638b8e82eb1ce40ba838b075637fc9e988f711e622448da887f0e0634446b28993183e3db46ae8685094a2f1c118887282eb0e2c1d5817519ee34ac92a894111ee23cc61a91b505f232fca8081732e2e096217cc4591eda3604c078259a8922f720bac3ab07161ce4354924d11e646d40ba845b05f2540435c8173125a5c5c1b7825923322e0c4bf899504165a9222dc5cd0e720eac92688fb0f7223d496588f7114a2194430865908b21a2426c848505520a9c94d97b9094a605443386c705c20b8c12f80bf176a1f6428b854728a10be639c83ab249a23dc64c894117ee0be4a248b9a85f3489c35483ab0cb248ac252821913c25bca0bac73907560e2c50f8ccd128230040ba989b132905d664494490d12286450e83ab249a23ec3dc88f3236a23dc452838b0cb218bc5d382f705f20b7cbb69717301a5b5c1ee83d909ce138c0ba845b049207748e944a587562294913825b05be5db4c0684a52ca1235e46b899694bb16cc62449979442265c520c5a10b66314a510c5b318b5265e5108a4107320e9c35486870e720eb44cb85cd29b21c84a248b88932f265c5c3456b8b9a15aa520c6bd11c6468492a83ad28922e1a510c739249a23cc3d886bd07325e7439085710b6a26d44db8c3d005600bc4cc49c582e6540464b48d791ae0e4c39c83ab0b4227145108a338b66343a510c6870d524d64390871f13eb3db468549c587261ce44e289f30b9a46cc0b995010b6616d464b49f38b66332a4e2d4490f11265e118968c92ab3db46ad48d791ae24be1d585a10e7222a492a88f30fce23a62d98c0491af0e941c9873911ae0e9c45485cd27a646cc47981730fce54042d985b517dd22a61c988a891af0eac1c9873922921734454c8a92cee0bd42d98bfa91531c843918bfa90ff171c4aa48299cb6307c1c78bc68f8b307c4f18bc68f130e4c343924d058a23cc3d894ac8ec7173402246bd873616cc5f1438f871e0112317ccf9280a2e9a2b8c7210e3e315a10dc21b2d0e01fc10d86bd077618bcb6e85708d7b086cb2e821b07821af4317c78d0c5d1af603f8b670d7a2c1c4fa807f16d21a1c5a58b650e76180c5968b3d0e42145cc3f8a2111d62bc49cf968c8ea31cecb46887f29411af610d83c128e6086a13dc3a90d7901fe10d827b09da01fa370c3bb0c5f1e2433294e280ff086c13d807f0f1a1cac9c7893284f709ecb2e821a84f7086c13d860fadba0afa1b6d7590f6909ee10d827b06c70f0417d968d29420d7456d815d04960cca13dc21b13e60f04b7a947304f60d8c6df427b878251ccb7a827b1a8231c46148bcf1a3635cc17a85170e525c0441b95ca86c72a141b186870ec6238c8ef88e906da16cc603436d86da572c5dd436d85ea572c5d7975d179509ee3a8875718e1086e13d94ef04f653e410d944304f5086e10d8b0715e22dac5b38b4b0e720eac92688f313262cf213dc21b16d232cc13d86e106d909ee10d8b691966086c583836d0e5e2da45a5893916d61d74307862f13ea0eac3e28c7912ba11bc4e2826704f51f1693488f30f6220cc53c462f84362c1c5b48b6b16961ce43178b668c1f086c0b98b0716d22d2c3078b6a8c5f1aa43438a7531290db61b696df0f890db610d8b4b0f8a062c5ab851b141e24e4317875f1052)))) (q (q (ReplayFast.packedGroup 6 0xe9475381dd17be361c6968c3707521cec28b83f483bb1a1c0ee8bb717b62e1428b873b14ad077634383a92d1e16cc608418d87260eac0c680cf0d9a0ef4759914d1d620e94130938b2d5e0f94397835d1022256a0c6c393031a077424286350e6e1a1c1628bbc83bb22040ee88d6831b1ce4242820e808b00ac08786c500be011417c827b09b90116362822d0d8a181c39c826d0a6a1d74237938f05760112087c02b0436077c22d818d0a92043c44088d7055207761d587370f11043e0ee84850e6e043a22dc02b00be1b140ef822d8c6a09ec11641df8056086c22d81df0a930174c3941df831a077c2a4873909c1152610784e1840e629a107c3ab0b4216cc3c48d0e83bf077439c848483bb0e4c25082071a5a2edcb488a4b1a52083c34382df0752208442188cb0db248e41ee86db0b6a08f432181df03ba01b2242c393124e0eac92585b30f1223cc5d991b52e4a05cc4e5445b8d8a017c270845b0e7212142d08bc888b7017c362853508b5121613d84848a6b0e4c1d587d50f12168460e8bc5058a1a2c4aa44e180be1b143ae846f08b612e439c826c89731b14303804505765d5222dc2071a5a09ec5db426d87561f543c485b31819017e551826c80bb0ef48df85250a4601744fb4045989a31d44b1402b843600acc3d802b0436011402f4201afe262c416041758b6a32b2022c0450d821e7c8b382eb3079017e10d802b008a08040ba8201043600ac022805f17c2353c67c8d6910fe226491982b1b04a5c6a02fc02b056205dc72d845b19b62f0423087050716017a22dc73908b621fc44b88f907564f4a22dc84b174d0ac610d8d390e7220a43cf89cc8403086c0158201008a2902100c0450402116a154c5a11a75080602282010f3e1f542d085b3139a3012022c2a9008a0ac42a4988a856301142a482a90a6a01141548549077a0ac4c1b8d0485634c5c3cf84b90d6a1734158845907564f4c43c88f68563173435a8c9919760e2c1d58517082645243a883a4808b0aa40228c7f18ca313c5c798870e72173491488f5259623dc43283ad13a21e7c2708c5d188e145c22c869705622c2c20992ed245e12c41ae855d09aa2fa41d287450bf61d6c1ca91490e1a06fc2c54045855201142708535adb634ba022c79f09c214d42b580450b623412022d8010b8e0e2c02245c78e722ed41d593d311e6264c4e68b82808b173439c845904b60ebc3ee804511ee23cc913980f236a1c0c458868321be273461983a5185e104c99f935522a915ae6528b9b0e7217341c58045139a2fda29ac4e1097333342d88c8887eb1d5c17a87291e5d0ac63cf8535298226244738361027e079c438817085530aa41fa854905610fd6154862f09c60ac434a98a526ca11a435c950109fe1c34291849b2aae16cc5c48c49136a0eb42e689951f1a06fc2fa90e5041a58aa158c5b50b6630f2154c2a9056215242da84b885530ac42a483f5055115263ae936508d21c54b4b43f58f3e13842da83f50b9a16cc1c989df2f9605cc0cf89b7137a406c017948687eb16cc64042b1856213841fa85b517290fd627082b107ea16d465344e18f3e13821fac39307ea12e62d98c8c85630ac425c84dd8b662eda25cc2b10726137425c44318c066032158c79f0562138421882a98b6a0aa22a2c83905990ac615884e1a6ca11a427f97fd0e1a1c642f981e92c6e468c760896085630ac42da8c8a89bb17342d997cb0b6a05cca808b92897316cc5cf443187261ce42d982c513c61734347868b23aa05cca8082f799260b2e7b68bee8563096c1c987390d6e0ebc2d982c52f461de434788f311c646d446e817310e502fe902842e8057086c4ea802a8157086448d402b817e219c05f802b0156243c6a68c65071631946828d4b0c064c845348cdb0756493447b88f3236a0ac42528bc1306e26dc9b296af0a2a264460b42b18cae1a246528259b16a5402055c0bf005602aa120c8e323424ae447588a511761cdc31684a7302902ae05582018b4207ee2d98cfa815718bc087863507261cdc34382c50d5e180c0558a2b175662fc52b8a991805043e2d98d00817f00ac0fd82011b1233e45618c7f1b1602fc0878d68817f104c358873b0c06146c2e3846110fe2254449886511764b2c25c84b109c223642a285490da61374322967311fe19fc3ec825f017d043e0fd82010056086c6978207304a33e46c484130b625a8c661843108d2540412091572c6e06ec0874241a17206ac0cc85f7202657ac8384201805607ec17c84e308b6080412c4215a2aa454c29f903e840308041c985b3041e22dc10a420f949a46d43d89641106661fc6088d230df60b344db8bb7041e5c9a10ac73b0c0661c46918f6d149a1d743438c1114ae14545cc89b6840316cc69441fb80560ac40fd8c7d19ee361420985cd24aa23d4965838b07561ce4695922f12821574baa8c3483f70ac4015820102ea313c58584130b9a274495c89d70c6223dc0fd821910ca0a9c6239365132a1c6448d42018402085472d87390eee23dc47988bb11221ce41d597111ac2338cc388d5d1eda34444c98c1e842b15ac2e6925511ee219445d8215082661c43da82a704320e2c1209155074a3db4b4f8cb9154e2652120d1f30d721a7465c4215871615ac1d58ab30eba349c4a08c330e5e0d7417d895d0e3609046be821513c2) (q (ReplayFast.packedGroup 6 0xe6e132875f073623ac45283b306063b044cf92571792358c0c186a71abe1a741f388ac88e3267c6b3440183f60dec015821b04471b14b9c83b30606088c8738dc911a90dee1bd821b03f600ac3af879f0802108e4d5826b06160edc92286cd10220c0c9a383e508da24ea200c21b0f3e00ac200841d8b420ecc1818ec1133e28ca200c37b043600ac1d9929d09c20fd6015881b07664a742d0839907ea16cc5d643f5875a5e742d9872318090dee01581fb06e71b14b9c83b30606439c94597612bb60dbc20e822903060504502436faec2576c21184c28483006c01541fb843600ac00d81fb04820dec12081fb080209040fd802b06e6146c2be8e5b06de11841fa445ba4be16021fad4e127950dce12081fb06e60dee2be837a86e709040fd8401048207ec015859b176a15f472d8df70a36118439c922911e622442c081732dbd0dbe2be8df6848316840fdc241005607ec1b796ed2e9a35a472d8bc7075a0ecc8b9436fae9a35a472d836f06060edc4d58c1f0ebe439c0968d11023e406a1b7d74d0ebe0ecc4ce83031ad22f1c1d68c1f21ce04b4bf68d10869b5d5c4b142a789fe1a5424d41fb80565bac0fd802b2e9a0dba0fdc2410056086c1d9974d03f60dcc1fa974d073223a492a88f30f62173463d85b322e60eb45d68d0f05d61b04c1e424184825bac0154241843600ac1538240855b0e1c9184241b1ea09042be8e5b055a0d34200c57d0f7e34121a6c46104ca146c3319254855b09042be8e00854f086c01585a1048309041c38399298e0e5460f424184ca0904ba28d6919c634e472d82a7195634e492a88f711761ad453d82650f3e35941568bc713560c2c1db8303251646bc92b822b146e00d43638d6130e210046ae42ad983e09941d682df2d26080c0ed835507660c0c918834d23d227a413f8cb0854f35a422c925511ee2294432879f1aca1a2426c82a727aa5db42078d6123322f1a120c37329560fd438094ab0f3e0ab422d83b706161ad413288e32342495452a8d370d0e0c0c9459449235e495c1158d35006a090431e8d330803100434e42ada9560ab422dc5b31a1e0e6c60242ad91d6238c91388a5234249546098d3717721c8c34383ad05be5db4364967b09560ecc1818355055a08641a543f586e652ac6fb4373ae9a459a115d727045609fc8ee82d0810347a48fd80812f290d161c585c914350be6af5906685ab0a84a6142218f22515a015c02b0442086a158c73907560ac49e9426d84da331a100c5cb04010ac64c988f28553180c239427b8f3609a63958932845b05cc16f83a92e2e20e48ef9227108248ac43a83d884431e6c3959443126508062308200818f611cbb6405d84b60ebca03404599c22f143b18c1c805700acb438045018e00ac10d822118ba5b64623805d0b2e31a2110c045018e31fc10d802b171e622c110810f18f90886063821b005601141168b0b075a31744e882df0f5231dc110869b09e24d944ca986b0e3247cc97c80ab0f6508b662e89d10c0e1b144e482218b3631a2063c02b2d0e031a107cf47034641aa0ebc26905a9031e01580c70a92086a0b8c1d703aa0504b8640c7843600ac06384f122ce086c01580c709ea13e423781710be237048df96371b4e595a0b8c21b0056031c022846f09ea13c427c84f71d9a05c4107938f074a0884a00965712ca014c1a24221a8d24e3c5e18221039633b4269805912ca1d32107c4f10af25c94a128bc3159a27341d2417189e217acb9291bf17861c34baa874b074a1eec56640c7843600ac0228171018d077e1078bc6818f077c2f981df04f622ac0f48575018e15dc4b285650459077e13d88ab018e17bc11682a903bd09ee2fc88ab018e08b413d85f485531cb42ba874b0dfa100cb56896484f71cb43a1827b1eda252213dc5750c66072c6f041718056086c0b888ab03d211bc2ba9725237e5a8c4db9637031206ec0de87190e665284a8594d106a60d7c1d2867503e20bc446f829882e300ac0b8821a84435084a9d877e82e315d40b8835f2e4a46fc4db87190442633a0b8c0c70bea15d44b096ad2d463162063c0c702e213c48b340c7818e088e36297391b92276c20e9760818f17d40b886c52e72181c6e48961018e5ab426794d1084617e433d8471135e1cf4b82871b03a2044cb6041718d8a5ce413d84f50446276c0b842238d8a5ce4111417184f613e427a82a90d8a5ce44b28dc9011a04fc0b882b109824f1c4db42b188de1d740e884b92a750aa636297391306088e4db82232bb509ee362846f09921074a8580c72e7225946e489612ea246fa136c3ab06e508b61168be117b22f045e3850f099908b6107822d1b120ac46c18d8b10722294353422d84b64c0c99094d6841f35a46ae8d650f5235820fbc2df0631077e0fb83a90716083cb8d923303be23ec6a592751a9d083e6b493212eaa1f120fbcbc70b3e2e6a0efc1770cb607762cf8cc2808b00acb438044831b096c1d48da0808b00ac10d88ab0089043e3cf84f2808b011401584e314420e64520846f021e2c2c0c6987f0d7a1c842b882fb06ba16d44da97252d4626dc61e98cf305e07dc34d8219295a209c1d682df0f6506360878b0b00ba238c8d087372f6a16cc5c4410f94821b14b9c8a0d2e490116015821b021e01140c696d922ce11bcb519860831b063427389cd0726) (ReplayFast.packedGroup 6 0x59d46a4857b141509b63ca878d0e86292412bc60f0749088e0229687078207540e992892aae47a41474129808a2b6c1e0947303be1e54a86812904ae32840af822303d5095ea33822381e203e4a3141dfa8ae01120bac5db214504a609480450f1a1b841344129825a07841ca80450252077c0ba96dd074a5bd42d6822318ca35342868bc08447174c284825722b217041118c4e84af27b4239822399ee14345d341dfacba01120bac63f025904a6b43804481932afcaf64045808a03242d68129008a2fac0644129808a0324094817482ef0e2c1cc8be882eb16b42d38c0e8253011406481752e9a04a402280c902eb174c15f4129825201141b980c8825304a402280c902ea16b42d38d0482eb1ce42d384690d2e16b41bd8a45176a213c12b4129808a0e941ca80c903c2174c3d090a9025205d4b928185037e5f7c0de81bb2a1245347a38f8b209221f47ff4175808a03241d285d30f420e5409491630b863aa43ae9491044504a602283a5072a03242e987a1025214248ad84c90b86458a094c469008a0e941ca80c903c242a4aa08fff023e078485496370b5a45341d58c5c808b01140ef40a980e23a12022d4f90152109ca748044815314a4022c045025202a42ca8d3a815304a402281750152134a0bac5951a6d02a60948045080604a402280a90b2a3182054c3950d5204a402281e105ea1434054846502ea4e245dc41758b7e05dc16040a983c214341d582f5072a1aa42e9890105824a540bb88f711e623ec5298a4f19a246d43dc89b107b602a41ee4129825201142664129808a04a42d38d068253011409485a7180504a602281290b4e3142094c69f0f4a040c1c381e10eb2169c681850d025217144fd9491198904a628686a907560bd440f82c111ee23cc47d8173236a1ee4b9289b107b60f746628a29144a02a632b866106b22702022c0450986011405485a7182102a620085a717c6169c1d58c0d0e56539c1c381e10e72170c3bd88fb0f720f741ed82450b4e040c3ac969305c602a4a488b7e81531aa439c85c30ef623dc2d380a9114e15842b1898f13162dfc5fd87af30263a6c2318c0a8153137c5fd4045815204a42118129015201142d58595187d01162e1839503c21ce417a83ab071e1decb3e94c511e621048da83dd07b64edc1b5835506b21974330834502061cac3ac85ab0de601144f2853d077a488a094c0a9025216541a541298152040c3ac826c808b05cc39c85c307561dec47b834503c205d4094804482eb05cc0f081750253067c1de812882eb2e844b5896f138104a68579005025205d2136c5c303c209b42d3859518a509b61ca873905ea0d141d5838f12821deca628d0f175a23cc4209491289246d41ee826d1a1a21241b540a989ae138405485a718bd02a626b84e1072a040c350872b03c21d642d382f508d234b42868bb704c25c3cc098ccf017e170426f98131a52104c8fb86a5149a0ef4054817303120db441b886309ba0dc21b6ca4d24760db4c38871b1a460fbc4d740a9882611a42c585230a4a0db443188cd096212dc32a80bb0db602a416e96bd00690db638c851508261cec965923b06d9138639594e7072a078427085a70b86040c3508c5b0d525a4cc2f8b8911ee0984b879813077a219445d8c491616137c20998710f6a12dc62b82190176492413f82d089c3170c39c83ab0ef623cc8da9707276d135e26b83f489bb198425844d789ae16ac2d38c3c89af0eac39c85c30ef623cc8da93b702e60bd41ca836b0cc219740f094c510820f6c1ac83dd11ee2504b3e87a70b565c9426b89d9192e27744e044d78b4e3202269c5ab0b2a3272266c5ab0b4e3232264c4c91906139466c44c989be328a261c5950b4e301225ccf25036a3f1a24dc7990d761882231c8bb10ca104c3da84b1096e118cae84485875e173cc13447389ae6042238c5ad0b2a307a211c5ab0b2a32b220ec0cf2e61088e2d682228807165460944018b4e16ac5f743738b5a0dca1fac5a70b56326a111cc17178229a463289e304464c821bdc5a70b5a303c4f18c5c86e7169c2d58c988697169c68942ad8e5a100a143c53b0a86410a111c6a30eba1b2c900421384ca0ab20fdc51b1539077e10d802b025a07763cd93a882eb41b40d18f48825b043cb4381fa821f00acb7580c982ea086c0fd802b01920ecc94e88ab050d032610d802b03f605d41a580c90da2088c0ef40c98192362c087853922cd0326564822304262f8416f899f1ad20ecc181977f0ebe0324873812d0da209948dd81dd09e21a8c7ed8fed2cea0a14bbd91f32c5e5ab40e3946912fa4ef21a5c175043607ec015879f07660dcc94e98f503be0a1e6b2859b1a55077e1d983031d82084c990977f03064a743af81df182e352c69c8bc1072a1ea416f83ad2f6a351c47d872d115a1ee42cf83d9194a0d5434d834b2d7e149a109c3b306065dfc0c1899d248a1b348d7893b08da0a1c90141df87660c0c3af899d21ce04b494e830323760e1c0ef85c90b362ed41d69693035640120efcbc703be0b7c1d697b50e5a084c47d87b907b20d541a5823303e2520a0bac37b043607ec30c81750056100420e81fb00560fd43af842282eb086c01581fb06f6100430c85a102e90e6e7a381b51ffd05d61cd83b72db24a740ba439b87362b04238439b873630841f3c18b2e49))) (q (ReplayFast.packedGroup 6 0x25242fb430faffa17e45e18acc84fb077c022827d06d2003c8979107062206fc187436b856e4f442aa4369801e077c550431188320112187c3cb22990b966de819d20c50b5e0cb8fb684eb09d488d41ab9fda06ac84842b78e1a1c4c38a972884eb44547c0911114c6419a114c6bf29a21bba052c2912d3215543898715014908260df8344826304bc022400f808a003c3ae851d2d324ad4b5198df0cee11d439e89b8801f003c3cf86ff001d01ee05a807b0451047e2aa82910e3225da053c05907c626b2052c26f2e09020634a8d970931003e0078045256a11d433b80a52d4614743ae80810f421e8c39589b8814b003c02297c3030254ec05280a70f360e92053c181159a06ec9fd40a5801e01140c0967917865f7c211400f801e550404081310f421caca75808102621e84395800f28ca02a4022826f028e00f4052892924fe1554a2c84210e960d54a3397ad01f235443aa8275084e2ad416f811f0f563242052c04504de020409887a10ece00f41c3872b001e519405481db01a202941d381bf077a0514a2c874b06aa5eb410483db108e229413a8427156a047c22f40a58262003c02280810f42051c052830f014d082666e84672d76083465740a7807a0c42052c767007a1d64a328413014a15542ac92fd014e1c64907835283b3156402c8974827b0334ae3826312f104c600780450bde07a40a391d10ab21c3402c8131083625943a54131801e17bc02281470ab201648e8870d03d21d2c4b28449008a003c2f7813d028e15640f4805923a21c343a58965083e1e6c6fb85210e2a1c64137817725be459c2f884972da210341b88209294e07640e283bd02620adc7068f7b0956440a0ecc49703b20d4caab82bd066e3814114429d837e06ec094855485231c342aa427d84de05da09ec13d008908a64a7964a823f2fc42cd85b1023e1ca47bc8c3e8287016420f822913b504f63cd834a80f70164aff844907c62a5c204813d1365003e022807b02860b5c007827d053a4f4407a91e90ab20e740e8427d807a47a413e80ef073a156213ed1e903a1003e16b8143008a364401e807b0286356407a8d9105ae020402282e500a60e7404b95f504fa0a44145848906d21e84081800f0aa63e9c38c8973290a07f2172c143093d0b5e022812f00f601140a18d59093e57d4278828e83bf0d2c02241438102050c239953b008a02040a1803d0f421d9c395875900f60dcc2098103013e029404c8f67071e0dac02285370a12214c06980fb05ca32f40ef83bd174609d20efc2e522ea0decb6381df151e0f3c16b84b906da2a24200436d888e091c1b692af0b4e4eba1bdd78b0b4e165455a83a918a50dae25f8558828754ec0a1807b0bd6011456683732e1a008c1bd42b784120b7cc558bb4841362b4695414382861e6c49e414380f617ac0228373028504f6104961e80f701ec231808108e504a638c8521027901ee03d846301021e843b282850252095c6ac412988c602043d0876504ae05cc03d846301021e84022803d050a1d9c3ac838705ba2f5c2388355197a051c1da83a706ee175c2aa855908261c5402c827f014e5b1492482b70252263413a8ab514060dacb3f851e825327bca598128876b01140a3808108c61e843b298bb076911c60228463007a11c40e497510aa911c62318045007a0d1214ecab1155e311203dc07b08c602043d0872b04ad01ee03d8bd705ca118c13a86d5197901ee23180810f421cac12b846308e201ec13ac2750539127e1c781d088e3118c040847108e71e843508d5288e30264231808108261e82231c045084715bc2fa44138eca0ed2201c0ef0739050eb618147028510060a78fa287df58346c74143b176050a1cec4c101910e3e0a3804486f702640a1437384de01121b8c09904de050a1b6c24717f1050ec298975028606421b5c5d7184e30ac5c08c230f5230921a5c26f07490a3e0a3828f03a50d160a38311a7be4902187d4652a1a05ac43b428f828e0ef4bc6426d94be3f4c1878fee84af1eec9e8874a8447179c48441df854210ac2259221093e204c5324177872a05da09ec09906fa0642098d675265e34c2097c131025e4f4409e4129851e5f12064c44b0a21020602296870782051cb7a80c92f2a1e5404040c9878251ccb438147010a020c97e87430d8502061e094732d0e051ca8686c30e865b24a334045808a515c0408045025203241c382572dba05dcbf58400819303243c68044819304a4040804503be03220bad15d0a824112064c1750252078404080450f26032411196870ba6142414790a084475bd42e981bf2fbe5164676878a82eb0114040812902ea077e1d296dd08e105d6111812903c201140ef96f50f26429471685d307825a1c13683c51b5a59d49da90a10af605d20efc1df0251088e0648129008a088c0df94730f165bd42e986652a1a06ec1ce946701e203e4bb14223819204a41118044858332d42ff4223837e1e2c33a86652dea51cc2e9950d037646a41ce88f10322519c07c96c481930114b7a8223008a0f0402296f50f2604a42e994590f1603243328675053203c454681eb02be0762147c5d317da2fd212bc1290102130a0efc08108e104b6967802a8253011403f87910259020609480452dea077c3c6812d03c21e543c9839507825a1c111808104da095c1e28311276a) (q (ReplayFast.packedGroup 6 0x639402382a1050a230c4d18b148187005c061818680cb0194012803f2aa205440a58dd0818715dc2bc8131042e030c09881d8842f0094302829083b3009477082171bd9061e11c801703b200f4c7281870f322af415f4187802e07640c384530f02040c38a91bf057d08e600b818708a6076401e870b1b9e1d1a0c3c0170472199c33786ed004a0fc430f81d9007a040c3d08033030d08e6333866f0dda00941f8861f03b2538c74681878cd2061c68c41d9802e07642f5866f0f06199ca7182392bd64adc3038609007a3164098824283b300941f8861f002e08e4af592b71cf6076211cc017004a0fc433b8715047217ac3cd861f040908e600b803d026219bc33394e303b21e0c11c42438c0e459c6e98dc309e2251c8008df6847319dc38a8585004a19bc33386eb22ce13c44a38edf1bd2085e299864883b3199c098802507e219bc377861f1d1a00943028b4316de0fdc590403d8ade00f20c3c0250c0a1e1a00bc01708a901ae49b955080cf2dc41c68b08802f566c098802504d20adc0c380171c6a375410b8e39087e019c66f8341068e36547138db92ab208f406a8bb080cf009471a843f0262547c6f8806b0ace38c200bc29d030e0adc134828f004a0fc433b8667002e1e94033849d064a3492033c28f04d20adc0c3829d19be03d433380170f4a04c4ac7951f00d6019c33c87170c0a199c19a829504860b9412a8d150dce0bc4188830f0772241c5794017826200941f886770cce0c8c00b849d047253e40ec860505420c4432489071302163c5ac42398472005e0818016864700941f887150e221814385825306462ea211cc02507e219dc333849d04720c9607d82551a2a1b9c17883c30a11005e00b81310c0a181c07a8cdf05165084a8f847900d61f7c1728311064a0ffc5a08641167d0c960988605120e16945b843118bc63b6a187cb390c920c92172c605167a2d8c5a5890706490a761478abb0539061e081828f030d0ade4df82b685af14b4a9342b7804a0fc430f828f02620a8601286052f7a2cf214ec131004a0fc43e18b3c851f1c5401283f1051e17d409886770cce4cb43cd8585053a19dc38a858519be547c0358da31b850a7624e9166852324fc49583f712390a3e38587450bea1c5433b858b0f2a1e6c01283f10262199c303827d1ba649b4b2a88131bee251c8008dc280cf019c012424380ca00941f88ea31bba39146fc840d0486155a13ec79b1afd09a6ac1958a84730d7c1ae8970842f00941f889a8841f00f42bd420991da1d1a098c13103cf19dc38a858502060afa0dcc531024904c633786670ba6079c2b782390262079caf582090371079e385820f047604c410481e70371083e09885d30e2a17cc0ae879b0f2a083a098c209004a0fc433b87150cce161424e8131042e17bca719166842f0824098802507e219dc333849d0e2a161438582172a8e459a10bc02507e219dc333849d0e2a161473d85f28413085c10442398bde08e210bc6770e2a161401283f104d21e6c2f5821684d315bc2e9866f0cce08e63c194e3021d08261048099004a0fc433b870b047203c4690823b8be21d1211cc20902061c5466f85550ba617dc3ca810e841300941f887150e2e1c2c8d6932d0f3608242f882178c3e459a107c555021d082699687950f361c5c3858715235a174c01283f10cce17d48b3926d2caa043a0dcc1b91bbd079eab1845483bf558c3a441d980ee01c428941b9833206bc6c94191a78a17fa0c3d2b7057d051611d8238827b33b41498cff2486085a04eca3b013904c6a838c86814f1b8c17282d71f99019e21a843f1d89011604180872a51008e902842a801f008c007804504de09a2011c045001e41f40988045001e008c033946719e203e4075826f02ee0e9415f875d0a3a5a6491681810e82234c0539163220e3e2c8ad8f4722ca454425586d509d504c6022800f0046019c07898ec825f0a443a2407b83761552033c0450046019c007807b0ade00f43a0876c80f7003c022826f074a04c46eb4067808a051c2aa8291001e09bc15b80671bea2b32033c04500ce02640a3826f2d3204ba033c07b008a051c147814503a215642aa806700a657d438986a3027904bec2981d880f701148f482b70aa9008e03d8045001e047c011407b80f6011208fc56f272503de395876f007a1d2203dc00f00461cac3a4803d13fd008e1c78045069604c40dc80f7023e0114011807b28b253f41db83810612061c0ec4023826206e4022800f02520694bef8099037e59e40c882a100461cca07bc1df01ed01ee007807b025103de104812f03ce047c07b8045041e15b420b827d037e0d4213ec131001e0692107c11f025e03dc10481e7008a003c2f9850509ee105c23d92fc825f01141378045001e082409783a5061e0db2104c11f037253f40228209062106e60dc80450696003c6eb41b986d6011208fc045069601140a3836904fa003c107807b023e6124094c39b037206dc782411f801e55040d2407b808a5f0c0f481e7001e5504132811f1b8206940df81832fbe0c241be81290e1e637c03d855a834b0dc40d281b71f6d047e2ac805914d6099414e811e841f0da4007817706e60e6c0079849041d0dce1b4804506e606fcbef967906f25c321b9c00f06d255040bb8371a0d6067c7ff411f8ab2016408f436d801e) (ReplayFast.packedGroup 6 0x1fb43f18801285e38a46cd911b22460bb44608f811e7a027c6fd4377807a3512112c30d224606c48fc81b1067e40dc7f68151021256243f6880105da072c7c041b1844a43fc0ab8109039607247c090372246035c176880128ae1fb489182d90272128425785370a7e251c88a8a7d223d06beaf58fec8357057481b410983b606ac0cc90670362441caeb800f035e3cf411283770212448c2ec80a1005503d674480f5091e026a189d1230baa0e4a0c8c16b21fe057c81b816d223e05947f691230a5e14fc0c888c706261fbc86887e314620a2c88342ed8bb21b92153c79f20f903ce23286bf0702451202dc9350b3224aa013c4ff0d2a1e7c02d875b054e12540798077004e1024140942881e71e7c02d84ff0eb60a9c07982ed12c217ca22fc03d0e950ff696a8586825b04b41fe44558122012c06e803902065542215c56f006506460c888c68803015499242cd8752379c16643938726315459e826f00fd0bf617e97aa87270e4c68c8401180e0bec21583c106ba5d5492080328857100460382fb07260d744e697550f421d642154441877a216a215c3a3084f0aec9064393872634743c98427072710ac59e83930802301c7ca82c5175e0eac98b8d171d2a2842215c401180e346c34987990ede086c01e938e884f4a8c68e4401861a1002210c38d04b6186c37b86fb105a151220cc26f0435104e1c68a9e85532bc41d5881f11e646d4ae58b3d04b20bd428c8729055251245b24401801e2cf21ffc77307fb0f0c087436faec201641b743e587aa0c1c652879b07c90fde186800e87cb2c5c0078307272a3292183c76107aa174c183810f162d0f5664f84cd162d0f2e8da87b10c460b32183c5d300360c1a1b6c78d27290c1e0158b1684b3096456c94db28862b2ca6e8ad70eba0db4571882515a61cac38e83ab07120bd4c648ad50a3a0adc18388d3121a269a1b6c25915b252d4a6d425984b20f2c56a425993aa2b8ca698ad704b20db456e4259a99620941d5838d0e3a460c93a86570d1e23cc56791b504b10db64ea8ae30e7220941d5871d29960e34a698ad72f3a2b7c48686bb06da53321e5cad329ba2b5ca6596790b5e2b3a1e3d74103f50f0e00789e70055099e1338a508773036c2548624876f053c07f941e876b542c26586c518b10b5e5a1859916b90a1e34b82d6842b0544aa84175842a0a1c0ba439d99ee0b7c5d3439b8142003a1c7c26f15fd005e00b90e08707005c9a14329802e0ca21c0c0171a610df600b88da86f7005c5cb4379802e540a1b9c0171b750dc600b83e48643005c190436d802e272219ec01706790cee00b833a86d7005c47240a1802e028215dc0170575026e00b809a86d3005c41e435b802e52421a8c0172e1d0d2e00b9696868f005c25e42b9802e0ae208bc017022d0cd600b95e68663005cb0a432f802e4852192c0170aa10c8e00b9492862b005ca424311802e5182187c017287d042e00b810a85cb005c91142d7802e480a164c0170d010ade00b871a85431ddc95c8739169d0a761d683ab10490a6e343868f16410a4633686750dd10a3e360982284fb11b44fb426985f60d3a01bc02f006d09062e98241021d09561038b448487005c1e3423b802e5f6a11cc0172389085ec108b008413081c5a341fb8b9207ea02ec6b700b9081635b848483cf15745c840bfa32e02fa07bc11f01ed06560ca941a83b30e34be541d7829a0d6a032c6ad00c904be2b9812e823f1e6c08f41878d8e075a098c4871b39040e0258a6081f7056434840c38f364a0a032c3a92455009639d865e803f324c74a8c94803303ec2298984802f005c00f81e70032005c385823a803f370400cc02507e2187c00c86670f4a076200cc017003e370400c401f8032007c00b870b0e8e17bca2a8a650c0e182401e8c59026219bc333957929fa543407586ed311a2e744d18b1f164227c467a401f80321d0c33394e3004a0fc40324019802e1c2c00c80f90e964cb40b5962280331c2c3a588ed0e161d2c996801f026200941f8861f0031007e01283f1002e187c07897ad284209f200cc9a3162a0b5c01240178206006438b80c3040a0cbc00b818702d20a0433387a5003e509401283f10cee199c24e8bd4840b061c8f48103003233020c3c01f0032040c06181310e2e199c19883331bb61e9457c806795d61694578401f802e007c01283f10bd61e6c032c61f03b1007e00c80c31d25006633c80c30e2e005c00c95eb0706556c333870b0e861dac098802507e21814754884500cd00661ae80c30cce005c3a1810304aa05bc098802507e219dc9ff80192a0a187c22982051ad5006608193ff0186199c38580170e861dac12a816f02620094302829b01e626ec3ef8441030e114c00c8047003e1df471d806513f20b22032c5d300c9061e08180c327fe0a6c00b87430cde199c374810327fe030c12a8186840b3aa46f683151cb1061e91a91af0cce1c2c3b5802507e218147548ded1cb221145f38315185d040e0619571002e1d0c0618e3b0e161c5438b8ea907aa2b1a061c02507e2061c10b80c3002e0814081860a840b0814061870b0411030e0c3802507e2030c10bc28507f9030e00b803d030e030c3a1821731ca040c13f871706660e943de82be842f030c102c79b03b319dc38a82048187061c00b803d0262199c38594e30186))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40ab81db02b6419c16391150106022c0848001035e4d3cafa80b9272a3e040168045059e101c6cd8aa50b222cea0d7c0131951000608481b502ae056c83382c7222a014411a808b002615f4b92949922362aa421b80e50372554440087f90001056e16c82c7222a020ca108f3d02b6424410f843b2249056e79e912301ba00e481b81b5046a150c1db81cb1f0212bcafd87d90fe2056c51381af223d0ede0ed8381836a0d5413942d9836a0d540a28380858f44540da8355058e051416c90670703072413942d9828a424408481b502ae11e41aa823505b208940a290910f96079479e880710de0e0488880f522365794891438180a200fc21a955085b3051484880d71f02073413942c788f244540da8e89206e05340af9091021200548338105224617642a18dfd0f9619340088f3d01ca205c88d84a1058d0b3e81b82350026035c16787d127fa60a472f87ef09422aa42c789c3103a0c048888a2d1e790b3e81b80130a6e1504a36911e843f06d40a29037029a08d40de8f812246035429584af05b106d60da90fe8373042471441b5810601d4045896481eb004c5168e910d7e03d20d8d03708d63fb20acc159088e1774aa841918a7e448a0afc0132a1905567f6843308a6113c225911f2222612c88a815507c212bc29d841510ae1f8c09183f70371051600981c11f02057c0f581070376448c07880f91e7a1f3cc6c911a820f041ca4340138026051488f815503223fb20a2c013059e42440a88fed1d120aea00ac1b12121004e1c09091064a174c1c090910212004c51f80151f01004e0098015802a40dc0da911f076e03bc0e6845300aa25941c08272802712840da911f224615fc0b983812122042400a90370ba63e040ea80950dca12bc40091150ff21f1c2a78ce502fa18a41a4833f002643bc0a2821e876f17e41c0c1b5223e0b3e89185ed2236005481b81bb20ce15fc0c88fed033e04040e08f8119ae025425582278a0603020dac015206e06d40e2c15d1fd906d62ae85f72246005481b81bb20ce067c9f281010afe1f843fc81c1150e3e020d5c02b021e53cc00741a382a2064c42841918356005600a82ce80d326ec88a406394da0792020c8090702579200ac0150be606447f681650082419c08280152236174c891857f08123cf407881b5222a11344dd806900c614dc0e281a32be90716833857f1f02335c2e883ff1189068e226920b1376025c0d18d2080d3446c25084ab1f0257d4aab81c504c2089c910932f2c95018e082961d113e22843f8886f0fb604dc034806327e213a41c0cf8108f257d20dac105086e129c2a1961d113e22843f8886f077204dc7c080632c1e57d20c8c04120ce005488d91230322445425385432c3a20fc46341918082419c082801522360644297911f224615fc2048f3d01e205b408d8d9b033e174c4dd95ff2a1e11e49a781a30a6e231c3e987ef061a1fec40a817f0b720d9c53383a5220d068e1f18451085a37249aa4191829201048338105033e048c3f5889d002a446c2e991232b6216dc2a1847908fa44540a7d5ff2221010600a911b008244440da81bd1f02335c0c896891fda052407f81a3029e3cf4bef91231012445435c8df7269e543a0c8c191061f5a247f641918942005488d81bd19ae3e040da8041222201342e9803b029203fc0a78f3d01e25f7c0c88479230e2a5c11a806d088a44920dac1bd2d123fb489180412222005488d8f8119ae202488a95ff08f2010488896891fda14bc88f8451002a0f8c0da85372c5e57da0dad6891fda448c7c08015223612ac66b85d3118e1fcc4379743224901061f896891b3606f400a911b0346010421e85d31f02335c274886d10d2213474d83f9002203020d1c1bd1f0212ac891414f836a4ee4b12404188f211fc0d140158ba617b4891911f029e14fc02091110a5a10fc54a90672a7a00547ba84790906068ebef8f3c8083448c2f6911f0a7e01047f6852f2b62419c0988f3d036a0eda020c04107c617b488f91230ba6068cb44961120ce0e0454a84472249068e891804107c617b488f853f029e3e04b4490670afe60a40d1854b1e7904c624797de8083448c2f6911f0ba6445421c80411fda5a2489185d30bda447c88a84390266156429f90670afe13bc098858916920f0c3df42cfa12217e40d89067020a424408491230afe0b3c79e88c101263692167c1331d12119c27882c783a60744aab82c7059e0c3a233c5d32122042483395bb2122035cafa8f808813037c0d180930902503c05743818a6e447c296911102ba40dc89185f70be61564b44901f20ce3cf42bf81a30126635a192c1b120cd0bb65398800836306c4112c5d9224506c60d8838103b604240d88225064a119c2fc912308da0bb4204903688db05441928453036208940848409206e1f4c40585430fc64454401805903ca034c15244679d122bc410d872f0a6e558c7f687d3206e153417d82b6864b06c4084911f064a40dc891853f076e0e06ab18fec864b447c2f182250212076c74483810a6e119c39782fb064a445421c911f0bc604240e38f8101ae03ea233c5f715e1118e07280d72236271c7c04409867e0d040e384092219089618681b10212089488682ed206e0d040e38409a1de3e0416882ab04b10e062fb821a85db06c48fc8fed2b123fb40a881090fde) (ReplayFast.packedGroup 6 0x2234000911f005a42440289037029600548338223223603d4888843f0bc615a2034c7ef0083000488f802d2122014481b814b032204e2000c001005a0894848400180a240dc01f8f810002010488d89c702d205bc7f680692b1101ae07788a30806130434a80a280d33fb487f802d21221fbc3f687e3100201a406e8f3d01ea01ac8338d9b28f101ae01f8f81005a072c139406980a240dc01f8f81005a42441e694b9221a072c8334041805a42440289037029600fc7c0800101ca01ac7f691230106072c88683cd21fe05bc03f88c70fe61fb4437880103ca069c074804100d101fe028903700d63fb4016909101ca00fc7c08083039644341e690ff02de448c0a580130a6e150c03f911503ca1134176408380a240dc035802d212203948338e032b7501ae89182f902d200b48488051206e052c009806b1e7a18ac3e5853708fe217c888406b80a240dc01f8f81005a424400080e9155626ec22891152222150caf884d10fa101460e29123005a4244009811b00a2039406e911b1e7a03d4035911f309617741c9406b805a4244000816308c50146028803f1f02071c833802d2122064c0a89123039a00040f282730bba177c0b0911f138e446a028c03f1f02071c83388030fc601ac01f8f81005a424489181cd0002004c0b189c72236177c1bb821a802b00b400a403f805a424401f8324808b052c2f3844300fe14dc3a78138807f00b401f81730176074201fc15d007e40dc7f68101005a42440a881731c06011406b801300a24fc40418e9b067e20048918aa103ca068c2ee911b223e05540b1820e80a300b48488fed02a205cc701803f206e035c009805103ca448c0d184af0bba446c88a911f0896058c1694083805a443413982ab068243ba035d3e5223d014601681731c0602547f6810110021fe40be857f224500fe016909100a220043f6803e80a33fb4080802d212205440b98e03012a035c0f280510ffa05f403587ef0fc6163ca3c406b805a00fc8484051805a42443f8803e808b00b484888af0fb21fc4022803f206d0116022802d00a20d0413940518692011605d8045077a0b42022d0ef005a424445787d9103208dc868825902e600b4848800f1b32065c1959106807f052c9fa402da246051481b8001005a447c0b6803f20ce04140228f8100a603ac4e389bb011a446c88a84510a864444af8885d0fee04ea022c02d223e051481b8013008a14dc2a19115089a288a022c0bb007e00b488f804508a611442268274808b051481b803f20ce0414016911f02da00047448045011a3704069911b09564fc43ec87f1026e231c0a68fed21fe0cc4a434045807e051481b9067020a004c02c8071222a12bc02887f3008a519c87f40518fb62164afd95d311723cf488d80f5222100fe18781bd1f0200fc88d84ab19ae00b488f8145206e00040a480ff1012445402c844d2c123cf49f695fa807f06fc88681bd1f0200b488f816d028a40dc00080f908a626ec562808d222a43bc1688543055648f44b4402d828a40dc009853f007e419c0de81bf1f0200b40b2816b1fda231c3ff87ef0fe6446c4e187db00a23cf418981311b350146009809101aa57ec2508a6f08f202bc90b800e805b00fc8339689005900fe0a290370a7e00fc88d8145206e041403c87ef0fc6004c41793e51fd900fe29f85db121100b60df910d037a3e040a290370a7e15740008fed01fe1ffc88d80f902aa0234562840121de0b4415589688003004c041808703d60e040009067037e0052000c051044a026c016808b091e444401f810900d63e0406b899b036a055c00082350026086caa88537087e397c88f854f206d022e0358f81036a055c88d8109012a1b7c891406b836a055c0ed809b005a00041aa823500263a2404b911b00d6022caab84c706e62a82035c0e50026122c08491110bca00fc21e806a8117033c00081b506aa022c7448311062a1b1c4d0842e812f025c24484030696047204dc02d08f205cc0da83551e7a024c04d815f212218740ab83010f961f343e487f10ff209cc0e6903722460414a9785bb02f9026e0288f8113363cf4016847902e600040da82350106022c0098157263206543e582e90942136c88d80c90d2a22cc21791a7254602cc891402d82e600040da80830116004c74480df13363e040af909102ae00b4285809b0942187489185d9147d00b684880d702ae05cc11a80870106022c88d8135029e02e4016802909424fc43ec92e7007604ac7f6414fa1223cf430e8454805b446c8488157012a02e401684290a6e053c81b854f2246447c44595d5110e15a20a7c0d7020a54bc3f983d3287a441c14590d0813729fca4c84bf013504d621e814e81bf021c041801301be07ac84840df8002004c451911b036a037c2ef912281bf57d40b9931902ae004c4518f3d01be00e488d81e5126e201452d912482675c941fe4001800201460af9090808b051409a90368003022c0418235036a4454163815b20ce000479e9319008a3e0406e8039224644940da81db00a20d5411a80870116004c744843b02b2447c13982bb039a06c2022c0dd0072055c00980452236142c25094312249011621b84548003056c1639115008a40dc000906700a208d4041808b002657d405c8ca91f0200b49ca80d7080a47a48888d9b1fda10d43f240458266)) (q (ReplayFast.packedGroup 6 0x325ca20821e80df325c61e806f19360654133406f992e01bc3c78c9880df325c3cb87611951016664b80592cba326a02cc49b193258e4aff933f19261a2c38f847b0d76083c61e9317045e2e4c35b822307260a1c11283070b2601bc0b7838700b25b82112c20f04de30f2111c20f187a0a9c3cf96390d761a5c14390ed29820fa42828428841f126c64c805d875609a44799275192a017464b820f0446324a02ec3ab04d223cc93a8c9511960174b2c822484d30e341d587b10fce20cc17b4237a886003a02ec05d192a08dc64b863d19263db40da423780ba083c11b826799321a641d181b4846f0eac1c6801e80bb099c649805d192e126c64c82238d161314111405d84ce324c342805d046e326202ec26719261a14112805d28862fba02ec2df0d520e2417a87a700ba0b341028739095a0f949618c8084cf083c64b826719324c3caff94490c722e4c10c8065104246d4ae582ca84cf083c64b8687046f1314112d4491725088e98b8b92843f32642d08b14841f083c47983ab24ea5a1464a420f8756076c64c87e70595076ea2181b5801e2c520d8c1472e3106560ca816f0b260e4c1d5838d0ec21684ae48b432db237dc2e586c90e3e069e7b68b3e832b05bc2c98393004e57220b7c1950726058c0b74195832a344c0d38d0f02c634440ed81b5032b058c68881a71a1e1a1c0ca83870362314c1628bad041e238c8d083ab24ea5124686420f82c634440d38d0f032a0e1c0d88c532c8220cc4fa8c04834f069cc3d8d12834f0a9c3b985d3034e058e0b1819483cf0e8c00741638746058a0cac195151634420cac1951a260644602820f0d1627d20cac1e730f60652107c1e70362314c1c683ab058a2eb417582612952342c74a97131a19079e0d88c53071a343c34381e71a260b145d68191180a0d7422041e79a1e5bd40edcbad0d0e06c462983a9038a5a3c41088cb180a019410c8f6d2dfa342cb4a8d0c83b31a1c1c683a905be071442188cb07ba1794bb641c5871a0f2a0dcc24b0f1506c69338b3b001e06c40dc839f02c506e600d82be836b5bd468941b1873e344413781af8b5a043a0d3c10f1675068e2e981958ec20afa0c9c7230d1e0e5c9ac4191861a058a0b7c5d302dd05de1de82fb028e4e920b7d8a91a21058e0078b3a82c303ec12c415fa89209620adc2f5071208120acd7b704b1055608593488017002c133414f801609f20a6c00b142d00660058018828b002c29e413b80160a9209cc00b06c904d600582e68263002c6d7411d801627f208dc00b13ed0426005890a808f002c0234105801626da07dc00b125103de00589ae81eb002c41a40ef801626b206fc00b134d031600580c48193002c28040a9801621aa046c00b0b1901de005896680eb002c4b240738016257a038c00b1019016e00588e680b3002c4ab40578016238201ac00b00690156046800b801601d400740539b6e1612016c6a91c0d002e039807100b2014c02a800b12a600b402b81db03d6016c1c380770be217bc3ce8791099615644a58959124a24c42e683bd2d26096203bc92b00e601c402b81eb0016254c01681bf261a24d42cb968b1239015e02b805b80162a2c4a9405780ae016c4a5405780ee246401683bd04b2096c1e089590d6e0e1c1d3805900ae014c02a82df28160f641aa834f05e6501439c896d126101de1d9802c80eb015c02a835d04d100b6005895300e601c4b6181eb00b6252c3cd94e3005a27ac486405b801653e44a9400b81be05cc00589190316016a005c0a912961a1c064895900e601c403a8077098a0764005890c81bf03244ac80a912961aa4343807300e2015c029805500ea01dcb6f8919071a0eac262890d077a5c2400582d106aa25ea054c0ef015203244ac893900a6015406f81d12d8625140b983a70e6e1abc2c9924b126a23cc0c591b50f624e8c48c40ef80b2014c411892501be2514077891907664a7402d40ef8192256439b86b5071a0eac74a924b127e23cc3f38f6d1225037e02c80570d7618ea064c0c92cba252a064c0c91272169449540c98f2a00b4b7a890c805b1b440388075053e0b7c01640c78d56606205cc78d272502be3c693ac814b28240e940a383ce44742ec908a81371a8c13182c8812f1a2427280c72b95022e394975a810f610c2c4408387f601fc0bb8b0e80ff05dc1cb838d15c901a6355845909b212d2022c21b008a53e45b389ff000a01a456c8045028e24e40978929050501a603494f916cd01a602286a127524e5407b8b0715e201461aa9680808b2a2ca5a8419160e01440b9821b0ece2dac3cc803d16ce0eac022923311f6051cb4c881f24ea029405986c516c9014610d826f160e086c0c0838728860144339879915b6086c5b38af105ea2d5c5b583ab0726146439487070e6e2d9496180b3055101463cc8b0728862bc417a821b03020e1c5b3805104b2143416f86ad03b64aa405d82cc80a32d9c5ab93892dea02cc1548b6a808b4edc1d18af0808311740fd403f87a20002016c2f10001005601e91e68027013c9a54001805a4244192803f1f02010488d802d2122005479e80691386000488f8051206e004c1808479114644542a0862b0bba448a020c001223e110c01690910bce005479e80dd00a240dc00991230a7e011407d4015802a000488f8051032240da00ac0410fee) (q (ReplayFast.packedGroup 6 0x30c2028c0ab16aa0144b2e8b5080a301440558b03017e09645aa8b5303b227545a540bfadea2d52028c0ab16aa1e3405f92dd00a2096205fc0ab16aa22d45a840ab815e2d44a7c8b53015e2d4405f802701562d2a05fcb5307ca031412c80bf169a1c7c34780af16a22c0c1d5838d23064c5c5a740c58d1e131458140bf8d1e2c0c05f84c504b102fe58180bf075651245a7873703263db457640bf8d5e02fa057c17115da2c0c062825902122d4c1c486d1015e2ca417a83af04b61e9cc13873710722d3c36281f6818b05c45768b03000a2d2c062827b16a503161c483ab0d0e1c8c06240b9adb2251a057cb51015e2d2c05c800516a902e60288b50815f2d4405c8b55006602ba05cc79b0ee60eb414f8b5105be0004250800b07ca61b4344929b09b23b54464916d2fd20ecc581405186da2bb401984ed0172014458141838ee61ddcbda825927965d1c0c189470d9a033c0a784ce830b5bac0b8d44316a604263438b03098a09641c683ab16721c84062d183017f51245a74005804223dc05f8259000a02ac5a940bf817e2c0c1d99779017e2c0c1d9802111e61ec45a9944d2dce2bb205fc0bf03b22d4a05fc02111ee2294354877305be605c00583e480431dcc2e980bf04b2031440f9275141e17145a7974d16522c0c362825b02122d4c0fb80208213031440f87730ba6283cba68b03017e03460ec8258818b0a7405fc6a9018a02fca2482a0817f1dcc2e980be818b207c93a85c5169e017c59440218d521dcc2e988f700420964a248b4f054249d405fca0f2e9a0eac581402191ee20e43b985d33102283cba68b032b96510c57640058ee6174c010800507c901a63b9800a8043512435088a509ca1a244328861053e2d3cc158b4d0e6216447b18b4923e6618c59485c508b201a4010831e8157169459c40a38156028c0078ab6815702acb4580a30b32003c5be40ab8146165c0078b24814b003c5a140a3801e2d1a04dcd710aa901be03785d300560962037c2591712166c1cd8b8a805b0dec007400bad16001623c801501161b4404d9779046e011400580b315160014a3280d1005a45ac2f0916f29fa3352016c04507562c142c78b00800b11e4045809b2ef208dc02286d100161d64002889b005a051c1a280a5067a074a016c237008a00142eb84d511361d9423c80150116026cbbc806f075a0964368800b01661aa43508759289202fc1508e2b11ee1cdc45280a305ba0c7436e802d0c7a195459793d51699028e2eb80b3014602ac0b88489062a0f3c83f40aba8ba098414b80ab03aa03140ca868d055a113cb6083208157045c16a82430149001611b8479002a022c04d806f075a0964368800b0166001402297790d421d6439594e30e860b94052813f01560424142880f0269042651e8a5907ae2ab2055c13f1c9101be23c808b013608dc02286d1001602cc8b990af00de2854a2e8dab02121d0c88483d72265002ea2186a10eb211a40ed95012d4602ac005411f8eb21cac15b40ab831203bc07b822a8137510c00786d108f2022ca2186a10eb202ac3d283bd001711a4a8096a3020a0614005809b0d9e5a94145820d093a56fc42940ab874e11e400a808b0166207c47991b529de510c08f821700b202aa08fc47901160054a2194ef074e02cc40f88f3236a01142c781af01570ef412c4015811608dc3688b370e565a2c02284df168e047c5aa85c10abe163c5b094e7288653b457d825716221ca417a875704062ddca2480ab15c60b7c3a5801528da4b6c1788bd305163212101c5170c061cec43d411f968e5a2c02296790b1e2d82055c3552d02057a045c11f015608dca218afb0eb20d6c57186ad05be5a2c54583a11622572c1d4967f04b620e41aa9227247208641018b5501162ddc362831881171d641ad8ae307422c44ae5883705ea1d5c0458b468407051c4d2800527bd02aea77811f046e1cac35484650eb20d6c12c83ad05be510c10194e7237e5c941c381050e32098c04d822d0f822c2c3d487b301562c22101c75906b609641d6968b008a080c2df8a8b103e0e1c47991b50b1e0162101caef160a607c3d3815b0e6e283c0dad2c316b5016602c8aea835f2bbc582981f08ed047ea2194ef023e0d54350800f164a2b9c57e86a9036a0eacb40825904c21b341a88b19077a03ec067938b162e0b742e48202823f08dc08f944315cd047e0d7811f043e2b3c395801f29da0eb42e98afd036a1e9c0ad89410e6e16fc1ea8b1f12062c6210fc11f0d4209841a88b19041f163c00f41dbad6653aa08fc11f03b6510c5f941db87ee011208fc11f2886003c573411fa9de047c0dac3952b2d047e0d783f715fa0eac00f811f12822c5a0d7c237164906561de832303a501be8b585e5215d01763c689fe80b311dc580401f803e076c64c401f803e326c02e8c3d162a09bc00f8761035d007e00f806f0066016464c80b906aa1e342768c3d25ba007c5c99681272a2fba02cc761032a01643b081950726007c0ec96f5172506560378241162901be0378393032a2b443ca935f11a2459a0cac06f04420e4a037c01f2dea2e4c2e994b51932076402ccc3d07764a74654401f992e59740da805900de2e4c64d81951932017461e83ad17fe621400f406f836a325c0378c3d032a326402e8c9b077e1e120cad4f9192d01be17e806f02de) (ReplayFast.packedGroup 6 0x15ea070c44d06820cec1f59626819f3aac15d40cb82ba029a003c0e91d560a0413b828921b20d1caab829f05d60af48b2818f000e43cc8a8915703da56a4a0e821c818b44bc124916480134594222843b22b6455c05b950f2bfe4694004869b2b65030e2268a230a9e412429b816d22c63aac05489bb1e8e03e4075915b1f1612acafd87d90fe2231c15d8ffe81770d04879407384a201ca05bc4530bda288a059c44f091e573c6fd40af849a01ca04dc045001e0bec1ae9774808b026c02282be8137086cb3c83932c7a0382043c13504c21a8c54d8295016e084402a401b8036021c01080b300f611e42d791670136230cb4d80e0813723dc43280b300f6026c22c86ab015e16bc5a985cd31c612c45ba840f0c7208bc08240b380f6026c0578b45004223dc45280bb167217340598c4304b102ee34486ab11ee229436d82dd10ca167459d875308b211e406185c507264a4c20795ff09661a7405d8b3f2f9e60ac1518b41020a061c12c40c388b21aac47b88650b5212c41c9840f2525021e03d80868167026c22c86ab015e23dc43284b10b5e103c062408796fa16bc5a3401b80f611e400d8b45010e230c070408780f6006c23c80b30856021c8b3401b8b5e030c215879500362cec043cad1010e06fc2fb401b8186026c344879500364b74580842104b1030e2d785a9167902ce3b9825480f7026c39586a10ee202c43b4878d08f21b44284876101c201ec35580b3004223dc43288a529ee310c20782590186168c062d1990bf9030e3b080e1007a473c2c885a302c502ce35080b10e561da43c6876101c202b62d18b4680f717042e280b316aa060401e851d00f6175a04dc09b166a02b4a5a8b36815b02bc344802111ee22940568193166102b604d8b3515160e8457f83ab01362cd4057802111ee218434488a50d521b6c36b872b0d4260ac5978a8b07422bfc1c38f6d15d2190c17182e111f61ee447991b51246247c4d8866104be0c7c05687cd01624b9c596835903c60f6a046c18b0119017e02f944c815f136404d84d9166a52d459b819508f2136459a89f10f364ea44ff8aff070e2c9c1d582f50e5263240618050813716bc593405f91c61ec48d0809a80431aa404d88910042096406280cb074e0eac07b80cf021202bc02f97e304c220ec91d8b0505ba23341a897210d0648da084c02104b2031407b86cd0ebe053a07bc02104b2031404d8891019605c41d583a70ee62bfc0d7819e81971aa493a924b0e7205c408440c58042096404d87b10d520314a2680cb24ea492c37a987f070e0e348d78ae502ee2c2a065c09b0f620314a26802104b20e9c1d5826f01f60e3c57282610142032c58285cb028503160108259018a0eac13780fb01ed03160108259018a1284a248182818b49d40108259018a2cd49488b74818b0084354929504b2026c8da872b023205842be851d047603140a68aff2e762ba20b0c773018603ec0594021813646d41d6802102c206140e295cb031206340cad44315d106361d6802102c2026c0c281c5236a572c0c4988130ee171407094432d362bba0c4cb3515f261dc0508b5e830b06140108161075a063457f418584de0086bda873901361ec40288021169606140ee8aed289a2d4a0b0c3ad24ea026c13792c3236a2c2c0e295cb16ea510c57a409b82c21d7c0ca826f01361b340a7d1af061649140a78370813705840cf877304de5d34507809b11960964bda976d0e721a1c0c4419582c2067c04d88cb0ee60654bb68259076206be137929d128d067e18186a93102207c3bb8259074e634c40d41958d0e1a243b981950b965d340cf41618d5222dc02f816101ee0eac94a809b11961dcc0c181930d121a1c0ca85c501c25a6cc3b819f9632002c5af41959626002c59a4193aeda057a0c1d2750d524a5459898770b8a065207bcaff031a0e9c1d6825904c2032c0a185cb0305032e3638231233206c416d8425019603da0c6c6a9252a61dc0c1c5c5160a5a6c5834161916e017c0b092c324ea026c465877301f60964bb686890d0e022c5ba40c582c249d48e081b480bf1aa402887392fc6495492597b5074e0eac12c8aff160a017c130846f30ce38aa04dc8210d5213540c1809b00a21ce4bf1925524965ed41d5819304b1026e06281612586026a0b0c3ad02c1026e0a180c509aa1aa493a8b0b23822d6c07d81470b7e09645b282df247215bc211966d043207a420d8075013503160628143031a49d4598987709be06565ad969b16c906361d5877515fe615c26c8b052cf22bf20a1c81f257238aa062c4d50c5206340a19881103e031412c41438afa1dcc05981470ade108cb3691d103d2050c20f871900ea26920c6c4d50d5206545828b2b0756137c94a8b570956051c211856f031a15640a1980304b106560ca988102bd06560ca84df09b212acb4d8b0716360634c098258832b2bfc0508ae92d362cb44f885df3026143412c41838ebe135435487732e9a065498d83b304de0994bbc818316a6206c2ce9449060e096435198812402251a0cac6a904de2d2439c818283272bfcb908b04831307745a94171a4aa12843548773015e09ac9e5974502e6251c5a4877708c20aca084c0af165212ec5a740e1808a2da2062d4491c5502fe2bf819f0202024c070848102fa5034b0340a381462d82055c5d30ec2)))) (q (q (ReplayFast.packedGroup 6 0x16144a182532ff100663cf807f0aee15e4a7c802700e2141c00c8417006236dcc678d8c80e301fc3cf85f90aee53e43cf80270bda459c3788291020a01cc0578071006207f2029c79f300a014a03fc79f0be6141c28280750e9901e6ba48b7c80db02e4507406780da01e4033406d80da2bbca958ae680f301b40438aee80db0134237809315f601b457c94f915ee008435488f7114a1a849c480b104b2011416f9817011501b60498afb009a1d8403f806d15d501360268af900f22b9c00d94f915ed01e6026806795f2024ca7c800b15ed0136033804d15d61d8403c404d81262bec57b8ae900362b9cb3c8aed0b9a1ce434386b515d61c84a6c94ab009902563b087a1074a0134001409395d6515c3b98207008a1e342d28af8811f0fec00140878b322baa03fc3a7253a01fa036c08715da1ce457c872100da2bdc2cc979d15de0e1ca63808280db021c5768af900da22ac022406d8b8616a4036837515cd021e57c80870ade1694022408795f25a642cc8aee80ff0eac5724079804e60e2036c73924f64792031cb2300362de2027cd652e5e05ba026c76100fd011e04d821a807300e4081403b81f6046a018c70f0e8d008e00d8ae6802709b44e74011a0de0674804400d9e9606cc80440098e5e0cd2003c03d0e91000e001800722be17548b14003800e004c161800722be004c82480031ffe03fc00680092a790036003915f088e4592004c00722be000c2978ffe800f003400490a9000e174c009904900063ffc0a480630012000c6eb40098012004c8248003196a3ffa004c0132092000c7ff80ff029200c400681e922c617b48ad816d00063ffc299915108a2015400485b3034a04a400781bd2fbe5ecc1968f8b010e0844378800107de12ac1ce400982da00340f480031ffe14cc8a8845100aa08d48b185ed22b6174c0099049029200ec026880b002206f47c580db095663647a397df08f20024036401182da00340f480031ffe14cc8a8845100aa08d48b185ed22b6004c82480ff02923aac835857f017e3d1c0089157026657fca8783e324a6124c2458b5f008e008c9af93f311de017c5ae404796be03cc5ae968700be23ba008c4371bfa129c2a18011102e2152006c00d00063ffc0099049008e000c7ff801320920034ac34047801e0c34160403182460fdc092400d80063ffc006845101250036006915b002641240018fff01fe052401d804d0062288c29b81370fea1fcc418804f225e011c0eb90f3015e00040738245255e10dc8ab950d0185013e009904900063ffc0a4803b009a01c4000916501ce11145214047802641240018fff029200ec026912f017a01cc00080e7048a4abc22291648063000c6eb800d22b642a42f28044801b000c0068dc11bad0036246800d0a6e000c7ff8013209242a45388031008e3d1c2478092808f004c82480031ffe03fc0a481370fda20040234031801a14dc009904900063ffc07f8149026e1fb440090a913fe114c0188f47008f23048b14031a9324704654400da2c602dc85485d90435000e0018eab290e04341bd9540800742a475591630006177415d915e8007033c2fb80130586458c10d85592152457c02280132092052c026809d033241ac04c80311bf611248ad80e5088615a444188891d361fb403c8003001a4abcaea8235018a3e2c0b38aaa8063457c8a8852d0725004e00980950bee00c405340138062004c02385770725011e01880cb028e02548548eab008e0d0403a874106ba43cc8b280d301c247a4027823d22ae3ffc21d803b0429011e01880cb00260254854912f02ae0f5c88380470e5e1cb48f483931ffe001c09395a7017a04046a481c920d5011e01880cb012a42a48b18047117e04c48ad8f8b1e8e024436f4031812a42a42ec91628027025485491630bb2051c10d80d522be025485480070026032c4e691e91ffe05440f2880110063a6c3f18031011e0f8c049c53322a1023e0a380932bee31641b7808f019a03047c54031812a42a47ff8151139a11340a38eab006203f408881132c4e048445680f7066e02f2009d157012a42a400391650876004c0a88fff139a47a2009c0cb012a42a40f2880522ca27348f48fff007628bc00980ba800f0394003915a8197051c04a80cb0392515c0d540d5812a15742fb80a7828e086a003c0e301ba035c06a91071e8e3e2c27880068127051c04a815d0942458c04981c71f1612ac257915b22ae375c225842f08524d7cb5189468127041c2e98095215205747ff8151094241ac0538101021203540f295a710021fe47ff906b0202025405391630a6615fc8a8817d011e024c6fd8f468213025408384a122c63aac8ad85fb094e12ac8ab8f8b2bee07341f5914d01ee1fa2083c1470436051c0ae809522c617042e28dd728ae2d5206aceab01c6037406b91071e8e3e2cafa95570912124415c40bb817644ba04ac1bb20d603548af916303823e2c04a810720d63ffc08081a527ca15fcacc40d5a2c603542e985ed22b604240dd906b0afe07040e1812d1f16453404a80db0956174406087d70ff60eac0bf4109a2c603542f6915b0a9e455c25381c303760704323818102ba41ac0d2943281ef1d0419d40d5828e05040dd81c101aa521c7ff40d5a8aa41ac0808f8b012a0dfc8b18f470336035402280510b8216ec11340e9889a) (q (ReplayFast.packedGroup 6 0xc43ae873f0e86531c041803700720554023800f2d461e54b4394652a6e103402680b4808f001401c8795298e020c3a18a49008d0136234879528ce4aec9b94039800a00c43d08037298e020c3ae873f0e86055401c804d001e019c104805700a206ec0ba96d32a1e103458087d516890136002875d0e7e00e401887a1298e055404187430bea013400780050f421d0c1b0835f00b101363ae80b706f100e601b85870b12540433595a1009900de002803100721e843ae873f006e531c3a1805506f20da42c1825306c2016c19f80052d46020c007963700a217d40ba811d3081016e00296a323f2094c041800f01de07c41a981bb0bea016608e80c91b3e103405a4055ad4607d40774039a98e00dc3ae873f022e1d0c01c858301ea07d41bc4039800a1e5404192b50b0a00e419b96fd001e5a1c0238051124229240dd81748073083408240378b0e1624b9295010a4a0134a3b820d000a00c4a6380830e86102c206800f016900c63a1969900620d843cf8793243e04e2018c005006e1d0c39f87930f3e00c4308974501060d843ae857d001e5a6402a821b07060144a33946501a603c407580590ac2158c01c833f06724fdc99d81748073184496c8259047e44048a3914b1e863e241238091007101667fc8f4520d20404a0840558f3e1d0cb4c8793027100de00287430f261e7c01886112e8a020c00796990272014402281bd037e59c496c808704b208fc8a440318e865a64018807501f21e7c3c98743027100c63cf87930e86112c8e78743010a02240f58138804b00dc01882fb027e439c1de802480630d7439780310e9501361f68525011500c6002803706ba00c49cb827f0516082c108869705f615ec2288453130e24440408d970d8208ccc67828c806300dc19589cd0f26084434b872f009a0cd4018867d010a0bbc8f38299015204e2018c2fb06ba05741a780370656082c10886970e5e0cd402a86710cfa1d2c01889112c725672026c16500e500debaa835d05f60ccc0b480e92c720134095815d006d01361ae82fb066605a415d86710d2e24442bd402585f60d741a78f6d0d2e1cbc10880250c2e1aecb1c874b00624e5c13c827f2cd23704a87804d06420b24035807703a10136002875d057d00c6226949a804b0c14b8f40238ada106cc2a81c10ab1002e002800f00ce0e9400183fb177d001639594ed0016009401180050eb20b541bd400b801e00c40058068804b08dc05893cd00f6002e186805b00b253e40118051296a0134a7c94bf0046086ca5a80050eb2002ca24809316ba00945b94059a96a096400594f900b1016ea5a805a80f74f34034c02300a252d4002806916c22c141c483ab12820642034d4bf0046014410d806900f6164457e407ba97e008c10d8389075625042c8801e80d3008ca5f821b296a16445924059804652d400294bf141e016202ec3c5013602741e683d7220101665bd815b1619008e011870f0d42051c9ef803d0ee1008e011878d00ba23f401e935f028e04bc97e40238046148408f4023a8860014007802300b2002ca7c8b5c80b700140514059a886003ca7c805900162d0a026c3ab00990166a5f858f008901360058b0c804753e4a218031001e008ca5f80450b22083a011d4bf000a1a843d283a1008a2c145ae808f1632025c0a28258802b0bfc1944005846e0164011805b002a001400a8059017259e400d802111e646d43958369011a2bf41d580a1009a0e24bf3934480b308dc01194f900b62d44b3c980b1685008e11b802329f20164a218af680b30054a7c80230a522c343b983890175008e01180690029008e02c807b0046016c05c80bd00f6128c00740598046016c39580b900b202fca768afc817f02e400a805b0b861ce495288f90f6e016426f81e10bd2157c00f40598b56006a011c059002a016ca7c80b90182030c05f82b12886008a061c05900b653e405c85a7017d030602c805b29f202e406080be80f753e405c807b162503062d185a7162502fe00f85ab0169016600a872b0172539c1c380592886003c02683ab12822c9a02cc72b29ce0e1c1b3801500b6170c39c92a511e646d447b88a501720eac05f9443001e013402c82f513620964b3e86613026031c5098b40817f005415880b0817b16ac61d405ba97e016a00ad4bf002a016e02d8044802b02f4a5a8015015b02b45924015817a52d4a7c8b7b08f2005205ed4b503ce003c39794e707e902e605880b9061a52fc00780bd04b253e45a180bf07ce0eb4586838905ea50144a0873716a2240c8eb40bfad0e2dea05ec46f271102ee5bd8b0d14722d0a05cc46f271252fcb43830d001e011412c83e701722c4404b800b164902e635682df297e011401088f711e622948da98172b96002c57e40b59686006c00f4057830202dc1b4402f910a5ac435f9556805300bc014811700ad00d601a84690d4602d427d40b78e320c1408a80de8163510c01840af8d6a0802053c68b16dd02761aa838707a60f1204dc3c5212a0f241e790f48133008447b8b23003637cc07d92c304b210c45ba409386b62cca03dc07b1665023e58c801b16b9022e23a8034810f170cc4e407f86d6077a039c169027101c61d2808e80b70e6c10d4053861204f2018c00f00cd006603f85770af253e43cf802700321bc4c028d550a0e016c8b38053020a) (ReplayFast.packedGroup 6 0x16f426f96f504b245ac16f944f2211004e005801300470e9c1d481588027008c028801b00520284033878b00620d141ef803d0496004a014cba50035008e001801b000a1e4cb438073008a01dc26f85c10a6e00ccb7a825901020b7c2af911d231659d46164005800a006e00589cd00e1005e2cb8080800b000c00587950f3e016c039801700ea018c00d8023000a0142011c0030f2a016c01088f700ea4c440118f6d010249cc023401b8f3e000c00b80630f2a016c039802111ee489c005801b00a2008c7b680470c7a01ec3628637043201940af40238016000c3ca805b00ce02f451c8080803701d4002d1c101121174002401780061e5402d879f00e6008447a882b0016005c39680811eda5f5403380bd03fe0bd451c8729062e01441aa80be802f000c3ca805b0f3e01cc351802111ee229498886a900d6024400580470c021a140408725003601dc252825904c2008cb9686d70c2a184c16e84d503fe0fc41f980172c960a54c35830d08ae0e1c04494bb015e097c12e81ef02f21eb2011c63d289201ea00dc047010263741f8950f13a65d8403d401780ce00dc39393a10529000e00380450036007c00d8017000e01140118003168e16641ae938f16c215e43ae8105065e02da001c00b071a000a011c03700160e3400380450036000c00fc7950411006e00d8007008a002c1d5801f0046019c02f87d500a601442e5856f2d322d72011c0290e5e006c35a800b16861c8417d8f6d00461664c4a8b5d0e720da4028402980160e3401088f30f6220cc20981a68037002c00f801b00522ccc01088f30f62104c59340298016006c1d5801f071a00a4033805f05ea1c8c3ea967700a21cdc9618b728053006c00f800b071a1cbc17d803506d2014439c802904b20b14c329707053500a63ae837b0a461cbc2378029007500d600d801f000e0114005838d01265b6412c82c50d0e0b5a011c687014d006e00f8007008a002c1c6801b16662cdc2158795271e030200dc00b09fa006c10491bf2e4a01c4001804d0e1a1c6403f835d0d4602c4b78401b89fa5d2c5a340178186001e00b800700f1005e00580d12dea1b442e9800b071a025400b80ad004216a447987b110663db458e40178016076412c85d3002e1b4404a80a1002e1d741ad86d10ba6023c0058051010e0ef404c83ab22e5005e2e9809a802b023c003c0070f3e01143c9800b003e016c011803500ce00dc00b933f002a02242df815b04b2107400d40158ca24cfc396800b05ea1a5c0228043002a09841be801a802b002c12c9271002a081200bc0070016007c01a806700461e4c02d80170087010c23d8259150601ea021c6c105d60984aaa4017803e002c003879f008a1e4c02d8023006a00dc021808900ce0bd41d583372d3a004c12c80510b860812009c0310eba5a64916873d0576005c1a180128087019c2df815b008500d63c9879f0069008e3c9879f006a02f200fc00b071a001c3cf8793003e00dc055803706ba1cbc22f401f803e001c3cf8793001600d4022806700860ea40114043ad3a096201ac0ab004f028404d4023ad1e1a2c2d28b3e803f1a5c003879f008a1b44005860d0e5a010c7b681ff00ce00dc17a8723003e18a423d93170432096412d83a9304e4e6cb4787e7106e0d5432985a5104220ac3a582af056a435418d824f05ba36c406c804b1b82054c853805d0c96193c1a488bd03e61f8ca17401f9eda00dc99f801f051e02cc9c6401f800e1e7c02287930b4a0184054401b851e28b49c640158b8a170c03b92c300a1001e00c800b00e21c243978025271e0bec1ae8007084d002e05a804500162c44c3d800b162202d402287950046073c58680330e89002e05a804500160064586400b804e002c57f802300a2020c2e687390d6a02d402281cf0d0e006c02f801f00ce0bec58087210b32536458283870eba5a8c991920d002a042c01a40278106009c586805f06ba019a013c0b5008a020c01396b48047020c0e780570189002e04f8023271e002a04fc09f016a011427e8b1101061e7c586805f00ce0bec062846f0062591408280b72419027e01180b5008a031c2fa40238046031c05a804501062c042cc8b052d465c941da81c7013e06f42fc81cb0062281a011c0b5008a13f458880c701060a9c586856f0bea073c02f80670ade07a4011813b0e95031e05a8045010613c4b5a40b58ba602d2062c17b1609030e4ea804480f316945a140538fce23cc1c893f9257e46e2026c079168d00ae48a8052803f2bf40618c3f073600ac026801f0b4a3102015c5d300562bf2061c04d0b422bf2060c037000502ae012808e813302ac02d403186ba00c404c83b304e10266018873f04710016002809880f3001403c4071800a01c205fc005315d013e002804e80c7001403140bd800a0fea05dc0051be502e6002810e816f001407640b5800a07e2058c0051bb102a60028c30813b0014c12409b800a0afa04bc0052c65024e0029166812300144a6408f800a1e82046c005189d022e0028d76811300145af4085800a2d4a041c005161d02060028b4480f700145ba4077800a2cd203ac005164501ce0028b7880d700144a84069800a31a202dc00516f901660028d8a80ab001463e404d800a311a023c00516e100e60028d2a806300141d28030806f00141d24031800a))) (q (ReplayFast.packedGroup 5 0x1c00a801300b61aa401088f7114a003400080bb2dae1b643138258801b00440098085002e0224002800700b6099403b8461078d00060088005000e004c02d86a308f2021400b80890b92146c01088fb0f7223d496588f7114a22ec1328739002a1d7c00684a124020d6c03d82590d660b7c1d684110dba00042a3804907b9005e94e80048027001494e800500265b9c0338c7b11c6223c02f801704d65d040088005000e2d845aa875f0031005e00a800504b20074b738066802b00140038015002e0994b73838500ce062c02f80a280331674592806d06b653ec2308b36802b00141818011000a001c02d802111f61ee447a92cb11ee229413280850e720244035875f002a0e141c38173031602242e4851b03f6010432a846100ea01dc351920106b601ec12c86450c860eb4b49976d0a8e1794c3c40178606001200ad3690009003600696eb000900461378004801b0044003801900b6005412c8009001a008404488f31122005c03b85cb00ee1184040851908b5005e00680890ebe0d6c00b8074802b004400380150ba6002200ac6ad00220054022801f00420b7c1d688f711f6489c3dc83d906060d5400d8657055e0864482401b808a019c00a801f00be0eb416f802111f61ee41ec83572fb2055c47b88a5012201acbb696d7088a61e200cc06700be0044003801f001100561c39267002100364ea974d001900460078004801b00540024003804a000a005c01900050026368808e800f4b3c3ca96dd0135000e001800b1685000e00485a10006013c00580a10149000e027800b000634b400580092e9a2754003839280071dcc006808f0ee60024ba68015000500360058d0300125d3462d87d5139a3032003c363001e001a005c0090b3216cc02797fb29560012004c009005201ca004c0090a3a1d7401680728013002402c800b13aa022a004c0090116002e03985a7007100263b985d3017201ca000c001070e46ec0024001800242c40cb81a907a641bc8049563226d00060008165036e4022000c00100160e1c90f800f13aa4d9c00a82810012004403e970c8013003c759800880173d2c00681ad034242c4b44906e80030e1c01580010016003c00683270525002e000802b070e006c011400180560e1c6a290b102d603c40f5800b070e000400989d526ce001404e838b002a45cc03485cb011a00bc02a82df122e01ba017c4f7005e08a2005c00f00ce003c1c483872376002a015c03f226d00a6027859b0b4200e2011c02b0009006eb738004802b174c00780a10171004e1098399000b001400d80150782002c01180030026022400d879300e600140228f8700ee) (q (ReplayFast.packedGroup 1 0xd74002834c8007003c0138002800b00240dc944a80030014ba68007011200040058096800f00141329745000e068c02240078016000600283b3000a) (ReplayFast.packedGroup 0 0x4007872f0006174c4ea80b90ade5d4a001c00f139a000c00780090782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38066 : (runProg 6 (evenMask 217) (s38066,get4 s38066 0) p38066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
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
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h116 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7137,(R u1 Z4 1)⟩,⟨Z879,(R Z4516 u106 106),Z879,Z879⟩,⟨Z1744,Z5371,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3722,Z7423,(R u68 Z168 68)⟩,⟨(R u86 Z1114 86),Z4650,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u46 Z1939 46),(R Z5653 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3959,Z7643,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z4816 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z5756 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2922 57),(R Z6745 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4250,(R Z7807 u64 64),(R Z623 u15 15)⟩,⟨Z1497,Z5201,Z1497,Z1497⟩,⟨Z2321,Z5858,Z2321,Z2321⟩,⟨Z3246,(R Z6981 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7185 u111 111),(R u65 Z24 65)⟩,⟨(R u91 Z945 91),Z4550,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1802,Z5396,Z1802,Z1802⟩,⟨(R Z2607 u116 116),(R Z6286 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3754,Z7447,(R u65 Z213 65)⟩,⟨Z1130,Z4679,Z1130,Z1130⟩,⟨Z1977,Z5675,Z1977,Z1977⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6558 u111 111),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z461,(R Z4006 u78 78),(R (R Z7685 u111 111) u116 116),Z461⟩,⟨Z1319,(R Z4845 u78 78),Z1319,Z1319⟩,⟨(R u121 Z2125 121),(R Z5777 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z6785,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,Z4305,Z660,Z660⟩,⟨(R u86 Z1535 86),Z5260,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u46 Z2358 46),Z5994,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3314 u96 96),(R (R Z7036 u64 64) u116 116),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,Z7251,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4581 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z5525,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6354,Z2670,Z2670⟩⟩,⟨⟨(R Z303 u15 15),Z3799,(R Z7478 u64 64),(R Z303 u15 15)⟩,⟨Z1164,Z4720,Z1164,Z1164⟩,⟨Z2010,Z5704,Z2010,Z2010⟩,⟨(R u117 Z2836 117),(R Z6628 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4029 u78 78),(R (R Z7730 u111 111) u116 116),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1375 91),(R (R Z4863 u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R Z6836 u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4398,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5283,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2406,Z6070,Z2406,Z2406⟩,⟨Z3353,Z7072,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3675,(R Z7305 u116 116),(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4606,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1885 53),Z5551,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,Z7539,(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R Z4782 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2040,Z5728,Z2040,Z2040⟩,⟨Z2893,(R (R Z6710 u64 64) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z580 68),Z4210,(R (R Z7766 u111 111) u116 116),(R u68 Z580 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z4882 u78 78),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2247,Z5830,Z2247,Z2247⟩,⟨Z3158,Z6889,Z3158,Z3158⟩⟩,⟨⟨(R u32 Z774 32),Z4478,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),Z5312,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2465 46),Z6142,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3412,Z7110,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,(R Z7144 u64 64),(R u1 Z10 1)⟩,⟨Z894,Z4524,Z894,Z894⟩,⟨(R Z1762 u106 106),(R Z5376 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6226 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3729,Z7428,(R u68 Z172 68)⟩,⟨(R u86 Z1118 86),Z4654,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z6492 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3981 u78 78),(R Z7657 u111 111),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z4820 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,(R Z5761 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2931 121),Z6754,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4266,(R (R Z7831 u64 64) u111 111),(R u79 Z640 79)⟩,⟨(R u32 Z1501 32),(R Z5225 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5868,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3261 u111 111),Z6992,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7196,(R u65 Z28 65)⟩,⟨(R u91 Z952 91),(R Z4555 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨Z2613,Z6302,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3762,(R Z7452 u64 64),Z225⟩,⟨Z1143,Z4690,Z1143,Z1143⟩,⟨Z1984,Z5680,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z6566 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4010 u78 78) u106 106),Z7691,(R Z487 u78 78)⟩,⟨Z1330,(R Z4850 u78 78),Z1330,Z1330⟩,⟨(R u46 Z2141 46),(R Z5782 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2956 57),(R Z6791 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z664,Z4312,Z664,Z664⟩,⟨(R u32 Z1555 32),Z5267,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2362 46),Z6010,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3321,(R Z7050 u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7256 u64 64),Z88⟩,⟨(R u4 Z990 4),(R Z4586 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5532 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,Z6370,Z2679,Z2679⟩⟩,⟨⟨Z317,Z3826,(R (R Z7487 u64 64) u111 111),Z317⟩,⟨Z1172,Z4732,Z1172,Z1172⟩,⟨(R Z2024 u111 111),(R Z5710 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2846 117),(R Z6646 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4034 u78 78),(R Z7738 u111 111),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),(R Z4868 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2215,Z5806,Z2215,Z2215⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z6853 u111 111),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1609 32),Z5291,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨Z3372,(R Z7079 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,Z7357,(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z4616,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z5564,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z6426,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R Z7551 u64 64),(R u68 Z361 68)⟩,⟨(R u86 Z1211 86),(R Z4788 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R Z2906 u116 116),Z6725,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R Z7779 u111 111),(R u68 Z587 68)⟩,⟨Z1450,(R Z4887 u78 78),Z1450,Z1450⟩,⟨(R Z2267 u60 60),Z5837,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3205 u110 110),Z6910,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z793 79),Z4488,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u65 Z1698 65),Z5338,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),(R Z6158 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3418,(R Z7115 u111 111),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R Z7156 u116 116),(R u1 Z14 1)⟩,⟨(R u86 Z901 86),Z4534,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1773,(R Z5381 u106 106),Z1773,Z1773⟩,⟨Z2576,Z6246,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R Z7433 u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1122 86),Z4659,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1966,(R Z5665 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z6526 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3986 u78 78),(R Z7666 u64 64),(R u65 Z427 65)⟩,⟨Z1300,(R Z4825 u78 78),Z1300,Z1300⟩,⟨Z2081,(R Z5766 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2939 121),Z6769,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4282,(R (R Z7841 u64 64) u111 111),(R Z650 u78 78)⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R u46 Z2350 46),Z5962,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3293,Z7010,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7212 u111 111),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z4562 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨Z2639,Z6322,Z2639,Z2639⟩⟩,⟨⟨(R Z251 u22 22),Z3778,(R Z7460 u64 64),(R Z251 u22 22)⟩,⟨Z1153,Z4702,Z1153,Z1153⟩,⟨Z1998,Z5688,Z1998,Z1998⟩,⟨(R u53 Z2818 53),(R Z6598 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4016 u78 78),Z7699,(R (R Z492 u78 78) u106 106)⟩,⟨Z1337,(R Z4854 u78 78),Z1337,Z1337⟩,⟨Z2151,Z5789,Z2151,Z2151⟩,⟨(R u121 Z2977 121),Z6800,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4381 u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u91 Z1590 91),(R Z5272 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2366 46),(R Z6028 u64 64),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3331,Z7062,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,(R Z7280 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4590,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5542 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2692 u60 60),Z6379,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z330,Z3830,(R Z7511 u64 64),Z330⟩,⟨Z1176,(R Z4773 u78 78),Z1176,Z1176⟩,⟨(R Z2028 u111 111),Z5717,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2859,(R Z6662 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z557 4),(R Z4043 u78 78),(R Z7747 u64 64),(R u4 Z557 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4872 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2230,Z5817,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6862 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4416,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 Z1617 32),Z5297,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2425 u15 15),Z6102,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R Z7382 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z4626,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5570,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z6446 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R Z7587 u64 64),(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),(R Z4792 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2058,Z5742,Z2058,Z2058⟩,⟨(R Z2910 u116 116),Z6734,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z595,Z4226,(R (R Z7794 u111 111) u116 116),Z595⟩,⟨Z1472,(R Z4892 u78 78),Z1472,Z1472⟩,⟨Z2275,Z5843,Z2275,Z2275⟩,⟨(R Z3209 u110 110),Z6940,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5355,Z1712,Z1712⟩,⟨Z2500,Z6174,Z2500,Z2500⟩,⟨Z3425,(R Z7126 u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7170 u111 111) u116 116),(R u65 Z20 65)⟩,⟨Z917,Z4545,Z917,Z917⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨Z2584,Z6266,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z206 65),Z3741,(R Z7441 u111 111),(R u65 Z206 65)⟩,⟨(R u86 Z1126 86),Z4672,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1973,(R Z5670 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6542,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,(R Z3996 u78 78),(R Z7676 u116 116),Z436⟩,⟨Z1311,(R Z4841 u78 78),Z1311,Z1311⟩,⟨(R u57 Z2089 57),(R Z5770 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2944 121),Z6781,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4290,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1516 32),Z5251,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2354 46),Z5978,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3301 124),(R Z7024 u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,Z7242,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4569 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6342 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z276 u78 78),Z3787,(R Z7473 u64 64),(R Z276 u78 78)⟩,⟨Z1158,Z4713,Z1158,Z1158⟩,⟨Z2003,Z5696,Z2003,Z2003⟩,⟨(R u53 Z2822 53),Z6610,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4024 u78 78),Z7706,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z4859 u78 78) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2190,Z5794,Z2190,Z2190⟩,⟨(R u57 Z3011 57),(R Z6826 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u46 Z672 46),Z4388,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1594,Z5277,Z1594,Z1594⟩,⟨(R u46 Z2372 46),Z6042,(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3339,Z7068,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,Z7295,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R Z5546 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R Z6398 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R Z7530 u64 64),(R u4 Z340 4)⟩,⟨Z1180,(R Z4777 u78 78),Z1180,Z1180⟩,⟨Z2033,Z5721,Z2033,Z2033⟩,⟨(R Z2881 u64 64),(R Z6678 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4048 u78 78),(R Z7756 u111 111),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),(R Z4877 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5823,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4473 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5305,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u46 Z2458 46),Z6122,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3385,(R Z7093 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3716,Z7400,(R u68 Z164 68)⟩,⟨(R u86 Z1107 86),Z4642,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6458,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,Z7637,(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),(R Z4797 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,Z5752,Z2065,Z2065⟩,⟨(R u57 Z2917 57),Z6738,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z618,Z4239,(R Z7800 u111 111),Z618⟩,⟨Z1479,(R Z4899 u78 78),Z1479,Z1479⟩,⟨(R u124 Z2287 124),Z5849,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3233 u64 64),(R Z6970 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,Z5362,Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u111 111),Z6194,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3441,Z7132,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7139,(R u1 Z5 1)⟩,⟨(R Z885 u22 22),Z4518,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1750,(R Z5373 u106 106),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6214,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3725,Z7424,(R u68 Z169 68)⟩,⟨(R u86 Z1115 86),Z4651,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u46 Z1942 46),Z5654,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2753,(R Z6482 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z396 1),Z3966,Z7646,(R u1 Z396 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4817 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2072,(R Z5757 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2927 57),(R Z6746 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4251,(R Z7809 u111 111),(R u79 Z637 79)⟩,⟨Z1498,Z5206,Z1498,Z1498⟩,⟨Z2339,Z5862,Z2339,Z2339⟩,⟨(R (R Z3258 u111 111) u123 123),Z6986,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z7190,(R u65 Z25 65)⟩,⟨Z947,Z4552,Z947,Z947⟩,⟨Z1803,Z5397,Z1803,Z1803⟩,⟨(R Z2608 u116 116),(R Z6290 u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7448,(R u65 Z214 65)⟩,⟨Z1132,Z4685,Z1132,Z1132⟩,⟨Z1979,Z5676,Z1979,Z1979⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6562 u116 116),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z462,(R Z4007 u78 78),(R (R Z7686 u64 64) u111 111),Z462⟩,⟨Z1325,(R Z4847 u78 78),Z1325,Z1325⟩,⟨(R u121 Z2126 121),(R Z5778 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6787,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4306,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u86 Z1544 86),Z5261,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u46 Z2359 46),Z5998,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3317,Z7038,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,Z7252,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4582 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5527,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6358,Z2672,Z2672⟩⟩,⟨⟨(R Z306 u15 15),Z3801,(R Z7480 u111 111),(R Z306 u15 15)⟩,⟨Z1165,Z4729,Z1165,Z1165⟩,⟨Z2013,Z5707,Z2013,Z2013⟩,⟨(R u117 Z2843 117),Z6630,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4030 u78 78),(R (R Z7731 u64 64) u111 111),(R u79 Z532 79)⟩,⟨(R u91 Z1378 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z5801,Z2207,Z2207⟩,⟨(R u124 Z3097 124),Z6839,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4400,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1599 79),Z5285,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2407,Z6074,Z2407,Z2407⟩,⟨Z3355,Z7073,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,(R Z7306 u64 64),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4607,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1887 53),Z5552,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,Z7540,(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z4783 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,Z5730,Z2042,Z2042⟩,⟨Z2895,(R (R Z6712 u64 64) u116 116),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z581 68),(R Z4213 u106 106),(R (R Z7767 u64 64) u111 111),(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),(R Z4883 u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2249,Z5831,Z2249,Z2249⟩,⟨(R Z3180 u64 64),(R Z6900 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4482,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1689 65),(R Z5330 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),Z6145,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3413,Z7111,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7146,(R u1 Z11 1)⟩,⟨(R u86 Z895 86),Z4526,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1763 u106 106),(R Z5377 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3730,Z7429,(R u68 Z173 68)⟩,⟨(R u86 Z1119 86),Z4655,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R Z7658 u116 116),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z4821 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,(R Z5762 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2932 121),(R Z6761 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4273 u106 106),(R Z7834 u111 111),(R u79 Z641 79)⟩,⟨(R u32 Z1503 32),Z5227,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2346 u110 110),Z5871,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7000 u64 64),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7197,(R u65 Z29 65)⟩,⟨(R u91 Z954 91),(R Z4556 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1814,Z5402,Z1814,Z1814⟩,⟨Z2623,Z6306,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3763,Z7455,Z228⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨Z1986,Z5685,Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6568 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4012 u78 78) u106 106),(R Z7694 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨Z1331,(R Z4851 u78 78),Z1331,Z1331⟩,⟨(R u46 Z2143 46),(R Z5784 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6792 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u46 Z665 46),Z4374,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 Z1557 32),(R Z5268 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2363 46),(R Z6018 u111 111),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3323,Z7053,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,(R Z7262 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4587 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5535,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2688 u60 60),Z6374,(R Z2688 u60 60),(R Z2688 u60 60)⟩⟩,⟨⟨(R u79 Z321 79),Z3827,(R (R Z7488 u64 64) u116 116),(R u79 Z321 79)⟩,⟨Z1173,(R Z4768 u78 78),Z1173,Z1173⟩,⟨(R Z2025 u111 111),(R Z5713 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2847 117),(R Z6650 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4036 u78 78),(R Z7739 u116 116),(R u4 Z551 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4869 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z6855 u64 64),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4407,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1611 32),Z5293,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,(R Z6090 u111 111),Z2415,Z2415⟩,⟨Z3373,(R Z7080 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3690,(R Z7361 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z4618,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z5566,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R Z7554 u111 111),(R u68 Z365 68)⟩,⟨(R u86 Z1212 86),(R (R Z4789 u78 78) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2053,Z5737,Z2053,Z2053⟩,⟨(R Z2907 u116 116),Z6731,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z589 68),Z4221,(R Z7784 u111 111),(R u68 Z589 68)⟩,⟨Z1469,(R Z4888 u78 78),Z1469,Z1469⟩,⟨(R Z2268 u60 60),Z5838,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3206,(R Z6914 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4490,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),Z5339,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,(R Z6162 u116 116),Z2497,Z2497⟩,⟨Z3420,(R Z7116 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7157 u64 64),(R u1 Z15 1)⟩,⟨(R u86 Z903 86),Z4536,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1782,Z5382,Z1782,Z1782⟩,⟨Z2581,Z6254,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3737,Z7434,(R u1 Z180 1)⟩,⟨(R u86 Z1123 86),Z4660,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1969,(R Z5666 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2781 117),(R Z6530 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3988 u78 78),(R Z7670 u111 111),(R u65 Z428 65)⟩,⟨Z1302,(R Z4838 u78 78),Z1302,Z1302⟩,⟨Z2082,(R Z5767 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2940 121),Z6773,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,Z4285,(R (R Z7847 u64 64) u111 111),Z653⟩,⟨Z1510,(R Z5248 u106 106),Z1510,Z1510⟩,⟨(R u46 Z2351 46),Z5966,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3295 124),(R Z7013 u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7224 u111 111),(R u65 Z33 65)⟩,⟨Z966,(R Z4564 u106 106),Z966,Z966⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨Z2658,Z6326,Z2658,Z2658⟩⟩,⟨⟨(R Z254 u22 22),Z3780,Z7462,(R Z254 u22 22)⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨Z2000,Z5689,Z2000,Z2000⟩,⟨(R u53 Z2819 53),(R Z6600 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R Z4017 u78 78),(R Z7702 u111 111),Z493⟩,⟨Z1338,(R Z4855 u78 78),Z1338,Z1338⟩,⟨(R u46 Z2154 46),Z5790,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2979 121),(R Z6805 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,(R Z4382 u106 106),Z669,Z669⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5273 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u46 Z2367 46),Z6030,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3333,(R Z7065 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R Z7284 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4591,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5543 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6382,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3833,Z7513,Z334⟩,⟨Z1177,(R (R Z4774 u78 78) u106 106),Z1177,Z1177⟩,⟨(R Z2029 u111 111),Z5718,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2871,(R Z6666 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z560 4),(R Z4044 u78 78),Z7749,(R u4 Z560 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4874 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5819,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6863,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4418,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1618 32),Z5298,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨Z3380,Z7086,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R Z7387 u64 64),(R u68 Z161 68)⟩,⟨(R u86 Z1103 86),Z4630,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1914 117),Z5571,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6448 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R Z7596 u64 64),(R u68 Z372 68)⟩,⟨Z1235,(R Z4793 u78 78),Z1235,Z1235⟩,⟨Z2059,Z5745,Z2059,Z2059⟩,⟨(R Z2911 u116 116),Z6735,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z599,Z4230,(R (R Z7795 u64 64) u111 111),Z599⟩,⟨Z1473,(R Z4894 u78 78),Z1473,Z1473⟩,⟨(R u124 Z2276 124),Z5845,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z4499,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z5356,Z1720,Z1720⟩,⟨(R (R Z2501 u110 110) u111 111),Z6178,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3427,Z7128,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R Z7171 u64 64) u111 111),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),Z4546,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1796,Z5390,Z1796,Z1796⟩,⟨Z2585,Z6270,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3743,(R Z7442 u116 116),(R u65 Z207 65)⟩,⟨(R u86 Z1127 86),Z4674,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1974 u110 110),(R Z5671 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),Z6544,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,(R Z4001 u78 78),(R Z7677 u64 64),Z440⟩,⟨Z1313,(R Z4842 u78 78),Z1313,Z1313⟩,⟨(R u57 Z2095 57),(R Z5772 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6782,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z657,Z4291,Z657,Z657⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨(R u46 Z2355 46),Z5982,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u124 Z3302 124),(R Z7026 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R Z7245 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z4570 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5521,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2665 u123 123),(R Z6346 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z281,Z3789,Z7474,Z281⟩,⟨Z1160,Z4714,Z1160,Z1160⟩,⟨Z2004,Z5700,Z2004,Z2004⟩,⟨(R u117 Z2833 117),(R Z6618 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4025 u78 78),(R Z7715 u111 111),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z4860 u78 78) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2194,Z5795,Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R Z6827 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4390,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1595 79),Z5278,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3341,Z7069,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3649,Z7297,(R u4 Z143 4)⟩,⟨(R u53 Z1038 53),Z4598,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R Z5547 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R Z6400 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7533,(R u4 Z341 4)⟩,⟨Z1181,(R Z4778 u78 78),Z1181,Z1181⟩,⟨Z2035,Z5723,Z2035,Z2035⟩,⟨(R Z2883 u64 64),(R Z6682 u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4190,(R Z7758 u64 64),(R u4 Z566 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z4878 u78 78),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5824,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6883 u64 64) u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,(R Z4474 u106 106),Z758,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),Z5306,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2459,Z6126,Z2459,Z2459⟩,⟨Z3386,(R Z7094 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3718,Z7401,(R u68 Z165 68)⟩,⟨(R u86 Z1108 86),Z4644,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u46 Z1929 46),Z5579,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2749 117),Z6462,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R Z7640 u111 111),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4798 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2067,(R Z5753 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z6739,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z619,Z4245,(R Z7801 u116 116),Z619⟩,⟨Z1481,(R Z4900 u78 78),Z1481,Z1481⟩,⟨(R Z2290 u106 106),Z5852,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3234 u64 64),Z6972,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5363 u106 106),Z1735,Z1735⟩,⟨(R Z2505 u111 111),Z6196,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3443,(R Z7134 u111 111),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,(R Z7142 u111 111),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z4520,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1760 u106 106),(R Z5374 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6222 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3726,Z7425,(R u68 Z170 68)⟩,⟨(R u86 Z1116 86),Z4652,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1947,Z5655,Z1947,Z1947⟩,⟨(R u53 Z2754 53),(R Z6486 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3967,(R Z7649 u111 111),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4818 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2073,(R Z5759 u106 106),Z2073,Z2073⟩,⟨(R u57 Z2928 57),(R Z6747 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4258,(R (R Z7817 u64 64) u116 116),(R u79 Z638 79)⟩,⟨Z1499,Z5207,Z1499,Z1499⟩,⟨(R (R Z2342 u110 110) u111 111),Z5864,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3259 u123 123),(R Z6989 u111 111),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,Z7191,(R u65 Z26 65)⟩,⟨(R u91 Z948 91),(R Z4553 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1805,Z5398,Z1805,Z1805⟩,⟨(R Z2610 u116 116),Z6294,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3757,(R Z7450 u111 111),(R u65 Z218 65)⟩,⟨Z1135,Z4686,Z1135,Z1135⟩,⟨Z1981,Z5678,Z1981,Z1981⟩,⟨Z2806,(R Z6564 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z464,(R Z4008 u78 78),(R (R Z7687 u64 64) u116 116),Z464⟩,⟨Z1326,(R Z4848 u78 78),Z1326,Z1326⟩,⟨(R u121 Z2128 121),(R Z5779 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),Z6788,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4308,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5264,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2360 46),Z6002,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3616,(R Z7254 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4584 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5528,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z6362,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z315 79),Z3806,(R Z7482 u64 64),(R u79 Z315 79)⟩,⟨Z1167,Z4730,Z1167,Z1167⟩,⟨Z2016,(R Z5708 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z6634,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4032 u78 78),Z7733,(R u91 Z535 91)⟩,⟨(R u91 Z1379 91),(R (R Z4866 u78 78) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,Z5802,Z2210,Z2210⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),Z6843,(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4402,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1607 32),Z5288,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2409,Z6077,Z2409,Z2409⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,Z7337,(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4613,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1900 117),Z5557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R Z7544 u116 116),(R u4 Z352 4)⟩,⟨(R Z1205 u22 22),(R Z4785 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2044,Z5731,Z2044,Z2044⟩,⟨Z2901,Z6713,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z583 68),(R Z4214 u106 106),(R (R Z7768 u64 64) u116 116),(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),(R Z4884 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2264,Z5833,Z2264,Z2264⟩,⟨Z3197,Z6904,Z3197,Z3197⟩⟩,⟨⟨(R Z780 u15 15),Z4484,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2469 46),Z6146,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3415,Z7112,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7151 u64 64),(R u1 Z12 1)⟩,⟨(R u86 Z897 86),Z4528,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1764 u106 106),(R Z5378 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z6238,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3732,(R Z7431 u111 111),(R u68 Z174 68)⟩,⟨(R u86 Z1120 86),Z4656,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1962,(R Z5663 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6502,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u78 78),(R Z7659 u64 64),(R u65 Z422 65)⟩,⟨Z1288,(R Z4822 u78 78),Z1288,Z1288⟩,⟨Z2079,(R Z5763 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2933 121),Z6764,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,(R Z4274 u106 106),(R Z7836 u64 64),Z644⟩,⟨(R u32 Z1504 32),Z5228,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2347 u111 111),Z5954,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3291 124),(R Z7006 u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z7199 u111 111),(R u65 Z30 65)⟩,⟨Z956,(R Z4557 u106 106),Z956,Z956⟩,⟨Z1815,Z5404,Z1815,Z1815⟩,⟨Z2634,Z6310,Z2634,Z2634⟩⟩,⟨⟨(R Z249 u22 22),Z3775,Z7456,(R Z249 u22 22)⟩,⟨Z1150,Z4695,Z1150,Z1150⟩,⟨Z1992,Z5686,Z1992,Z1992⟩,⟨(R u53 Z2810 53),Z6570,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4013 u78 78),(R Z7695 u116 116),(R Z490 u106 106)⟩,⟨Z1335,(R Z4852 u78 78),Z1335,Z1335⟩,⟨(R u46 Z2147 46),(R Z5785 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6794,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨(R u32 Z1562 32),(R Z5269 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2364 46),(R Z6022 u116 116),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3325,Z7056,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,(R Z7269 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4588 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5538,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2690 u60 60),Z6377,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u79 Z322 79),Z3828,Z7493,(R u79 Z322 79)⟩,⟨Z1174,(R Z4770 u78 78),Z1174,Z1174⟩,⟨Z2026,(R Z5715 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2848 117),(R Z6652 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4041 u78 78),(R Z7740 u64 64),(R u4 Z554 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z4870 u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z6860 u111 111),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4413,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1612 32),Z5294,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,(R Z6094 u116 116),Z2418,Z2418⟩,⟨Z3375,(R Z7081 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R Z7367 u111 111),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4620,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5567,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z6438 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R Z7559 u116 116),(R u68 Z366 68)⟩,⟨(R u86 Z1221 86),(R Z4790 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2055,Z5738,Z2055,Z2055⟩,⟨(R Z2908 u116 116),Z6732,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z590 68),Z4222,(R Z7786 u64 64),(R u68 Z590 68)⟩,⟨Z1470,(R Z4889 u78 78),Z1470,Z1470⟩,⟨Z2273,Z5839,Z2273,Z2273⟩,⟨(R Z3207 u110 110),(R Z6916 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),Z4493,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5352,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,(R Z6166 u64 64),Z2498,Z2498⟩,⟨Z3422,(R Z7117 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7160 u111 111),(R u1 Z16 1)⟩,⟨(R u86 Z908 86),Z4538,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨Z2582,Z6258,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3738,Z7435,(R u1 Z186 1)⟩,⟨(R u86 Z1124 86),Z4666,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1971 u110 110),(R Z5667 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2782 117),Z6534,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3993 u78 78),(R Z7672 u64 64),(R u65 Z430 65)⟩,⟨Z1305,(R (R Z4839 u78 78) u106 106),Z1305,Z1305⟩,⟨Z2083,(R Z5768 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z6777 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,Z4286,(R (R (R Z7852 u64 64) u111 111) u116 116),Z654⟩,⟨(R u32 Z1512 32),Z5249,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2352 46),Z5970,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u124 Z3296 124),(R Z7015 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7235 u111 111),(R u65 Z34 65)⟩,⟨Z970,(R Z4565 u106 106),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5413,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6330,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u86 Z264 86),Z3784,(R Z7466 u116 116),(R u86 Z264 86)⟩,⟨Z1155,Z4706,Z1155,Z1155⟩,⟨Z2001,Z5691,Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4020 u78 78),(R Z7703 u116 116),(R (R Z514 u15 15) u27 27)⟩,⟨Z1339,(R Z4857 u78 78),Z1339,Z1339⟩,⟨Z2160,Z5791,Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z6821,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4384 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u91 Z1592 91),(R Z5275 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u46 Z2368 46),Z6034,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3335,(R Z7066 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R (R Z7290 u111 111) u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1865 u116 116),(R Z5544 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2724 53),(R Z6390 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3835,(R Z7520 u116 116),(R u4 Z335 4)⟩,⟨Z1178,(R Z4775 u78 78),Z1178,Z1178⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨Z2878,(R Z6669 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),(R Z4045 u78 78),(R Z7751 u111 111),(R u4 Z561 4)⟩,⟨Z1394,(R Z4875 u78 78),Z1394,Z1394⟩,⟨(R (R Z2238 u111 111) u123 123),Z5821,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4419,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u32 Z1620 32),Z5302,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2455 46),Z6110,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,(R (R Z7396 u64 64) u111 111),(R u68 Z162 68)⟩,⟨(R u86 Z1104 86),Z4634,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1917 117),Z5572,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6450,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,Z7633,(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z4794 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5746,Z2061,Z2061⟩,⟨(R u57 Z2914 57),Z6736,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z607,Z4234,(R (R Z7796 u64 64) u116 116),Z607⟩,⟨Z1474,(R Z4896 u78 78),Z1474,Z1474⟩,⟨(R u124 Z2278 124),Z5846,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3230,(R Z6958 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z845 65),Z4505,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5359,Z1726,Z1726⟩,⟨(R (R Z2502 u110 110) u111 111),Z6182,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3428,Z7129,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R Z7172 u64 64) u116 116),(R u65 Z22 65)⟩,⟨Z940,Z4547,Z940,Z940⟩,⟨Z1797,Z5393,Z1797,Z1797⟩,⟨Z2605,Z6274,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z208 65),Z3749,(R Z7443 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1128 86),Z4676,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1975 u110 110),Z5672,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6546,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z456,(R Z4004 u78 78),(R Z7679 u111 111),Z456⟩,⟨Z1314,(R Z4843 u78 78),Z1314,Z1314⟩,⟨(R u121 Z2121 121),(R Z5773 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2946,Z6783,Z2946,Z2946⟩⟩,⟨⟨Z658,Z4294,Z658,Z658⟩,⟨(R u86 Z1531 86),Z5257,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u46 Z2356 46),Z5986,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3304,(R (R Z7034 u111 111) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z7249,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z4573 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5522 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,(R Z6348 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z291,Z3794,(R Z7476 u111 111),Z291⟩,⟨Z1161,Z4718,Z1161,Z1161⟩,⟨Z2007,Z5701,Z2007,Z2007⟩,⟨(R u117 Z2834 117),(R Z6622 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z523,(R Z4026 u78 78),(R Z7720 u111 111),Z523⟩,⟨(R u91 Z1372 91),(R (R Z4861 u78 78) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2195,Z5797,Z2195,Z2195⟩,⟨(R u124 Z3090 124),(R Z6828 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4394,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5280,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2403,Z6050,Z2403,Z2403⟩,⟨Z3351,Z7070,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,Z7301,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),Z4602,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z5549 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6410,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R Z7536 u111 111),(R u4 Z345 4)⟩,⟨Z1182,(R Z4779 u78 78),Z1182,Z1182⟩,⟨Z2036,Z5724,Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R Z6686 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R Z7760 u111 111),(R u68 Z574 68)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z4879 u78 78),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2242,Z5826,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6886,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4475 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5308,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2461,Z6130,Z2461,Z2461⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R Z7410 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1110 86),Z4646,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u46 Z1935 46),Z5582,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z387,(R Z3894 u78 78),(R Z7641 u116 116),Z387⟩,⟨(R u121 Z1268 121),(R Z4814 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,(R Z5754 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z6741,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4246,(R Z7805 u111 111),(R Z621 u15 15)⟩,⟨Z1495,(R Z4903 u78 78),Z1495,Z1495⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨(R Z3235 u64 64),Z6976,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z859,(R Z4513 u106 106),Z859,Z859⟩,⟨Z1736,Z5366,Z1736,Z1736⟩,⟨(R Z2506 u110 110),Z6202,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3445,(R Z7135 u116 116),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z7143 u116 116),(R u1 Z9 1)⟩,⟨(R u86 Z891 86),Z4522,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1761,(R Z5375 u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6224 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3727,Z7426,(R u68 Z171 68)⟩,⟨(R u86 Z1117 86),Z4653,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1951,Z5656,Z1951,Z1951⟩,⟨(R u53 Z2755 53),(R Z6490 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3971,(R Z7651 u64 64),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4819 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2076,(R Z5760 u106 106),Z2076,Z2076⟩,⟨(R u57 Z2929 57),Z6749,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4260,(R Z7822 u64 64),(R u79 Z639 79)⟩,⟨Z1500,Z5224,Z1500,Z1500⟩,⟨(R (R Z2344 u110 110) u111 111),Z5865,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z6991 u64 64),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,Z7192,(R u65 Z27 65)⟩,⟨Z950,(R Z4554 u106 106),Z950,Z950⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨Z2611,Z6298,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R Z7451 u116 116),(R u65 Z219 65)⟩,⟨Z1137,Z4688,Z1137,Z1137⟩,⟨Z1982,Z5679,Z1982,Z1982⟩,⟨(R u53 Z2807 53),(R Z6565 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z466,(R (R Z4009 u78 78) u106 106),Z7688,Z466⟩,⟨Z1328,(R (R Z4849 u78 78) u106 106),Z1328,Z1328⟩,⟨(R Z2131 u106 106),(R Z5781 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2955 57),(R Z6790 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z663,Z4310,Z663,Z663⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u46 Z2361 46),Z6006,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3319,Z7043,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3617,(R Z7255 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4585 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5530,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,Z6366,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z316 79),Z3823,(R (R Z7486 u111 111) u116 116),(R u79 Z316 79)⟩,⟨Z1169,Z4731,Z1169,Z1169⟩,⟨Z2022,(R Z5709 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R Z6642 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4033 u78 78),Z7735,(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1381 91),(R (R Z4867 u78 78) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R Z6847 u64 64),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4404,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1608 32),Z5290,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2412,Z6078,Z2412,Z2412⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R Z7342 u64 64),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4614,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1903 117),Z5559,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6425,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R Z7545 u64 64),(R u4 Z353 4)⟩,⟨(R u86 Z1209 86),(R Z4787 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2046,Z5734,Z2046,Z2046⟩,⟨Z2905,Z6716,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z586 68),Z4218,(R Z7775 u64 64),(R u68 Z586 68)⟩,⟨Z1447,(R Z4885 u78 78),Z1447,Z1447⟩,⟨(R Z2266 u60 60),Z5834,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3199,Z6907,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z791 79),Z4486,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1694 65),Z5334,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6150,Z2472,Z2472⟩,⟨Z3417,Z7113,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z7152,(R u1 Z13 1)⟩,⟨Z899,Z4530,Z899,Z899⟩,⟨Z1765,(R Z5380 u106 106),Z1765,Z1765⟩,⟨Z2575,Z6242,Z2575,Z2575⟩⟩,⟨⟨Z175,Z3733,(R Z7432 u116 116),Z175⟩,⟨(R u86 Z1121 86),Z4658,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1963,(R Z5664 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6509,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3985 u78 78),Z7661,(R u65 Z424 65)⟩,⟨Z1299,(R Z4824 u78 78),Z1299,Z1299⟩,⟨Z2080,(R Z5764 u106 106),Z2080,Z2080⟩,⟨(R u121 Z2934 121),Z6767,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R Z4275 u106 106),(R (R Z7840 u111 111) u116 116),Z645⟩,⟨Z1506,Z5233,Z1506,Z1506⟩,⟨(R u46 Z2349 46),Z5958,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3292,Z7009,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z7200 u116 116),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z4558 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1816,Z5406,Z1816,Z1816⟩,⟨Z2635,Z6318,Z2635,Z2635⟩⟩,⟨⟨Z250,Z3776,(R Z7458 u111 111),Z250⟩,⟨Z1151,Z4701,Z1151,Z1151⟩,⟨Z1995,Z5687,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z6577,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4014 u78 78),(R Z7696 u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,(R Z4853 u78 78),Z1336,Z1336⟩,⟨(R u46 Z2149 46),(R Z5788 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6798,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u46 Z667 46),Z4380,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1568,(R Z5270 u106 106),Z1568,Z1568⟩,⟨(R u46 Z2365 46),(R Z6026 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3327,Z7058,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3637,(R Z7275 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z4589,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z5540,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u60 60),Z6378,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u79 Z327 79),Z3829,Z7506,(R u79 Z327 79)⟩,⟨Z1175,(R Z4772 u78 78),Z1175,Z1175⟩,⟨(R Z2027 u111 111),(R Z5716 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2857,Z6654,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z555 4),(R Z4042 u78 78),Z7743,(R u4 Z555 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4871 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨Z3105,(R Z6861 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z752 79),Z4414,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1614 32),Z5296,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2423 u15 15),(R Z6098 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3376,Z7082,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3692,(R Z7369 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),Z4622,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z5568,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R Z6442 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R Z7577 u64 64),(R u68 Z367 68)⟩,⟨(R u86 Z1224 86),(R Z4791 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2056,Z5741,Z2056,Z2056⟩,⟨Z2909,Z6733,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z592 68),Z4223,(R Z7788 u111 111),(R u68 Z592 68)⟩,⟨Z1471,(R Z4890 u78 78),Z1471,Z1471⟩,⟨(R u124 Z2274 124),Z5842,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3208 u110 110),Z6934,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z817 1),Z4494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5353 u106 106),Z1706,Z1706⟩,⟨Z2499,Z6170,Z2499,Z2499⟩,⟨Z3424,Z7119,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7162 u64 64),(R u1 Z18 1)⟩,⟨Z914,Z4539,Z914,Z914⟩,⟨Z1788,Z5388,Z1788,Z1788⟩,⟨Z2583,Z6262,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z202 65),Z3739,Z7438,(R u65 Z202 65)⟩,⟨(R u86 Z1125 86),Z4670,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1972 u110 110),(R Z5668 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6538,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3994 u78 78),(R Z7675 u111 111),(R u65 Z431 65)⟩,⟨Z1310,(R Z4840 u78 78),Z1310,Z1310⟩,⟨(R u57 Z2086 57),(R Z5769 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2943 121),Z6780,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,Z4287,Z655,Z655⟩,⟨(R u32 Z1513 32),Z5250,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2353 46),Z5974,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3298,(R Z7021 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z7237 u64 64),Z35⟩,⟨(R u4 Z973 4),(R Z4566 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5414,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6338 u111 111),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u86 Z270 86),Z3786,(R Z7471 u111 111),(R u86 Z270 86)⟩,⟨Z1157,Z4708,Z1157,Z1157⟩,⟨Z2002,Z5692,Z2002,Z2002⟩,⟨(R u53 Z2821 53),Z6606,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4023 u78 78),(R Z7704 u64 64),(R Z515 u15 15)⟩,⟨Z1340,(R Z4858 u78 78),Z1340,Z1340⟩,⟨Z2189,Z5792,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6823,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z671 46),Z4386,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u79 Z1593 79),(R Z5276 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 Z2370 46),Z6038,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3337,(R Z7067 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R (R Z7291 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1018 u116 116),Z4594,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1871,(R Z5545 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z6394 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3837,Z7522,(R u4 Z339 4)⟩,⟨Z1179,(R Z4776 u78 78),Z1179,Z1179⟩,⟨Z2032,Z5720,Z2032,Z2032⟩,⟨(R Z2880 u64 64),(R Z6670 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4046 u78 78),(R Z7753 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1405 32),(R Z4876 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2239 u123 123),Z5822,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6871 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4470,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1623 32),Z5303,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2456 46),Z6114,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,(R (R Z7397 u64 64) u116 116),(R u68 Z163 68)⟩,⟨(R u86 Z1105 86),Z4641,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1919,Z5575,Z1919,Z1919⟩,⟨(R u117 Z2747 117),Z6454,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,Z7634,(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),(R Z4795 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨(R u57 Z2916 57),Z6737,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z609,Z4238,Z7797,Z609⟩,⟨Z1476,(R Z4897 u78 78),Z1476,Z1476⟩,⟨(R u124 Z2285 124),Z5848,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3232 u64 64),Z6965,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5361,Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u111 111),Z6186,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3430,Z7130,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7178,(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z4548,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1799,Z5395,Z1799,Z1799⟩,⟨Z2606,(R Z6282 u111 111),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z212 65),Z3753,Z7444,(R u65 Z212 65)⟩,⟨Z1129,Z4678,Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z5673,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),Z6550,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z459,(R Z4005 u78 78),(R Z7681 u64 64),Z459⟩,⟨Z1315,(R Z4844 u78 78),Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z5774 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6784,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4298,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1533,(R Z5258 u106 106),Z1533,Z1533⟩,⟨(R u46 Z2357 46),Z5990,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u124 Z3307 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,Z7250,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z4574 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5524,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6350,Z2669,Z2669⟩⟩,⟨⟨(R Z302 u15 15),Z3795,(R Z7477 u116 116),(R Z302 u15 15)⟩,⟨Z1163,Z4719,Z1163,Z1163⟩,⟨Z2009,Z5703,Z2009,Z2009⟩,⟨(R u117 Z2835 117),(R Z6626 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4028 u78 78),(R Z7722 u64 64),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1373 91),(R (R Z4862 u78 78) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,Z5798,Z2196,Z2196⟩,⟨(R u124 Z3091 124),Z6833,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4396,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 Z1597 91),Z5281,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z6054,Z2404,Z2404⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3674,(R Z7304 u111 111),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),Z4604,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1881 53),(R Z5550 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2732 53),Z6412,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R Z7538 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z4780 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2038,Z5725,Z2038,Z2038⟩,⟨(R Z2885 u64 64),(R (R Z6702 u111 111) u116 116),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R Z7762 u64 64),(R u68 Z577 68)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z4881 u78 78),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2243,Z5827,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6887,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4476 u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5309,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2463,Z6138,Z2463,Z2463⟩,⟨Z3390,Z7109,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3721,(R Z7420 u111 111),(R u68 Z167 68)⟩,⟨(R u86 Z1113 86),Z4648,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3955,(R Z7642 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z4815 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,(R Z5755 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2921 57),Z6742,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z622 u15 15),Z4248,(R Z7806 u116 116),(R Z622 u15 15)⟩,⟨Z1496,(R Z5198 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2299 46),Z5856,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3237,(R Z6979 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z864,(R Z4514 u106 106),Z864,Z864⟩,⟨Z1738,Z5369,Z1738,Z1738⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3446,(R Z7136 u64 64),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38066 ok38066)
