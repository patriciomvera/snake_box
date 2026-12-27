import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s34874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 1116994971095728186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196232862) (lf 1144013269855109172) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 64328208785445) (lf 8560136003903971360780) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1384601) (lf 3293509) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 1144052852877934716) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 9372063008604333998182) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1153035863748902932) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 113256140750876) (lf 12148170899) (lf 12148170899)) (node (lf 122609439694991) (lf 124805710135322) (lf 122609439694991) (lf 122609439694991)) (node (lf 974899) (lf 1153022671488221232) (lf 974899) (lf 974899))) (node (node (lf 6241624093) (lf 86870344859678) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 9150620975343705309214) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 1044959920871243838) (lf 66526963769417) (lf 66526963769417)) (lf 141303956185305))) (node (node (node (lf 1138823) (lf 3293463) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 113258623926350) (lf 2751782949) (lf 2751782949)) (node (lf 11953832472922519257092) (lf 1144016568389992506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 6936651389728249266190) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 837764092583575580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1022439170599796748) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 8191210135125922136086) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147957909) (lf 86863432089607) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995733) (lf 1035953265466703900) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396644407632368042000) (lf 1022424878559035428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566565) (lf 1153043562209460272) (lf 8389566565) (lf 8389566565))) (node (node (lf 52231030431771) (lf 963864887183458348) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124061) (lf 9371864818334892130348) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 1022438075651555408) (lf 1810525) (lf 1810525)) (lf 14020088513050675216444))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 1117010364258517078) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 9372062994310682837068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 8117414147233648443406) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 1026916379263352860) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1044959917650018318) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 140749299908634) (lf 1958063) (lf 1958063))) (node (node (lf 3825410071) (lf 117653515763719) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 783713203023888414) (lf 12819308711) (lf 12819308711)) (node (lf 134155184308420) (lf 140752723427366) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121147479) (lf 1153025970828460092) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 95666437881902) (lf 253969) (lf 253969)) (node (lf 68723570810909) (lf 918829987938271278) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 666609712409772044) (lf 69825498701855) (lf 69825498701855)) (lf 14093884496544902398014))) (node (node (node (lf 335897) (lf 3309881) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 1035953267547095140) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9298194958719975735382) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 140747420680212) (lf 16712016041) (lf 16712016041))) (node (node (lf 139277) (lf 3457387) (lf 139277) (lf 139277)) (node (lf 3288702993) (lf 927843783054671900) (lf 3288702993) (lf 3288702993)) (node (lf 61029271347279) (lf 140752723279892) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248886961) (lf 140752253059098) (lf 17248886961) (lf 17248886961))) (node (node (lf 32437539397651) (lf 138547391594524) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107986675349635222) (lf 7896134291938117009438) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653084887) (lf 1022431476971077688) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 1153049060572987452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013887651) (lf 1026919680013271092) (lf 12013887651) (lf 12013887651)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 6510338141) (lf 7969732107153134878732) (lf 6510338141) (lf 6510338141)) (lf 3227907)))) (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 927853682484691020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 516145) (lf 9372080995515052818484) (lf 516145) (lf 516145)) (node (lf 130307766132933) (lf 7969876222341210996748) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 3227975) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 837756396002066460) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 124803965206540) (lf 5302231115) (lf 5302231115)) (node (lf 1071986468854513834) (lf 1153049057888632852) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1144027563506122780) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491791) (lf 124807723647002) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 1153024870511509552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080595983) (lf 1035914784640122910) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550600218) (lf 9372080983420424912926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987383320) (lf 1022435875822960708) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 9445854497302812360920))) (node (node (node (lf 1335435) (lf 3244315) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 1035941173053407310) (lf 3288670245) (lf 3288670245)) (node (lf 13758931139) (lf 9372080998813587701818) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288167) (lf 855761998686928910) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994319) (lf 94564442800156) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 8191291199919214952470) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517438318590189256710) (lf 94567060045852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 1117019159478976540) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1022438072698765348) (lf 14027432137) (lf 14027432137)) (node (lf 16712114405) (lf 1153024871048380472) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 1035922481221517356) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 1026915279752134700) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718491165) (lf 1022439175700070488) (lf 68725718491165) (lf 68725718491165)) (lf 141304224653501))) (node (node (node (lf 122887) (lf 3375405) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 125351037239301) (lf 1400875) (lf 1400875)) (node (lf 118210990497987) (lf 9371909873022863589454) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757367775272) (lf 1153030365788028942) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124955787) (lf 3457381) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105872015) (lf 1144009971319816220) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1022407285298987028) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 855787287454646298) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 6442680327) (lf 5972893717) (lf 5972893717)) (node (lf 16577405095) (lf 810734800788160542) (lf 16577405095) (lf 16577405095)) (node (lf 134155184144532) (lf 1022424879364341808) (lf 134155184144532) (lf 134155184144532)) (node (lf 17114800375) (lf 7969930291925018607676) (lf 17114800375) (lf 17114800375))) (node (node (lf 237585) (lf 1035923580867362862) (lf 237585) (lf 237585)) (node (lf 139100906021037) (lf 9298086850338686091310) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364353055) (lf 8191020978444014092300) (lf 69825364353055) (lf 69825364353055)) (lf 141304358887647))) (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1144039658604183652) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1117018059967332448) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 6789194534027151147028) (lf 892971) (lf 892971))) (node (node (lf 663569) (lf 3359091) (lf 663569) (lf 663569)) (node (lf 11879702673) (lf 1035930175722176540) (lf 11879702673) (lf 11879702673)) (node (lf 100949364581849158054887438) (lf 1022418280549646358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1153052362330144944) (lf 7010591500505180471332) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10404224882845128286218) (lf 139647037456412) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3825639465) (lf 9371873817837565493278) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 140752723574840) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 8117540274411494113342) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528357437477) (lf 1116991671687872519) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705567) (lf 9371783757939645825076) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321753) (lf 7010555458514021908492) (lf 6510321753) (lf 6510321753)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3227925) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 1026932874152804428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441185969646010416) (lf 9371873833230728282170) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229124) (lf 1153040261258608652) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5033385995) (lf 3457357) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 86867861291036) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 140747554897942) (lf 7315693613) (lf 7315693613))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 1117010363385823260) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297806) (lf 124809334456346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 1153029268558086192) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 1134993976576671774) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 810742497369554988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711884953) (lf 140752723673156) (lf 16711884953) (lf 16711884953)) (lf 9445854497302006923448))) (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1144027563976278094) (lf 7046832169) (lf 7046832169)) (node (lf 15369576645) (lf 9150548943038434689100) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1153011674090078222) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918813498284261508) (lf 3277145) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 1135001672419213340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 1022418280012775438) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 1153043560464629782) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671546515) (lf 98959536390151) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 1144050653250650140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482329) (lf 1022418281623388198) (lf 16443482329) (lf 16443482329)) (node (lf 2072821) (lf 1153040264211398712) (lf 2072821) (lf 2072821))) (node (node (lf 122056462221454) (lf 1144008872412823596) (lf 122056462221454) (lf 122056462221454)) (node (lf 4094074925) (lf 9371972904725949218860) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1044959922884509788) (lf 16980353229) (lf 16980353229)) (lf 1153060609204256988))) (node (node (node (lf 1171591) (lf 3408175) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 126452897726560) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 1144027563506270286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 8117540248023215046670) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 963869282075574300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 990895278289027098) (lf 17248936145) (lf 17248936145))) (node (node (lf 10268893333) (lf 126452763508764) (lf 10268893333) (lf 10268893333)) (node (lf 12013854871) (lf 837756398552432670) (lf 12013854871) (lf 12013854871)) (node (lf 52232775720983) (lf 1022438073504071728) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 1153035866433257532) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756948515482959888) (lf 837768495663366196) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 138551150198964) (lf 1026916379263762478) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587343) (lf 828739301008424972) (lf 17114587343) (lf 17114587343)) (lf 1153061708849987774))) (node (node (node (lf 1646727) (lf 3375425) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1144040757645852677) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1135033558256894048) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 7010591491709087449108) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3252619) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 122609573945547) (lf 1022425977131155478) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153051262549885104) (lf 6936768496512700645414) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 6241361947) (lf 810734803405406238) (lf 6241361947) (lf 6241361947)) (node (lf 11511308765289616048152) (lf 9371909846634584522782) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804116066455) (lf 1022431477239513148) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299961) (lf 8191345269503022563398) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 927840485727911988) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 6936804511016068513804) (lf 827491) (lf 827491)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1135019265209892940) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 1026922976333529146) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1153049057351761932) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3440975) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1134993975837704220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695947) (lf 1022425976460066828) (lf 1695947) (lf 1695947)) (node (lf 1941733) (lf 8117414151631694954518) (lf 1941733) (lf 1941733))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93091568025198314593337364) (lf 126450683084828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 1022413883442593828) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1153035865627951152) (lf 2007157) (lf 2007157))) (node (node (lf 6375858207) (lf 810742499852582956) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454634) (lf 9297996777246626889772) (lf 104466155454634) (lf 104466155454634)) (node (lf 1818844) (lf 1022439174492110918) (lf 1818844) (lf 1818844)) (lf 1007675))) (node (node (node (lf 172037) (lf 3195173) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 1026938371710943318) (lf 12416524455) (lf 12416524455)) (node (lf 47834058006599) (lf 1135019264605683788) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7674638246268285353998) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 918829986595848220) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 828759092217905178) (lf 7449731119) (lf 7449731119))) (node (node (lf 7895918115861830975622) (lf 112155286536197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 9150359766565317345310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449493) (lf 1022425978204897318) (lf 16443449493) (lf 16443449493)) (node (lf 2007221) (lf 7969849227131725791292) (lf 2007221) (lf 2007221))) (node (node (lf 999903581552427150) (lf 918829990555516974) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107757) (lf 810743596881182766) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701911) (lf 140753059471464) (lf 69825498701911) (lf 69825498701911)) (lf 2089087))) (node (node (node (lf 139271) (lf 3424565) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 138547525812320) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 1135024762163822678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 7010438369321756573716) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3309929) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 1116991671687872540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1022431474555158548) (lf 1695823) (lf 1695823)) (node (lf 17248919761) (lf 140750239547418) (lf 17248919761) (lf 17248919761))) (node (node (lf 14563877013) (lf 136348368306204) (lf 14563877013) (lf 14563877013)) (node (lf 16577257623) (lf 918821191845249054) (lf 16577257623) (lf 16577257623)) (node (lf 52232641372183) (lf 140749300523056) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 8191345264005464424508) (lf 2023655) (lf 2023655))) (node (node (lf 3422855203) (lf 927840488345157684) (lf 3422855203) (lf 3422855203)) (node (lf 4228341807) (lf 1144009971320225838) (lf 4228341807) (lf 4228341807)) (node (lf 122609976598687) (lf 999876089398640652) (lf 122609976598687) (lf 122609976598687)) (lf 17249067257))) (node (node (node (lf 1646725) (lf 3178821) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 1135043454465704056) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1144052852273938528) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 1153024868632461332) (lf 1941707) (lf 1941707))) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959840787) (lf 1035940071326973980) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 1022439171270885398) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 1153024869840420902) (lf 958515) (lf 958515))) (node (node (lf 4093878293) (lf 927828393717252126) (lf 4093878293) (lf 4093878293)) (node (lf 16711622825) (lf 1134993975838244894) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270018969750) (lf 140752723607612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956283609) (lf 1153043564356943952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 125906229436579) (lf 102263507648570) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 1026919677798645812) (lf 12819226783) (lf 12819226783)) (node (lf 1859779) (lf 7305757406889440149516) (lf 1859779) (lf 1859779)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1135009369605242938) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516157) (lf 9371972909123995729972) (lf 516157) (lf 516157)) (node (lf 107598678076773038304280644) (lf 1153024868095590412) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646745) (lf 3342661) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 774706000279355420) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 1022395190134030348) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1153040261795479572) (lf 1859787) (lf 1859787))) (node (node (lf 3422740499) (lf 3391869) (lf 3422740499) (lf 3422740499)) (node (lf 1532083) (lf 1035941170838618140) (lf 1532083) (lf 1532083)) (node (lf 131406606491847) (lf 124806381305882) (lf 131406606491847) (lf 131406606491847)) (node (lf 811091) (lf 7010609521500759752752) (lf 811091) (lf 811091))) (node (node (lf 51129237020685) (lf 86867861291015) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638576050203) (lf 9371981904228622581790) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438467608) (lf 140752723623998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141303956185273))) (node (node (node (lf 1204359) (lf 3326231) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 113258758144078) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 7010438366023221690382) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 918828887084204060) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1044959917515800588) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676941) (lf 1153025968278323222) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 86870478536732) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1117018059967332380) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 1022425978070679588) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 1153049059767681072) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 94566926254124) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107771) (lf 963864884700430380) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057741) (lf 1022439175163199568) (lf 68725987057741) (lf 68725987057741)) (lf 14020088513050138345532))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 1117010364392734806) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 9372081008709192351820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1153024868229808142) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113809185431691) (lf 3375461) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155279) (lf 1035923578652311580) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301325) (lf 140752723230734) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 846777889042399258) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 117656804573212) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 8486285987109820284958) (lf 12819308695) (lf 12819308695)) (node (lf 120960776175764) (lf 1022418282294476848) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523800679) (lf 8560172059089269456956) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509813777) (lf 95666572099630) (lf 6509813777) (lf 6509813777)) (node (lf 68723570745373) (lf 9150503890549486485550) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418639) (lf 6936642381429482881036) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544365527102))) (node (node (node (lf 598041) (lf 3359035) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 1117018060839911524) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9298276023513268551766) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 6936714443421567451156) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473613) (lf 3539307) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 963872580610506780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784527) (lf 124804636295190) (lf 52232238784527) (lf 52232238784527)) (node (lf 15638077617) (lf 140752387293210) (lf 15638077617) (lf 15638077617))) (node (node (lf 85231410240267290920763402) (lf 138547525812252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974287171734) (lf 927828391100006430) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110881943) (lf 1022435875017654328) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 1153029269497610302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8338730055520019054755) (lf 1026919677798285319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018385) (lf 1153011673955860492) (lf 53332690018385) (lf 53332690018385)) (lf 3260675)))) (node (node (node (node (lf 548871) (lf 3326223) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 963882479369502796) (lf 1368103) (lf 1368103)) (node (lf 499769) (lf 918836585008037946) (lf 499769) (lf 499769)) (node (lf 130307766132901) (lf 7969885229540465754124) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739467) (lf 3260743) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 918821190502694940) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996995) (lf 1022407284762116108) (lf 5167996995) (lf 5167996995)) (node (lf 1941613) (lf 846759197344481302) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 117654187327516) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 124807857881114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 8117423173124600873008) (lf 2023669) (lf 2023669))) (node (node (lf 4228112411) (lf 1116979577932939294) (lf 4228112411) (lf 4228112411)) (node (lf 94905178115550791936065562) (lf 783720899605282860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384969) (lf 1022438074846249028) (lf 14564384969) (lf 14564384969)) (lf 9445854497302812360888))) (node (node (node (lf 1597579) (lf 3277083) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 1117005966212005966) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 927853679867445324) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 999877188910268430) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 3178841) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770743823) (lf 1026915279751708700) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625501773) (lf 124804099424270) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906480301) (lf 8117540252421261557782) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777027746147745798) (lf 95666437472284) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 1135033558256893980) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 1044959919126413348) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 1153025970560024632) (lf 2040053) (lf 2040053))) (node (node (lf 122608365592727) (lf 1116987274514333740) (lf 122608365592727) (lf 122608365592727)) (node (lf 33539064438813) (lf 1116987273641721900) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441746460) (lf 1044959922616074328) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 141304224522429))) (node (node (node (lf 188423) (lf 3440941) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 125353251864672) (lf 3154485291) (lf 3154485291)) (node (lf 127007486173379) (lf 1035941170838765646) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757233557544) (lf 7969930266636251168782) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113811198828687) (lf 3506533) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 837768490630152220) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1022408384810631188) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 891816085010481178) (lf 17114718383) (lf 17114718383))) (node (node (lf 466969) (lf 9060483100) (lf 466969) (lf 466969)) (node (lf 16577405079) (lf 8412526032412612132894) (lf 16577405079) (lf 16577405079)) (node (lf 1761367) (lf 1022425978875985968) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8117504244514963456060) (lf 16712130791) (lf 16712130791))) (node (node (lf 794653) (lf 1116988374025961518) (lf 794653) (lf 794653)) (node (lf 139100905971885) (lf 963865984212058158) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967038159) (lf 1153002877862707212) (lf 14967038159) (lf 14967038159)) (lf 141304358756543))) (node (node (node (lf 1187975) (lf 3506491) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1144039658134208519) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1135032458745249888) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 6936768486617095995412) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 1116994970222805020) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 1022420479572934678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986469257216176) (lf 7010609514903689986084) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1946378261) (lf 774706006252159006) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 963857188119035934) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1022421581634715708) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496542763149099064) (lf 1153040264614051902) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 55528894308389) (lf 1135006071070359604) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216607263) (lf 918833286473154612) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321745) (lf 7674638245168773726220) (lf 6510321745) (lf 6510321745)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1035940073407561804) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 963872581281824826) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 8560280119092047478796) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1026907583170199580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 1022420478901846028) (lf 1679563) (lf 1679563)) (node (lf 8389501005) (lf 1153018271696814102) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 1135024762163740700) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 127558583386138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023603) (lf 1153030368069730352) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 1144001175697211422) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637234) (lf 9297969755648862617644) (lf 104466222637234) (lf 104466222637234)) (node (lf 1117012018962432152) (lf 1022431477910601798) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9445854496202495295672))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1144027564110495822) (lf 7046897705) (lf 7046897705)) (node (lf 15369609413) (lf 1026932871938179148) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 6936723447322287325198) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 3293529) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 1144008871808172060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 1022420479036063758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 846766893925957658) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532435) (lf 98965106622492) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 1144052852273938460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836757) (lf 1022420480646676518) (lf 14832836757) (lf 14832836757)) (node (lf 16980549813) (lf 1153042463234687032) (lf 16980549813) (lf 16980549813))) (node (node (lf 122058542669974) (lf 810743599364210734) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094074909) (lf 9371981911925203976236) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 140752723869788) (lf 16980353229) (lf 16980353229)) (lf 1153060609204256956))) (node (node (node (lf 1237127) (lf 3457327) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 136348368306272) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 9372062995410194464846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1153040261392826382) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 98962489376796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1022421578950361108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936113) (lf 999902477677985818) (lf 17248936113) (lf 17248936113))) (node (node (lf 12416393367) (lf 126450682527751) (lf 12416393367) (lf 12416393367)) (node (lf 12819161239) (lf 9297996769550045495326) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 8117540273311982485564) (lf 17114783959) (lf 17114783959))) (node (node (lf 1335331) (lf 918833288956182580) (lf 1335331) (lf 1335331)) (node (lf 138551150198956) (lf 1035923578652721198) (lf 138551150198956) (lf 138551150198956)) (node (lf 14966972575) (lf 846753699786342412) (lf 14966972575) (lf 14966972575)) (lf 1148553160883421374))) (node (node (node (lf 1187973) (lf 3408193) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1144040758115811430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 1144040757645852768) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 1153022669609173012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 963882476215304220) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300559) (lf 1022431474689376278) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 1153018272770555942) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 918821194328277022) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 1026907583170740254) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 1022435875286089788) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775456473) (lf 1153040265822011472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414891845003001860) (lf 927843786745823290) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 8486430114392524308532) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 7305739392490930634764) (lf 843875) (lf 843875)) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1144026464464650316) (lf 15503581351) (lf 15503581351)) (node (lf 13624729795) (lf 1035930175722487866) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 6936642382528994508814) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1144001175226662940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 2072813) (lf 8191201127926667378710) (lf 2072813) (lf 2072813))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025196665124454420) (lf 136347495694364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412361) (lf 1022418281489170468) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389599349) (lf 8117540266714912718896) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 837764097616855084) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9371783753541599313964) (lf 1548349) (lf 1548349)) (node (lf 14899970250) (lf 1044959921408114758) (lf 14899970250) (lf 14899970250)) (lf 2072701))) (node (node (node (lf 303109) (lf 3260709) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1026938371845161046) (lf 15637749927) (lf 15637749927)) (node (lf 47834057990211) (lf 1144026463994642508) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755045) (lf 1153018271159943182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 927837185984806940) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1022435872199081998) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 846773490995822618) (lf 1958119) (lf 1958119))) (node (node (lf 1253401) (lf 112159246352412) (lf 1253401) (lf 1253401)) (node (lf 12819308723) (lf 9371720695450234617886) (lf 12819308723) (lf 12819308723)) (node (lf 14832672917) (lf 1022431475763118118) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 8117423179721670639676) (lf 2023543) (lf 2023543))) (node (node (lf 253981) (lf 927837189676056622) (lf 253981) (lf 253981)) (node (lf 8389107741) (lf 9371756733043346669614) (lf 8389107741) (lf 8389107741)) (node (lf 53332690001951) (lf 7674485122781442850828) (lf 53332690001951) (lf 53332690001951)) (lf 69826975227999))) (node (node (node (lf 204817) (lf 3473717) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 139646903238752) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1144031961552781398) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 846758097832853524) (lf 15638241449) (lf 15638241449))) (node (node (lf 139279) (lf 3342697) (lf 139279) (lf 139279)) (node (lf 1450033) (lf 1135006070465789980) (lf 1450033) (lf 1450033)) (node (lf 52232238784587) (lf 1022435872601735188) (lf 52232238784587) (lf 52232238784587)) (node (lf 17248919729) (lf 140751447654426) (lf 17248919729) (lf 17248919729))) (node (node (lf 14564139161) (lf 136347495137287) (lf 14564139161) (lf 14564139161)) (node (lf 855785096216887446) (lf 9150503881753393463326) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151174) (lf 1022420481854636088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 8560280145480326545468) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 963869285229969460) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 8486529190285791756334) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579551) (lf 1044912086343434252) (lf 140202699579551) (lf 140202699579551)) (lf 17249050873))) (node (node (node (lf 1253521) (lf 3195205) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 1144050653720461432) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 1153025968144105492) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 1117004865827602460) (lf 1482931) (lf 1482931)) (node (lf 122609573945487) (lf 1044959918186889238) (lf 122609573945487) (lf 122609573945487)) (node (lf 1007735) (lf 7969930279830390702118) (lf 1007735) (lf 1007735))) (node (node (lf 6241361941) (lf 963857190602063902) (lf 6241361941) (lf 6241361941)) (node (lf 16711622809) (lf 1144001175227203614) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553853078) (lf 140750105829436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 1153042465382170712) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99517413531813) (lf 102263641866298) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 1035926877187604532) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 7674692288364302270476) (lf 1859747) (lf 1859747)) (lf 3195149))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 1144016568860000314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228325425) (lf 9371981916323250487348) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 8117423153333391573004) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646761) (lf 3162439) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 783713199668314140) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 1022398488668962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859755) (lf 1153042460818767892) (lf 1859755) (lf 1859755))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 1117005965339246620) (lf 1466531) (lf 1466531)) (node (lf 122609439662223) (lf 124806918242330) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 7969840213335401267248) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 86870479077406) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 9298275992726942973982) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 1022425980218163268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141303956054201))) (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1026933973664432206) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 9298276008120105762874) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 8191029986742780477454) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 3260753) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 927836086473162780) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 140752723214348) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 8191246163922941165590) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 94560953008133) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1135032458745249820) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 1022431475628900388) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 7010609525898806263864) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 94567060471852) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 8486466138791496826924) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555702301) (lf 1044959922079203408) (lf 53332555702301) (lf 53332555702301)) (lf 114852565098911132447113276))) (node (node (node (lf 1613957) (lf 3260711) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 1144031962022789206) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 963883576398102606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 8191210130727875624974) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938927759) (lf 3391845) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 1116988373152940060) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1022399588717477908) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 990893079265738778) (lf 16040911055) (lf 16040911055))) (node (node (lf 204821) (lf 6442680325) (lf 204821) (lf 204821)) (node (lf 16577454265) (lf 9150368773764572102686) (lf 16577454265) (lf 16577454265)) (node (lf 134155184308372) (lf 1022420481317765168) (lf 134155184308372) (lf 134155184308372)) (node (lf 8523800663) (lf 1153029269363392572) (lf 8523800663) (lf 8523800663))) (node (node (lf 794655) (lf 1026916381478387758) (lf 794655) (lf 794655)) (node (lf 103916399665325) (lf 7896134300734210031662) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641437727) (lf 7305577262904345001996) (lf 52232641437727) (lf 52232641437727)) (lf 115457101795695841518534718))) (node (node (node (lf 598057) (lf 3391803) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 1117018059967332359) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 9372062999808240975958) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 7010501419716539875348) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 102261024309276) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 1022407285433204758) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248690353) (lf 140753058463770) (lf 17248690353) (lf 17248690353))) (node (node (lf 10404098780955983101962) (lf 139646903238684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1107989973884518550) (lf 8412643126002923978782) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415303) (lf 1022438074040942648) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 8117459209618201296958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 1035926879268028468) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 837768493180338228) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338137) (lf 8117315066942334484492) (lf 6510338137) (lf 6510338137)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 10846892702916925472774) (lf 112159112298572) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 499761) (lf 9371864826031473524794) (lf 499761) (lf 499761)) (node (lf 134705812644005) (lf 8117459182130410602508) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1812045835) (lf 3342663) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 927828389891653660) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 1022408384273760268) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 855766396733440022) (lf 8389501029) (lf 8389501029))) (node (node (lf 97866602414227) (lf 3539325) (lf 97866602414227) (lf 97866602414227)) (node (lf 1482805) (lf 1026938369496236060) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 124808529051674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 1153025970023153712) (lf 2007267) (lf 2007267))) (node (node (lf 6375596059) (lf 1116979578067157022) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559987) (lf 9371729710346070769708) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885015) (lf 1022439174357893188) (lf 16711885015) (lf 16711885015)) (lf 9445854497302812229816))) (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 1135020364721520718) (lf 7046766629) (lf 7046766629)) (node (lf 15369543875) (lf 9150512914241415659596) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 140747018027022) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3211609) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 1035922479140667420) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 1022407284896333838) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1153040261929697302) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044749778950) (lf 95666571690012) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 134702322458773) (lf 1144040757645852700) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 140752723410980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114357) (lf 8117504242315940200504) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 1135001673023848492) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 1135001672419639340) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810637) (lf 140752723837016) (lf 1810637) (lf 1810637)) (lf 139104664395965))) (node (node (node (lf 319495) (lf 3457325) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 125353386082400) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 1117005965339394126) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 8117504219226196017166) (lf 15638257893) (lf 15638257893))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 918833285130780700) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1022413882368851988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 936852081955274778) (lf 16040714415) (lf 16040714415))) (node (node (lf 729113) (lf 125353251864604) (lf 729113) (lf 729113)) (node (lf 12819259559) (lf 9371756724247253647390) (lf 12819259559) (lf 12819259559)) (node (lf 48934106587159) (lf 1022431476434206768) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 8191291220809935880252) (lf 16712130775) (lf 16712130775))) (node (node (lf 794649) (lf 1144009971790233646) (lf 794649) (lf 794649)) (node (lf 103916332548268) (lf 8486466139891008454702) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114587351) (lf 1153003977374351372) (lf 17114587351) (lf 17114587351)) (lf 1153061708850118878))) (node (node (node (lf 1253511) (lf 3522875) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 1144039658738401380) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 1144039658134208608) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3473779) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 1135009369000722460) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 1022421579084578838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153052362329948336) (lf 1153024869706203172) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1946378253) (lf 783713205506916382) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 9150548917749667250206) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1022424880169648188) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956300009) (lf 1153042463637340222) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 55528894341157) (lf 1144013270325116980) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 9150503893848021368884) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 8117360102938608271372) (lf 6510288977) (lf 6510288977)) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3293461) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 1035940073541779532) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 9150548933142830039098) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1153042460281896972) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1035914782559158300) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1022421578413490188) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1153022669743390742) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1144031961552699420) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 17181728794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 7969930285327948841008) (lf 1859763) (lf 1859763))) (node (node (lf 4228112399) (lf 1144001175831429150) (lf 4228112399) (lf 4228112399)) (node (lf 104466222637226) (lf 9371756731943835041836) (lf 104466222637226) (lf 104466222637226)) (node (lf 14967087307) (lf 1022435875957178438) (lf 14967087307) (lf 14967087307)) (lf 1024123))) (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 117656670437462) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 1035940071327137868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1153012773601722382) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 810743593928343580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 1022424877082640398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 140748494503962) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429642899) (lf 102263507337244) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449541) (lf 1022421580158320678) (lf 16443449541) (lf 16443449541)) (node (lf 2007269) (lf 7231979464182001549372) (lf 2007269) (lf 2007269))) (node (node (lf 122058542669966) (lf 837765197128482862) (lf 122058542669966) (lf 122058542669966)) (node (lf 8389107765) (lf 9372062976718496792620) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1044959923018727518) (lf 1826911) (lf 1826911)) (lf 1153060609204125884))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 136348502524000) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1035945568885276758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 8191345238716696985614) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600842271574514024582) (lf 3211625) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 1026919677798285340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1022424877485293588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 140750105313306) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563877015) (lf 126452897726492) (lf 14563877015) (lf 14563877015)) (node (lf 16577454247) (lf 9371783745845017919518) (lf 16577454247) (lf 16577454247)) (node (lf 65426915254295) (lf 140749300326448) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089207) (lf 8191327249606954909756) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 918833289090400308) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 1116988373153349678) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114587295) (lf 972854491231764492) (lf 17114587295) (lf 17114587295)) (lf 141304359002361))) (node (node (node (lf 1253509) (lf 3522881) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1144040757645852679) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 1135043453861691488) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 7010609506107596963860) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 112156629106716) (lf 3557187603) (lf 3557187603)) (node (lf 122609573945543) (lf 1022435872735952918) (lf 122609573945543) (lf 122609573945543)) (node (lf 958563) (lf 1153022670817132582) (lf 958563) (lf 958563))) (node (node (lf 51129237069837) (lf 918821194462494750) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 1035914782559698974) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962077846) (lf 1044959920737026108) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456441) (lf 8191345275000580702288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517413499043) (lf 927843786880041018) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 9371873829932193398836) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 8117396131735627300876) (lf 1876195) (lf 1876195)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 963883578881130574) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1017924579749298371) (lf 1116994970223116346) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108203214782563847118798918) (lf 1153002877996924942) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 909820592747806859) (lf 3490127) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8707709976289488486540) (lf 783720896249823260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663171) (lf 1022435872064864268) (lf 1663171) (lf 1663171)) (node (lf 1941709) (lf 1153024868766679062) (lf 1941709) (lf 1941709))) (node (node (lf 10268876947) (lf 86863432089605) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593222676) (lf 138546787385372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 1022420480512458788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 1153040263674527792) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915351) (lf 918828890909671468) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124085) (lf 918828888426643500) (lf 4094124085) (lf 4094124085)) (node (lf 1802442) (lf 140752723689542) (lf 1802442) (lf 1802442)) (lf 14020088513050675347548))) (node (node (node (lf 565253) (lf 3309861) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1035945570965700694) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 9150621000632472748108) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 1153022669206519822) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 963865983540641820) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793849485) (lf 1022438071222370318) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089199) (lf 855780690384781338) (lf 2089199) (lf 2089199))) (node (node (lf 1677910037) (lf 113258757996572) (lf 1677910037) (lf 1677910037)) (node (lf 12416606375) (lf 6862972508620426952734) (lf 12416606375) (lf 12416606375)) (node (lf 16443482261) (lf 1022435873809694758) (lf 16443482261) (lf 16443482261)) (node (lf 8523817079) (lf 8191210156016643063868) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509813789) (lf 927837189810274350) (lf 6509813789) (lf 6509813789)) (node (lf 33538661785629) (lf 837765194645454894) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701903) (lf 8190993956846249820172) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544902529118))) (node (node (node (lf 335889) (lf 3522869) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 139646433230855) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 9150611998930776129622) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 990873288056193044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 1144013269854748700) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784583) (lf 1022438071625023508) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906513073) (lf 140751984590874) (lf 15906513073) (lf 15906513073))) (node (node (lf 972878684850667668) (lf 136348502523932) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1107989974287270054) (lf 9298077834343338311710) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151126) (lf 1022424879901212728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1153042463503122492) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 98964972765236) (lf 11476967587) (lf 11476967587)) (node (lf 8523341883) (lf 9371972905825460846638) (lf 8523341883) (lf 8523341883)) (node (lf 140202699514015) (lf 140746883809292) (lf 140202699514015) (lf 140202699514015)) (lf 141304291885304))) (node (node (node (lf 1384593) (lf 3227973) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 1144050653854679160) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1153029266679037972) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1144026463994478620) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 140752723296278) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 8117504232420335550502) (lf 974947) (lf 974947))) (node (node (lf 4093878285) (lf 963857190736281630) (lf 4093878285) (lf 4093878285)) (node (lf 1116994424494424216) (lf 8486529181489698734110) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 1022424880303865918) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1153043564893814872) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125905692598437) (lf 1026922978548154426) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 1116991671688233012) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 7969840193544191967244) (lf 1876069) (lf 1876069)) (lf 3244301))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 927853682350473292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516153) (lf 9372062981116543303732) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 1153025967607234572) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379454317793767374980) (lf 3211591) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 810734797835190300) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1153043560330412052) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 1135020364117164060) (lf 1466515) (lf 1466515)) (node (lf 131405532684431) (lf 124807186710554) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 8117414165925346115632) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 1026907585385365534) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 9372062969021915398174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 1022431477776384068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136904835801273))) (node (node (node (lf 1204363) (lf 3195163) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 1035941172919189582) (lf 7046766631) (lf 7046766631)) (node (lf 11953940561512800755716) (lf 9372062984415078187066) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 1153003977508569102) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098436) (lf 3342673) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 963864884028997660) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 1022398488803180558) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 8117504223624242528278) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256524826167014998022) (lf 94566925828124) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916265447573) (lf 1144039658134208540) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448465) (lf 1022435873675477028) (lf 14027448465) (lf 14027448465)) (node (lf 16980582645) (lf 8117414170323392626744) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014031999119) (lf 1026915281966759980) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504349) (lf 9150548925446248644652) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 140752723771472) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719037))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 1144031962157006934) (lf 15637881001) (lf 15637881001)) (node (lf 113812943986883) (lf 9150548944137946316878) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282128667113555558440) (lf 1153029266276384782) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911371) (lf 3424613) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 1135002771930857500) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 124804502077460) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 140749836845082) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 8926265372) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 9371729702649489375262) (lf 12416508055) (lf 12416508055)) (node (lf 134154915709076) (lf 1022421580829409328) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986798679) (lf 1153030368875036732) (lf 7986798679) (lf 7986798679))) (node (node (lf 237593) (lf 1035923580733145134) (lf 237593) (lf 237593)) (node (lf 139100906021045) (lf 927837187193028654) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 8117234002149041668108) (lf 69825364418591) (lf 69825364418591)) (lf 141304358953183))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1144039658134208517) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 1035953265466703968) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1153011674492731412) (lf 893027) (lf 893027))) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 11879702697) (lf 1026922976333217820) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465414) (lf 1022408384944848918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153052362330144976) (lf 1153018272636338212) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10404224882845128286226) (lf 139646432673799) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 9150512888952648220702) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1044959920468590648) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 8117504245614475083838) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528357404707) (lf 1116991672560844852) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216705583) (lf 9297996781644673400884) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 1153012773467504652) (lf 6510338129) (lf 6510338129)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3195157) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 112159246516300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 466993) (lf 927843784262795322) (lf 466993) (lf 466993)) (node (lf 128108474179749) (lf 1153035863212032012) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3375437) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 963857187447488540) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 1022413881831981068) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 999881586956779542) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 1035945568885194780) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781587041621250719886) (lf 124809065988122) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 7969876242132420296752) (lf 2007219) (lf 2007219))) (node (node (lf 2080563215) (lf 1134993976442454046) (lf 2080563215) (lf 2080563215)) (node (lf 105016045559979) (lf 6862999537914772619308) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 1044959921273897028) (lf 16711885001) (lf 16711885001)) (lf 9187586568371679461560))) (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 1135020364855738446) (lf 3825606697) (lf 3825606697)) (node (lf 13758963909) (lf 963882476886474828) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 6936714440123032567822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 3227993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 1116987273641295900) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1022413881966198798) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 1153042460952985622) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671562903) (lf 98964972404764) (lf 10671562903) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 1135043453861691420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836805) (lf 1022413883576811558) (lf 14832836805) (lf 14832836805)) (node (lf 16980549861) (lf 8117540271112959230008) (lf 16980549861) (lf 16980549861))) (node (node (lf 104464276177038) (lf 1144008872278605868) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570860061) (lf 1144008871808598060) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072797) (lf 1022439175968505948) (lf 2072797) (lf 2072797)) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3522861) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 126452763508832) (lf 3959808043) (lf 3959808043)) (node (lf 127008023109831) (lf 1135020364117311566) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 8191291195521168441358) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 927840484519739420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1022418280415428628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936169) (lf 972880879511109658) (lf 17248936169) (lf 17248936169))) (node (node (lf 5973155865) (lf 125353386082332) (lf 5973155865) (lf 5973155865)) (node (lf 12819259543) (lf 7896044219945569435678) (lf 12819259543) (lf 12819259543)) (node (lf 52232775721031) (lf 1022435874480783408) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040055) (lf 8560226102284798001212) (lf 2040055) (lf 2040055))) (node (node (lf 794641) (lf 1144009971924451374) (lf 794641) (lf 794641)) (node (lf 1135011022429913260) (lf 9150548926545760272430) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14967038111) (lf 792710503452590092) (lf 14967038111) (lf 14967038111)) (lf 1153061708850118846))) (node (node (node (lf 1384583) (lf 3350935) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1135033558861054054) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047159881) (lf 1117019159478976608) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 6936804515414115024916) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3539315) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 1144016568389681180) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300615) (lf 1022424877619511318) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153052362061512880) (lf 1153029267752779812) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 4093878299) (lf 810734803271188510) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 9298122870339612098590) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 1022425979681292348) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956299993) (lf 1153049060707205182) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88253503491431971867082756) (lf 1144013270459334708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9371864822732938641460) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1153018271025725452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1117004866700378188) (lf 127005338427555) (lf 127005338427555)) (node (lf 5033730115) (lf 9298122885732774887482) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1153043559793541132) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624254603) (lf 3408207) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1116979577059786780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 7010609507207108591638) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836931262867980292) (lf 3473791) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337380) (lf 125351037239324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 135256306630834) (lf 8117504237917893689392) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 6375596047) (lf 783720902088310828) (lf 6375596047) (lf 6375596047)) (node (lf 103366643826858) (lf 837764095133827116) (lf 103366643826858) (lf 103366643826858)) (node (lf 14899970250) (lf 1022438074980466758) (lf 14899970250) (lf 14899970250)) (lf 1040507))) (node (node (node (lf 106501) (lf 3178789) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 117656804655190) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1117004865827766348) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6936768483318561112078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3342685) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 837765192095219740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 1022425976594284558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 140748628738074) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429708439) (lf 102263641554972) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 774706003769131038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564237461) (lf 1022424878693253158) (lf 14564237461) (lf 14564237461)) (node (lf 16443547829) (lf 7674701321951836094524) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 918829990421299246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 140752723886174) (lf 53332690001999) (lf 53332690001999)) (lf 1139544861982818492))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 138547391594592) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 1117010363385905238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016101) (lf 1153049057485979662) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1035926877187244060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1022425976996937748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709681) (lf 999903577189629978) (lf 15906709681) (lf 15906709681))) (node (node (lf 12416393365) (lf 136347495137285) (lf 12416393365) (lf 12416393365)) (node (lf 16577454231) (lf 7896125284738862252062) (lf 16577454231) (lf 16577454231)) (node (lf 52232641470535) (lf 140752723509296) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 1153040264479834172) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885984291) (lf 927840488210939956) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 1135002771931267118) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 990868890009681932) (lf 140202699579599) (lf 140202699579599)) (lf 17249067261))) (node (node (node (lf 1384581) (lf 3547567) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 1144040758250029158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 1144050653250650208) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 8117414150532183326740) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 1026932871938015260) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 1022438071759241238) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 7010609516003201613862) (lf 958547) (lf 958547))) (node (node (lf 1946329101) (lf 927828393583034398) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 1116979577060327454) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101206) (lf 140750105632828) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141303956283625) (lf 1153042464845299792) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905692565667) (lf 963872583764852794) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866527) (lf 963869282746941492) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 1153022669072302092) (lf 1892579) (lf 1892579)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 963883579015348302) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1135009369001033786) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 675618011176157198) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 810742494416699420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1022438071088152588) (lf 1663115) (lf 1663115)) (node (lf 1941677) (lf 8117423158830949711894) (lf 1941677) (lf 1941677))) (node (node (lf 12147925139) (lf 86870344319004) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 139646433230876) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632502259728) (lf 1022421580024102948) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121131061) (lf 1153042462697816112) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 927836090164428844) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124077) (lf 8412634126500250615852) (lf 4094124077) (lf 4094124077)) (node (lf 1818826) (lf 1022435876628267088) (lf 1818826) (lf 1818826)) (lf 14020088513050675347516))) (node (node (node (lf 1155205) (lf 3162407) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 1035945571099918422) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 9298276018015710412876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7010609502809062080526) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 95663954444316) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 1022439170734014478) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 990888681219162138) (lf 1958095) (lf 1958095))) (node (node (lf 204823) (lf 117653515763717) (lf 204823) (lf 204823)) (node (lf 12416606359) (lf 7895990176750040891422) (lf 12416606359) (lf 12416606359)) (node (lf 16443285653) (lf 1044959919260631078) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 8560145037491505184828) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509813785) (lf 963865986695086126) (lf 6509813785) (lf 6509813785)) (node (lf 68723570810925) (lf 9371783754641110941742) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689936415) (lf 1152999579327774732) (lf 53332689936415) (lf 53332689936415)) (lf 14093884496544902529086))) (node (node (node (lf 598033) (lf 3277113) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 139647037456480) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 9150621006130030886998) (lf 5436416071) (lf 5436416071)) (node (lf 16712016073) (lf 999880487445151764) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 3288703017) (lf 918836583665713180) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 1044959918052671508) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248886993) (lf 1044956066809085978) (lf 17248886993) (lf 17248886993))) (node (node (lf 32437673631771) (lf 138546786828293) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974287270038) (lf 9371864810638310735902) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610110881991) (lf 1022425979412856888) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528305946681) (lf 1153043563014766652) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013838499) (lf 98965106982964) (lf 12013838499) (lf 12013838499)) (node (lf 4228243487) (lf 9371981913024715604014) (lf 4228243487) (lf 4228243487)) (node (lf 1144036915261587614) (lf 6936714439023520940044) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3162371))) (node (node (node (lf 1646737) (lf 3260741) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 1144052852743716988) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 9372081021903331885156) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 8117459186528457113620) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 963883575726948380) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 124805575901210) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 8117540261217354580006) (lf 974931) (lf 974931))) (node (node (lf 6241361933) (lf 86867861291013) (lf 6241361933) (lf 6241361933)) (node (lf 1531963) (lf 9371972897029367824414) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 1022431477373730878) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 1153043565162250332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229502117) (lf 1035930177802911802) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551768223) (lf 1135006070466150452) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 8117414146134136815628) (lf 57731139018789) (lf 57731139018789)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p34874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4414f512386761c5a890c04100860bec1bb8334a23f088469f50f5a1ea019a88ec07300ee0bba88dc6bd0f9d446601f80430dd21a0414d51178d7618ca88acfdf10e1444e02080450a8e15242be85a10bdd443e12582b091a317d4887489991a223e444c511192c2295a887c7290cae18424b0c1cb12c144362c68572a217239c4644803809223f440180bca2130fe417751078d5e18723f8c8f10fe2019a41ac8a703a221bc41a50cf8a3e433c03350d780ce435c0f7510586720d82881c7210d1a17c419a833303ca0e6c302879f2203231c47c8906a1ff054c04350fd857a087287dc8ab103323f440c50e783a2439c40e50f7a1ee044c87cc8ad101f23fc40750f788ce162287ad0e50fdd1fee07e812882d305a43fd50f388aa1452878c05300aa0d925c9c3b3076e2e4a877c72511d723e44758708915f23c445750ed905a43ae47e8802a1d322bc873c8f11061439647f87faa1c706ac1b050e187ae0d7286fc05300aa0d8286ec3ad0752266286dc47f0f1143665258a4d010d435e41c87eea1ab16243f9c0670fe622c2869c32707a1433e86787f0a1a322bc867c8f1114543361768086a19729a45368086a19303c40434f8f9f1e1042863c15b010d43162c68576a1870a2c1e950c1849a0eb41c450bf85ca1b0416a50bd8d2a0ee43d150438d96410a80cc5af203122a647c88a8913b230444e50bb82b6090c85cc0f7010d42de43b886c91a7239c469501f8ce6407c43442b385ba0aca85ac44f0c6142ce48788630f7f1e5c3df8701070942c67ef8900a15f0ff47c250ad9202225648888948c4317cc31050ab8e861abc3de50a981de033a853c6830b39429621e861ca1471a6c7c550a18b4a1a5c0508fdaa13f090c1be509d8a46143a84dc47d010d426612c8303072d425e24985ad0b3940de83183970b3a0c241859036904b23f441250958fe6019a831c6870b39237e8318bfc912f237c482889690c322e443047eb8fd62122849c69d0dcd424636086ec91c32384339508f8d7a1f32846c69f2117126482850898d820b42843c7530f9942163ca87450f81420e343859ea1030c24185907fa06e167a83ec4930b2d1f963f28902a0f70c0c81450798fd624043cf507784be1a2283ac713073141ce0658510a0e310cc266506f8d523e2a3e1c7970f8541b61328396a0d7113c7c450698d6a1f0a833c6bf1fed22fe35e8f848fcf1f9c45f50658b3e40961f786872049418e0e58ad8a0c3099482fc3ef204941763988544a0b70c0c1f78392a08b1a5482287bca0b31d6c2bd505787e23e1282ac75b026e0d92829c69f07a9414635f8688a09f126c24b8032a09b1e5c3ce904ba04e41263cb87430d5e1efa823c5f70d8a113c3ab8636a08b409c3d1504387ea1f3a820c3fb0f9d40fe11d82350c2540f62fb85fb043923763f588dd0ce540ee3d290398ce6240448888dc9ff71a7c7fd829905ca087281bc49f093a00ca24ac495092200ca811d023122940d62fc85fb006540ce2e7859ea0631d142e187bc9123239c448502f8d563fda816c7970f7d40ae2fa872f0d42184a73dce7b02ee381a814c75b026e0d7a813d017121d40961818398a0271e5c1259012a04723e44685021849e0ac27cdcf9b0ce5188621e8620a0270f8416e87c520260ac280fc8e711c140763ad85cf203704dc2bd47bd8f2e1ef280cc7310f61405e4888900a02b239c429501390a6239c48b501181aa034c013807b02711fce47287f28c4b106422942c180aa1894160821c8673010c11a81db04090cbe197870f067102be01f828b015d403e407816991fe20ba0b3c169001a059a806c1090e2d402e17e8390a0131d6c09c500785f60d7a802c04105f60c1c0914f898eb23e22801c5610e2d40060208157010d18b62fb862d0d113ffe0ed82029ffb1ce41994ffb846e08d414c44ff89fe106c2284ff988e211cc2664ff784b21a227fac0550472021a7f9cfeb01623fc612a86ab1fdf124c3444fed80ae11dc0434feb807e02ba41cc8ff1071221647e88849fd31a8439787b29fcf120404346678cce1e9448087eb10c623a41c2866f0e11199e33386690e120e1447588f910cd3f963cb83e910ea3ecc3e24fe38d9a14527f0c49d08a53f7e48888629fbb3f242f741b9826e06e27edc519091212da7ecc5a10b393eb634b8fac9f4f17c439286911f4d3f5e09b85769fab0bf419b4fd38bea18427e8c81d11e2201a7e7c75b0e2d3f36249859c90eb1e5c1f4815f075609341c447e98fd221d27e5c47b0f113f267c688ba9f8f0c0c38b4fc58f4619a41c24fc383f6021a7e0c5cb1f7f12642cb4fbd8b963e727ddc1ff1f7317d421986169f6f1c8c34a83bf0f3d3ebe3cb8fb69f3f1e5c7d787eb12023e7c43287e512263ede3e087c30de619943cf4f9f870e1be47cf4fb58b821e5c0af85a71f5e1fac48087a10de61be43e083871f67244c7d8c90510c93ebe3cb8863121e0e1c38087c09f5b028413a4fab85e60e127d4c30304be0e427d3c1ed0c0d3e9639887b29f4716bc3db4fa18a3217ba7cfc3890cd21e7a7cec4990b3d3e6e48288de9f331c6c349879e9f2f15fc3a08f958e3e3e4e1b587669f230b7435b83e108221efc7c7c8711f1b24444874f8b8e621eda7c4c5f70d8e086c31b4f87883611627c2c7550fa53e0e2d785969f0316dc244843d09cd) (ReplayFast.packedGroup 6 0x1d248204391a2421d3c888801d00d22194502825f1cf61e5402288d113c21c84346879f12022444487912b09460c0c1c844a387ae41244f285f70945281689089ec90cb1d248214069861a00748959111076a219403483cf1af1240e1f1904a90cb4444186801d225601a41e783b522561b0402288d10e9e4104432890314d227f44e0c3dd1e81240e1da804312063bb47a081ed07ba266a426c8e7109921961da87232256011446883d7094621941da872300861a34481904b1dda07b44d449038086398c4d7486594d2399c4d344a38d82194c31982bd1c3501a600e825f061a44ac897401da2220114468801d00d2128c38891211dde3a22429c5a10a91128e888872300d2007438885f7008a23441da84a3138a271c346914f139a446c1fe896d038a2702251d111076a01a400e87110bee0114468804310a6446c4328a73140a0f6468f8d7d14d217fc251486587c2360a429c01d0d0a010c01f8069061a44441da8853079e0a6c16d87230f2a0114468804107ae33846968313082221cc482890310ca1e7c717868d13f9214e33e86850e1a01cc020803f0086011403b829f10a60bbc89386e891871a1438a839880d3007438886850bee444403488c29cf700fc021839b07723ad473d48c3808a234401f80432242230c4f089b313ca27b4346872107c2412c1cd83b91cf70a7c4cc48538082010c6688d1d0626356a034d111003a1c443428715008a2344461885300d20f5c1cc4069808634b40208ce1062635a41da87230bee01cc00c80691b060fbc1a180cd1a2a33f4661819b130e39ec4c448538d0a1c548a68398803b444402288d1003a3acc42991211ddf45243ca89e11366274434687210d6e0e8c7b74eb58082010c3968fd490a73acc3ca804511a201cc01f8069003e010c03b80790e9e448418189e113661a3439083e10d6e3ad44f286530d7618cc70d86310dce082c16d82ef04b23fdc14f84ef073611444eb879f1212240c473890510a621cc15a841101720d9c4b783ef20513ad6759912113660f8402288d113c21c84346904b077624ba759c74f22423a264f6911b07fa25bc0e289dc9cf71a3482547a18f2a1e82717c24f1f552326329874b222d00d613d8688803b1d3c8888795008a234400e89c5076a00d453483e11c5e23244fe4e678d2a412c5304e2f8d6e0114468824f05e60e14434886d11ce21dc429891b2092298432991171c36082c16d82b09193010401f894d1cf60fbc0dd8986806b446c1fe8987038a292a00ec74f22221c8c186807300ee1a3401a82ef1c3623241e78e2f0d1a17c4021801d077e398e0f68eec803b007400c82670f2a26bc4cd899713521af41d1824f05e60f643598689070a121c80f48c980e601dc177868d0e46230c4648e2f9c5e0efc0f680431dce0b74204904b138d38be391899713520ed41f0904a9c37194c6f1c6bb0dd12326039807705de010c4e689af05ba07b477348c387e2446a01ad1110eba386c74488c3229209a434685f10e461e54020803f006a010c02283b5229e3bbc7338de30f3e051407081771212240c4738905119221cc302863908d2446416d841106d2192446b88d911e222e43fe87f50146001c03348c3a222386c744874f1c5e446c4e68a05076a0f644614e2f87ae444470d8e890e9e0c340398041007e00640348043076a230c1fe80cd07a23acc7318e2f226a44f2461c68d0be21c8c3ca89cd140a093c179838510c6244446188570c0a0c5c31c836722953a261818259073201cc00c806907de0334020803f0086399c7188de3227e3ad270dd1111c361d3c88d868d0e461e541da91371d123cd43298a73138e27fc1f086b71edf093c7b1c79f202e42ca79ac3b50f2a011479a91491ec53cd688c82db223601144e68a0507b2450413d8f351e7d3d8e7b785ff1ec5226e473889aa26f0ed43a7911b0d1a1c8c744914f139a281489b83d9223218e4251514fa09645261f083dd136944de1da868d0be21e5402289cd140a0f6489b84a304f63cd62ff8f349d130c0c12c83989c37444434687230f2a0f5c74486531c36271c1da914f229227fa8a7c65307de26240dd89509c3701a4744863907ae44443468723061a01cc00c83b52096453c25183fd019a0f441da8041007e454c72d8e1b1b8605b489e5153876a00fc89a9151923e07144a3513582d605dc6e944a38d1a17c43918795007e01145029135139a093c1798385090e218c48888c31202180c3d285a10946135450d514f87e245361f79147932645160dd89649d1344448a385ff22320b6c1eb868d00820ed43918795228a3a228a5c72b0f15452612782f3070a41e683c8862a28f446416d83d70d1a010402283b50e461e5473e91458f3e0c4c8a1c90d0fd210428a0ca0514e6273412782f3070a1aec31891170c5a21a437384ef0416239c51888530d720ac289fc173227b062448f504b8f2a412c3cf5137807e011489a84870d121afc36a8a3109a244da89dc74f060644e63958716a26f122450d5135940a273412782f3070a1acc80f484b83da212a899c2f3062d44c648d904890b70c5c46488e710b544be18183ed07230f541c8512d87a60cda895c03f00860b9412a829a90971c942f8869105ba092c1d8860504e2231c47c884aa2431cb4890510f85ba443a894c6810dd9449e3c38546a24b)) (q (ReplayFast.packedGroup 6 0x452a8ccc6870539465e1e2829ca32b057c1c3429385261a228c9c5c10d6a41a40ca8faaa32307fc3528616a31f0f1c3db518d873e09341c4518b918e219a478c3e911e1462617e8716a30f1a34390879ca30b026406a518384b2402a8c0c0951fd545fe227850a8a9b153447551038c9e440a8becf830cf2406245ec6950772128a45dc8bd11761f947c6879d0cca1ef28bdc57d0ec545e681384a2a2ef0bc489c517581e20b528b9c41908a145c62d69157220610cc241859302b2152285ec5a32296146485e890a9d47061c751516f84c2030416a431fa01a0c7c091516d87821e928b5c4211106019a460c6a10e5e1ec232ec8c111e5184632e8610a2a71a848a951698e56163c3c651678fca23d281dc4892075459638e863b0ec9458e11387f0a2c3055c091515f85e60e1a881c6a3220545768068122a2b707fc198515990f610828abc5ad086615028aac72d0665454e3978fd2a0e31a8c83847cd8e921f328a6c4932299453e24c8f82a29b16b42cb514b8b4644f6349879ca20f1a8c39a910388663f4a477c51911dd43f607880d2a19f15fc7be50c18d4e16cc3d850bd8fce17ba81dc795049e0ebc81d50a58e4e1e2a822c6930b464132809c68d0f4940462bf87629ff71b243e64ff381de034a7e5c24b11b5143633f850c9f8b106422a4fb5809e433a7c8c79522053e063ca90448ccf1e543334f638f2a3f12717c051227924462fa8fca8937008424d490580aa3fea47fc03f1fe523f63cb8f908c2317d430848f98e8e429247bc6b7202523c61d78fb491df1ac47c0461f8be6187a476c17b1ec523a60bc913491cf1e6471747fb80961fea472c5f3220d238e02a90fc91c31e6486048d78f2a42f2466c05320210e263cc83888c0717c430141118072044230ec5f30c3907c601d81f083e700ec0f941ef807607ba211c03d0845108601e8420884b00f421240a3806e028a052c0370149029e01b80a68257012c0954129809604a2096c04b0259049e0258126822b00e408a40bb809202ea05ec0490179083e026820e84230134108420d809a083208cc0390231109e01e8426822f00e408b41138072044a220c04f0881110e0278442887f013c21f4445809e11123e0c7970f81231648288c48feb24443fa48c19222233200bc8e5002d21fe472887e908b2394422483b91ca20ea3ffc8e50ffd20264728808914b2394452488b91ca222a3f0c8f10fc1222647888d690fb23c443e484391e2210a40ec8f110392046478881090ef23c4444485d90ee2172427c877109d224e460889291b7239c47048c791f223da42cc8f910b122de47c88c690df21bc45b488390de220a46cc86f11b522d643788b4914f21bc453488d90de223245cc8b911b1215645c8854908f22e4423483d917220f243dc8ff10f5209e47f88268fbf23f43ef483f91fa20fa384c8ef0e111fde47687088feb23a4384467391c619ca033c7f700cd1fbe3fa80668fdb1fbc03347e38fda019a00bc7e3002d1f863f08016a0d31e5c83443858f320e121c3c799070d0e2e3cc838a8f3b1e543ce47a58f2a1e923d1c7950f453e663ca8f988f8b1e5c3e246058be21812303c5f10c0d13be02b84ee9ccf1a7c73350a980a242a288bc5f7222d3bbe2918eee9cf71a7473d50bf84aa42fa8a0c5d11f7d40260299008858308dc16040af81e602ba81fc5f5207d189602b8624a0631ad481844ff80ae13fa7ffc2351ffd087602a821c88ab015c22a445980ae1162229c05708a5114602b845088af015c22b4f8780ae3e1a101c043040544fe2d88fcc816700fc05940b1807e02c20f1c5fb03c510762fc841c8247010409140d180a2034206ac05101a918de2fb86368273014c09c40d380a2034a066c0510199033e02880ce816b00fc05a46138bea184a30ac5f50c2918d62fb86348c6717dc31946318bee18c2100c043040108260218208840b010c10242078086081a21ac04508693ede3ca8fb68c2f17d430b4fe180a23f82468c69911a144ae34f912aa07b015481e4897912e19ca3efc7df002d433e22f90cea27b033404c913781361a22898cf231e3a1d84780512f88aa17e438b51278e2e043487951198d0a1c5a888cf510bda3d5a879c68521e543de0a4803d21ed43ce341809d2069438e871835ca1673ca42078f088c3f1abc30f4fe181e213cc85944ef89de3f8285ac70d0e221e22859c09b019d23262fb821b119141e639486570f11415634881ed04e1407e18183ef20a9405e3a686bf0bee194c85a4fcb8bf61a14102829a9f57122428c84ea9ccf0bb47334eb586f63ad2308c7291f9618427b7cec102da37ba739ce7302d63b1a3c9c74d0e5616343c6449b8056126c87947918f221c2c3c94f6382d605dc6eb4f3582aa054c3c64eef8d7e123c2884eb586f2021a759c74f0cc20de43c54e899d1206ec0e28b1c9d132de40e58a989cf71afc29186ec9ccf1afc29386ec9cc71d3c1bd812f06bd21b64368877226128163ca9078921f093c432c3e70d6e218e3ca8f628fd71fac431479f8e421a34251c7950f3d0e462fb88c880d31d2488d401d80d20114468801d2242278200ed111003a44ac1c88a050f2a1a34390879f12022444890890f2222219400e912b0722281403489d1079e0f747a0874f0945219600e806922422192502c3b90746266a432c6c113da) (ReplayFast.packedGroup 6 0x232e30184b31126232a46bc8d7157d4b0623e8434a55f10f481885c3122e226c27348d7a55e2b1c46b8ac90e422b042fa8723156a1c647df52af8d364aba95fc1c515094abe46b8ac9255e2b143ea9018a55f235c56487190e3a1c7c5608ab50bea3efa88ad11508213efe3aa925c91af1c6446b8ac7255e2b1438e8ac10d423e8c9578ac50e3e2ad446b8ac7078e0f2c55b8fbf15394abe9608ac10e4a2ad446b8ac70e321f6c34d87b3257e0f2c9578a9ca583235c56386a12032235c3ed8ac6a57f235c56386f30e321f6c3d983c7156e0f743e090490b7216f45618abd202e2aea957c9131f62235c56387db0df21c643d9839b078e2adc1ee9103849a0e1246bd1030e321c6c39087230b462b145608ab5255e244c3f286990cae184c0ff88d715394abe3908ac10bea1c8c55a871b158a4abc8558ac30e964aee17d9138a55f16d42de8f9d1575440e38c8ab9257e244c95d8ac70e361c845628ac122062b0c85585b9157a163495752bb95721c6435392c10fb64aea960cab90e32430295fcab90e323ec495f8ac721824b0455a871f0e4a2b1456092af0f02441a960c6a70b661c643db92c1078e0f2c55b92c3849a2a72960c6f90e321edc1cd83c7156e0f741c252bb958a1c7495d8fb915814afe38d8721158a2b0495ec43311a14aee38c871b0e3a1c7c5638ac1156a1a840ff8a9d1f7e2adc1e38fa29f7f09341ee871b158e1c7456086a10df21bcc38c85af0f6e0e6c1c290b7123640b48ed86b50b6a3efc55d4fbb8d563eea95cc49d0869468e5e8826923462f0295bc4330d46185c1958548a3471a8c39b843323462e2a95ac6050eca4ace46288f4a5630a8414e81f504b600ca957d15715814ab62fa9138a5571d3c1bb9006a5531c8c1d484a2a54f0bc48fa52a588661522951d097157146a635291a8a543198400e8086a53f194c22b477d8efa1dcc38b529d855a083294dc31303dd042e0858716a533024c0768feb016248fc0669297891e1b3493a529582a2048c39c9009200a1c5a26bc6c705a1133e26b8679099d132e26584bd0d1120d607488350a390b2e1659274841f186c107529381d220c445181d10a3a061426c923ea523206441f8127041a061415180cca51f038401b804b01fa1fb4946c80f250d4a2e33d868709a54a260bb80a6a50f05dc089488d81fe05ac08940658f0e120c331888d0c2d018643d880f00ca01840898119002a07ac212460988fa1a74304488d8f0e1a6433148558e6e185a289c88d10451436286851285c71fbc42a82e2a50b17b47be52838842220c40052818102164a3e8c75507fa1f4293fc07b0b2549f60938013041949ee23b8456a4f31c2c2a252778cea19fc26952758d5646ca939c4bf0a89205e44188169007023c401527188c61fc2917c2fb245d406e3ad901aa4df1d64363821b0c6549b633c8687053149ae35487330f6d49a625c84c50d110d8e115803b0096050484a435b86c61c4c1ad526783aa016c02e884710c220f410883710c7607ca29ac5350e2d499627c80d08fef234c3fb46098c1210d2931d15d0a9149862998596a4bf03f4089525d85f61c5a92dc1df040949661918122865b0904016900d065a1834102433f86960cfc38b525786a21c5a92ac75b0aed494e3268452a4a320f440a524f811602f4052924da1ca2012925c11123da04a2924c07b0a59491e1838032a43b4874403524582020594094881d1051490e04680a32483059441287f8a47f024c07680ce8f7f3e347ef87bea47b1c543888360a4771e6491c88db10d2245c3df52398dfa1c1491bd02d246b3ecc1c252338932174c2cf5231847a0812917c74f06b948b60c7813f243e0404403881d0251426e022909aa4573d542f38f48a4531ce42a35227a202180a912c7010709488e0808126a443055c193837ca43f023c05e4f0f88d61194787521d903a049a90dc7590c6d486635b824f10c5485e2358da4a42b20f43f7521383962c9a908c7432092408c4724fc588e23f12907c1d503dd48361438202a417337c18a8d2aa4130e741d883b31541481e2da859ea40b0b0c07782eea4071c84826520187720e8c1da8b8ea3ff011401f84d0a2331d3c88c51fd878647ee34a87a2a2330bf43969118a3f30c0c7e751f784b20e528efc30323bd47d63a79138a3e7409c3d051f18d8a086431b51ef822247b6407881aa3d703b405a51e98d6e1f128f3c859063141d61169094a0870fd412f90752085479638d87a0a3a30c0c1f891d10f9d478e18183f1072547863ff8812a3bf0fb48eec25f0731476684a91d8a3b71cf43e051d9916216128ebc6a907921eca8eac21b06c9474e34987a2a2ab0ddc8aa47cf8eaa0fc43e751d18d020e628dec7390e9e46f28e7c73d235d473639c8716a3971b143ab844f0c6147260f687250c09471e1f591c2a38b0ea447351c38d6e1f0a8aac2fb22a9470639987b2a37f18e430250418eaa1b2c82051bd86ee1e328ddc2fb06ee0cc28dcc255053946de12a82d4a36b1cdc38b51b384aa1a228d8d04f0d11456e39b915aa35f1e7481387c0a23344641cb517f8d8a45fa8d6c7371fa546ae0498032a2db1c8c8b651a983fe184a8d3c2fd07253f2e35c8fcaa34b15fc2ae4fbb8e6a3eea8d1c1ff0c2d46861e087230f411fd63fa8900a33f1fc4403519d81721ae47d5519b8e36))) (q (q (ReplayFast.packedGroup 6 0x43e42c153cd8f561f729e5c5df093216720f9c22103aa07ca9e4c58d0e56151a9e3d1ed02254f164459095000a10fa9e1c52d0d3a13529e0c099057603429dfc17b277b07448078112a77711c428291729fcf03dc7f353b9807a119c84a53b7811e02ea474c8e91b8205bc6e15391a72205f40b78c88a76b0a6414f80f301614ece34285f50bf64e84058807d01e6081414c53b18aa633ea9d7c409080635129d5d3ab1a8a103c6ad528981c24a229d6cc9b0bda32729d5c40b081a350a6dacdab0bca36d2916c0db24594ea668785ed1a194e8634293a0a74f2b9458c8b1f16162c041ee843d242133466688d1b1ab60c5466753a581b632e29d1cf8d0f814e8614f923105394e7e1bb91a8a73b1c3420f8546814f12a407280a697e7186c5f9539b827a4e1607e8126a7034e046c784651b49447e9c2911f1a554e6618a920ea72f05340a28cdaa72b42544098112a72703b404980cca723341c0b68c92a71f010c01f829ea71b03849c5c08d014548c62fa85fb246133469c58cd1061e33229c5c311062634729c4cd710bda35ca9c3c4c301614e1611682271a2d4e0e01e803b1a414e0623684691b0d435e0ea90d6a6ff4dfc0bc816f198d4dfe668816b1a0d4de69bc87eca6fb03840748c9aa6f74d3c58d5379901e04629b5d36b192605dc668536b82f24daa9bbc02100d602c29bac32923514dce6d285ed1b554dc63868546a6df024c068536d85a60b441fc923ea6d705f46425369a6d2354c1118d3ea6d308c41138d2ea65f11d49974da99b52367c2f28da29b5317b42f38da8a6cf336c2f68cd8a6cb05ac684536382d634329b0ccd70aa633129aac0e1011a4d529afc07d00f60df29aec083010a0df29adc12921f6160a9acc1230a894d5e0b69356a60f0544983535781c202340c39355814605a60b481d0a6a717d42fb82470cc6020c1be51a98bea17ec8d45351992205dc667534f8bea17dc58c863b162d4d367ef8856a6971c342a04cff9a0a33fc1898cc6a6930ce491e5347827e04a29a2c04f009633c29a1c0b1004e048a9a0c153267f1c442fb85f90af215dc27a8452a67b36e499dcdad0ec235a299cc5af214d4cde2fa85fb0482081299ac4fb247d4cce17686eca66301cc03e80f501ee244245cc8b90fdd4cbe2fb85f90abe1152996c0f50dd94cae87280a2925f24bc4998086a65336b42f68da6a64f12fc992c47908694c8e17582470dd1437e388871521bd4c8638887150bee17ec1af836107f2087298fcd2b19be0c4c6b3531d808a01042a4442780ce220c213531b87ce21b44735319a632327c0bb8cdca63305ec0bf8c84a62f359c2078d52a62b346c2ff8d5ca6274c4c64f816d1a214c4e0bf817119114c466d881711a254c3e4588588a617056c0438243047e0a6a984c3410f154c0e07a852ca1b71c44386848121b54c06341859ea4af170c5b14c458b9231128d4c23f040945a639285ff062d395e6b4840f1aad394e6cc8da90aa633e2724c2e50dd1391e35490189c7b06ec5bd4e358f561672718c7d7211d387658d8a6583762dda4f4c72f0f6d278e36485dd1f091fce39b91a88a6b012c29a8e268c5f1fcc2c145718cea19ec16a4535809a38d4661804f1c9215c43179257009e39240268e350ae218ac72b862f2602330c3878735068e0ce471e8e3113d2394c29a85391c8e4c0c70e4571a602013471a804f1c92014c661835906a20d1c71e89e30ace15c43c98e530e6a0ce48b48e3113d2395a4f1ce3d009a38d40278e491f8a391c532872b0e6a0ce471891691cae27a42ff8e5313c614e4984516984764c2a532c04f1c923f1471e804d1c6a44bc042847508ee45a47298a6506724bfc986c6a51fa5299672b8e471c621854532530b88ee198a4f4c7350e5629943b08e4713d214fc984c3131c394c1e0838122a6031ce40268e3519864c02532c7610bfe2992982c87f11614c0e18985ff13c515c62b88716a6030d6492b5009a012495a97fc1db0401430639890c0a5fb03cc7f54ef1855a3bc297dc61704823f4a97cc0f301ee134297bc7710ef61c5a36ec6dd0daa1a22979d08125e51bc696f86f120c94bd618192f3a1060e62978c6bd20ad4bb62c68788a5bb1a6c96652c985fa47328ebc72723ad4afe35d86530dcd46fe0f291be8de32afc37892be9f4b17dc3ab91cc9f27151c26385448de31bc42e78abc9013202441546f1a5ba2a1437885d515911bc637885b50e8a2afc3de89130fca3e4c9768ac69f274b2434d88d70e8a2afc37885b50f7a245446389130fca3e941e38ab51f262b1439392ef8b5e1ec27d2d2ed158e1a6c7d252eba2f21ef2964c7450de24b7454285b50f7a245448987e5157e231c46b92c925d62b1a964c7db2592416a976c8d725d7452c95152c9957e1d143dc88d7158a1f742bf83c725921d9a7c9c57f1f251bc696e8a850baa2b2435a85d315751bbe37886750ddd23e62f988f8a5d31a6c80c52e7a2ce1d8a972c7551f8d4b8e2e687d2a5c3175496fca8525bb071455f52db8e9e3f1a273c48909cd4b66819868707311a9e35385b31f154b5e39591f8a5ab24544638762a5a7124c8194fb98e6a3ee2968c73906614ad6348836b03da4ad2967c23d05dd19763b1865d0c394b362d78f8aa59740b43368384a2670dac89952c986d62ad2963c64d0d761b9a962c755211d) (ReplayFast.packedGroup 6 0xb6281fd03f04393c162018f04a5f7185c97d8200a9a30f8c2e39084a0e71b3483954cf84be0fcc1cc54cd8d3e1bb2a5bc21b296e0d941ae802f02a604e2a65c21b0eb249bc1ae863906ce1d92a64c1070271531e12e821503c5531634687210c0941fe180907ea98712742cb502f892640baa60c1f503c552fe1ce81ed22064d3489954bd87620b741259054a9771b0412a82e50d3e0b4419c8298a94f240433694a6a973095434f8688a96f3e2493794b588ee1142833c69f0932419a1dec0a1077a377a427c84f121952b68bc902ca8c34aa485891c4a32b0bcc1d39194a2070bcc1d29102802f005c4158164a543197c950530588ce4c12946c14525194ef60a293bca80f04fca0350f9829243e29f6c45d27d94f1e0a093c6a7ab089c9ea53c5809e4f129dfc145277d4ad639292b4a4a711cc929512f80ae44baa1bc39d29591bee0cd86faa1cf0404873541d8e7a5182150c10105414ece2f0941ca6ab04fca1b52b782da4d52957c67727654a3e09f928ea52b041c94a52398d6a4aba39bc737256d019612380648cd719ac91c51718e6a45c2488c6771221522e237948aa90f051ca43548188f2520213bc14704ed50fe06f943ea7cb037c9f244e381be138a9f0c46927c146d62fa91b4a7b3050c9ec54b3893a16729ccc22127314d5e09f9356a6471a7c9915287828a4a1a927c0d9249d083e113820ea53708ac94d51658e7e45928cec5bf233950be120942ea93b13eca4e548f8482523aa58c11f2451448e0a89122a7cf11f49f342c589320b12907c221241d4cc633b9330a74319dc9d0538d82da4e32917c377245d23e635888f8a58f1a6496351f18eb247c2906c23d2419455e39a91568c3f1d0c30f47fb827a1fea472c74311c9238e11b88e2956f1bc455b53df81264f7a9e0c0ef278114d60248534a6df03b49b749e387fa278a8c8c737232145ce238917289df11cc277462588e218927ffc0431ffd52be36680cb05b151ee180947aa2671c7c89954ad87b244549ee54ab85ca46e2a54d0b7121a1e82847c749211d529e7ef8384a3830f2c8e054a587e201a28ebc7db23ad528e3328669246d0ade15b867109d9431e12190c6a94303d405a5473873a51ca46ac87b11a9527e23984f508ad50be23e942ea93b06a487e549b8096050c3f851ad840246b41015499844e17fca4bc1d503e152563948612a26f03bc06893c1226d18a611d86290eda198aa49c6bf0dd619e428854918d9a143aa47c60f0409053e0a787f0a91b1a7c375548b829e1d842c45489807a21f43f8800b08410006000800302c9521e1898118a53f13d42af929f0b2552160c493b6a90719d43408298a903011407a84c1010e009421a547f8a5e1662a3ec0f101a13f9e1228fe6a87703d4a1d547b85fe00caa3cc0f70a5951de27d80f10a5951d634e8688a8e70bcc9ee934d06314c169828420a11f1f648475471876a0dac3cf916722c951be15d927f81de38ba259c4890965487623984528df74f8c080921c85af01fc93f42cf85ae1a0416746738dfa1bec339546d8c9e49baa35cbd91f1231ca4f4c6a113d151a648d87c2a8cf1d6c2bc5465875a2b92a31c5cd0b2d426e34e82450dc6426c26654618e364baaa2fc6bb0c6151762e78596a8b70594412880ca70b03f49c2540388ca105426e9402a4bf04f492f54598ada04e2a2bc6990c2551563858546a8a709a410353c786e24f1c0935451860e0432a27c08b289d3ee63518fb8a89f0364052544d83aa0832a25d2690161512601e84652129511e20a845d0841511623f8086a887047400d416982d20292a20c475010d50fe04793e4854300dc074813f030e012c150533583524cd2a1ec47309f2114287cc11321f21612a1dc4c1016150e684a883303a14e1e07a9386a86f05ac0c381d0a86b14ac21a42a1a12a207c0934297852e19ec1505433809e4e52095c54b025550c62898442a85f183c3315305a60a160aa16c15b27fd50ae23b8454a853120c2c9542784024c341025425898e02c28dac2fb2369508e260852ca843039425480a4a83f0234052541d828a064ca03541b8ea6175c36450e7827e061c8738128a833091c04354178bfe2dca9e3c86110414e1609e93c72709505604580d90179504e32b94118d321ba2a07c10b027150360ad8ff4a8170d3c1ab871680d31f64034540988ea1142a03c0fd277d501604980ed0161500e2ac843ea247041c0d38138868b0d1489154018a720cfa4c9c9951326021a9ffc24706f94ff623f8592a7f7013c938401b8036008c04353f98032008404353f788be137428e5283802a0034258928301494fd625880a4a7e711fc27a855f08a14fc6091872b20194fbe3a6874b08a94fb6027841522d54fae1238662a7d30c9c8b0488d828a223204ac095012e1a229f3c60f0869138e271819701794bfe15680ba846b08d497f53e589be02f29f1c19b243d4e5601c9394a7c3105430d8440a6671a7c99947b58e621ed29efc0ed1fd513ce27984fd0d111b2636487d2a7bb0e741ec88e6a7b71c6c251526b879649aa162c5d30b2d0aee15d82c50d114f662a9812884ef03fc189811084df09bc3348276a1d3074487485828c1b183419c53d782aa158c09c53d5809a118c30d87ef108e08429e9c03b0286012c2379074a7a304fc080818721ce049a9e7c1490226)) (q (ReplayFast.packedGroup 6 0x216e34891c903da216ab11c69d0dd15886348863b23924ace9599164ac3f05149ca561d88fe14b2961c24f25851b0e3a886c2ac37032c7f156198a3212cab0bc5bf217954fe34d86c1267249ac1728255079654fa925c0fd249558561278384ac270e841d18b329d871d5c7614f8b9f0619e47c5561185ca5232b07c39d062d583623782e2ac170e841ce8adaac13106421a530d8e6a4c32b03c2e50dd5581631c8e498d3e1b0472456038d7e143ab00c6b529cd139e28c84e6aa931aecaa455ff8d261a3457b55fd8e6a441c219863922f615028d8c6bf236157ee0a1935aabf3076ca47551b8d26546aafbc5f10d1e1e6435b824f11b5573eae78866abeb231c33755f384aa535aaf8c71d0d1e18128e0c6a9238157be12a86c105ca0b42af6c5770eae1892af5c481217e031429655e98b5e166247fc09511fd3e862de8fa09d87113c2bd47c58d6a170c3e24bc98d6e2f226f8cdf102da3b0aaf3c25505a5579633c867f0dd1578ea0282d2851309e41448688abc3127c0584bc98d6a2f22aefc6bb0c69577635a945cabb7096417755d9a94652b2318c6bb0eae193431855d78fe62eb2aeac69f0dd1574e1c290b10f4956e635d95b8aba319e42ce55cf90b20c5aa6dd4db0c6d57361219000ab97014c02881aeab93011401f84d4a3cf479c48355c7aac21ef2ae2d405053556e634c95b8ab871204296485790ae0c62a2ec799049a539a2d8c4930b625172a73c48929cd4b662e7908125b157062ea92f2ab7f3ffc1b043eb87d640b2adec5b5036948de1f386b7049e48daaddc0b705b156e632686e8ab6f1ae424488dc9fa71a647e955b58d3e0a6aad9d2472b6312742cf55af9f1a3f7c96555ad8d6a17243de4865875a093434a8864a9530ea4a5447f585e61fd495455ab87ca5182ad4c75b026e173c2bb55a78b9a53ca923c305248d38f671e8b1ea4db49b4a3155a3aaf2568c5724f9f87ba3e7aad2c69f29e60fec12a82e5217e17442ea923f0539568e1d18b1cab433d5c7b087611e51567e05980970b395676a5094df0dd9566e2e68598ab331a6c3eb87b0ab2f173c2cc55918d2e0f74ac85595aac252b2ac9c36b0e7a5592ac8c24d2b11563e34b9588ab1b1af43e9558b8086010419b55898d6a122491d47338e664972ac3c5d529e5561636592e38ea64b8aa64c151299156061f09570a0c341840595575aaea5602ac1c69b0f6d56065d683bb155155fe1fc81b88fbf0be417b87df106e07baabec3f917ad55ee1fc94baaaf30eec1d08c1eaaef095434f82e529ad552eaa58bff07662c72abac3b9076e2c72ab9c5230dd51c263cb8708a7474e8c4794eef81963bbaab8c6b7205955be1fc94caa4af1d6488b4ead9d5a061c76e4c45988a171c92b4c45988a2daaab0c6b72ac13f1e2fa872f1f8d55b61dd87a0aad72c748c38b16aad3553cab3c3bb15c93fc63608ff0aacb0ec447e466f90ce19ba384c66b0e1223ac85b866f922a4b2a335c66f0cd5558e1f08bbcaac31ad45e354a9a952239aaafc1971c852e465c88bff07622eb25c8c3b507722e428f9c6b707c20eec8f9902ca0ef1b0483b555d8d2a0ee4a5654b98d8252e2aadc3dd07b22f62aacc23705dd555e72180db27a155563658ff09ff717447fd55539d0a05dc70a554f873a553aaa8c8e717ad553e1d08ad2aa9b0daca3950878b9a421a88dc75507fa446aaa5c3bb076a2b4aa94d529073142be2ea90aeaa9319343755547a7ba2d22a77c69d0a4653baaa2c523091e1342aa1c6931865176e1fe85db1f093c562f58f14aa8306bc3e581b0a3df03f409e91ee87ff0ffc364c5dd0d9154fe265829c8d871b0c31851b38d524ce48d955398ea61b2ca9c553d8e5e1a8430b55398bb654e2a9dc6cb2a730ffc3e94b4787b22d1aa9bc49309a553ee34a88bd05ba092ca7d890889af0fe426b55358c9a49ba42ec85d121954ce2078ec2aa63092c16e94eaaa5f08c4a1c552d8d061c5aa95d05f20b654a612c83d4a0ff0bfc83f5527a8f61c5a396c74f0e5a0ddc3c7439587320e5417e83d4aa4b2cec0dd8ab2aa4711b43f8552184be0fcc1ca551f8e9618c2a8ec70f0e261e3aa8dc48911b5546619283d0a0771a4c35c903aaa2f079413855158c7249baa89c05500ae18daa88c687053521161068845103d543e1f8918282d30234070816d02d1543607f8110a3df47bc09344e9816e13a2a63c305298d542e24c9072aa13127c24e947b006607d419851bb8e5a46ea8eac3f923a9541e1ec824f071154162f986b111b510ae018842b25f51b3636684990d1144ce1ce9132aa07086c1ae55018eb2086c1b054ff86820b52a7ec0e927a153ee4268272a22b0e7c88a9102a9f3082c1b3835ca9ef18e43f954c185fe5302a7ac6c30ea218ca15ec2bd03c54a4e3f89292a983095ca6054f38d960fec7c254f187420e7c55854ef891e134a7f7c69d1fdd53b61cd83eca9d7028434b8272a9d3020403d82eea9cf1a5c46d54e584860bba8eec25905fa0f141cb5183878a460a841d08321020e5a264c4bb09921a22762c3f523b937d6762816d1be9538e59381bb16fd538604a80b0a9bf03cc05a4fa98cea19fc26643ed87da3ea2a6ec63903ca184aa6dc057089a00caa6cc2390439135e10d84d6a3ab1d648ea54d7853a50148db54d580a601440db54d3826200ca854c2d12152) (q (ReplayFast.packedGroup 6 0x1abc63786b717aa0fdc60e86f714a654d4937906b18d2315c390874522f21c242e382f129a513a663b879b07ee307443182490ce2093c1268bd517561a7c172886b120231dc7c6902d0e8a315c8248c6f0d82113444e87dd0dda145c7c4821b20d610dc16984e9189921ae1fb8c1d049a2eac954886b17f9391e1ee886390c6391c37c92349c8f40b4379886290d72c6c1fb8c1d075e21d2339d0af16ed135eac38bd4889b24641fb8c1d089a1a7c8da8c7509ae2ff48e083cb0fae31dc1ee904918de19cc380958117aa54fc10d95e28ce7135c5fe91b518ea113448c91c10fae31dc1fb8c1d07ba2c6c1d082fb10d619cc96544d787ee307458d91b518ea113448c886b27ba2f5412a82e51c8e1f5c63b83dd232a41245bb84d718dd391e8da8c751c8e1132a2ec2f3259546d658d83f7183a0e8c226890b0f3e31a48da8bfd10ea3eec3498c36a36b0fdc60e83a312161e7c63485f5089a21ac9ee950117aa3fc461b48758f3e1e8c63485a91f7630da226c91912162eac43a94b5236a2f545fe844d1f6e517243acbab10d60fdc60e839f123221d45ea83d92c2a541c380958118ee446c5bb815f163521d643583f7183a2464529904118ee0f74824969518de0bc4380926f205a1ad46268b1b10ea534eb498b76a36b0fdc60e839f1232242ca5a8bd5089a31dc3aa87d718ea1e7c8da8c68889b0fdc60e83dd089a5a7c824902d18de1ad47c4926f189a1b7c2278c570b8e542c5bb54b587ee30741cf891910d6242c1ec96150df21c0445e958128bb31d43eb8c76a0530f749124ebd8c6e18cc20d94b49c3b0bcc8e283a90e46573a6f4c24104050c26184826307310fdeb4e8e1d07de0fda215c095015d0fdeb55945d17562f5416e8e1d2d325ab463a83c716360fdc9af905f29ca099475e8feb02da37a21fbd6ab2d5a31d41e38bfd16362f541fb8c770d6e5aa4a2e8bab05ba092c70e969914aa294c181905f205209941318c570e8a560448b884d202a52f4a7582b118d230dc105872f0856534c1ad56ad97aa0fdca2e8bab05ba5a643cd87dd1e1a5a6476c945d16360e540b6826525fa381a1fbca5507ee3872b55d05b1c395aa6a2e8bab076e2c6ab53c5a9186d5a9674e818f1c855a8e3aa8716ad431cc48fc5179a2f25a7e83487c30f8242ac62686b70e8a31bc5ea906b18ad5a66b4c8bd52d3b0c0ca678e1cad371ac4310569987be2ddc1f08c7714aa0fde52983f69f7f1ce47df56978dea1e92b30c49d083954062d4869322d9536e12c905ea8bb0964901905f16ed480e0dd8b1a90b71a3490146738e861d146378fa518ad1136226874518ae1d0c637906b189a1ad4363926f0bee1ee412687010fba19341ee869b2d2a31a434490b70d22121c339444d8e8631bc2fb874518ae1cec38086f314aa294c340945d17aa49bc7c4821b04ba098431c844d29b6491c38b81350e7254045fe8367074a193442d8c68a8bb1a1c3a18c6f0e8a315c38086fd0de60f9c35b969510d242dc48d87c30b6a598462685c928ba21945bb8c370b6231d2b4ac24d140b0e7c1c246f78e0e1bdc3368665140a0e1237fc7070dfe1bdc1d195d987ba529ea5195d9294e128ab09d61315de0eec61456938eb21b14a89821b07f2032ca8591d5059e04bc7f356918e72010c0208334856f42c4b0a40b98d7202e42df82b6a1af013486b568f83962a3ab46c63b11f123861d688e121621e7a32ec741087a1ac432e50118e824042b45c47708a55a26359861ca9571a7ca5556878496057c1d5966aad0b057c1c554798dce51e437456838d0e1332b40cf110bfe3b9aaacc0ef057e5562472c63b11c959fe1d183dd2959197631d865cacfb1aec88b96372043082c81043eb8d6e0faab3dc6bf0a1559e613a80e304e155be38c870f2add59de200835caceb0f843e151c387c2470ab39c5c1238d59c63a28b10acdf409c3e1566d87462baab35c3e5071147c61d78b1aa2ff113c761917f23e204d482752258f861f043369224aa771754a9d56698cc61bbab33c2dd04dd40ee2d4903aaccb0e8ca8390b127b5598e3608feeacc3472c36f917eaa071c3c3859502a0430b6c810565fabde1a7c17282130dd21bb42408662973f1a7434f8b9e8c231ca435e87490c2122e645c8648a17711d422a5079883e1502308c6990cae504c83c86110dce42ec3c5565d86d61042b2dc3e32cb31724834541989025062b2bc36b0e3e1d92b2ac4992c35594e24c85d31f0559463eb911aac9f1d3c3c7564d8baa22fe1fe88beac971f6488d4c1b8e7a1ef2574cae918355926087831c95d3072c57456478d7a176ab22c7350c25590e3f287a2836f0fe40db56418dd61bbc34d87dca1af088486b527d903a210c93e563f811602eab1ec04d212958ee39387b0ac7311ec022805101de431a87bc17721ed4d560c780db26aa43b49db506f879241ba795c4091e5558de34e96358fba1ba2b19d14d0bea45c48019156ac6341b4059562f804e58b603d8122ac5715fc85e50938a461afc84944b78ce212dab14d4c52202461a39bc5b30e6e1a9ab13c6c104aa0b94b1355e38d82095417295e30539000eafd80030c5d589eae282d2ab8303f49ca43f787ee5702a98c3b72a6110ae351842aa9e30e8ca7855498d3255223e2c7450f89551634e9544ac4b1a1482f550b8ba6542a8e4c6912391) (ReplayFast.packedGroup 6 0x18ec53e401d85b60d9ca7586770e1a0ddc8a182f5008a010400e953f8f0a151a8a1c7110e2a17d44f78a6d21e20ed41eb8317a2861e7a17ad4eb0eba18e49cf83772a7e1e1437282f506ce0c5cb1290f7a19238f218bc2e505b60c5c6008c21286e2f6218bd0f717d20ed418b50f787460c5e1e8938885eb0b6c1b3959b0e420bd445e879f076a2e5217ac2f518022e541dc831685eb1c8434683b505ea2ebc18bc3d527110bd648388591212213488581ed1a4e3494303826f062e0c742f682f521ed566e2fa8c6d18060ed4a7193892c4a0f3aac2cc232aab5894a715549917a213ca5e553f8cfa19dc37390db01ee3ad2a96c7110e2a17dc2fd835f11c648f2a94c7110d0a1c5433b829b2a3e0b941b084012a4f04c40d390f2aa3f1a1433b829b05ca0bac81e54eb98f2072c59954e7956607b45934c7f98fe07b45db50798b4241e2a69c0ed010d52de17983a9062d52d60f68d2a9aaf34b46ab826b1949528e6968d6906263382a47c23b2079518e62d8c7311f23142a20c5f70bf25a2a909c5f518da17d490952cb83962cb293fc7150e1a0cd42fa85f71b7234b46b48ce106263012931c7110e2a0b0c15f835ca46b17d42fd8285240708f410151f386a60b528f3c47b0a8946d60069286a19307140e58a9aa03f17d480f4c07890245e2602cc07180618ec602509d96622c9c31d8b2ca0f719ec34086e8a0e705c40bf8ddca04b05ec0bf8dcaa03f1cd48fc4fcf88fe43227c2c71b23e53dde34a93da9eeb3ddc2f38f7e9ee33dec2f68f769d7b54a41c94e55877e0f0c4974e4592ca0f0c53f4c7787de407c83d8239207a01d4181875b18ee47341be4c77808201149e44c758bd617a47b94c6fa3ce1e92634c3a30f45315e9238fce913323bc44c88f8989b197c3308086986f3dd472a84df1ee130763ed90c098371afc02b8051091e42725fec48924712f5635a8c1a975741cc31b961a96ef1afc24c850b0dd6143c2e9927e96371b1c10d8ebd23652996329951e94ab0f048d0885d06350ace12582b294a70ee434a83e12ae20b741258917122621343f2827302fe1e8a47fc72725b5227681290329127014c02b857a90d71d6c18287168fd702c405a869f01291ede20684091e811c0602b94408c531a1c33d95c88c431aa43db44d78a32168c7bb444d841656ea1fbc9131f620e9e1ee9102856b4f743f594bc855f0ad433682ae870f0eb412681fd87ce060e35b886282bf0624722411d89ae04740af913f18e904761fb8c1d10d62ff41798b1b074e04741c290b71236057c63a9339186e188463b8a5514a61cc42d7889d2d3e2ddc2da96531f06530c626849f2b12528c39d92470e2d04764358bfd02be31d438093390d3630dc3108c771636113444983f7183a295452982490cd219b4338824f17aa1b048d982e50d9a313439890190b5e0474b13829b041623fc03f807b01ea1bac31c81832a9231bc82490230c3d060e95c862924c504762d787310d8246cc24f849d05ca047419c95ef05a6060cb208fe1035a57a20c1c24127ce08142a48541005a0564091411d8b5e1a6c80c8731267207dc0fe803303061bac32c948f0a92150408e81090b26400caf4418383ca0e9c17985170dbe509c20f84b3096a05d40c1838710ce42dc42c891b06361bcc81648e190b219ba435c70102be1b2c63a4701986e188463b8b1b07ee30745d5824d07561a5cac48c4d24062ddc0af965318e91b2e35483cb259918de23984548c43057c63a84e98fae4ba21f2c2f30e46574a0afcb1b07ee30741d784e90c422eac34a863717aa1b2c5bb815f2d0e0f9485b88e1121a31a43d185a10b52566c43546cbac9a13a231bc4e90d9642bc274904107ee307458d86211756093434a8b7714ca234c0af87010c6d29961d7886912125a1443ac6f909451c063108bab0d2a0fdc60e824d09d22c6c1d783d70f961c041c4463789d21b2c31b8f848e0342dc486914d2d4e1e8a31bc4e92b0a315c1fb8c1d16362ddc0af8621175609343cc87c70ba23134380863718de17cc35888f929ce18e461b910718d2135c470463789d256145bb86cb0c422eac34a83f7183a093458d83af0c6618dc23b8451296616843d189011fbe5a1417894b68e03082c339821b18dd19ce3a3969a8c4313a458d83f7183a0ebc91a8673186e16a43d189091202234c7ef887517aa561c5bb815f07b60e241c395a729e60fec33687012bde315c2e8820b043631343108c6e90eb13a443a964d16ed19ce27486bd09d229943398bd494cb13a458d95550e2254ec53246738ce621d691a8b1b07ee30741d7815f2b5646d45fe90b7121a21d291ac693186e16b43498c3709261a3463484e928c645c28f8c7390d06127ca9351c1aa5a167a81cc9172061135e1fb8c1d07b60f741ec8b7709ae31da382d0a70b32167424c849d093e177c92396a28baf175ca79470387b23c3237ac5f10d1a40e43cf46678e061bd437e87050ccd46d6127966aa2f317dc2fa8662913b0fdc60e83e92d3e17242e38c4d1f82315a274c4e90d261a3434a8c3718d22eac44e8fbb17f922761fb8c1d09d219a43328c7707460f7437f868d18d21a4c61b879b05e61c8c38483850e761d0c4348c6f202a54d4326967d17a913a61fb8c1d23e231dc1fb8c1d07ba13a2435d171186d1bde88591c889d331dc27486b5189a))))) (q (q (q (ReplayFast.packedGroup 6 0x27b246cc04321be1c4433e85f50cee17ec386865f0cc237a43c093330dda021c79a952c90bf1c4438686498f1e1b7c3c6436f803a1c44386836f0f161b9498b436f8dc6079e36f8e56803b53ac00e81e724260dbc53887110c721c343c7847f0f161b9438a85f50bf61924103833906c229ac388871506c20d7402190df0bee4eac5da829118e60714a938b828c93079438886390e1a1e3c23f878b0dca1c84346875d0e2a17dc1868b9106660e6c3cf89092216181c01e84690c920a4446c863d14ea297458f81c9038e425442f837126a129d60e581cf039a259c84a885f10260dc408c8cce91b34b2c63946498e221c542fa85f70bf6080c7ff821f06c229ac5da8a750c9231cc46c81cf039a019a5dacbb5081e352c30d8d2e976b34c430d8d5e97230cac9d54a7780861a1433b829d03f603d40434a718e2218e400e870d03ce1e3c1b7878b0dca484c38a8a71066a14dc53b4a718e2218e400e870d03ce1e3c3418a71167714cc2ce4a718e221c3431c801d03ce1e2c1b786e524261e3c538852f14ef4c542078d190bfe3522538c7110c72007438681e70f160dbc37293ab0e2218e400e870d03ce1e3c1b7847f0f161b9434285f50cee17e41ea829b14ce29b6260843494cf1c342a4436fa9d6484c39081e70e221c3431c801d0f1e1d7486f867d0d061c542fa86770bf21baca96815514ce29ac4f6836f008a14dc21a852f066a134c04f80f3010e0bac173823714da29c453b8b9519a20f3c0e2962516752d7e6cb85eb1b2529de39081ed177629ce1dc94fa94e32ebc5c894fb17b129b62fb8d251a4634a468b861b0bd631ca4f6c5f50bf6010c11e90cd04050dbe33e86770c721bac86f86830e2a17dc2fd836f046e087417282e924c6021ca48969113da47fc52d89af146207b450d85191a490dbe98a863927020dba535c5f70bf2159c22a4a678e2218e400e870d03ce163c3c748b98bf654b486f87150bea1c349189235241a0ccc083912321e50dbe119938302960bd4026836f1a4a348c074861b11710dbe2ff81d51b0e361407493d485eb345c2ff8d3683cf18e40d1801d0bea079c63e863905ea1f7499e42f58bea079c63e85f70c720074a968c7b0c8218fca7587110e2a15f40aa82f514ce432c17482ed17620ee481e90e106dd299e33e867708fe1f74373436f8bee17d463d8bdd0d660b6c38d8a6b14ce2ec41778695117a092c06b8a7712120dbc1b5884d202a1fbc138910f107a07ca17ac2db0bee17d463d873f0e3629ac53387110e2a0bac173823717622f741ae8695077222f4a7d824b0d660f5c4848907109a405446380e104e2443c3b38f9503e60dbc90a41e7803a53ac38887150bea17dc386868d0e4229b416d8b5f14e229d464086430c8a2ed45f7839b27b624244268a7305d60b9c11b82f517be0d74a7d94bd04960f5c6028271062e0cd42ff81e70ec20dbc07087ef108e084469b85371a7929ce2fb8b5f190218e400e8a7314da53ac86f952d176a19f433b87dd0dce49fc99d80f702a251125f7c7150bea17dc3868331180a0dac1da8d5a976b17dc2fa9235225e1f746bc4bb3a1be1c4438a82e505d60a2c81e952906b92d7e31d811d003a29b4a9694eb0fba2d7c0e28b8696bf18e433b867d0dce18ec2fb85f50bf2589409b8c2718ca0e8c6bc92351a5a17fc6c88479086a3f142918d9d087a314a539ca730c7629ea5a6d0350cee17e495880a91f8529b631c81a38cee19f4b1a401d8c7219f433b801d0dd2068c3ee42f5976a18ec5d941a38c7219dc33e801d0dd21e141bb939f29d6068c375870d169a29b45af82f50082151a5afc04518052d3639086850cee22f43cf839b076a0a645ca42f585ea29b652f81cb12d10bd64808fdf05ea18e433b867d003a0ddc3758eb5266203d4342871507aa0e5c9c893af15ba2bbc8818ab285eb18e433b867d003a1ba43c281a30dd653ac23c84b305ea461a259c70d0b42150217ac67d0cee18e400e86eb0a52149423c86e90f0a0ddca7581a306ce0bd471e84b3038a2da4483885912122244390868d0e1a0714b0c8b4d0bfe0ed4b248546896707145af42f59212224433e86770c72007437585290a4a11e4374878506ee4e7c38694eb03461c84346851706ce589417a8bf509662fbc5368c0c97eb1c345fa8c1114db151c1da82f3021e31ba259c68d0d0a19dcb0c8fdb0bfe027c14d9201079e347217ac90710b22424448868d180230846288c3b076a0bcc8b484b2834718e433b867d003a1ba437594eb0bea29a453681a306ee1e1417a8c038bea17e423c94351d690bd62fa8c030e460ed41b3870d0a8e150408785a10f42241c42c831905e656120d1c6390cee19f4b1a801d803a53ac61181a30bee0bd431c86770cfa1b9c93993411af149ce07b82430bea17e43869235244234b42ff8d91008a11e421a90c724e54d062fa85f7225f0eec84e41a38c7219dc33e8c230dce007412194eb0bea17dc2fd8a6714d631ec63e863f0c8244bc6ce861b1a820d041a3821d057e360c67e8e4919862ec40d183b91af2488467080fd027a049c40f80db212944be2fa8a6d14d203dc12187110e2a17dc38684732196431c9a0912e984700743ee4b7f8bea0eec5934a7d8bea555253bc5f505b60ba41768bdd176222f41dc890d0fd210441ec83df184658945bf42f594ee) (ReplayFast.packedGroup 6 0x58dc0ad82db01e6431c865831707ae43c21e7c5f50bee091c4d843758182057405f85f50bf21c341bc837706f652040d1836f06e611f43c38f930869068e33e86770dd61e0c37640c182ba02fc33e86770e1a03041b981a306ee0dbca9f86e886df03cc145836f079d068e060837302ba02fc0d180f3051653948ef83d286e7057405f801d0cfa1c542fa86770bf61c346ba83b507762b741bb8337241a58d2060c0bf01821e1c9b8436fa3be5392060c0bf048e03020aec0bf0bee212c1f288c306e62364194836f02ba02fc42583e51186236419281e506ce00742fb8d7507462dfc5748b89184d03062fa85f70e1a0304331415d8cee1a142fd85f5017e212c1f288c306e623641018325053a52ac1948375061a00742fb8a8118522f8c4f683d902ba0e844e7942f1399273e66f8d810686100467d818523dd273642585fb0bea02fc1f288c306e6236410183250cee1a1414e8375150227b4194870d018105762fb870d02ba35d246cc0bf10960f944618373003a1a0c2fa86770bee23644e69221139e198c603847d09a229f45db8c2918860e7c5c6cc931ada12a46b84a7d8d0619dc2688a7d1a3a324c6b68d7109522e841358a711a8929f61d183b91735273e6518d2b1aea09b45db83a31735273646c884b07ca230c38a870d225926c623e866291b302fc42583e511860dcc34285f50cee17dc386829f064e2fd4342867705360b9442583e511860a7c05f83272a3e09a4186801d194634ac69f911f19be483c0ea8837103220fc10688d9068636041ec817715dd2366388871506ca33ec20081852735230e05f801d0d0a19dc8d49353224a0f3c46188d887cb212c05f801d0bea19dc9cf837906ee0dec1f289b104d20f3c46c83b91aea347432f8c0d219607b44f749b1909602fc1bb86770d0a4e7c00e83e5224a02fc1bb801d0cee26c41e78bb7181a230e9008d7487cb0d9c3428677139a0f9414d83cf176e480446143e58bea0ba417683cf171a2ec45db8b9517360f64127868d24020f9470e8c9302fe539a4e6c269079e23641dc88c39aea1e0c6bc484b817e007453e884b2c4a230c1bb8c53017e007453e884b2c4a230c9cf89cd05da54924e6c6850cee0a6ca9248c380fe1a142fa86770bee4d7c9f58ca3118654941769196918701f481e8d3f06ce17d42fd8269040634ac135826d1aa635d407783271982337c0bb8b33164e1bc41568316909729f405f8367003a17d42fb88c304d2539442589cf05ba27345ee49cf8bea17dc2fd8d53191e091ca478de90cc611dc23e8483006e03846978d1908b612046a58d491a9e01341108d4d082a05343f684a922b127363488be317be2f841dc8c10909702fc13494e5003a17d49cf837706f6212c4e689cf17ba2eec62694b4909702fc1bd8379003a17d416e884b1aa6197c865484b817e0ddc00e867710960b744f78c0d1aa5314e13486850e2a0f541cb48c39186308e4b281cb14b5230eb129525017e0d9c00e86850bea19dc2fb88c306ee0f1414f81e506524dac5998b27165a2cc45c4d2b32989230e05f88c30686589400e86850cee46a414d824321922e0c9a9865f06f631344c981bb12d12e0e6518cfb26ae344a53ec0bf0d0a19dc1f68a7d2c4a549417283c523520a6a4d7d12b135d29f613483ed073602fc1b385f707aa0ddc53e86912c4a2e0c0dd8b33165a30445984b8397122e0c5c38c11a7b6459c8b24bf597ea198a606c37b0f064a82602c203064a0a72601c5b523812fd623e80c0817f02fc9d5839b003a1c4438a85f50bee1c348e08bf516662c9c5968b1f0f3e242446990c90ba6173c58488f916292fd605f93ab07361c543868711238200742fa85f70376072c63c8c6d16f61e7c2e985cf1212234ca314bef9a06103c6824bb58e7e51c25d9cce3169b063c6554a758476087205fc0bf003a54b45a6870d0e2a0cc49838cd115ba30241dd8a74969b02fc3888715169a0a2ca8f835d17660fbc87b4bb38e2a2d3405f8bb32d220f425a6c3d32a5a02fc86f801d0e2a1c348ef962507aa2d3419a4b91846e40f25a6c107223a53a434287150bea17e41cc8b4d172243cc9028ff3010a0914a778ca31b6210d49888d8f09622bf25c8c68301e6537c9ef909b1a263304988818915352d36a6481070e2219f433b870d0a662d3407994df05de130c12286e70f1e1f725a6d11d21e63ef47f94a759aea29c63708d7891b317d45db8c0918520e7c63f8d1c917308ac1178d18817f02fc45c9231266e068a45cc04321be1c4438a85f50bf61c3446c833314e254b411e8107040640d4172903d06ba22e409b906d080129c69d588d9817e19f42fa86770bf648d446c8de92c69236691a80bf003a4c5c0fd832b0bee0dbe386917902bb50bc060c4830a8d02fe388870d11b21e3c99b80bf01820cac00e87150bea1c340ae812f14e9030638a870d02420cca05fc7110e1a23643c6878f0dc217d42fd8de90cc2197c99b836f0086437c38a85f7189a02fc1af923d043a0b240608333023e2d32060c29101f102fe388870d11b21e3c02190df189a1e3437085f50bf637a4330865f266e0dbc38a8a7106560f141488b91206a03e405f80c1207a59da5c8c01d0e2a17d4386813114eb3a247c894e294e3010c38a870d0666041c5a648d986de437c33e867711b21baca9681550b1e)) (q (ReplayFast.packedGroup 6 0x9c9c3816d192d178e14d83d482571a0c2ce8d9116ca34240b78d6d025605b464b8d8701d21d7400c8cd5008217ec2fc85e31b1205342358ba10f0635745f08cef00a6041c98380330656024c2c48d21270632d4458822b009242525f0c14d177604049ad85f70bf2152c2a9942b1b092e866c4875d00323354388870d1b1e1e3c5d0937519de34849e9930e8257361c00c8cd50bda04aa5d1c01919aa2cee3418b3a96cb429c5b285af17452f7e0ac93fc96cb364498085cd0bee006466a85d5299233bc3e58d7d03222d945b3ca9503962dd25b2d3010b9a17542e887cb1afa006466a94c919de06445b2968f16d52d962fb85f908b236145b3801919aa532467785f50aa610f46c48b6502b2164c31d84831b1d2d9e5c08b6d087a2d9a5eec10720692e8e3ee8d909743006466a93070e5a006466a85331a1205c46c54b9b8986528231bc5f70bf218da420cba3014230ba2f1c0190a663352095c5331b1103ae2be8546803300649b280ea803300646ae810f045e08ac6a483331a4103ae5cd8d87003235740a385e319de03f44208c971742044409580eb2a5a35225d0c0191aba17d42fd830d06260c446908d6d0522081a420c5e319de03f45cd8d87003235740a385f501ca04ac088830d06264d24690412b81fa012c6c380191aba051c01c85f70bf220344098819212a116c22f8d85025611522f1cb9b1b0e03a42f18813174200646ae8147007217d42fd8bdd1a9221046908d0901fe0444186831106724cdc1038d6d1a6e363c1348291176e325c8728bc49083178c4098019108235725eec0191aba043c1998d21108309dc68445e39736361c41d85e301d6037c4208d49196a34dc15fc237057e40f22f1cb9b1b0e2e8400c8d5d028e00e433e8677212a013c02680491b0a34dc65a85e3010a11dc81e82bf0dd5178e01c8b9b1b0e2e8400c8d5d028e42540248cb5009e361445285f70bf2114c53584d90a0a36246c685e30a3d2e8622d846b08be2e846c44b9b803235745cd840f1a912f1604680e301452e6e3728d908033342400c8b95901e223208bc0ff022d21066c385f50bf603ac06f80e51a9232d464b8b89241a2e546b68d2104d24e6200cc81b00320d1c1a08cef1afa06449cd42d1848e1e1c60340199a6e2104388867d17ba0d0c00c87d31b220b446c78227173608340ea8d21273e2ec699c87dc973735f4388867d0fa60f8400d48d981d20742168cd8d1afa1c4433e8d911a6e1a0c34285f50bee1e0c36f93eb0dc2361c23b84831a920b446c2850b0ae63624152854f09ba2f1200cc145068635f442080390bea17ec5ef8b9b0032363c46c8bb71762075469091a9047e080c19291831ada2fa465a80dd01b22f825f4c5f70bf234241c08ae90c3636142828be38ada11625d8d29d0422083465a861b054606a406985051b0900665ef83431afa054c029804d1082091c5f18d2103aa4a741068cb505460a940d480cd1a92006404993f9192e116c5d887ec97c7091c2fa85fb00864e7c0438c0708b6361c3f680e501d62f8664b920d1a912e6e11182271a922e6c6c74bdf82a6014c03f8bdf0442088c69089ed1a912f7e06b807f068635f402688410bea17dc3f688d91b1e4fac9cf87871a4236240ea846b253a361c0788cb497bb206c677939b1777061c6844bb7809a089c3f64bb181ca03646c38cb500a23f9a46cc45b11b2118c5d0ca6b1b090cce38a870d246a0ccc9184b9b8dc236425cac09325f92e2604980ae96ff08941064a818cfa1a148f9948e94fb036c0738cae94ef08ec6034a71830e062465449ef8e46128a4e7c4d90c4927364e6846f08da367a4e6d2171b5526c62fa85f9264d2366234846f1b11230e2fb85f908aa172c229484b9b0a17fc69145298cee1a149c7867d010e0bb4a468a77053112ce6dc8d910bfe34b2217c48306dd0f960bb816d198d0dd633e86770dd21bb472b8373848e301a1b7c24522f105762fa85fb2405030669285ed1a4d006e99c801a817f06a4069401d8fca1e7a00dc01b0fba02fc00e8db8817f006c05f85f50bee1c341238663079e120c06086e10a8e488438a8685072e584c6bc40c1848e301c1f2401b81822a040ae80bf0cfa19dc00d8783181a03cc996401b818202fc1bb8c0906f60de49cf815d003a19f42fa86770e1a006c9058d7506de1bac37494812a7d006e06080bf06ee30241bd837902ba007433e867706e64fa41b780270dd60dd407a801a86eb01fc29480b086e71a1438a8d75072e0e7461440c182ba02fc00e86850e2a03041b98377085e0dd425981a306de35d41cb83b507462fa2259c47908fe12cc6d89387004e45821bac37706f2055c33e85f50cee1c341ba884b0dd61ba4a4087850a81212e1bb803f06ce0b6c07991431d6910be05f801d02ba03041b9837706f2055c01f85f50bf21c3432f878706ea1504a408435034603cc1b78c4d1fda01444f78c1b076a28cc6b88d6f09be32ca1bac15722c2009c00d938701e6068a1b9c375048e301c910837314e20f9633e86770fba1bb21bac67d0cee0dd4121963486eb48846ba83738d0a1c541cb96128183057405f867d0bea17e40608375079e0dcc217843507ca090cb1b442f8cfa19dc23c86eb051610bca6f43e5817e03041ba83cf06e60e6c0ae803f06ce1c4433e87150bea17e438684351f26) (q (ReplayFast.packedGroup 6 0x429c4d88c9b000a2e8400c90a7136227346148441029a358c6c4cd3f2751358e0028019214e26c429d9366984f1fb48728d04800b2e8400c90a7136227346148441184e05341b38005094214ec6c48d6314921fc431788311b1a32149b083e5198e07440c5834319a53636220814d06ce292486a8d3f19120f949a74d63a14e00644d889cd174230a42fc85f5000a128429d8d891ac610d4041807f08820534a0280b1004e02246c680391a7e1fc43178d0b1956201c2a5855327ca338c0c281389b1b335c6638ca709be34dc40588a70a3d362600c89b1196650149be40058032429c4d88c9b214e00644d889cd1742309c6148005088205341b38d891b1a292403388a7136214ec2908cd89b1b00644d8853b098e336466b84df280a329a6c4d0a7003226c44e68ba1185211040a6803900ce229c2908d629adb46d40524d0582da507a524c039007600dc6b68c84888333bc1a39344800b053400c85f51a0a358c28e88a3102222bc2c480050a76335c4468d0a800b21dc9fd8005088218ec5244d63829a00644d88d93009e343469f853b19b134fe0b58d909a0b00644d88c9b81ae32cc9be8093284930a600c90a7136217d42fb85f90c4a11c47e284d9086a152c29d84a1098e326c9be8c289937429c00c85f50bf211c421a84c70a7626c46d485ed26ce363464d4c29829a160c69c88b51936336401b81771292019a613c14d0032429c4d885f50bee17e46d2937301d2309c31284711f8a136421a854b094234e2613cd9b009e006485389b11b4a03a40a689cd0a76337c01c8d049743006485389b1139a17d42fc8cd518522e846138da5194603a429d84c719be10d401c84711b36013c682c7ed101e22346894c278032429c6148ba119aa26c44e685f50bf214ec6138d611922333c07484c7007210d42388d5f009e1fb4407888d1a09309e00c90a7136214ec6c78c2917421c44386878f19aa273469f80491b12358c2f68c9b184e32e269fd0a7003214ec4d88d951b3e336c0748d3f0fda2e549d44d95a14e006429d89b10ec204742f693671936131ca029363275232cc6c8c0ff2729363e33e8677192e0ccc3754d898032429c6148ba10e221c343c780491b12358e64e8c27197534fe3f68067101e22d4a458cdb111a343a614cd3f046208cc1168d431852346a69fcd67045e08ac6a98c291a552e865d080e1006e1c44386878f19aa006485389b1139a17dc2fd8d8f1b56359c6c8853b1ac6337c203931706d6360408c88e3102658f469f4d91803205dc29d8cde9b1f429c00c8d8f1b2205dc29d8cce9b232e84388870d0f1e4dea6c7cba10e221c343c78019214e363c6c4853b19b5363e5d087110e1a1e3c0bb937a9ac7256c86a4ba199aa006485389b1139a17dc6d493731b164d9c5d08d630466363c6ca8fc50ada4a3c67a4d8f846605dc07080370bea17ec02793fb0fda1ff440792870232521c006830d1a4e514c0514ba18032429c4d893731b164d9c66a89cd0bda35841198ba09b1b00642fb8fc50ada4a3c6794ba182ee006485389b11b52038404f85f7275236346c986250a0a2e826c6c0ff2865362e00c853b214d36263b0811c9b0f17d42fc8479086a17dc0278049196e361629186249afb19f434285f70bf608e410e8ff5068203dc8ba4d6d99164dd46484caf831232ba6aecd5d1a2205ac66e4d5d82e205ec6634d499b4205ec66c4bdd80a62f7269cc46b0a3a43442c14d37831250fa698c18718a534be07380e1191d34860a6813f19e934262a9862e99df013c0268d3899ab05340a58d62996b087c81e911e996703a49d24caf89be20d264bc03900763322640c67d0d064dbc06681ad0a1531fe38887150bee17ec10e82c906bd31f66d593b11b3531ee67d846319e1314e08095fa98871e0c1e74c298a760cca613c4c72809304602880450d0617d433b85f908f614bc0ad843529a6134a604c24720012fd6195933697d313e43124be18cfa19dc1b786ec827b04f49254bbb827a57025d1c5592489053e230814e913f17d42fc870d23ce10d2401c68d0e42412a06fc0df016e19f434185f70c4a3f1426c85110a3a15b444f8a7110052e864d880450cfa1a0c38a85f700ae18947e290f30a2214ec2b6810c96cb154cafd4a6d8bea17e423c8a6c91970f9c00d48b39ca622cc2a7855119e122ce6ca855919e9218692680a28c93160c455881902590dc6388805300ae15e2095c0512355006698090a71a1216840958b650eba006466a85f5174636240a6864919de4c1c2d785ad061a2e842a5856d119636140c5837708c235f46ae858506a622cc69b8861044a0dc25d0c01919aa1924677930717462d945d093009197173c2e58a9115262a3454c8a8b0bda1cb4aff8721091218e44654ba18e221c54a6481ab03521cb41bb91bd06ba1b845404649974636240a69301214e34240958bbb0c922e844618d850aa62c2c92285ed011202346c39387192d19262a58649248a023c65a4ba1977634240808ba31b1204ac5b2801919aa1c443868ba108e612046c28d8f0f1e154c9ec93751616207c69081cf27a52e8622d8bbb174636249808d09025617dc2fc8d870bda2a445f085d308b21212324c54b0b9e172c922923f011a325a095c6830b3a04ac5b2801919aa1c443868d09174214cc0b78d6d27d219225d0cd090256) (ReplayFast.packedGroup 6 0x4ecc5db8a6b1a152ede2fb8c7b17d232a25d0c005003217dc5d08be91a152e8665b932f197d2e0e00c80050cee14bc29b889f0d06037c26986e309422d366518b651a2529260278145007219dc00c80050a5e14dc44f868301be134c07b89b1094211ec0228463102a2eec3f69395101e003408c80a5061a321c91880531916431ca438c90902b19dc00c80050a5e14dc44f868301be134c07b847b008a08cc1168227102a3244a068c8c902b006400286770a5e14dc44f868301be134c37189b10942513c944826902ba447c15f8cac834b006400286770a5e14dc44f868301be134c37189b10942337464f8db1034a05140708d97009e118c40a944f014a4a2465e800d04d20afc9ca815d223d205600c80050a5e19dc29b889f0d06037c26986e31b6206946cb8463193e038466e8145007226c43fe90e510224fec5db925f046633dc64d8d649017037c00c80050a5e14dc44f84a1101620544e7cc9f01c22d3468841a58032001429780df193e19dc29b889f0d06134c4d884a108f617dc3128be9265e29ac26c8cbd1b5e33dc0d2924e902b006400286770a5e14dc44f868301be134c37189cf057e58e4199911f0bee2fa4677880b0dca051400c80050cee14bc29b889f0d06037c26986e31b72329468a8d9d01c220524e7c80b01be0064002852f0a6e227c2508a49265e273c6418cab16cb03845a6c88d23c234124e7c0190cee00142978537113e1a0c06f84d3136211ec3718d871016051407b84a1008a036c4e7805302aa43cc04380fb043e044c9ca88130ffe513c6518463193129262f08677003200142978537113e1a0c06f84d30dca36da4e7c80b0032001433b852f0a6e227c34180df09a626c425089cf1492513c3fe881124be1b9467e4a49a70a321a4e7c0db028a00e400c80050cee14bc29b889f0d06037c26986e3136212842fb85fb031e06546438c7b19f633b4a2788e321ca2edc673480b8cee0064002852f0a6e227c34180df09a61b9467040df80320014297853714da037c4058cdd0bd63362405c0df003229b4002852f1016273c2f585e7197a34446d7888d265e20345af90eb1a6d273e00c8a6d101632cc0a280df0bf617d490680050a5e36846928cb91a1a17840248da31b4e4cbc3708b5f1b4a08b440ac4631a7d202e0a280df01e6006453689b1000a14bc23d8537008a1c540288093057e40d407d810d02aa29ac0438cef16be087c122880b272a117c2318da49017073c06fc0f30bf617d4906801914da001429b847b008a1c5406f80e9196633646928d0d00a2024c15f9639111a40d469d8d61102a04341898155010e09149338da481bf006453689b1000a14bc29b889f0942292466c8cc7169a329c0c489cf101643ac453882d03a2018c28e80df09be335a4e7c1890032001429b85f71a6e487c4e78cd6969b17ec2fa920d0032001429b8a49199229b466c8c97136214bc44f84a108f6011438a805101260afcb1c90351996333c086804d0442052c5358cd708be4a4a524c0f3003226c40028045149201440499639206a03ec9de818524c60332524c0f30bf617d4906801914da26c4002847b008a29248638b4d16ca2e0c67185fb0bea483400c80050a6e03cc022847b218e33fc5368d0d0e2a1c3419a867d0d0617dc0aa8a6b010e143c12282371a02342c68984df17e52e0e07f818927792d960a28019000a11ec6588cab197232b4654822b14d632dc027845f1a7d2d360928b4c94930514029805714922d945a6c0fd277a29c45a64b65803200142978537113e12846788ca919c6117c6574a4999660064002852f1b4232e4679818f280d2736231909493630064002852f0a6e3572002c019214e17d42fc800508fa16b421a40058bea17dc2fd8005043e26c46d58a490462089c6a78d3d241a336c10e49b19b16001410f8ba10032429c4d889cd0cfa1a142fa86770bee17ec2fc8b83045a3304263843508e233d41a0821d068e2d948d48203241a0c94a6b4b659992349468f8ce51a4617b407e819116c933d62fa85fb26d2483488f4cc1800a2e0c1138ba10032429c4d88cf51a7617b46604cf59b1600145c1822d1742087c1188c0500ba0d1c67a4c058d0a17d433b85fb1a3230148d44cf58bee17ec10e82a306820afc66d8cc91916347c6728cad032258fc7e8939a99b717d42fd8203246a52aa660ccc1043e17d42fd8c8d223e339c101826926ae3402660c34726d2326e1a3911f246a34cc20183431a692e0e6c58005043e2e8400c90a7136217d42fd937319be326c8d48203064a09a46ba8cc1080636041a18b829983362c66f90a71742001400c89b126e6326c8d483251aea17d42fd920d081a354a64dd11f196a34ac1518229068e354c67d82bf19824d546894c2982da439a524cdab045a349a002c019214e14ec0028cdb272e2e8452484410032429c4d88d9f01d2273469f8d0e949330a400c90a7136200146cf80e917420d9c4e685f50bee17e4312847109b210d429d84a1098e4e5c66d851d193a29240bb88a312921fc2614c0050032429c4d889cd0bee36a46148c9d19363f142b6853b19ea4a3c9b34c9b9742001400c90a7136227342208019214e26c46cf80e90a764e5c6c493669853006485389b1000a367c0748ba1139a17d42fc853b098e4e5c9b3843508e211046c440058032)))) (q (q (ReplayFast.packedGroup 6 0x35c94841f183aa01740f8826925f9011e02d805f008d0f3e00c80db079e1b946614625a18e54b2269c4f903cd0bd6002841f1096186c17a43cf81261a0c9c3859c83cf17dc2fc921c837f069c16180cc822b1c448e04047808e04a207ec415087d037e4228126808f207c445843e8033039c0748a7d1a5e35340498019270e354200cc5a1214d001600c8047000a34bc536880a800b03f400c80050a5e14dc44f84a101be04544e740fd8032001429b852f022a4c6433b889f0d06134c0df80df028a011c25085f50bf6178407e863f043e079c5b28625079e1ff4408811924be0c3468a82050dbe447c98f834719f5189610f8231046608b46028d4283cf19dc00c80050a5e14dc44f868309a6011c647823103cd03f608a80df003200142978537113e128407e8b6519424cbc64c40fd8032001429b852f022a4c64312881b0cee227c34184d301be12842fb8ba1102a03f492f818f10264d1c3ff854b289e3f1464c48158032001423d88151b3229ac67c4815a65e342a31fc019000a14dc29781152632189433b889f0d06134c06f81450072128402787ed08c6079c5b28d150dbe344a1e7c019000a14bc29b889f0942037c33b868309a6079c5b280470bea17ec94482691a261b7c6f48d5683cf329436f8ca2822b06fc06f804700320014297847b14da04545358b5f03ce013c44688130c7e17ac6a683cf1b4d18fe00c800501be29b408a81e7111a204c4d88625100a14bc0df847b14d62d7c027815500a6051401c80451b42117c69b9095197a087ca694115803229b40df80df028a00e402380050a5e0454409863f1b42354467b85e7009636bc6d9932f16be117c84a8231045e36c46218d648c7f00645368115102606fc02380050a5e17ac2f08d4d19e6368c6d3804b265e2d7c1e7c9c901be051401c8019188636941e789cc822b06fc06f811502f617ac92f8cf2822b06fc06f81450072011c00c80050a5e36846a88cf70bce012c07e925f1b5e04540de932f061a2d7c22f863f212a207c9cd463f8bea17ec10f8229040a34a2312c019000a037c407888d0a5e14dc44f84a10c4a322453681e7837e0064002852f1a1a17ac68841bf8032001429b852f037e29b498c80471a5e037c44f84a103ce203c312925f191e2d346438409068632520f3c0df028a006400281bf14da011c697881503ce18e401c847b008a17d42fb8b8302b635f49b484410fda118c6ce8785023a190c31f8c66902b06fc00c80050a5e14dc40a889e9707037c00c80050a6e14bc0df8a6d008e227c2508b4d16ca2fba5a6c04705a3323c2078c9083cf06fc02382d103ce0b44023931685a3006400285370a5e06fc53680df113e12841688b4c8c4b43944078d6c837f19f433b8047037e1baa1e7c047000a006433e86850bee17ec10f9369182253fc10e41bf800a00640df8787079d06fe40580df028a00e40238019000a14bc23d85370cfa17d433b85f70dda1e04a1786630102087c11d81bf0c4a33bc5c188110fe22edc22f8d491ac2521c6924bb781be0064002852f1b2e348c6af817b290d2e0e4058047003200142978537113e12844518b830a42117c6a5840f1abd2e0e0238a499a9a27262078d609017011c07480e71a9906fe00c80050a5e11ec0d2cfc10b25037e0238019000a14dc2fb8ccd01be3f142c681a5079e103c66741a5803200142fb80df0a5e14dc3128047113e19f433b957281bf0064002853719ae037c0238ccd0cee19f42078ccf19c2310c37540df8032001429b80df19be006400285370dbe338206fc019000a14dc5368c85006e14bc98c804f008e3334073889f094211ec022867d0d0a17dc1188463034a333c0ad8d7d01be332c078861b05a6329ca2782a70ffa1fe45e987f121d606fcb1f41a5808e00640028537199a08c45368c85006e14bc073889f0942052c40540df808e00640028537199a29b4642852f263211ec02286850cee17dc0ad8ff51996186c06f8ca700a23f3c985823f199209ac55640df8032001429b847b02b601147fa8ccb0c3632142979319008e333444f84a10cfa1a142fb80b7289e0a9c16987fd1392210c043820f047e07546644047803200142978537113e11ec02286830cee037c26980f70dc6069466f8a4919ae011c1198227199e50346654047834a00640028537008e333c0a580df190a038401b86770a5e227c34184d30dc6337c250880ba7f61ff46828cc6808f037c00c80050a6e069464280e1006e11ec33b852f113e1a0c26986e319be03dc4d884a1008a58e48638ca700a6011c02b944f198a335c3fe813f24e106964058019000a19dc2978537113e1a0c06f84d30dc61c542fb870d034a038406d8ca319062fa415f96391932323419983351922186c645831317f506960a28019000a11ec33b852f0a6e227c34180df09a61b8c07b89b1008a06943fe88110232497c186923117064c7c67d8053218d2e0e4d88019000a06943fe88111492051408c830d246214bc29b889f007219dc34180df09a61b946ce8d2d045a4fea524c019000a19dc2978537113e1a0c06f84d3102b17dc6c241a58cee0064002852f0a6e227c34180df09a617dc5c18a49034a361464c41a59706292440a8145034a0064002847b0cee14bc29b889f0d06037c26986e3136212845b2944f014a001c00693951742) (ReplayFast.packedGroup 6 0x251a31fc73d0082011438d919b0c7e241a4a3c1cb129924d62de8bd4923f49bc53748cb8b7a1ad4975488ba4de289a41dc03f008a1e76aa28073007e011403c85ad09264f0c26745d78e7216b498e43ff8b6a453200fc3ff0d82006c00f85d714351c6602180450e6a18a634c86168baf16b43148fee803f0ffc4308a7f07fe26bc00f85d6834b01d4020804500f206942a145d794f6296c8cd8909112201d4039807700f245144c99233146242844b2401f87fe010400f804527921cac2eb854914b616842d785ad14fe259450d8693135e23440508e4514d21c843d2890911223f6c51884990ba623245d546378be243ba2ebd14707ff18dc44588cb10760ffc4c58041008a247c2a185a10c6e232c445883b07fe26042a387190e721cd4398896f130e263c346879d120e231c2eb8f9712f5247e465888b00ea01e42eb8592907701d4020804500f220ea465c861126a222c31b8041008a251c2a188cb0a8e16842d6897713021c6448f8973227a242444890a1225625aa4a3c07500f2569c2c94935911618dc03a8079131e54e42c988cb80820114a2a953a91171d2431b953b1302072c48f48618e6216bc98e484b8746582a41dc70b0ea620de2c985468c6f07140dd89468af7370c0b68e5a88e30f4c22141b985f65a4206cc08b01b22184b1f41b7836e021c238857b0372032c1fc801f0b6a542cb2a845524de086c31b41b988e215ec06583f90b6a06e22bdc5b5036e021c00f847107f215ec09b884b106e407422985f724de20ec445457b8af606dc043889f913e28742dc8a20913f16f42e18a348af706dc04385b529e628c42bd8a450b6e296a2bdc1b7010e16d4a79801b08e20fe4020801f008a04dc3ad93c9109615ec229926f111718949ff484b8eb60d6c10d84530af521163ed963a907749bc10d878706b520de3ad8fd6902b432c2e18a2490170df4a8146378dc60b3a238c1b7010e16d4a798471132618dc24c92068c7f231c8bd85468c6f25dc319c5bd130118963ad85c78e724972238c1b7010e16d4a7991450b6a53cc0db808708e2126402080450b8e170451a906b1f824f248a68f83149e168408e8a0d14ae1c6c3498199209911c623885c90b822882238ca310b7e296a221c73905f6562a0dbc5b529e6014402b81b7088611c4519444380ae16d4a7981b70886264c80d8a470b6e297a269c05500a21a1c33f82d8836f014402985b509a618940db863312fa170c4bc46338b8e172450f462580ae014c2da905889a7015c02885b508e312647f1444380ae014c2da85c520b2291a1e7c0f109f214b21c0c4712c110c2e18594ce83cf4a6c9288276833f067c9db41c187c60f6c5df41bf8a721c5a05cc1e70e6a2b9c0e080b9037e2bba0f8c27d230102e6572872b15d602e42bf8ae30d7a176c09940b98e622bb43958aeb0e722b2c1b5873515ce1c641da868d0946241c463916515d2242444d90150d7a2b943858f950ed61d0431c8ae30d8618cc2ed926f239610dc1058a89156e2b841ef80b883cf1cac57541c18e622bb20dfc73915960ed439e836b0e3251c43cf8ae9120e24044638f8d0eca560431c926f156d04ce0e28a888257001420f8a66819313d40f340c7807e17ec2fc812a80b71c4402d857880bf001420f934a80b711cc99f4059a73a001200cc05f01ae001407080db0032016c9be8c830dc60afc6518c8d09a6326420a861b00b2321c6448101030e031c06484430a264d1a064c4d31932001420f86830ab2154c6508c9d09f611fc29993c2818f016c0708059190e017c9be80db1906006415f8c8d0dc6328c2698c990c3632240c3805d000a105402880d7190a031c2a98c9d08fe1892063d4310ff5017600285f50bee010c0638a6080b3016c070801901b6320c15f8c8d26fa1b8c65184d31932186c02880050e221a1438a85f50bee322402c804102a20174649839715d20e0464a82c3034e448ca4e857319423f3c0c6823d16fa031e2ff8c8a80bb01640208bdd00b6038400c80db19060afc646937d0dc6328c2698c990c3600142fa85f7246a322c2ff805d034e07045be405d99121c4433e86850e2a17d42fb8c950732062c5748b7d0352031c3e988cb17b50166070805b1912006406d8c83057e32349be86e31946134c64c861b00a2035c00285f50bee017491a8c8b0bfe016453081bf206a32540c5813116f9016602d80e10032036c64182bf191a322c0ea800526fa321407f816b09a6326420a8059007a02240648c950316005a064c0050dc6328c64585ff190a1c542fa870d0586069ca4e83431942324419a818d06262d2a02ecc89190a05ac15f8c8d0dc6328c34287150e1a324c1cb805d0192325416181a7293a0d0c6508333066233440c68a86819317dc1c0818b15d22a2430d80c903ce326202ec2bf191a1b8c65180510bee06fc64a8381031624d45748a89206a186c09986371931016e00c80e901ae0f3c6598b89012635c402d81bf080635fa02dc0e9079e006400285fb0bea4834692805b0bfe369465982bf00a200fc049903501ae1c4438a810d06ca0914049803f0e2217dc2fc82c3019a32040d6942b1fda05642bb405b81d217ec00c85f5241a0f3c6928cb3057e34ec0ea8051007e024c81a80fb171235c402d81f1106e20ec409805d19e62f749bf8cd9062a044202ec05b00ba)) (q (ReplayFast.packedGroup 6 0x219448489d12216213446d83bf03da3e9c252827488e31e5c00f89b3132e27144da883b1f6e17c417989070dfe23aa02ec4430e3201743cd847080bb0bf4b4883670e7201040218fd5073607f400f803f0c66265c4e2892b10761c843cf80a1120e231c89089cb22ca1d944e3805d0eb24622319c2fd2d220d9c39c804100863f541cd81fd0c66269c4a688fd01421bcca7d463387c21adc17e969106ce1ce402080431faa0e6c0fe86930e42200c18b94ad05ba1d144d48fa51341110e02080430c661ce422183c51fa9110e3198045232207f4349801f08861e744da89fd0d6e0f8439094ad0e7a4484500479d808a464439c81fd0d26007c8a486ff03062714495883b0e42200c2d48709138e46bc17887591805110e1cd84428c6707f4349879d10c6227c31983a3243118ce34f863307364e3c12c83b513a118ce44f88630d6e1e740fe8693094652b4480873d0e8a1d0c31989f7148228f418185f723e918ce7c6863310a62802319c63312b222740dd898a913f1c84391892690c71e740fe8693003e26cc3918719138a0ed43cf904b1202271c7c68fdf0bee20ec81686b51376517483389b49077007c02080450e7a1d144e593c9137d1e761ee801f07c226d412c83e320be25b22ebc7450b724baa0fec01f03fa20ec4db89d307c21c64508868d0e46007c4db86b728c227c41da879f295a240439e87451f1a1e743198a0a896f1aec53241fd83fa007c0218045096e21542eb89b7142226741f087210d1a110c1cd83c5243227c20c1c24f030507f644f87190e72007c020804303fa3f5417e839b2d220d9c84b89b714220b741f0831683fb07f484b89f083fb1a541d6824d03fa007c01f8045136e4524aa288630d6a26ea4a3c3ad10c5227e00f8719113e26cc4e989e10d6e0ee41f083ff2cde1e7a44fc01f007e0114391889f136e22f4aa2890113763e347ef965b20620e9c4b689bf113a26d244fc7230e32227caa48a10913f1adc020803f008a55147db89011f1a251c9e4889f2ce91e7601f80450f3a285a4a3cfb712023e3400f883b142e26dc506873d07d624d44b99233140d249e38c89e0921716e43de48539f1a007c8a490490d6e56043e1874510a6093c1d187be90a727fc4fb901713e616f44fc46338c661d0cac04633803e31dc35b885313120f8480b87c30c6625da429d1c70b8217245279017144121161f391c4896f1a7434f899c87ef3f7c7c685c107d248920dbcf8f0f8503ae34d8844803f218425b801f01d644ac4d640eb81d6448413483d4803f12dc00f80eb036e44844f583ed140644ac1fb89ac836f01dc03a807300f206dc075801f2156232453744b7921612dc48580eb0e560114020892710a6461a493c07700ea01cc03c81b7003e24047c690ab124e44ac4d4490b81d61cac02280412792448403b807500e601e40db801f007e1a544938947215628f44f2874520623edc1df87bd144e2424485866d11a25514885884d0fce29845098fa703da09d42549113149d251e02280eb2242244c3f28fb7128e23444f049478d2a03ac89087210f3e53b40d24927919203aa25bc0eb008a234425b491f80962eea40ad2331029222e3a586530f1120de390914a90170f0449344b7a256269a1dec3d5077906967db84a3075a2742075c01f0082011403b80791076251c2fe84b70e7a069450680eb0c72198c895899d10c228644c78935140e202c2a185a12c5207b491489d2901701d403c897a837323cc80840eb907606944a384b70e3a007c39e807500e60104022807700f206dc9378a130c7642ac48a898f118e28643b1873101d506964308947096e069431d863913261c7400f873d00820114405888b0e7220dc537919b0a8e241c2be88c70ece0d9c0dc48378e7201d4020804500f2472c41b488b834a18e44a384b70c76202c4c9807500e600fc021804500ee01e4445912b123e26644f291cb125e164c4ed80a10afe38242ff8de0923f12dc4c9919b12023e34484884d128e069431d8639003e1cf403a807300ee01e40db926f0f7a26a433681ed077e3eb44a8488b928e12dc0d2863b0c72247a405c947096e06944c9863b0c72247c31d8639003e466c4808f8d126a222a31fc935204e466a0d2c993003e12dc39e8947225625940d28935133e218451685a30c7e58a439c81ed13ad06964c9801f096e1cf44a3807500e601dc03c81b72256259485587c107ae21840d285a1101629bc4d4863f2c521ce40f689e4901701d4020804500ee01e483585930a8e1ce44054965931e21844b289ac9327251c25b871d003e1cf4020804510c2295c4c981a50b4244f448489072216231c4d787630afa151c39c89dd239244ac4d149af928e12dc31c863b24de293a4c9ca21135e293ca8a801f10c2295c39e807500e601dc03c8992935f007c4308a570e7a01d4039807700f218ec4c9c98f036e2f524c7c71d0082011448a8913118e1f943b191870afa16842a1497d9f423f245ea4977913a25da4bdd06b0b25259648b89152216231c38e8041008a47243b1857d0a8e1ce439889ea896f20ec50b811d096e146451585172a16262c0de8958896f20ec4a3811d10c244ac4d58a79142e01d4039807700f206dc2d1918712161f9c484884d11221a3c889873913ce07b41df89591f5a028425b4947928e1c6452549478e32) (q (ReplayFast.packedGroup 6 0x7c5ee49d7803e3f3a4eac01f1899274e00f91f08e03007c38049d1803e315a382c01f0e09273e00f917e8c23007c30849cb803e46c24e4c01f25e5271e00f9082938b007c92349bf803e4b624dec01f2b6526ee00f9508936f007c83f49b5803e51ea4d9c01f218d26c600f8fe6935f007c8404911803e24424d6c01f224d26ae00f90f29353007c75a49a7803e40da4d1c01f209d125600f84949343007c81a499f803e3fd24cec01f1fd900ce00f8032810f007c043499b828634224ccc7212025265e33990230f89265600f847f21711f7e01d87de829f013c0a746f58f2a1bd24c9c03b21ad197638e865c93231cd4b19498f8d3e589a4c6c69f2bc5262e39194b690d717ec435486181e2218207ec45d01f9045e0b5811686630bf4198498987723dda4c0c221289925f606d948492f31a645cf43378e720cda4bbc15702b21e423efc2f30fbd25d6179960e92e71e54a8d49718f2e58024b6c723295125ae240929e92cb00f49f6407789c6179c8768864800f12a4a4487fd014a001c00880768c1b1ce430648f1880e3ca2475c3bb11d523063f28fb105e64aa433483848c631d14aec44d7878e0fb2012c05100ae009424c9602886b40140df43f792c624ec8cd895c804b009452f8995037a25a2012c3f712da009403884d70b7a26247e68975086a18c44b285df12e6261c2be897d131918c64ba85a51245135e4c5896c87ef25b41fb84d70c6225e44ec87231182244c3f2914b12ee2822460c5c100ae59cc8558a291f1226f2318c3f7118225b431885a712ee24ea318c8c112da16f426b83f712ca177c318897713a918c62de805712ee18c450a90ab12261f948d0893a918325b42de84d707ee014402985a30a3225947538e4d0bbe063c4b88723217a452c2be890113023e3449a898c89af25b41fb85f51182168c26b89790b7a263c4b244d787ee23044b685a309ae014402988f10a323a9c0c78e4c9183135c4b683f7118225e4478c9f511e224f2460c8c11f9a25d2460c96d0b7a25ac2fa862489af25b446084d712ea06f449d44d792da262c1fb896d0b460bf439c879b0bea16f426b89650bbe400c4c087dc918301ac01086a32a6e3eec7f543f792da0fdc46081c51321263e31285de918317d431285df2bd10fde1fb8989132226343ed88c09303015c0298980931707144bc43f792da01b4011898b12f228bc4ec872f13d20e6c9ac875d00da01c42be85930e7a407c4fa83f711e63e524c5c73d12da24d448a88c7131226444b8872f131601b40119358931715f47ca4989838a25b24b5c5df12d625924bbc49320e125b64c28a230b921ad44b685df212e283c4bb8a4d130e047439e95ad122a231c4c5857d131e29644c48f9513bd26264c4926b129627ec7f289a4931f1cf4ad689130fca1c6c89e85a91295262e02b805328cd26261e389e8930f015c029858d13031d342bc497b829a052c3b34977804a01c42fe843512e615f42c6811d0e3a25dc39e92d52b5925de02b80550c7218ecaef8a5092e7015c029854112df1c2c2bc496d930a17244b285c900a225b4727914d141e12b49bb8dbc92db015c029818f1d4a137c754496b80a2014c2f58e4f031e3aa24b2c05700a230da4b0c2fb23e9142617293de83cf07540f345018a1214043444959835604e219ac73906692546047818d28b525360a681710bd2074232ac6551bc524ae7f080d3019e14b404c86c128e9249e00f9418921f1564873490b806e309a094c187025123ae1da83b9153d236e20a845d0849227e232803d01d2052c3f64865832e0742431d43b270e150a430c4f9019d214e0dd836b023113be27786dc9077141491f48158e9a4432405d28b24ee133c14d860f29191ec63958544874b0384682438b871631e42d28b328717168c2d48b1e86371d3439592ec82e70e9412682f303da1c943488909120e2404885884d10b23f7c7d382712cf209d4a5b831b071611a41178173028e36423cec21b295e2c6a38cce7902ee380a198c739078a0cc2319c40f1e55175e0789264894b119c21044718d56096c055829a888700ec83a43eb828604a21dfc01f010e431c122878a877b007c07b8fe7218e1e2a0fec6990cae52520d2c35f11c60d820c1c01f00a643fa03cc17304ed01de01e84a908ca45aa00fc01f0d7a42bc03b401f803e308a03bd151039606ec4c040758d7a421a039c2f327ba4d34b0740698722194c3a787d9261201a202ec7b10d520f32022c2f3246d010e34d87270085007e00f886114ae007c4b040438fb61eca020c3e7030500fe3a2890a803f1c6402e844303fa007c02089b3132e27140f6801f132e26cc3cd803f00860ef449540418886017444f81a503fa01cc4d3899910161adc349879f12023e3402089a10bae268a020c01f008201149e48c77135625ac39e83ea80e7110c02e889f034a07f43498041008a11c449383bf1f6e24047c680730e7a1d1453193c9147101ce35b87b900ea01cc03b807925d60fac4c3889d102a28e2238c07500e601dc03c8e5504961adc0fe879700ea01cc03b80790f3e1bd4484910b08e202842528fa7125d11c63cf8909109a07f412586b70d26007c03a807300ee01e413a81ed13ba24bc2eb89db18ee06f44b741a583fa1a4c2388633133606944fe4633a1ba243a0d2c5f10d6e1a4c3cb824b034a) (ReplayFast.packedGroup 6 0x490a656c28b29bd063e6568e2d031e3a42466d041119932beb408f22995b06240c38e26945b28b47604ca997de39b2650c39507a5327e736816b1d81326e0bd818102e2396a64cd2c90c5931867538f2d1dfa3934006c1410019314e6298c611bfe05b47684c5382de06046294c9787420eec1db8b988407080c7fe442991d62ac41d88ada826704cc572432f892a10a452b420384060cba64ac5330b31323e4e9859c97bb0bec7fe428d8e2a2f7201ac28d0069321e4768e5d02da371a641c3a107762d4a640c1cb03762d4263dc3b515d931de042928087cb0f94642816b191131860bf81711ba5315e0df83210c592efe5df840f081a39ba629c17d1bad31369978a4a989305dc0bd8e0c988b0cac14d4c439d7a0f4261bc1bb039626125ddc6770d0a0a7a30bc7350bea14dc5dd86169867425caf0859c984f09f41478688984719dc342829c977705648069259037d1dae33c91988ed359b4597447588ea115a149c27f05251b0e0918755201918b60ac915c89930a0c2648bba883753d4361841b0c591bce3b486f30ed5304617d8334981319e4a884c058f0250a2601c0f313552fce807888c828f051c9ca4bef828a34fa350c6a125f52edea13925b176d0b5619e87170d0a0b525d0c0e717410a5e0028297191e35146a9826d1a310b5616a903c97d319ecb414bdd821a26825edc235261a0ce25e6c1971c3d125e286849708a92e0e0738b82978b061c0c881931dad2efe735840b1cd12eee20f800505220a54141861325721a225dbc5fb0e2d106e20d8450884f00ec2ff8469084d2eae2538c329753015411b8086974b505490f8dce945b061c7494a27944e28b25d1c03926f128ce0288a3294d701540434a6994d229ac0ca81911c3d06760ce8ba2974303840748dea973f038407480db1b7528563a78a149713014407680869707036c0748e3897032e0478a8f1a970317b42f48f1696fb08b486a4b69847a090c19a4b678bd63c62327c47d08320e04327845296c31e7c390922696bf0b6c20690b2969b1b1ca89420d83a608325a5c189282928ae1358a2a9337012c4cd4b438bf619dc38a91ad0669273602789cc913f0224995487f901e227a005c145111a34fc409800b10fe108258dc18727092aae3fd91ed24bd2a7e23a856714ff05542c94a7d807a45aa53dc7cb0fb929e607287e30fe243ac3fe94150a320292191c73906461c5a537cef504463c0218ac311062a3ba240bc81711b529b6a6f8feb0d460252474c2332a4515ee2bd817d11d115ee89a857a94d73a340c78e2894d3062c0c481871c450036153800c94cf05b40b58dca94cb06240c3818d1c49298e5318b4903962a1a531c1c503762b4a26fce3b09be3c4a530c22b045e3b9a003c465000d10a6214803294b716f435a8693075a09347c087a30dfa25c44844a57883a00ca43ac3ad049a1a5443a83848c231f64308474b8e7217dc3ac925c86bb1d2c1ae4a558e4641124a3c24d128d29462d79140870f1a541c349d780a2275a527c1dd040129362358c5294971a0c33e850e948f03d423c9422948b0534874428983b60b0402a847d0c1e3ffc144849525711fd63ca87f48c630bcc1ce87230c61290639c918e947b127424f89c487d30fa48ca4a39aba2406251ac5ed1db528ce07780869463014c02a835a83bf077c1034a2fa7920e0440a4a2da50a3de22c3c5530b0d09b61368a2b8bfe284a514c74d2189289e2f385e51ee516ee2df85bb189128965108b6916f616dc5b84a21988a17042de85b916c1287e747818f1c5528761638fe10d11286e7758f25062639d250ccfff2375285e24e849f0065080e17f8202942b1ce41bb878a8713093c1f3838894272ea40e58aaa94231ce41e39582941b0bcc1ce838493a712744e94a0b846218ba504c7492a7522de17d83770669181638e88b7118e18143b281e506ce4b42503c3b9049a391a31bc2f30c6d280e3268fd28263086c0984a018b1a04724ffc325040123061939306850303d414086c9812a512a362c5e9029a4c122c3c1430b0e43ec1f542af8752230209ac5cb02690866a0d86c90271066e080819b02c9037e39e87450e860864362889d2c4a037c47f8c6081bf1b14a6d87430e8a1b1444e83ef13fe037c181873b0de62e9445e89091202243480a8f8d0fd2477c5e686b705ba1f0c15795bc93ff0e6c1dc91f717491b163a18b668897477c5e640df86061d143a180df113a0f84a678bcc81bf1d0c1f091df168502ee0878544801f0bec968400d844649f440380bb001a003c06f42d98e262644883877322ad04c6362921b0896032c1fc82d904c209744e28033026247524e7c3e723d1145611e92d0879f11cc1e7435d8e4e194c70d92bf2a2642943c4847f02b60ef210ccb81113a317a09ad1cb208e08ec10c844f0eb21b14a8989cf0ae63b0c09a81551346275c28a42af816e1044157836704160d840d3835c885b10b408f803293fb01440768c088923124420e49f9824600b410049f78e4629524face0d1bca186c70949f38cae1fca4f8c3a307ba40b44898fb10fca1e8437c8f628c0f1a34303899893d723e4811903093cf1a6c3ed901893cb1f5c80c49e186421c5a303d1010c0d277e8cd90ad2339181e01d803d0e42181a4eec5b520f902f68cf80bc93b7038c11190f51789007e00f8d7c93b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db63bb876d0e2d0d6e10d835a9b13293c1694217842e0b4a6c3c71b239d360696093250dd507e602f81f89aff0ddc8dd86379ffe438a0fcd0a303f1149e3cc8636853b0a742934cd785f60ddc8dd874f2b7d1cce3a787329963102c20193a30ecd325e6be9566940f362c6c941f9934e07e2292cb0b16022c5c3a286b50d1a4baa0fccd870a4a07e41628a071826308460f8ae5181e0eec81889130fca474c4cc8c759816455c60c4a078a4a07e46be8c751b1d07de0fb81fc93771a5450347c5973a16a455445258b32361c29281f90ba61f146098c21183e303c81889130fca1e7c60c8ae50b52455c60547c583f21f141c5909718751f163e28d870b6a14940fc83dd1f3e31d44dd4b9995a627cc58b49bb82e21f746bf8f408f8b361c2e9852503f2316463c8c4f07ba1f144898fb1163a05c476495072af921d64898fb10fca21d24afc3412c9d181e6408ae48a4b07e4ad142818d2650720fcc9a703f20a0429289f9137514960fc828113f23d4c6c785ed0396073c3ae8f4b1eba1b9436f8f071eb61024207823108de3cec7938525035606b474c8e411da2066c41488892936192c303895e93f3325c66b49bb9ea617947ac45279ea617b47a545258bbe149429389a883f3269c14081f9137617846c441f9850207e44dd8d8083f30a043ee93cb0ba626ec7e6859d0f6207e414e442d810649220fcc49d093e1cac2a0932508f207f4296807d00f627e40fc842c937753c466b83b70b4e2e6214ec5e90bd63d22140c9a7053a0a047a98d8f0bda3d2c7ae86e51e0e103c2048f271e761dec1a24281853a1a7c1348d87030a26ec6c88f711b2606ac2ce86870cfe124c24f93b505023b847578c531c2a073c65849bb8b321f746c3829d0d3e16743438493093e12749da8d9503561d3c4e28717255a1dec3bb89ba9b2b10342018f691e1617b43728f669b273dec2f28f7e9b23100c7b64d87a796166214ec29d1b0e31d62ce849f093a27148fa49bbaa3a1d3c39691048ed70cfcb27429da12e16643b593cb18ea1a7c2e9859d0d0e19fc24f93b5050241cc14e82ed0a5a11e42a08739109602e23b5c5992796425c3ee872b0a821ec42cc869f0ba61674343867f093e12749da93e70ed626ec37582e5226e06bc1a2964e93774c1c08389ba8ed71b94a1d876a937726ec3b889d29b1717846c54d8f8fba3d726c6c1e503f9362e2f48f7c9b1317a47aa4d878fba36026c2c6530e5936062f48f569aff06ac0d695571d3935f61d183a1163935c61dd83a315c92ffeab48c1f073a2ffa6b6ca93152e18ec54a4d6581e258726b1c69f20a126fe1f989be9ac319e4238c67f0dd90cbe238832e9abf4f7c05994a1012e14426aec283260612e43444d57987602845d74d539aa6397c0b68dc89aa705dc0b58dd897d31aec6a944d58d3a1a1c1328be909aa14ac7f54d539a5e59a25f0c67d0cee2f843734d51826e0fe41ad4d4f8e7a0f7417995f51f2935368818fb323b524ae078892a9a9755445ff4d4982b6427a69fc6af0d6a55847c48c4a9a7b2ffc8818bac9a77120c23f86ea9a6b11fca3b4d2f890611fc3774d29800a11a422e8d9a96cb12a45b24d278d0640ca692c5cd211d0ba685b946885cf0b9c17480869a130bac1768086967b0f741f08b3c99232dd44648b40991b107c4684c8b8d8203148db4c898cfe127c60493870dd932161ec9614939f3ecc4e746f79a122f5a0b9c90902e61bda0f3cc911912321464581e71919348e96483d29a3f0dac5a44d198bce344674381771c2d342e7ba85eb0bc23de266dd0331f7a127c06841e183c200ca5e6ccdb1cd929962f381d0937b127c4de4a1f94ca287c0c98bcc825304040944d0998f2307c5ff931b18e1219606d886480ef03a403b4b618d1a2d822ddc5c10b7530a60708c2886bb1a6c1ae4129827e04a2626cc4d19f934163c3942c9a030884a4b49ff847e27fa67fc5d525e1000e0a180028f3b1d643ce43bd88fe0ef2405c6c12cbd1a96352880a921703844854c6f8e4631ba4ddc739137506867868ec103423c82664c02513a107061ef81c09767025466446338c662ecc7864cfd8d0619f4288419b811e066a46cc5eb11b133266648fea99f7015c01984190a9133de39a92a49893312467b4cf99c023d3c7a1800781c2001a328c3810ca23f1264dc74b260d05e667c8179193605bc72e417982f233e667c8c9b1ced33e664d816b1da1285e50b859c99ef37140bf8e7e99cb33940c3818d1d6133d68398e1502da3b82679c3d307a20a4419a4cf181c20292072d0252aa5038e07180e51e31331e48f81471d29299e5338cc71cc1017602e873107a1017602e83d099db05f40bc8dca99cb3a440c98ee299c7293c344421da082087266ece93270a39b266dc1771bdd336670781771d0105ee0bd8e8502e2398266bd4f115420ee45764ccb82d605e476a4cc98d560a0c344461b8c363c8a5d9c4071e0129c65388bb2990f36cc0b88d1491db23b4643817102fe37020bdc16b02f63b82663c1771bb9186e779861b1e252e3e90483b7171d318678b8c6101ba3932006c0dd001933161618ff296bf2d7c859840b1e01330e7ae816f1dc131866308f16877f03cc1df4cc19982376c0bf8ede998305b40b88e12997f14e462b4cbd997a3b640c88e90997b062c7514cb380e201b42c94cb18202) (ReplayFast.packedGroup 6 0x2aa4ac88ae4853f06dc58f8203023a2c746f5828107e6325a140d233212e2c0457a86b5050106de10181b725ba1f746f283f32af106de101909705ae31dc14f8cad036e18a41e483c70efa0bbc0ac830b024506de1019097053e32b416d839b246604743b782d7196631dc2be86292bd24ba42d7877d0b6a1b84853853722a632fc45b82e5079614943ac8dcb0dee55840db8cc106d618ec5fc48b7879a0bbc195811f0ee7531c50b46298fba299c2998cf4853f080c84b82d72466587463b87730efa1f7414f8d2f14ce14c42978be1016a0a4431487ea8efb4ba42d78c331b6518a63148be88ee705642998c050b391dbe39e8d968a93097caed45258efa376227fc1591a76164a238c6991fa618a43678ce2872b1c6c39e941d072a52b21f9d54b23ba55d21cac5b513910a7e853829e85871df46eb429f9b9233d2101c2c30baa279c1014275ac4a44ea101c4ff040609d414f8b1d15521a548318471072a092c1f98abe89ff080c13a829f163a2aa434a8ae5049a11c62c78203163e1e5c58582c30ba61674580848709fe12dc58c950520710a7e16185b504062c7c13a8b1d0a5e234458b87210ba655d4292427584062c7414f827529b62b9213ac58f0b22080c4a58d090d3e1cac16185d3212e429c2ce8b0115ea11c433f849d0d2615246c0827513e61c8c569429fa9b6080c58e852f0586234458b87210d1a2b9413a85d3160109d61018b1f16161d1435a967e8407279c101801b14be0b0c13a829f11da11c62c785910ba6425c2ce8c8f0cf219fc3b9429f853e09d46c5429f84ea080c00d8a5f08e223b42c785911a120a7c2ce8dff191d11c62c785910406297c684827505861a7c2c785d3212e0a7c2ce930308e109d610185330ede09d42bd83d30e56006c96d4275840631e43b78baf078614cc29785a10e56006c04f88d104ea4b6c610427598da2664484884d175e1a54126827503ca07b445b8c008edf1cac101801b25b6080c63c8c210a5e006c16190971876174c2ca88d118a252e47078c6c8407425c4de89c304061dbc64ccd8b19e91dbe395876f20c223b4b128c98937b270c10190970a661cac83083e525b51e8e6d087a285ff399c35f869f05fe26f495095d49387536c101477daab6558a37bcae917a6273c5fd46ad8d820b94a6644759cf205ac76a441d8e8a1d0c62a420393ce0b0c2e98203083a362c1e98c52883b167424e90a7212e163c14f8cf513861df4249429f8b3a19fc3438679214e425c395858f0b221e043b7841d191e32fc9f8832326ee0a7a20ec8ed02f213242a44203a12e0b0c2e985b50b4214bc29988d1083a368c1e98de50af61e1405a94df016601f40158203281212dc23a86c107f245ba23ad5611ba61bdc3e189131b42590a20ec5330a5e0b0c2ca90970b1e16442e9869f0d5a270c70a93772606342495f86ef08ea275420e877d85da01ac98180a9299a1bbc4da877c93872ffc1e88de48d5b0b0c2e990970a5e234429985a10e56163c2c885b50f021dbc700961d0d5a0bac1728d0921b229644e189fb0d1a3662356d48d0d5a1b0435d8e1317fe1bdc6f489011f1a1f0c855955b15d1380646882ed1c02384e7098e1587ca2582709d303291a19f44b04e0185da01f434f83d1176e15eca4193030dd5273e1f389cf11cd36ce47687ab0af52efe5df816b1b6525ce2d48bea86a30d4489c462187921882333cc79071630ec33389729acb380c0bf8f5c937b03cc17f89d51a12424ca6f42ff98364dda0fac3d107a60bfc0fa8334858735948a6858f2466167c33c867f05861dce3b7877328f10b0e2cf849f0d0648cc39589bd1c0203bc16180d09c1f17c4390903b17b138363888de293930f5c4e44e09aae23ecc1c44d658e561644919859f229a1a0c6028d651c0306d4a0581b09bff1dccaf2477d8cfa1df26f5d233144137a66d0899922da2fe26f2ced5199605c473c85331eb9376e6098ddb184126f6a6a8de31379025e8a680b1012e167a6f1c715238130166b08c050a2126f63a7859f137a44e26f0c5af1f15376e2e18c0e947b167c51e91c08ae315c48484c8f8a66323c9f84dd997b2375e1ec8c209ba70f841ee8bbc9347268c52b4dcb98b63144639865d18d93726249859c988b310c6228ca0892719e433f849329c1371e0c4924e9b8b3dac2038f309b8708941178ef29b83099404e465b8e1a1c443c746598cb6196404341dd83ba480a286c08d011e36fa24bc4970a1a524a288c6790cfe1baa24bc6bf0a22524c32984969b1308d46c441498a461afca0893248287050c0a48e588f6341743d887dc82bf37040c5815e9b833b5c0ca8e2a9b6336c45e28e8f03323a323bac77f0eea1c5a6dec67b0d021baa6ddc0ff28b654326dbc5950ba64f0434447b78f6e3c242018f0c9b6736cc75d840b1d7136ce20695329b63062c0c38ea09b5f06240c38e209013066c40493e29443288458f450d88ee1432510cb0b0b862c022e2ca2118b62dec2e28c509b5743b490f4d9d9b3a368e6d183c3075e2e5a6d1cbad0756307a6d0c68d2a8531ae60f8c3917ae57dc6354d9d963a51945544d99875e01026cbc74118b50e2e1c58c3a9b2b2d445bd8b79166e0e1c5a04d93955e15fc5534d919b2239423bbc5eb0eed36462f68e4c9b17425cacf418182fa060470a4777970217a477d82a71c95)) (q (ReplayFast.packedGroup 6 0x3d947028a171082078c2a983591d3d085634d86c107f20b9485f95f31916032c3d594cd2b863922109c0c5025e047434d8731036e594c2d7854120324b343d883a1079a425c0a1d1731a7e107c002810f0ede1e640ef8525028640b43358bf717d62ee45f889171226093c91b85c309123e6c17895f70e2e2fe43ac859d08621bdc33f89eb132e2ff431c820b095612bc26489f483bf107c00286c107f20b94a5c95ef1916127c24e84d3042a084c6c080330862510a0a1c71f05e614941b595af10ad04be4f380c5aaf2050c0978c2118261d1460f83f903be0bec062811d0e36286457486af053e48cc6ed40c585f60fe44fd8c13036e1d3c46491bd0e5a398c57486e10c72195c4ea86df13d603146458351181d077e0a183f9025e30846098745183e27ec5f2872307a2077c08e87dd06d625cc7948ae926be4d74357829f0b6a1edc04b95cd0e31077e1fc86c113f630840db872b0e9e232457486af03be07f432b88d12c9e10c41bd837913520b9c0628c8b1b11077e3958be50e461b046108c130e8a3064a5d868d172e4bac0f685b51bb63bbc1858d5f1816077c0508dde8287050c0979579177a30846098745183e56045298913172e1f943cf8c1913e63eec08e8f991815050e0978bbd1842304c3a28c1f036e2ffc5f282c302850a7e609811d053e30643a292eb0d2645c4605429f8e8a1e7c3468909120e4bac46988c70a9d050e39186b7295a1a4c3468c74825f55e40978c5902860fe463c829f06b61d2c3ee83dd1b063d041e990bf10160b947dd94b903fe5014604435b85f60fe452c8c59036e1d3c8de872d1192398c36f86390cae27543708c7113d603146458c4f06a3125c1e98d7e853f04bc62c814307f231e414f83d10fba270214fc6c111920f4463883dd2092244c7d88d3d212e55da0a1cc792af22f5c1f387452ae2244c7d88917049e19ac6a5874b2466425c6388c4f187227ac24489710c72575c635412f82860f5c09781b707f22f641a8811d0ede1c6c14f8c010e96425c6398c3b0be640ec345435180361d3c95d835a828704bc0a18c7318b60ebc1a8811d0c32300439c86670d821d1c63686990c06242446987dd0ec6032c85f83d322e2355cace8e028ec71a6462888f90c72441c7e9843128f11d1e17d87470d1a1e7c31d8909120e1814469968d18a2032c85f83d28ccf04bc30c8c0106a204740a18c73075e2f6412786b30fba14947a083d30ec631b43018fbb1212199c345476398b61e7c48488d32d1a1a2e9198c508c330d4408e812f18b6050c6398747075e2ed463686990e6a180c4838859118e44cca6e96568c0704747cc917118750d46097801b036e1d3c1ad92ab06a248ba2c4c3d323750d6e39583af18020f44391835b0b1207f432b92bd03ca593c1c583672ada21744c5458998022974636957b0f3e05cc5d7435b97b214944b6946107161a3495e8c6c82871d2c0db812f0286047438d876f0eb2186452f83af0b122f64a358131143254d493791730e1e31b431c835b0d1a180c47a4589825e1624636864d0e6a280ca2f923322e516262f89233212e314481d8c3a853f1c6c157946112da23d434685a1071657f463641438722194c3b1412f828604bc0db841d07ae0ebc1fc829f023a270c38d87a517a626f4825429f87f210741eb829f05f61cb41bb86610e561d3c8fa8de303564c8214fc3af0fea0a7c17985890d261a345f592bd17f1050e09781b707ae0fe40a1811d0ede1df20a1c72b0722194c4af412f828604bc4e483af023a1dbc17d8a1917961a2c34a86930d1a1f745e89171173a42fc172825503fe57125e8c80b14252f2e1d7811d0ede0bec50c871b09462f2c357967e979724047c68c55206248cc6254a198e3654d410d94cb2bde23d43f288b693930ebc0a1812f023a1dbc4b983dd1387047438d83af294e162417986930d1a2fac8b88bf892e71c6c0db87592a6a3e2410d8b4d2bde04c48b988b7120e231c1ad48b78f3e128c34a8a1286b749bc31c956f0eca151c1b3930706b504be0a181b7116e4aac91791bd0e5a014c097865713aa1b8464583d3143122de0a188c9083a0f4414f83dd075e35ac95394a6853f1c8c14f8bfb257a1abc4b989f08b13529ca5682f30d5e2fea0a1c3af0286107445b811d0e3616243d28bd30d5e26f429294ac8a9f18ec2a788e4937b1a54349868d23462e2a3d2c3af00821adc1c383e7049e1a4c3df890123ca16841628fcd185636845ce8c2f186a53dc4f54589823a1c6c20e83af0b1201143d248c58e1a16d470648b7828606dc3a788b7245e0bec396948f227122de20e874f075e14941e88d6b22ee1fd691b94a70e462ee20a1c3af036e06140a1811d0ede1c6c3be83e70f4b2f2c3d286930d1a2f048b88bd08f4b128c4808f8d206248cc5e3477d823a1c6c1d794a705e61d2c2c4c3af1772010402292370d261a341788beb13222fe20a1c3910ca61cb41e88525075e3ce479f846f0e5a1d743ac85f70e561e3c1bd834727e2050c74b8e750b1243ec9cd47638eb217dc39591f5067a1e3a2a7c54f0ec5180e39088c50fca180c83c87a48c531c8c3fa430b9c1a44e214fc7230e422fe2101c7eb0d3e0a2c5d98d5d1ac106deb268203023a15f43b781b7163e0a7c6f5869b2466425c9668b0115ea0e6c5ea8915118e3e5456986cb078e) (q (ReplayFast.packedGroup 6 0x18743ee85df04ba3a746bb8d7b1daa379426c92991d12320453181711eae390c39187a105e648b448385550a99251e84b805b0e6a27d429e859d18a619e4343849f11ba251c10293b493eb016c96e90970af605e42ca89c908ea1f243f58c2713d74d7c5df49c98fba11d202dc3d113921eac2ce849f09321874a5987a726721f5c2ef89eb19920f443d5905d260e1e9c2ce8499212e016a4f5c61d07a227243d5859d09321f5c2ef849f212e52cc3d393390ac223b49bb89d08d87055c36149c9a5d20f424e1cd1f023900d636980348f8b14cc6198c5288eb11d466587c489db016427641918322062c74549c19d2e061c764405b8eb6016a4dec0d52c5e034a4d2c4c32605265e16b90972c3925ce34e953692e31bb437786bb0cc5257e716816d1b7d251e014802d2c5a02c246ec07d01024d0a1f9d09707e5180e70c816d1dc905f6301817d02de3752420c84104b921763ad836090af343c0b68c9c8a4b33340b58d02812b009c8b08094854b0a94292476fa0f656d230ec2a90ede45f430e4849807200f473e484182de05f46ee468b9d8e05b46fb4203908203d4239868b0405210637786ed08ee1a2e35d84528c3b1a2c30e46f781d2512230ec841095e1874257876f0dee11d2420c8412b2e12ba420c4af055214cc92a47f582523b5238ccced0e3105de0bb8e828f8b05bc73047b58cf644a23d8ce9102da37323d2d0c107e51df63c28d488a1314249b7476f895e1dbcacb462b8c5629d2213c22d084d18b63be8c608ac31584316477d970236442f68eab1dfe003479746c981ea1b223b9d30714511dbe2a784af055216bc09b8a290fb91d8e2548d388923099452b405b885a016c8ae41e180a615bc2b6849103c21c5a154c5cf095d0a9615282a8892740cc6938492854f3bdc78182a71c7d025602c8094892f48ac2f284968e8f1a0c249472dab5212ba389c283052a1a22385c70b0aed1bde44e83b28007012c00145658aca1c5a301c6031d9d1ae6018802d08a6048e04181228d1704dc257466780960124710461d913a0f4230cc8eb1725180e0b68dfc862b37ec0b68ecc861f0c54732830f1ce10aa61548e32899317b452643b3876613222e1c3a1171d153eb2384ae8a4b3bc471b41f181e607c426544ed812a218a269c6c12aed13261d083bb17cd12be0e580c4895707f4142941280bb16bc02e87b486bb1f6c35d835c892f17b47a642e987ce0ba4b0a448f918e49bc31c9010889b1afc24787db00864ce401a8e7a88630f54784441d8d6e3e021e1c40f07850fce059962f016905fe1f9817f02e2373a1f9cebf02da37b21e1cdf502fe05c46e8401d877656045298913003a284a1cac69507170b74125827087131ac421e889b11a613b42268672814302845394387876659721bcc65714290976701816d1da9085e12e82168503546414d41318eb22d34098421597aa409c8f241b78e7a55c20a1cff908ad04be2d9926a818b593406240bb81760c62062c2150586085409787390d3603140db8143023a4b34b2985af0e964e9c2a28b190c720cac31d902b162d050e3ed91bc825f085434d812f079a4b32097c0c515a62c7c5728b0b0e8a0854aa78045157e1a6c0db933929723fc424c812f023a16bc39892cd0a82050c2a24215842a0a0417e80c5163a2c7c58587451296533c8ee83f3157e2aa435b958107c20b741258695072a245ca56811d109a1c841388d8d162d0a060628b1d05022aa434a8ae512962c7c1ee8947070e1abc35a8abf163204c45804281818a2b9410a8b1d16162c7c6be83dd050216d47ce8a208503421448987e50f3e2c5c4f9828102390d461f38e08842b54ac10a431d8e261e3210ac0c5163a2b4c58f8b0b0c622b92062d0970189077e1818ebc818b077c97492dd018a077c3d5829e83bf085406281df18f22ebc1e18c3b0d261e541c5923318a2122418e82fd299e2f6412595310d72212442688dd12125a5a18ecbaf18f230041ea95012a4224245ec884d2a61085684b8351018a06dc18e82fd299e477410a83c725b90c7639e841d1b0a047210ad2332aea085448b8913109a1f941bc831d23f6294c2d48bc086f32eb45ce87c523a50d4606282c3018a077c1a8435b82da29ca1a8c3d520b50c7661c953117ad0856ab095c7042a40b2185d4d906c90b0e2d7829fa0c6417a10ac5b507ae4bd2109cf571d3a15447af41dfa9b60312097c21501d5031684b812f018a3084b298ddb0e6206dc2d78541083e00142a2810f181e304c3a289fb18161a6c07592cd023a0e6c5ea8917122a21344698859118e077c5f286cb023e0cac5cb95310ee62ef20efc71f06d6595c18c831d0c720bc40f2871720561d6460c968d15d104be1098c5b018a04bc08e876f0e6206dcb2985af0a8245cc84b965318a21a6c80c85af0f624b3439885410f3230ec24481df175e355c1e6959f049a1a5c3a5832718e617cc358843d1f36382c6f988cf0ec218720efc10f0d361b2c0ef8c0117b21c7caa64213a12e031439881b70b5e150420f80050d36406410987b1259a0c8438b811f06560c9cb29917307421b2c097811d0ede0a7c1fc94c71462285a14fcd3f0a4a19ac816891712263ec414f8b8b178257745e3429fab3e093c1c4859d0d0e0b0c50b81e306aa05c414f42c39446283c4b889a4853f16743438a311ed2) (ReplayFast.packedGroup 6 0xdcc376401d83565322006c01d001a016c05087c700fe1eac691407f803a02843e3800d00fe4f7c02d873905290286006807f27be007402d87dd0f5636cc19383210656016c9ef87dd1b66047c9ef8051142e418c0f19559078605fa03fc05b0c4a007402d807f078e0c2203fc01d001a0f4c3d58d8b003a028400683d30f56016c39c8db306420cac08f807f035e572c831847080ff007400683d30f56016c6d98327023e0cac19080a10f521ce41c780f90dc2184c84b859d0a82418c95c807100fe021450b82bd05dd03e60d5805b1b6604840628739030a425c2ce85410e2e19fc24e8d8128ae1b7c1fc835501f218b432c85a50eee26e21c7cc7705ae4424278859c8143007400683d30f56016c9e587cb071e0c9c94a805b01424f2a1c7cd8b11d90c565bd83dd16a10c263ee87c7259102863aa9006803b007405092e900b600349ef8a67064e06a40d68cf519420c5431940a1803a0c2409b92e90612425c050438d82aa2a7c9fe850e814300341e98053003a06ac650868700b641845338cf5023e14ec64d80a10ba6115c03f808508ee152483d4309a5d200740d7800d07de0f4a00ec05b1f7e4ba402d8625003902861e98ca10612124200ed09700b61ce400683d305fa13fc38b85950bbe00749ef8b9b016602d4015807f0eb21154b01401d89fe0e3429d805b0e7200341e982fd0a664a5419583270e2e1cec2d0839b0b6a1a2c1c78ca1197a371433d825f07d615343af8855003a15fc59a8b6f167e02845ab401d96f200745a0438f80b60e3427f83270d1600341e98533252a16841c781cb07ae177c2da811d0a56063c75685010ec2180c36b840f1edd14ae5ac8b7b16f21a4c6c3438da12e13fc0068a6707a602cc65680b5005609941c644ff801a3262238ca1708e21c5a278c67f0cf213fa238c35903c50fce0ac8d2f2006164a1c6c05b0e72155416b86750b2a1a242a386990d3a182499286ee862b1a0433d8db7035d0aa62b184f0801b016c1e5800d1f7e1f7214ac9e111d900360bd82a900190a0e16b8dc88407016c31293ca801b003402d8283052a07863128554801b00340bdcfbf00b5058620083552bcd0036154805b001a299c190827b0d3e1ce438b875b0aa900360b0869f00b60f2c1e2873919ea299c869832106560a6c604876f04ae09543da825b090205ec73d852b097e51f400681af2b960544083808714ae078432a949e801b1ce40d581850e2e0d54006417b8902016c39c92330a76047cae18717232201f403586630c4e295a0b0c05b07960f1467a8a6721a61654a5c84010c65016e02d81610e2a1a141cb816126720f540b08715062a016c145829102f6080c3e58ebc84070c540b0805b05160a440bd867d0f9d05ee30e867d0cee1f7437686e926a6301c53194a311ba130c643416182f6058418a805b04060c0c89f96308407016c84c817b80b605841e4831504061e940bd420387921eac6c5417b82c216bc0bd416180b605848f18161062a016c4e4909907e5077e6e18a6e82c30c541ea816102f2016c2ca87130f9247420b0d0970fba0c541ea829500b6096430e81790aaa11c430e805b07aa096418a82950aaa05e42ca87130d76358c83b8cad071a47e480f853d0a62327c0b08343081e39ca0b0c75b052a15e40b082030dde00c422493eb0c560d820bcc1df00b60c5430e929923c618740bc93070fba330c0c7909702f9077e7e6831500b61ae453d81de8d73187494c83d5051618740bd930711ba063c910817d1e3e103c799431580b60c5438a868507320e5c1f886b90fba1eac98946b9994a05b468a400d9ede003434545a98e7a3e1218ac05b062a16a43eb87cb03bd16a618a91d100b50c5618a85a90b874b743ee45a990820c5602d861d062a1f743d587a723f24f2a2aad08b0bbd15365b8857f16f513c669d8a7e862b016c30e831519ea13c402d92e920ce0f52278c5df08e30c0c8fc87ad1d790c5630e805b071a0e3c67a8a670a664c1c238831509e2177c974859507aa1a2417586bb244247e43ad896f0d720692278ccf508e2016c1c7908a862b187467a847114ce016c1c7838d083a177c3ad831488e31ebc829441d8d7e1a2427886ec87d72d145c38b39083a2e12006c7b112be003475b816d1bcd0c5629e871686170c2c1af4181830235920bec17d0b4a169c5ae417d96b216a45bc405b80b60f340be939107e64dfa0bec17d00b60f341f99097016a537c4f5417d82fa016c1e692dc82fb016c1e6861d0af6314c299817d0b424c1c2e191350b2a210453d87dd0ba21f1c0c890970a7a14ec38b915d05e20204216847107d60c520c8c19113810fae2f68b791692270c6d08c6e863328d476e425d80520084013825b1395058623989a480b7016c30e92dd076609742a585cd0fba27244208d791daa37947ab810f260e4a640a68e891902298c0b88daf1d3a199c72187230f420bcc0b08d8f07d6036c48389f70a76207c42c8f45277208ac18c425d80b64b741d990970c3a097433b867d27424dfc68392af280a4c1c2aa8daf012a356c0e589c284bb016c96e83b3212e18744a389f5260e15342e886c30aaa097453d87c90f8e1a7c269915d137a01ec2168a6929c20c540be8df10bda270a12ed09704ba1f1634f86bd29c203d4999425d80b64b741d9825c8aab0b5c3e2454d8766)))) (q (q (ReplayFast.packedGroup 6 0x4e2c0538d0c86ab32e42f68cba8633001420f86770bf608fc8d6430982ae0f0c02f42ff9a0e33ac0c38005083e2e3464981691a0d0b565dd86850e2a078415ec39713f1088669682211a810aa606180bd0eba001401e87ed21aa43946cf9421193907865dd8005083e1a0c33b84d10bea2e3468e8af7159a07b4551417f829a35ca095c34105a9045618488b90452346a06ec04f009232da061c00508ca119c6cf40bd82fe4dfc09583e50bee17e4061858d2176045423f8005007a19f49c384c31736269407a8cad0042009c04480932672164426c849b13aa021c292835505fe34a410f85d3009203743c293d701f229c405e411582fe4c041f281e10186187438887150bea4dfc08a8785066a0a4431b411583c2187408a8a1483c34c0406183e50b1a4ce49bf80c303c21e1408a83190bbe31349c9838f27bd078608a81a58cfa19dc3734115822a05fe59d80c282370ccc376411587ca030c09585910b5a030c3c084830e2219f433b870d26ee0efc37640df8e22037c4ec94c9012615cc67e944081bf36a4388867d0d0617dc2fc85772856142c459923f143e2daa061c7150e1a045402c87110e1a0dcc3c6865b01be215c061805302a2041c4d581a92992516442f814d0a964e445fa93130f560014233875d007a1a1438a86770dc22e84622835319de47640d2830881870dcc32d817f06e6217c1b980df26261c34388878d27221eac32d80590bf617e43ec86e10cbe198446182bd0af2047c09085df1496014404380c30065037e02f93390e1a1c441b9878d0cb61b7c02c875d01be1cb43428715072e17d42fd83f302364b4490693aa8237001498383b31ae633ac9c484670202061c0f084771185037e386871106e61e3432d86df0e5a0dcc38687110f1a1f6406f8059023e031c1b9865b0736168438687110f1a16d42fa801b0dc2197c84b811b11862a04154922f07ae072c69f87c312261f943d18e888237196c388865f0cc2230c2bc85df1496031c08d8b8881bf1684386871106e61e3432d85b500b21a1438a85f70bf24c1c1e8839907ae1f2c00d865f07d6244c3e084010af2114c2828a7101bd10063e186b70f821d14855844a87d71f9453191a11d110dce2da80590d0a1c5433b85f706ce4dd41b9805f07d64e441cd88c1064e1eac86983d50c3a4584621829b004e0f5c3e582db00360b9417680cd14e2037c7c787c087d74ce41b9878300b24dd43428677012a0fac5cd83f58dca0a621f5c72d06e61e0c342871500b202541cb937507e60ddc00285f5260e0ecc6758d1d271235d40c39416812b19f433b832707aa0254145938729190dce02c83eb27224c4c2d780238e221c343c48247064e458401181570cee0af41ea86e306e64a821f5c05f00b2055c388870d0f120f0c0f1d33903c50f0e26180f526ee249a0f1c0590786425c0f180f307d50fce3428715072e341c64083af1d110fae02c868526ea19f433b80b5276a46f404a43c38cfa19dc193809507aa0dcc84b80b0871f19f433b960686e719f49994355995605ac65343198d0a1c543e5839919e50c2645c8d42857b24441ea4283809a012c6734203852227fa0f1c67d0cee1bb20f0cc831ae633ac2c38d6e834b08a41118d1682f746f41e840ab80ca02ac09b84af01570034032805b0e724a5419f8bdc80cb05ec00681a500ca078c0f086bf0a1202ac0d7805b0d8203cc39c82fb068a4b440f8c287259d069684b805b0c4a02ac0329405035e016c39c834503c6019405581f10a66031400681a50b860c640b79110834b00340d28b5e83e300345ee805a83c7019402d8625001a078c14181f883c7425c9bb41e181e607c43f540ab80ca003402d80ab05fa477484b9630815702ac032805b03c61a7c13e81e083c7425ca6f40ab8406019494c81e314d2078c94c800d00b61ce417d86250bbe4b7435f87dd1392320c05594cd0ae20fcc8888d9483c74a6402d84010c4a1b042ef80ab0b2a425c3a5964129725244059802b2855069636880ab81ea130c3f5409d80960124333816f1c3d01960bd800d0b862102006c00d267202ac03290971959019600680ab00ca1a0c34283e513b202fc1e9809d19420aa482f8cc4817f2764341868505da0b9415480bf013902ae032800d0cfa1a1433b80a100be06940f180a919422e6c53d86ec8153276405480ab05520af43ee85d50b9a532215ec67d0cee1ba4ae186ec8553174c2e594c883c7019400680a100b10696032800d0cfa1a0c342867700b6078c1f283d3194227646e08a7b0dda477ca4e40a18cfa19dc1544065801a4ce402d81a5064e0284006868500ca090c1f2828b01e60f4c17783f5194101fe1458b9a80cb016c0d28327064a0034002841f0cfa19dc2fb873900fe1bac032805880ff00340d2807f14f61a1438a8399001a069402d8327064a028433e86850cee0f4c14d84ed0b9a17444cb407f8cfa19dc03f86e8834b0284006871100b606943eb8a7b200d0a56038806f22f1078e342867705360cac1f241a5801a1c4438a85f70bf60694006867d0cee1ba43768a77247902860068005083e1a0c33b805b0142078c19382950fba1b943d584cd195a4c6214acce102d634520f1c00d2a5a02820bfc7110e2a4c8411d8360814300345d880a081f304fc0a58ce8814319f433b86e90dda29dc1b9923c80ff) (ReplayFast.packedGroup 6 0x2a41af40c1848e488205ec01306e9028699c8059057a0284009867d0e2a17d433b85fb01823ff469d86eb017a081c1028c2318ee172c4d240c180b2028415e867d0cee056c69d80bd063246a411f8528817b19dc33e86eb0d0a17d414c8b9b07e60a5a050c059057a03049978d2900260034002803d0e2219f438a86770e1a037437580a1018e006407c9345051a26b40448d35017a12843f690e5014a0b4206ec013001a01642be85b50b4219f434287150cee0cd41ea829b1a761bac28b89a50552174406e801a8183004c060867d0cee056c53d87dd1a764b8c2c942bd802601642419179047617dc2fa80a127d648f2154c6850cee0a6c7de89a485074ebc1c78d46832b062c0ca8caa84ef090c38887150e1a0d0c90289ac84db328c5b28d1284d7090c4fc83ed05dd076664181d8844336b46968d41003205344c941d995320e8c54441a39af205bc68a41159fe633141728ca0817b087c63f9368804700146d38ca50442001a00fc2432441004e08a90df0046045400f80bd0026163c13540bd817a4c1c01181152a5902f60ec80230dca068c002841f0d06008c33b92f909420454199801f19a21c5419a801303b21e0405e85f50bee17e49e4858f0b2242ec5d48ad515ae447c17a801900be25946cd41a3803e010c009858f0b2204540118333003e334438a8335017a3424a6f81a283b3045486f80230e221c3408a878b0026120c00f81d904d71c547fe92d102b227b20f0cd79081635a20ecc0130b22008c91887110e1a04543c586e30026120c00f86770f6602f41df82d483af08ac5d141a395b623ac0f0411586ee045208dc0050bea35e46dc8ca504da34b208ac02300261e143c3815b0e221c34002841f246202f42fa81a5077a12cc4a740238026008c3c2801f2755008e01180c18cee19f4374402380261e1c72b401fa14e004c29987110e1a007c01180c10dc61b943c540dfac3e334a060c0c10026008c2d085170b1a1eac462857d017a03743ec801a81bb17d406e85f721562c8458c8b0f165617bc3a287211175037648989190fca1f9c2f7956a818f0a445cd40c1803e395a011c01f0e2a030419983350e221c34011878b00261eac1ea858f0b22437c684405f828a017a060c6770cfa008c375405f8296333a011c013003e1e04011867d0cee046a011c0bd003e004c3c080230bee17e42c690bb015e00146d38d2d19c234546b4822b10fe09da011c01f00261e0472b401f80261e143c380230b1a11fc2fb85f9217634a422083eb02b6007c88f80bd0032338468a80ff2c3d008e00987870f0a0692009c05f0046196c38687110f1a1b8400940af81ba0afc67740a7a5a24c1ca9640138026008c9d540138046217c386871100461e3432d86e10e1a1c44011878d0f56016432d8bf519aa02f40028019022a004c1ea80a7023e02bc9d68007149102be05e894912960aa404489a0814f1c3438880230f1a0164009865b17ea045400c8cd5017a4f7c05383550186001401e8049212a20ac3d593a903120f4c1bf8166814f1c3438880230f1a01643d580130cb62fd408a80190b4218e466a80bd000a17d458e8b172c5218045548b1d0d2a25242fb8b1901860e6c002803d0d0a50e40c289031942037c3e5801a80270164011865b17ea045400c80c319aa02f4342867704d20a6c05380af061a047c06383550186001401e80490fda20e484a882b275203040c4808f03de004c0b240af8186006402c80230cb62fd408a86850cee0a6c0538da90c72335438687110f1a030c05e93a90f56001401e86850e2a17dc0e283d106fe0e641eb87cb0036059c41487f1009e48444a940a784d21c3438880230f1a1eac02c865b17ea0e6c2d0863919aa02f4002803d0bea2c7458b89490d1a1c84b1490950fda20cc41c80a7061a0cc40f78ae503b2075cae983db03a1029e0118cd5017a25242fa8b17163a1c8434685f716324c1c1cd8005007a1c54a1c818514e2240c1e893931d8a006a011c05f014e01649ba85f5015e008c5dd81a30f061b9414b83e50d0a1c541cb804313f1068e02c8157014e436c00f93750e221c343c486e3017a02bc01181a30cee1ecc5dd86850e2a0af2011c0af064e008c3d586e506e5008e05780228347001401e8d731a0e05fc6498d1d1a8a34cc233826b009a276a057d3750d0a19dc9c3802706122e6c9f483f52169029e02f80af00b24dd405e80050bea068c3c18317275a029c9c48bbb26e609b406040a781864dd4002803d0e2a17dc2fd832711821eac62183d506e6006469088e304d2447c14180a6862f068c3ed80bd015e01640d183170d0a1c541cb8400862f0d9c38a85f507360c9c3d58c43162e2c741b983d705b60c5a0d1c0bd015e4ca40d186850e2a0e5c33b870d0f660164200d3751776078e002841f0d0619dc2688af51b3a2e320d1c0af00b2008e99c8022815f078c3c186850e2a02bc1cb93390032030c02c9375017a00142fa81a327124dcc06085ff164a0e8c57341a3817a1d742fa85f7163a2c5c4a48b19192e001401e8d7302fe35d431e90d4815f01649f48027015e068a1f9c40d07c90fae002841f0e2217d4386823f064a2eda1f2c0050bea324c68e8a2b1ae90f0e038806b0a590e3e9d7840d1ad50dce34286772352178a140c6850e2a19dc1cc82811941029e3f690e5000a)) (q (ReplayFast.packedGroup 6 0x299a002c00504b905e6002817888b300143644455800a1f12229c0050aa901960028064806b001401a40ab800a02aa20ec0050839112e0028564888300143894435800a1582217c00522b910ae0028434884f00146db4323800a0c8a200c0052cc50fd6002876c87e7001439943eb800a309a1f2c00521190efe00285c68733001497b438f800a23fa1c6c005197d0dd60028bb286e70014a074293800a0a4a1b8c00518ad0dbe0028a6c86cb001450e4289800a0a221afc00525290d5600284ee868b0014495433f800a0cfa0dfc005037d0cce0028624866300143f5432d800a10aa18fc00528010c7600291f486330014a374317800a2742185c00516ed0c2600296a085ff001483b42f5800a3fc2175c005252d0ba600286cc85ab00147f742d1800a52e2165c00520cd0afe002902e857b001489b42bb800a4b22154c00509e50a5e00282ba852b00149f8428d800a0d12145c0050db90a0e00291cc821700140854281800a402213cc005253109de00282ca84e7001493a426d800a3efa135c005099508e6002832c844300149344219800a38ba10bc0052271081e002900283d300147fb41e7800a1a220f1c0050e2d078600292d683bb477c37841d7800a4b920d2c67b0d021b9a0d1c2fb2995065e3609610832b00144b0417f8eca282c3b3415f8e7e0db4320876482bb0bec1b04149800a44ea0a1c00502ae0c7c3ba413b950e0ed454c412b800a1daa08dc18d03263a2a08acdb1031a2f1474640f98e7a59c206fc0df0332057a06fc15f031a065c71440dd87ba2a22069c0052815032600292da818726bc4db83d081831c3c18e40bf800a1dfc19f40bd8b72433a057c6b705d102a67c38142814f052437740a184b2135200cc3f9003102760b68dc6812b0e746a7407f8d8e085a02cc27903b9008e0248a78804308e4095401f828a214a00dc4611335006612a879c8027116c21040078b46296a002d0a70b5e00140038013052a015c02987110bea17dc4498cb31166290c51b8a3b147e18ec6da4007803200140108007270e006a00cc0050b42004c2fa85f712c625744a7895500321c6c8c3873f0c7615f4973401b802600349c8401986e2004c14a805700a617d42fb894312ba253c4aa863b18f9001e0038013000a1c4438a8a7b21e1001e0098005052a0692002d3010032025400280230a66001c00d80af02ba14cc05785f50bf6483405f952c8037001c00280c91a5202540118533003e4dd4372805902ae4dd400d8bba8033001404a86e5003101665cd811a8033007c0d14005a672008c00f8007012a001420f85f50bee17ec2fc80190a660164918920d047a0574a588121135603bc51984850a0a1164a558cdb01a5016638a80a68033001c00c81a50046007c04a801326ea055c1218a7b0fba01fc08380592b9a28cc601407f8d0a1c541cb80130e2217d42fb85fb06ca241415f89f92a8229c46b68d7480334ce4009805b0046007c0038095000a1c4434287150bea17dc2fd9391241a03cc96881572b9a068c53d87dd00b200641b28905057e537c135809d094214cc68e8d7502fe109a02cc005083e1c442fb85f90a66041c10c8be30909008e01180950dca008c04a801f00b1017e07b80a080b303dc02c847f13660782011d339012a007c03f8007002617d42fb85fb034a017c90687dd0baa008c6b681c526f5017e002841f270201fc00987150bea17dc19b80a919a224c456c8ad515ae18ec00c805f19be34ac0eb8d66815306943be805880ff004c38a85f50bf6016c9b5920d066d007e04a8013001a001c03f801f015214cc91a80af8dca004c002841f0bea4cf42598b228153001c33e86770152004c04a807f000e1c4434287150bee17ec0d28a7b19420a2c17280bf0615028623f89b280ff02bc04a80a100fe03dc00987110cfa1a0c38a870d00b216cc69a961d135a158c1c640af812a028403f8007015e001420f86850e2a0f546508b6904ee2d0a057c007012a48d4009800d05ca32d4050807f2a3e0bac13480c91a5202bc002803d00b2265409d815502b6006414681e7113e1fb2050c0070cfa19dc05080a98f561b9a050c013000e19f4342867701421b9c53d8ca08143001c002841f2702025491a8013001a19f434285f50cee17dc1458059265e02bc01186e705ca1f7453d8cb50baa174408a8d6d173e26ac0ca80fb01bd008e0028cdf04da3692003c09500261b8433b870d000e1ecc1b780830dc610bc342871526520e5c01180a12722078a050c5ad29bd008e3428715072e19dc38687b326520164061802301422eec9c880bf26ea2c7407c8c9705fd028638a85f50bf6483400d92d08047004c08e85f50bee016c5698b1716322ed458e401b8bea17ec90682e5172209a4009909f061a0882003d339012a004c217800d0dc617d4370932900b2007c66a8b17073618e416d85b50b42001458e868d13322424885884d298a008c55481e9003609cc0038da6803717d458b868d00260474336824b049a507455f8ae52086006a011d2350dc61b84145951f0045025699c8013017a025453d8282812b028429980a1018202f4009868514f6025465080bd002629ec05080130e221a1438a867707320f4419580a8812b004c53d80950501030605e80a100261a1453d8ca1002603045fa87110d0a1c5433b80a98536) (q (ReplayFast.packedGroup 6 0x3a4c48f8e6c822f37bc046938d0a6639b407f8117222a058a0d0c13f06863a4a092cdef01c208fc773803b00fa0214040899f1de6075402682471e46087c0c28f0d0bea38ec0928e9303523c847608f6f011a17ec78e86010bfe051473685371e2217dc3fc88250a663c7c94181a08c0311b423484631e323c4478984f90832159ca0445ff8bea38ec0708ef3009a1f8c4859439107e12842f382111e320f3c30d45fb829a11bc2f29438824b0614123823f1dce37bc0708f23027e049478e93d30bf5049609f81251bde03841238f2300fa0214040899f1de608fc10f85ff179a33722ffcee70076013429b8f1108d242542fdc81f0bf3488c76045f79bde023407093f50a663c7a2fac0e11de6022c97f880710864a722f7c5331cd9068676081a102c9178e06d8dab10c9171e0478e3a8b8708cc4e645a581c2036c6f791eb1c75163e2c788068b2314ec788458f915e160a2c3c32917b50b3626c93e2858f14dc92f8e6c844306cc0d8936f058e0b341104175a80a38ea052c0e302ea023425692410149148627a91728a0b0bec0f1443580f62a421a0c0e901b63c644eb8e3a841b07fc40542059e3e05c4760407b80f628b20efc3411de5070e4508520828f11ac22f84651e3a3c4c78885050abe45ca03dc58f030a01ec09cc35f193d01ee03d8ec081af03a407080db1e3237bc99a8e3a80f7051c78e807b0ada3c4c230804f0a96061420e8189031638ec78683430272070c73680d30a7a14fc78f8f110bd200f431780e101ae024c6f741c39e3a118402781df03862fba0efcf1d08c203fc9e7413986a6077a067c4fb08f20d1203dc205030a04e4041807b1e320834066c4fb0689007e409801f21a901ee0c282050272051c066802b041a3c742f680e902a65324736803900f6107406784d90a0a10d41a98632886b3c4c0ef8fb4819b033421a8f0c819b051c78e846b01d20614102813902a63c04a648e6d007201ec0408053083a0d4c77981df009a1fbc3f89095108e1ff440980cd041b38ec0c48ec0819b39b420e80cd0052024c6f78bcd1d824e2c03c950d04d23b9c1868200819b033401982a3041908160a38f1d030a10740138107193e3b040c4818b1c763c3406b858709f6141478c8f1308d6013c1a183571e02041c73680fb005a042c1df8735272a087c1028a608b0f3b040c48e3b020e327c73680fb004e051c78e8185019e03540788f190bda11ac2c8854b279d051e0c284350b0e163c7868f0127ae158c760802701f6041c1a981891cda327c77981df1c76013406b814701aa164682085de828f13ec2828f191e26117c0a340d781ae03a406784fb1e31163e790818d1d81161e21a83431e1910d60c58ec0883b05340a5813f028a3c747808e93063e39b212bc2791c75091607a84c1066100169c38b9b134a1a7c002423b848e26720f7c4a102e209141238f0102960904773803b04763bcc026821f00fa02dc06d858f03de02d42c341ef82e209141238f0102960904773823b1de60754040807d00de09a40f785e90bc2095c78e8f21023e275429c8435285107be10f92b703a237bc41788dd10720c340f74257848a01f403785e90bc2570c78e8f210d3e001429b841d09ea095c4d1458f9c763b040478e6d062636ea2c3cdef09623c4429b8f1d0bd225342c3882d1e2643ac20c8381174a1364929458788c2006ca1c862f1d2606142a594c88ae3385c2f28e108ac33ee488386a7218216cc14882850dbe1a921f4cafb07d230c42b8856087d30f743a285b90f82244c7d883e90e721d2c61e86af0b0e30fc2d79583001a16622c3c5a713e115c62e08b5b15f61596199861c8ac3158448983dd0f86412483486b7187a30b48358bc28ac33ec419983e997da18741f48b5a8aab1d1447b94f92ac915361db83b111d62b6a0f8c0f303e114ae1f083d915dd14a625681688093022c02480e1006e008ca1c448d8cfe16543e6448b89ea48721b9cf3506e5005e12683dd0e7a40b491d8913091a122c7d8918d070a0bdc17c80168a4b462cb2b4517801a167a287c695095e213c138450baa2e4b42284c74d03c514067dd8af489ff0f7405d44f38c9a445c11a945689e30ccc56940bb812a15f4179839d0cde216438f836b017513be57981cb185d026e8c2809b01a913b63a6821689a31aec88b90210dd10c2e55f8ab711ae0c2c56383a309a224048a5879f0f4222f455c8ac112f2168416c84d5a2ae185c67b44d1956e0c2c56383a3099a2b241ee8abf1f1a3f7c8249029158616e42de8abd026a2aea185d2a309a21b2c2668ac9157e13441998abd0e8a2adc1ee85b90f8224643f389131f62245446388a905f6235c54e92c3073e1a5c1c295890e0e1a6c55d8499063a2b142bf90110ab618e421b830b0a2e3f642f744d1956a24b439885af09a22af43ad886b03c60c1c50b44d1956e0e7417984cd15920f7455f892d0e8a56bc4798f97158a0c741838305142d1336970914d157213342688ac7157e235cb268f9d150a585c55d44cd899a2afc2be84d5157a15fc3ec8ac489ab56a496f44d18fae133688d92de89970efc1e8402186920082259c1950c3912be34a84a2893703e458a8741166112462f694fc822b36c40cc8114890b1ab41688fe1217d120e1d180408137026c0f344558d7a1154ace4471a1fa0b341b2425d86be) (ReplayFast.packedGroup 6 0x3c3c2c140778a96036c047807721ce3c842b68e9280fb029c0a58049008e00041b3821f00fa06149ef86ab01023c64058809d26de141c1ba8b5e816303a425e84bb1e3e081478885eb007a11944a49438813b032c00080a706ce021413982770d8e354422b4081812612e416885d680f3130c2638f190dee3c42024c0470942029c1b381851bde02340248f6f074a1fe44128633034e3a4c0808164809338ec6f7804709420004042809d09b21a7432a92d308ad011e00080a700fa02140c280470a6a38ec0a580490a5a02a426c84f51bde3dbca0a8f210bc620142f085e51e3e3c7429980788093036c0a5821f00fa021478c8081009202c426c921f100e43ac3f8882d007200f412285911cd901266f78f6f009102c678c814b011e02d4058802b08a2152c06b8e930ada159c7908f1d144e163c27140d781b604049a3881f08160d8c78482911dcd02a698184f706610206236846508d63c8c7888f1d0ca2157ca3f404780020f3c78c94051bde029c10f808100fa01bc0c280a90bce3c840d48046815350147b7814b079e37bc07180371e3205a40e88949095220c44748f111e4619641c040799cda03fc94640479d26051c15040019d82011c78980a706ce087c03e8085030a00046f78f6f028202a471d80791e32117c15081171d2501e60c2808500fa087c0538f13008e3b040008def1ede05040548e3b01c200dc02794771e42053c79182411dce035c0708037029650e484a85e510263c7403c85ee829f029c0278367043e061423185fb1e3a18cc29981a70be902a607080370296053c0548f18829f117c02440a9809e14b426c921f100e1fc40a780a8828300046f780e1006e029c0a58ec1008e3c4c10f807d010a061478f81751c76050478c852d09b2027490f880727f607bc7914175800237bc760808d1ede029c0a58f1302ea3a4c0ce84071e4206b47864175814e0d9c08bc1a70c65000608b800082830914876943e822f029c0a58ec1008e3c4c027821f00fa02140c28005280a124c78c8e3b1706031422f943f0bda201c78e87f10a6614bc4244001840a3c7c053814b1d82011c789804f043e02140c282c526063c645b3845f01d20914a1c882d104a000206bc4610153117478e852f1e21011e78980a9008e3b0410280a702963c7c2508367043e035c08b85e11e4206ac3194117830a05a40e88def105a20cc87588a5022e3c440928f19287e4fdc71d81a91e41045e027803d08ba50e206bc0e901c2035c78c8def0972166a023c0a91e3e128478980a7030a3a4c0a082051d82040408b8f210bc215640ce8169121e00446f780e9008e3c6426c8220822f0614053836709423c7c7498141040a3b0408b8e3b035a18ca08bce93043e036c08b8129245a439c40d84d916ce43944b283a51e22291c6f741179d260404027821f0aa63c744b28f11058e14dc4068e6d21d6331c21c921e815302a46f784a11e26029c10f814b01c2045c78c84bf12ca3c4208bcf13009e117c4858ec08153128478980a70986131c78c8f11029603a410f8964814f087c040807d010a0614780899f047e091c7798ee71e46075408b80a701523c640d08f1302ea12840f984c71e2232bc20a8423110221e44238885041e4f8415184d926de137a0f9c61b1e3203a4773803b1de6013478f820516ce50e40a681451e3a39b429b8539195e3ea430a863518cd05d678c80e9048e029c11f8ee7007601f40428081133e3bcc026821f02ea3c7c1028b67287205340a28f1d1cda14dc29c8f11195e18545d54175843e3b040ba814d028a17bc78e417581d200ec02687e321d634dc0ba41a19e0202a478c80e9048e045c053823f1dce00ec03e80850102267c779804d043e06140d090950fda20cc41c824503e63b041d8853b19510ec67918ee71e22526413480b483e7061478080a91e32068411f8ee70076087c1238117014e01f40428081133e3bcc02680e9212a20cc1228f2303e6131cb4042459e3e081446c41f39e02091c08b80a7047e3b9c01d807d010a02044cf8ef3009a02a478c80e9043e06843f6883903e60c3468083b1218209a421841a180fa01bc042813f029a3a4c78e89a9153d02a67808247022e029c11f8ee7007601f40428081133e3bcc026821f024a3c4465781a12606269425084c52c463c7c32a86c126de38ec06d8245243a02a4209854b08461b1443d8f1d0fda159c09f8e92848b3c8c789861b082a191c46a842283433c0408b8125030a136411f8247195e3c440538ee7007601f40428081133e3bcc0268f23043e39ec35f93230b4a47ac7608e3b243e201c43b88890fe24f84325813f029a3c4c3ae8e93153e3c72092ca470d7e0912053cf2308da11a42318f191e223c4c5238419014d045e780823f1dce00ec03e80850102267c779804d048e3c8c6f7812503423dbc08b8f21035606b47498ec11c7617dc236846f08d2118c78c8f1d1e223c4c2af85208bef038410f807d010a1f8c150890b21d63c642508b4b09b214b208bcf011bde038411f8ee7007601f40428081133e3bcc02682471e46087c0c285fb1e3a045c2348f110a6e39b476080ff0a5e3c7c2f093be822f061410f8f01048e3c8c03e80850102267c779804d047e3b9c01d8def01c217ec78e812503420f5c84a87ed2872204c41590e50bc23c7c08b8ec08beb))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c01687b70a7a0a345af402d8026000420e807b005a00bc6f7803701c20124548892106be2a5c2bf85811d2604b420e881f212a087c1b692211e010126736802d002601ec0008a9112422a5c2bf858115563a4c03e802f1bde038401b802d083a204c84a821f06da3c0419f81530e720df2017c02f005a004c2be807b00022a4454b85ed0bd23c6478f9387000a009c24093e9226100be009857d00f6000454885ed0bd23c6478f8125018e00142a384810e6a32bc549402d805a3b04000802904f2171a016cdef1d820234014c00100f6004c54885e91e3e17b478c800b0afa1cac0148a8f06361d343c980bf0286151c2bc84bf09ea193a014c013000201ec3958a910bda3c64760800b0afa152c00a8e6d06be3a4c2a98f131116527a00ac01300f603fca2d888c80273dbc102800b0afa000420e807b04f238ec06d8ec1193e05bc1af8f091d2600340098f190bda13244bf854b0aa63c4c2be80131e3211ac3ae800104f214d4014802f005a042400a8f230f22080c5be8ee6802b11dc00a40298b2a4fa43c880c100520124220909701650126311850324f500a623b802b002b4fbc10b4013a70e0014013848127d21e42005c0011e42002c2a585511d26532464f80011e42179421a400b9e4217942be8001083a01ec5b580131e2615d4230800b148a160c07480e101b622ac78c8def1c762214092923f1e22136407e40139e42179403d8001086e2a4403d8f210bca00045b5857d083a35646aa820500163a4c64f8a29023a14ec2bb8f110e761d4c3ab846716f62dd42c195fb115a0054081810510f61094472871d0fed002e09c80019d82012471d80291e3203c40058def01c200dc03190e500023c740098e93027e012c0c2810102da0e9425083cf1e2611842a993d91852207c2f290951e4206b427d87b72b863c8c9c28443044e39b4773809d1de500a60008f1d002601dc749400b80023c740058f190bda01e2005c0491c7600a42a580011e3a004c74985511e42154c78993bb1e22018c43d83cf287a1284005407980f200a60248e3b280a00a441188b500023c740098e93027e061476084c91e3204942618f111e3e119c2f4858280c7206c014c0131d2604fc0c285f88003004c749813f030a3b0408080011036049a000c06300022d9c78f8533101e035c760400180c6012471d800113ae05640ad8f010c6639b40098e93009238ec0d68ec1193e3c842f08f1f00520f3c25084c31bde0e9405887fc8053012471d80f100263a4c00081851e2615643fd813d1042206c18683110626211c8728f091dce021411a82090402293c7798dc30052074c1088b7f0c360a8c30582a901a1018e0098e93009238ec000818500c63c644eb81591cda4e6c736881b101e01f64468ec080c7004c749806301d23b0464f93d080c703a40098e93009238ec0318f21035a3b0478684071e0201f403c90e680c73b040ac80131d2604fc0c280631bde05a425485371e21018e0098e93009238ec00080ed17121c0423d8f131e221564a0185130251004e0248e3b000206a479080931cda0544053834113ae3c642f385331e3e018c0768b890e02116c23d8f131e22137420a84a70a3a228c43e801280c7012471d81a91e423b040d380931cda029c0a8800113ae3c642f385331e3e0d0478681851bde3dbc29484ad014a018c1d280150ffa1fe4400853710fa2094453886f1e22059c28e85ab0806108c1c184e109b61bd2053cf1d009238ec0d48f210bca0202049c0491c76043c05380e901c23c646f7809310c600040aa8340814f029c0248e3b1d8205ac0a281a91e42069c000818503a218cc2f285e702a63c744eb8f18814f2fcc760404980923b02040c137018901e62a580c480ef04fc0c285ed08d603142a58648809302dc0c280b501023a4c0d88101022e0c34024816f00ee01f47848ee71e020034115875d278d01260408e93030a0124053882880930204749813f01b61bec0c280811d2604fc06d80cb03a204040478163022e01e405a81411e020c9c784839f06523b9c1868e93030a0124410883d241e077a0a0c1170e720c340408e93020202dc0d880b501b606141b3804916be207c190832b1dce29841b1851b1e324f1c3ae85811e3a081c5ef40cb81023a4c0c280ca822f0204749861d01c70614024881b104e066a040c079035602d42cc853d01a501e603c80b71e1a06bc15680811de502d603c808f030a39b464f80ff016a3a4c06b880d12a22094790816303561c0a06bc88d1cd9032e4168819009102d673680b5172a206a05ac185009102c60c280a7903a012203cc18512fa201c40e807900923a4a04ec32b046a02161348291271a37ba03ec61d02de0c9c784407980f201f4040c3470c6501f61a98079816e01e41fc82ce80f33bcc4be880710862604773830b00ef187464f816f06563c22024c13f2445011e30e830a8017104c25240019d8201240238001010a002c26184c51e3e01dc2f485e11e3a3c8427a855f0caa115a03bc049008e002c2608f11007a130c102807d1c76036c29a80a70296000410f8185018a50e42a5846721ce3c742b38e92801701f471d80db0a6a029c0a58049008e000410f8f1900ee3c64250821f16ce17b478f8f1d098e3c442328533001639b203bc0c50a9601dc1028c9f098e01e429988b11e3a) (ReplayFast.packedGroup 6 0x942d0859501da27c449b40ed819e25a42d0885b129e1a6449e85b52156245c44d82ff06164674075d097127500967e6802481af015c02a80d18d76486a067c0cf117e032a067c5d50197252c063c1c51245030635a89ba817f1a54020830a8177097467240b5a4f215142a185730e6a0e02059d55f1ebd02c63b483bb07423092056c52527b9029e1b5871b0e820e8c157887311ea25ec2088f972cae3e54073846f2a5d029639c89b503c5024e4258092813b1af416a409381260ecc576409387660ed41d18aca811f1a4c35a87950b4616f48a589091202224444d8f8d1fb63eac83491930f7a036415586fd2b6d02264348917244902162ba870b2bda150203eca9706d62a1a03dc5af0b3a127424f87311f7a425caf485cd062e00961e1802480c716bc51c8063018a01ec2e78de080f7018c3d59597018901e639e84fe80c71f6c026405b830e3a6a026c5af009a1b2c031805b0b31018e016804d0b5e41bc3658731023a2b4c57283db09d22c7c39e80ba809b57a402685b5005a16bc398811d128a2524554869b2b324b3458f839b07c6476c39e89151236231c3f4806314222b4c38f836b2cae3e54ac9897b082211bc37882e104be05fc2a5845280c7252c2d78731079a0ccc382404d801a4b72017c2b7094500b60168b7b009a423c08e802f166e1af4548875529e6415c7188b4116a22de434a871b06b65992026c02f166e00b45bd8a91130a02ac3a487d90c222dcc031804d294a41045a88b41056a2d2439c837319ad018e0168b7b152202ac3ec86bd00c61f3c5a84063952202ac017837f07a601261f983cc805f2a4402480ab023a1a7c0168b7b0d7a27945bc802f0e3655b44808fdf00c61f4c1fd905704da2d04aa38b5080c700b43aa8b7a80931a7c0168b7b0fb2012480c8b78809300b45bd87d90d3e1af44c2879b00921154056874705aa11041f5907b181a2d7a024ca9107761e6c0268b6b005a2dec3a487d91ff62d8c0318b75087a26143088b730d3e09a435e807d0dce18e493d88f900f2233c03d87e512e601244cc407d95220eec3cd804d16d600b45bd87490fb23fec5b1806316ea10f484782690d7a527c03c807b18920e340bd82bf078a10b414a407b8fb21d2434f86bd091a07a426540799bf2071c95b8eca80c71d243ec8ffb0d3e12dc32983911c364afc11b82ed08e629ac20d897704f609f42bd404d805a34945bd402d805a01344f3869f0f7201e45b5806304b20b2c2298b6316f22a441dd903112261f94017914d23a62d62031c9e716f21ee45488b51075e0c540318b4913e62dcc34688030906324203cc333169207844f3806396a20bcc5bc8a9107821c8c3dc8315294e1d0c5ba88c9168202bc4b685b5005d013601682690f722a444c1897f023a1cf40268b5100c60c541d086cb16920bcc04a80450cde56bc0e381c910b2231c43891332cae0e1c116960c80c704740268b510e7a1ee45488b79075e018c4808f8d1fbe0c54824945d16ea1d2c5a44063823a2de438d8a911f321e7c3d08b5916e616840178fbb02f101368ee8b49152201345bc83c1023a1c7c02d802f0f42241c463873d0f721f742d496572c0a2d02026c5af20dd00b60168b51009a04740318b7900f62cdc548873d14a5018e08e802d16a22cdc031807900f7477c5a040798e7a2a44ac995811692245c39b884d2a622d62031c02d16a22cdc54883b70e7a2dcc34880631682092cac982dd2b0223f45a4891706ce0bf41e38077909a142a031cb73005a2d4459b84d70e7a2d2468f92b52c4218e49378b74809b00b40a48b5080931684075817c805f45340be402d805e00b41bf804900c601342c44063805e00b45bc837f166e1ee44dd8d950d5e51b45ba404d805e2cdc0168b790d2a2a441d58b731ffe1c84917839107ae412c5ba4049805e00b45bc8b37009208d41c88b750d5e26ea024cb49005a00bc59b8b790d2a260c0fe8b7302e64aa2017cb37005a2de434a8a91075609341bf87b90f2e260c08e871b1b2a12bc484802f02fa02ac0248b4902e62dcc2cf8f9d2a6a121c5b1950516e9012638d87b90e962dd418a904c805f2a44055914c805b2a444f3802d0d4e00348a6402d93ce1a6c5488b37075609341bf87b916b21a5c2d792cd062a00342cb958909322d8a014c0c51521005640b811280270ca411a400b809a458a000cec10002002c07080db0029002e000807b005a0814548800b1e3a00b478f8b6708fe002c78e8013005a14dc78882051e3e00a471d808f00022d9c01794c91d2620240cd84d910561ffc7e693f5260637ba017c02d1e3e1784790800b1e3a08140148e3b011e107403d854b0ac64914749402d80163c7429980128053004c0058f1d0a6600a478c800b1e3a000420e807b1e3e08145b385291bde14dc91f8f1109b2119425388348053002c78e800108fe3f8406692608027327c73680ff111a2034412800100260234047801584ae37ba009c07b02c9002e009807b00022a4476080490016004c03d80010bda3c6400a8125019e14340148a96802b3b04031802f1cda03fc016804900260004788846721f20d0c00a8e930112023c2a98e3b10c23c4a016c02d16bd009e9c38005004e048a031c02d0f6d0126016801300f6000454887b70afe00bc7368aab1d260d0c5af402f8002004c03d8a910bd2)) (q (ReplayFast.packedGroup 6 0x1a0433d80f10431005e00b8a99013a24047c68073153601dc18586b700ea2a543a183e1205901d603b830b002e2a6404e89011f1a01cc54d80750ca62a5c1f081b680eb01cc54d807706161adc03a8a83002e2a6404e8909202a495c10583e1221d01de0538a9524de01dc0538a9500ea2a0c00b8a99013a24047c68907118e24248858073153618e4329864d152e2a4c38d873d23b647241eb81a3150d01de0398a9b00fa029c54a8073153604d403b40a780ea005c54c809d12023e340398a9b0e861abc81690ab01ba0fb41ea833300ef2a3c2dc802c80eb005c54c809d12023e340398a9b00ee2a543a186af00ea40b203bc0770616005c54c809d1212442c10d926f2a6a18e454994c505ea07944c7407580e62a6c03a80dc80ef01d45448017153202744808fdf1f1a01cc54d884507ce2a1cab8874500ed01d60ee8017153202744808f8d00e62a6c1f09581036e1d14181807480fb2a342de802c802f01cc54d8017150e00b403e830b014e2a342de83e1027641a45448915118e036454b8f9706122a3a06cc07300fa2a6c00b8a87005a0c2c0538a8d0b7a04ec54480d923ae2a0a06cc073153600b40538a8d0b7a01f41858017150e04ec54495930209029e03e830b002e2a1c0398a9b01b2029c544813b85e60e7405740a7814e04161c78a96814f01cc54d807d06161adc06c802d07c21f0c48a88c7002e2a1c39e96571f2e18e454791cb014d03660168073153616e47de8a8e814f01cc54d8a950e8601f41858017150e0f848248915118e1d6c1c78fc7152e35b4b2b407d805a01cc54d807d0b6a16f48a78a8c80fb01f454191df1512005c543807315360f741e68d4d00862a5a03ec6a904aa01f4016807315360b948ef8a89002e2a1c1ce80dd0112234c44d88910d8246cc243826905460f9417a8a8d15161ad428c90691f56244c05b80d91f62579c506820b043619a454a84b51fb6187c20f80a70c72454c6b6407d805a01cc54d85bd00f9029e3a787270b42078c1838305020901f61748a8c802f005c3658a8280ef0ccc5474017814e00b40398a9b002e0e6c0218333152e2a3c24d85b90afe32c200bd09715161a5c17d80731536005c54483c709ae010c199830b0936560416e824b11fa245c1b38076802f01cc54d80170d5e01f200bd09715161a5c0398a9b05f624744908017063a2a5a053c13b014e0e6c39c869b1f4504ee348869715261cdc54540a782762a4c05387db06f1029e053869b00e62a6c54b813d0d6e1abc1859535152904f654580731536247449085af002e2904544413b8e3a279c54b40a78e6e2a4c38e8c1d152d0276053809d150626240ca8a96814f425c54586930f362a1c09d89ee813b425c545869323ba2a2463485a3005901f63a58a9480eb2a5c2768a8e80e701cc2748a99077204ec0ec950f150501ce3aa809d00e60fec266407380e62a0c2748a9900ea1f6454b8989121a1fa438d8755013a0f5c12582dd0a1e10440f2836700fa0fc41e9800e813b56342e68a8f013a0efc543409d89d22a6403a807315063edc48388c7005a3e5c3ec8a9680e701cca878073013a052454b409d80e6096404e8907118e2a1c0168f970d7a029a04ec4e915323e6404e8a8a814f2a3c2e6905680e713a4039830b0eaa0efc1e895a4814b01bc139407384da13a454c807515121f6454b871b07b224744908a8700fa0f44053807312da50dc54781e50b420b6c9364075a58a174484b92c5151605049628a8d014a2a5c03a802d0c7222643298a9480eb2a3496285b509d22a6409e9097151601d454780a5152e1cac3c4802d0afa42f439080d1152502962da84e915321c6c05241418b9a2a3a09eca8d258a1d243a98751152e2a3c54a813d1516441c549865d0afe00b209ec4e915321d2454b871b0ea62a3c2da80a5ac5600b2012c0250149030e01280c28273009451e405f804a017a096c025137d049601295cc824700940fc4117804a0cba089c02505cd04260128d08820b009450b4103804a295a076c025077903ae012892681c700944e940d7804a0c5a068c0250c21033e01289c6819700944e24087804a26c203dc025135101c601289a680df009424a4033804a00ca032c025010d014e3a9828280a306fc7fe4025804a0144029806f0c3a06c4068806480df30dc012406d818a00b2035c07b2795015e7ee87bc80ab1d0ca53402580aa009496e896280ab033c1eb802512c6015402880530736032c06b893707fa0fe44b4830b0d6e015c4ae873d008a560491b83511266245c48a870705e20f2c80a88a9036224a42da82b311fa0d9c42e894b01c646944a14057819e032c1fc830b07fa25a406b8937073600944b1806d00d6015c02a805300de01c43a787db096e25543a18987128603ac1b090a505e20bec31c8657190a24bc4a7886910ce273c46985270aae5a22075c0cf0e9e00944b187270676078a06bc3ef019d034602a80530e9e0ddc0ae40cf819e572c49140cf838a252a063c739019100964a580c7004a014402981b0804b009449185d3127a173c4a1894b0b6a033c4b480d712aa42ac48b889b11de03aa012c05700aa00940688954804b033c4b4894b0b6a1e6c02880532156244c3f28a6907ae009460d893b07ee168c52a91d312660e6c1d19119126d00961eb894b019e25a43578743030a) (q (ReplayFast.packedGroup 6 0x146014809f07be01445728069163e1adc038811d0e361cf4aae8aa9013e477484b8ad300ee2bd2038c05115ca0c0c3a78071255a2c5a038c09f00e22b4c1da872300d22c7c35b802907be1a343cf8803295a240458c87451f1a12dc5859659089e2c02038c07d00e22c5a03ec09f005201a458f805115ca0bf439c85091616534448b884d00c627cc0fe8aa92aea07941ca4071813e00a40348b1f00a22b9417e87390a122c2ca6889130fca1e7c8c3839b0b4201c2034c05115ca01a439c81d680d3014457283f10606018c0288ebd15c9014602884f100d2093c04f802907be283443388592b56027c3468693162e2bd4068811d013a3ee2034c051049e027c1d1802907be2c7c35b84830f7e1a4c4808af50666043c56987a105e616844ee80ae80a3027c5858051163e1adc24189bb0c621a343498aa915a6140458b4051813e0e8c1bf8029030a018c01780d1162e01f43a487d90e720bec8de837700d23acc1b9805106e20d840fa821c80fb027c34680292b562b4a014c02d0052593458f4029813e00b401485cf022e453457a8693023a1c6c4a289490e7a04bc0908b1702722b94199807d15a504e62e780cf24664bd4096839b07ae5652097c75b0051048639a802d0052173c09c4117805a00a43ae8a012b51043e391871b15a6065408e40bf805a072c00b40b58d6a16f427540ad867e15e2053caf10ce62be2050c11d0b7a2c1204fc063163902462b4874f27f9003e2bf871b0e821d742a5800f0736024448388c720223e5456e809f0e96427204fc57f0e82152c007839b0122241c463871b202218e404f910715f9027e0ae8b0924664322048c75d23361e7c57e9171164d003e3cd800f2c260ed41dc8add23ba2aca037d09715f9003e3cd875d0fba3d5c63b82d7039a43dc037836706d60db42038b5f15ba3d0417d800f17ba01441fc81f117be048429b875905de50a467c9191213901be7ab871b0eba1d9c79488f502b61f949fe91e50bd63d42017c049005204741ed871b005e2aa412688bd12023f7c506826d15a500be38d83db0f361a7c037826d07a22b4cad282f306d60c2c70e802f03ca1a34b228b1680df1d043cd863904da0f4456995a5015a0c2a022c6bd008901260218b150d7a2c2c022d0af02d1010e048869b15c6028402184991c6a4b32021c0431622024434d8ae3127e250402287b31fd21ce4586807d15a101160228091079a1a6c39c92ee80870114048804900850116571809101421afc1ee809f06ba010c22687db00de2c3c1cd84ab09de399c568874320922c341988045122e1a3c392830b221639248df816a813f136434d809f014d024605f80b505ea2b8c58986ff074602d405f810f16221c6c1ee80f90e120bcc568830b09061a34048410f85ea0c2c241868d257a2c3205fc0b50d3a2c4c5718aa70d2a0eb405f86c107a626ec06086af15fe2c3c291810f0ca60e4437582b905a9043e57183dd0cd61bfc58880f90e364f6c38486292a6a49bc48382f115a204bc58640b5962613bc05a8b0d0e422b8c08b8aa7075a12bc4808fdf1f1a241c126810f06161a4c1e983dd1376412c1d39029070a2c3c56887bb05e223249378b11025f18e4302411789de043c18580b5161a1c843498ae307ba0e8c825879f161e2424464926f0436442c5888639131e0794af8410f8d26120c57140b58d262b8c05a8483061502d657180b50d260f744dd83a3154e54d45878743209601dc38d8ad113e62c4205ac6af2a6a2c3a050caff014244fc27780a50d962a9a052c3dd049a0e7cac740a186fe2b440508b110fb60172050c7310b5e01e204fcaff01f2027c3658ad0813f56044898fb127ba0b2c57140919f762c32042c085260e02d203ac79f12023f7ca838907118e2424885872107b21a34017824f0d6618ec0af86f516c2531404884170fbd01be1e58042806b027c56e87db16622c7c353806f079a2bbc01a86bb0d822cb484e830b0e7e02b2037cb2716620c241e48b1509362acc7cb92b511f618e484e884d00e900d601a812f15b900d63ed8b31163e1c7c1b587310d4e16cc3108aef006a2c547cb88f51f624f7417a830a806b1a743ad81e310d60c1c052806f0616079c01a829328e6096c08b810f19f5027e2b085b3013e19fc3689070813f16cc4f483cd01422acc1cd872f15ba1f6c59884330d4254f48a98a0303b6079431c86df0dc22cb4267873f013e4f7cb2b82d311f61bc44269666814316cc21980a0821b0434019416b85ca0954ada4165880a09c203ad4bd00e90136a79904102ca1f1c026816d2a7605aa0b6c7d7208105ae0e28b52809b41040b28c1f02d603143ea804c82d71f54a9c804c82cb53cc0b581650b9a304a0b5d5a702ca0714ac38b4e82cf0bec284416582ca072c0b2816715c2278c0b4c1c5002d059e0b2904102ba1f64575416595ca059405594f282cb2824303415d8e3615fc2db90bc81af530c2cb849f01ad053e3a58ae8828f1cac0698a2882872ef40e5830a82830dfc0e08b46827b1594062410591be4f7457540dd83822cf2053c0a70615036606581e2814f095417440958fb2410203ec71d0e7a0f741ce82f306d60254a5f80452b5e01f40a6887111e607ac208965701ce190c171409d83ca44ca03ec2f307ba0e74470897480ef1c8c34983b5295901d6937830a80e7) (ReplayFast.packedGroup 6 0x1f48b04011802214f400f8001081e3ca414687b6803f00bc0088533003e44447ab853b1e8a119c70180e10016002474e813f009603dc01c85531e8e13d423986e308a204942968f6108263ca4250823314f900e60178e031daa02340048e9d030e040442081291036209c0b1837f009100be7018ed5011a002474e8841002214cc7ab853b1e8a119c070813f0096152c094881b103e208c87293b9116a028c2c2875d06da0b7c7948f0902ae0ccc84f401f908200a2008cf5d030200447ae800b001214dc7a2802f0bd63d4423f801f030a0334b52401f9eba380c258818100123a7476a8101011a49041d2401588ca108443d81c280233d5c2f4802880173d7c01c8c950012084c7ab8e9d1ebe064c09f800b0a763d142338648801700a47ae81711da90026004800b00220314a64401188ea00a4005c00900163d7c2f385e51ea23d5c23f815514fe1cac048833f012a3ca2004c04f1eae05342a5800b1ebe17940048f4508ce160c45888a500d200440408f508023007c0088f4708e603d4054801f009e002426180150a85007e0058f5f009e3d5c2f2814d0a9600247a284670b0622ac87580111e8e01a470180e10ec63d4400f84f910822c0200fc0690016390c05994148013002c7af804f1eae17942a580690012128400f8f51098212fc017c1810051007e0a680e91a7100260278f57029a002c7af85e50a9601a40308f5101d211ac69c8583115a22bc028880f1062501423580e9029a002c7af85e51c0612b47ae853b1cf21c64943802f0012066409c801e80c300447a383cf00a3002c7af804f1eae17940304011809e3d5c0a6800b1ebe17942a58069086e11842c188ab115a221487280fd087e3d1400880871ea2027402888150239027625084c1097e380c0c08cf080a3021c7a8854b009e3d5c2308069029a002c7af85e50b0622ac442843f082603f47a28445116201449e280e701c2036c7848e0301a2390a028c21f0c82009c0288f6100024f9c1148eec810f152c034804f1eae11840a6800b1ebe17942c188b1114a0206074851e809f002c7af804f1ea2179c6f2802880c302cc09b802c809f020402780e701c2036c78480c11c05013e04e85671e8e013c2b4854b00d2002c7af80870bc23d74299852f0a6239e423a8f451092078c07e8887110a203c43d87e30232236c10f8061061a17f492d8eec810f04dc00580871ebd02762b38f4700163d7c22e8f450a6e14bc23a8f5d0bc200a204ac15501da103c0004081829605140af8f2880d3020404a80c5012a0204034800b1ebe16dc2de84750fa22c5204ac08100d213640058f5f012a16fc23a8016812b002c7af802d0b8a2334aaf408180163d7c09b80811eae1794043c02d031a3b52040c13709b2002c7af85671e8e13742728f511c8611fc1a2406986be01a4040407181ce038406d8f091c06390ca02936f0972131414b406980163d7c01cc5e10bca3d742998f56802b4c1c39c85408017043c0978135002a3d5c88885e91eba025401c83431daa3d04034810702a6053472184091e1201c40438f451ec200f40a8819f100e002c04f4039824200e408780168073071409a4015826a043c00a81a902d1005676a812f021e390c0c480151e8e027473c8039028a03fc08583431e821024784805f1ea2117ca1f8807102204441868d05068e3d840058ef882173b547218189021e23c47a081ab002d005654f872b067e1d3c3958155002a042c4ac811682bf0c7c73c4151855a027a083c1a9002d02760aa8015003a3d04478834b085501a60c58138804f3ca41158026803f00e4794814d00d2425400f943880d33ca41128ef906a6045a013c09d1dd9005600a8f29004e39e42b18f570ada3d1c230854b025e043c03491111daa03fc2078f090dc6568487c40699e5239e47ab8461029a152c034401582a6009c73c85631eae15b47a38461009e05342a5812f021e041c0c281ab1daa3d0452280ff081244447848071010e3d147b0801517de191487c4107821e041c09cc3431e8104d60878028820f3b540c58016804f158c7ab856d1e8e15bc2a5812f026a041c0138e03067e14fc29e8f451eba105425886c4804f15bc097810f0a96158c7ab856d1e8e11841af8185148a44442f48f5d0a7a1414013413580763bb41919306825f03a407080db1ea2380c99a8e42820f3ca42b18f570ada3d1c230804f029a152c09081070c5e17a47ae88f10a7a034c7a0410782a2041c112823304563be47b08eed0c1a0a02090c1ab022f23c47a0410f88ea379498391bd01550256233846f08c202542f28f451ec23d1c7af84bf0702122c37195b881a347ac13e828f05520b949b740c19c8650149ef86ab097209f4154829726dd02767948225045e08cc77c8f09013a3d8204fc3471df10276afc82890602047c7fe409588c2119c7a384191e8901f67b083490c1a08e4085945080ef160c2a5806c80e3090c02840698072160c9e788ad11620024407909506d20462028c47901ee060a017c0e914c900a6014809f00d22b941ed802f163e014455480c113762c043578b19026a2c2c43a94d080a300a40178b1f00d22b941ed809f1ae20144185825505ea0f9457a8b010d26596435a85c9122650743f282af023a1e7c5cc402f80a20c2c04a809f00d235c457280510616569c017406983ba)))) (q (q (ReplayFast.packedGroup 6 0x1742dc87450f820224489889b1f6200dc3658007006a04ec8af8a0d160a255c4ad830b0cda094c12888ef1f56139c21d82d105ca2ca405b897d093e127403f8807006603ec3f040378e8a0f742dc87c1122a231c454839b011221341bf8185079a00ec01b8b05014a2aba01dc74b013900de0e681cf0e0e1be42ae855b0ece0254207803b006e09bc492409d8e8a1f044898fb1011202bc1c2830b049219c412686c107f22a941c48aac812b1be417c90110ece049c2e1881e804f1a6c966839b0e62279c02c808507ba018c1bf87b900ba01e4021849b0b721f0404489151226234c45488c71f62025401a80270afe1b2c17d90971546078c0e781cd1272093450287590e0e1be417b80a70ab64f548084095810a01644f38063212e0fa203cc9e700b202141ee808700ba173c03c83330c3a001c01a839d014204ec79e83f9061501e6199839b010e173c2d889e700b202141ee80630f72017430e8007006a0bcc03480a1160a02bc044851909120c2c44d80b5016e55fa02cc059012a018c042805d212e01e45708adf0912146404e83330085027691c814e80f302544f3805d00f22baa04ac1cb00c502160428062812304f40144085839613a403781cb09d2017458485af010e122434d89e7259a2cc401a802714820f2c5778ab30f32093434b80850e962c5459688ef0be61ac444b4079806a009a034c3e91881019e2dd85c480bb29448a785d300d1007e00f8066806b021cb28803480b30b0c0434035810e0b0c02c830d010e187439896530b5e0174ac183cd00f22bbc584803515fa02140248f9711f623d444d8fb111de4f74596801980320c2a042c5cf2bd101e62d780872ca61cc4186861d0e7a01e457085bd17aa24544638f971f2a010c2be85b10b9e021202cc30d00b2021e274806881030f7443683a680fb008c002c005017d01c64fc8070809b01340a14061854a0a9a02cc61d0051008e0dd80be803b0bf4048801d0f6a0e5a00ec2fd0e7200741468392803b477417e839701220bf496891a700fa018439c825f034a01640f88841258e183c06781e3023e021c2b5927b003a48cc011407d85fa020407792050a92402a030c2fd066e3ff41c991dd072e01f412f81f10af60d0c0c7806081230bf404a8091072d025604a8003081a000204ac6d904da031c96687dc81230bf407b80810a91023e0ad83330b2502361998bde810f1a1c132826302050206121851480fb08f4902407786660122039c3dd154101c61e9800280730f4401c406ba12e2ac42d18aa280d316bc035859880cf07040a08b5480c30fbc00b4051832a00ba027c2d90d461352025c333005f00bc014403d8e56172c2c68773145228bc32b812a805f001c9198168800f001c56d802713ce237a013c00715b616bc2ce9097159a2b3c0138add005224d448b889b005e2b444778ad7000e2b6c398849d093e1d6406c402f805e173c531402f800e2b6c2d7873101ad001e84b802f15a22b3c0138add0f2e2b3424486930096237c01e802915aa17c43908837011e242448080071f96226c7c68acb0616464c096801680972b340138add159e18fc014403d8d26009c56e86b50e9a1cac4688657005216343c7841f0b7a168c0569619086e223c44a84e6805f2b3c0138add005240c448b891311221f9484b8acd02ba1a4c2d188372c32237c6468ad4804f00bc01387d911bd009e01780290fae2b6c0138ad1007a2b3c2db871b0afe42f484b8acc807b278c53140399096000a017d11b14c5009eb238a628047063c00b401f8f72037200dc2690a9900560ac842a802700dc01140118cf23222005c30f1435002627e836500e60aa2001c0091d3a000c73c8ed508ea2c6a002c1c50051000e005801b000600440028f450a6e44442e7802c800b00447a88003001600bc0028f570a66157c7ae8f470bd6129c20a80148023000c2a5800b005e00440048e9d027e012c07a801f1e8a00f400280131eae05642c58065043e1f8c40c87f4803f000c00d8011001614dc29d8a471eae3d742ec85e90059004e233845d1eae157c7a340038016000c7ab81590a6e14cc7a28f5d002617ac7a8801f08d211747b0896b1e8d007e0018f5702b200442998f5d002617ac7a880f508fe019410f85371e8a00f4005802f00123a7409f804b0fe2019c4038883003e1284a2384211e8e104c9f9401f80063d5c2998f5d002617ac7a8847f001600bc00880091d3a50149818e43059a3b52009c01b00d9000e00d800b005e00442be80051e8a14ec7ae81230bd2004c01680030bba11ac5238f508037002474e81871da9000e0048e9d005a000c2ee855322e63d1a009c0051e8a0044013801300363d82009c231045a089c7848eed1df20a1c009401b800a3d14013853b1eba17a4008800908fa27f4b52806c800b15f4005802f0022002474e841f08ce006c78480f3000a007c7948157007208ec0758f472222154c6988ed480733d8411682271dda161c77c402f81d2036c7a88e4309f601c200fc01101e608cc11582251ec23bb477c828703b60b041b78ffe8037039c002822f003e3ca2002c57d0022002c0048e9d027e012c9dc881f003617a48888f5d1daa0014080818708e64f647a3401b80123a7409f804b277222c4233803d003601dc7a3818510765a9200fc2310452088c7768ef90652) (ReplayFast.packedGroup 6 0x2c02c87d9002e232400a8195005e0bcc391801f03fa079401f8ab3155a01cc02a403f9f6e24244838901109a21647ef80ad2205007e3918059116e24244838901109a21647ef8059002e007c5598a13155a01cc401401f874e02a45934015919200ac038803101020142005c03d0fb2005c026802b009e01840178021001607dc32b88d10e52005c179869f0052005400f825507ca02c200fc017061640fc01f80ae801700f400b804d00c20084017804f0fb200ac0058015802a0e44185931b0061005636082e504aa52ac4c682eb26d9002e0268017007a00a43ec802b009e0184010802f05e60f7419c80872af6002c18580490b7202ba005c01f2b5240743bc801508960d3400540618fb2029a027c7d9009d013601e87d9002e0134027c0a70145013601e87d9009a029c010404d809a00f43ec801700c21b7c36787810dc2029c34f8029005e013c185825529560a6419c829d04d62632030c04d0d3e00f43ec8017014e00bc027830b0d820182027c3d905e6518434695ff164e0ffc057404d802e07f44f981e5005e01341c888c904160c2c12783d91c3a5184157866510a2103c158404d807a27cc010802f0cae234434f87d9002e013435f804f00c309540cb84592955013e017803d0fb2005c18583d928c20abc349891300de412495e8af8809b00a4026806101620c2ca30896d0d2616840278afc8163065c52394aa80c30f5c1ec8060809b01341eb83e700c30c2c0cb94ab0982134a026c72305e6529c06287430b7a2c0a01fc5bd0b7200b48e58048807b005c0ca8038802f00a401e8aef002e278c09940178266005c575803d2c962bba00bcae1007a2bbc030909715be0574026804913be1af42ed8016807b018401e8aeb007e2b8484b863f15bd00fe01e8aeb00c2425c56f919b12023e3401f85c12466005a01fc03d15d61cf43de90ab0d6e2ba4185906b009202cc01e8aeb00c21c6c8cd848f120d00f601f803d15c100fe030909715be1a4c05885a30d6a16f43de8917122622443f29619106e107c4688ae6807b425c05c803f0092059c01e403f819624047c685b9007e42ac35b8ae911920c2a065c061212e2b7c2d1913d106e474c3918ae7005e27cc02c40b181721cec3a2874300922ba42c68653016102ce84b80b2818f227403140c5855e244c1d4922521623eba03dcb11019a0314066807b019648cc623407b80f633fc066407b819a187403d8c15018a0ebc0688bcf018e240406c8c6513c6035c62340d9849e0f9c35b87be81af0334062964d0197033463285bd0195034606680c501a2153c06540d1819a305403d80c50b4e16d4a798c650b7a311c0988c5f0d5e1d0c4f840cd823a06f45b640cb98ca18740688c15019624047c680cc81a3187403d85a701a2244c3f291fd23ba2e9a068cc65019b42ac3a58c5e81972c44063c07b0b4e0ebc8fe918723a62e9c62e8fbb09dd00668a58fb70031030e360869f04aa1ab422c816a8183021400e40b780562cc42a580b7005e0ed48b88afd1f32241c4638f97005102de598802b0e363eec8ee87f315fa022c31c8f99120e231c8088028816b392401b40098d821a7c16882e50d5a121424e849f00120092059cc0b03962b7a058c78f003e1e22056c24d0d2a0ed40b2898a815307b41da824d2206262c2029054814f06540424079810a000a007c02b001e2cc2035c3bb074201e202dc11b00b63b4a00fc377003d001e003806a814b001c2144039800e00e2051c0071095006e003801a8143001c861409f800e02c204ec007018502660038618812b001caba4093800e33ca045c0072c2502260038bc8810f001c7444085800e1f72041c00707a501fe0038b2e80f7001c6314079800e305a038c0071561018e0038b1280c3001c5764031800e2caa016c007160d00ae0038b32804f001c592401f8ef6032400383d1003d008600383d0803f1dec3c287d900420dec01386d30db6007cad4802d067e0a34064849d03ce00c40158079024606bc21393c1088e59ea016c01f004e1dec01680cb073100b636d86d3093e079c04c833f051a06ba00fc00700c6009c36d86d306f600843ec87710ef61e14146802d0192024c14e84970b2a079c18c8399060a01c40658261003e0182038c02b00f201c42ef84472c0501e6084811304cd018e003877b051a0324049806280e311240564027800e1dec0648093004e0a343bd8063867e0642013c0070f0a1dec06480930ee201c403180271e71018e003877b0ee20084064806300e200b4049877b0fb21e0c6de80c907320cf4844801f0bda3cda038c33b042d004e045801280c7001c30e877b0042032404987850fb21dec3c18dbd01920cfc1cc828d067a4224185852b1e6e3ce474b84911d91018679b85ed1e710086003806300f603c407a837b0da21b943b8877b01920a34010809300c20b3c217857b0615018e3c2877b0ee2020c23c842f0a8d0176003802f109610a48fb8c7a801300240b04059800e27e2021c00707a900ee2d6804e806f001c03840358bca05da013c4091e09006684b8aa280130024238400780c6072c013869b259a0e6c4f38059010a0f74031837f0f72021c02e80790086126c2dc80070f8202242bf891311362c147d888ef014a2ca455786cb020a0062003c0270d364b341cd89e700b202141ee8063010e)) (q (ReplayFast.packedGroup 5 0x3c01385b9004a002400c87b9010a000c17e80f9299e0c2c35b92eb07360072013c00f005200640128009008a03e403d8aa700161c6c34a88cb24662bfa00cc2750011003e03e80150012006444e8029162a06540074019800a009c00a8043005e2acc34a800b001200a403c80191212213401e8b2703fa07941c5803e807b24244268009297a00fa013d4db00110096004889d00f9000e01180450005005e2cf8025004e005c24c867f0cf256c405f803d143e09e4662809b0592012404e804b1d8a02141fa85108097127c34386790046020c14d94c106560432024c05b019e46e402c40478666008a013c0bf004a339200bc4991fc2005a012c025004e008a012c499093e19fc34395b1017e1ce401280d306b242a406a80de804f033c0228042802f1a1c05f80df143e01241af86790d0e19fc22c8d53002e009c82b826d0045005e0a386790d0e19fc22c835f11da15ec02593cd013a1d4c0298047002d012e05d80be80930d3c0048357072e011400b404780460116a6d807c80831a7c4b8403f87da00fa01ec115036602fa011c009004618740044003807a000a01fc047032a0c2c1f7861d25ea00348d34007800e00a201ec099014900e62dc8554806f1ad47c040358736469c02e40318ae200d4688402780ce2892010c00b00e1005e04182bb0085000e021800280170eec00583b5005e477400b401f832a030200bc09507720eec00583b5005e0bec00b8ab305761cec00f831d07760ee455385b9155e364c38d8cb0803f0eec1da804a802f0e6c8f1400b87760026004800b0d7a42bc043400b8052002c042801f0666002c004807f00561cf40109581122a231c48b90150d6e021400f82fb006e005c1ee80490d3e00e431c87f3004e18ec018875909a100e62bf873d20221bcc37c871d06ce48dc013839b22b5008618580090016021400f8037002e00ac1ee807f016a0b9431c800100ee16e42bf91db122a231c20786f2803f00e400b40098052002c01f8009007a0c2a004c00b002a005c1d180790042021400f800907f21a7c12a8401016a1ab417495ea807f011401f830b002e0e8c03c8021010a007c020874b041a030a020c045007e0c2c1fc807c807f005c1d1807900421c6c00f8269066601243a59097007e02dc3f980d90c7206e201fc3a32bfe01044b38b2700ea2cb201ec0170746005403c8b310042010417d86930d1a01a44c88b22803f007c00ac6bd0029007e0418017074601e4005c74f00150056857807c8017005c01e87d90052002c02c8015061601441ec830d11ce42dc4868019005601c415a8081004e00c439484f280331c8c00c4015807a) (q (ReplayFast.packedGroup 4 0x540498c1101ca09fc0fd81ff0082002c03285ad07ca10b200ac0851a5e023c30e40038026153c042800f0106187417d828501420cd4072805f00063362009c54f010a003c00980a114cd004e007800d0012153c0428a070106187417d8013012600c2009c54f010a003c30e83250023004428b400f8c3a003c8aa854f010a11d2007c61d0a9e007c2a7861d096602ac042800900f20014046809f0116002404282fb017a01ac3ad828280130024023806c80130614003c0ab002d001651385331a15000e0038005002a021400185331a320002001c009000a16b400a800280170ccc16b4003810a167ca028003012e06c4071856905ad002600380bf037a0002003c0050122005a002c0ab0003001c0438009030a001c00a802b000a01c400582fd005248cca67802d01120c2c2de83e105ba470c48b9015056622741f7827520be0a7c82d8063006a03e403f80850cf61a042d0857f11fa00041968057039a0db4703851b0025002e00380c7000e0054014800500e2006c0218079005e00fc003801500560014038874f06060fbc01c40058012536c0024007800a002400780290032011401385b90016001c0108aaf24660854552400b80321a5400e871b00161c845918029001e009c2dc802501f248cc01d8b0515f6168c01b401d8052) (ReplayFast.packedGroup 2 0x40028003000d00160ca81490045000e00190650c3a003c39c80c90019000e30e8195001e000c2a7861d001202140068005011a281c041832b0a761d2c08f80c300221a7c13d86d506aa0f941459661057a127c01981b1036a0d4ca6040038a9e021400780830c3a0bec00980031a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34874 : (runProg 6 (evenMask 217) (s34874,get4 s34874 0) p34874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h77 h78 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,Z4410,Z911,Z911⟩,⟨(R Z1603 u96 96),(R Z5402 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2580,Z6846,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z171 68),Z3639,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨(R u68 Z1863 68),Z5867,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7162 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z4852 u78 78) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2018,(R Z6242 u77 77),Z2018,Z2018⟩,⟨(R u57 Z2922 57),(R Z7642 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z668 16),(R Z4094 u112 112),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1450,Z5048,Z1450,Z1450⟩,⟨Z2259,Z6594,Z2259,Z2259⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4526 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1734 u42 42),(R Z5571 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6907,Z2639,Z2639⟩⟩,⟨⟨Z248,Z3690,Z248,Z248⟩,⟨Z1128,(R Z4754 u78 78),Z1128,Z1128⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z7262,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z3975 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1320,(R Z4889 u78 78),Z1320,Z1320⟩,⟨(R Z2056 u56 56),Z6370,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2951 57),(R Z7686 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,⟨(R u32 Z1503 32),Z5137,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2348,Z6658,Z2348,Z2348⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,Z5706,Z1788,Z1788⟩,⟨Z2675,Z6997,Z2675,Z2675⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨Z1162,(R Z4778 u78 78),Z1162,Z1162⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7342 u64 64) u77 77),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4015 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),(R Z4930 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z6446 u64 64),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z3002 57),(R Z7740 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4226 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1519,(R Z5251 u112 112),Z1519,Z1519⟩,⟨Z2411,(R Z6732 u77 77),Z2411,Z2411⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3586,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z4674,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5809,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2710 120),(R (R Z7067 u64 64) u77 77),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3806,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 Z1196 32),(R Z4815 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1985,(R Z6166 u64 64),Z1985,Z1985⟩,⟨(R u120 Z2903 120),(R (R Z7394 u64 64) u77 77),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z605,(R Z4042 u78 78),Z605,Z605⟩,⟨(R u91 Z1391 91),Z5003,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2221,Z6510,Z2221,Z2221⟩,⟨Z3072,(R Z7768 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z854 65),Z4290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1562 32),Z5311,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u16 Z2458 16),Z6801,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,Z4472,Z916,Z916⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5417,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2598,Z6858,Z2598,Z2598⟩⟩,⟨⟨Z175,Z3645,Z175,Z175⟩,⟨Z1115,(R Z4737 u78 78),Z1115,Z1115⟩,⟨(R u53 Z1874 53),(R Z5966 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7172 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z4858 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2023,(R Z6262 u77 77),Z2023,Z2023⟩,⟨(R u57 Z2929 57),(R Z7651 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4102,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1471,Z5056,Z1471,Z1471⟩,⟨(R Z2268 u42 42),Z6610,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4536,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1743 106),Z5586,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2648,(R Z6923 u77 77),Z2648,Z2648⟩⟩,⟨⟨Z257,Z3719,Z257,Z257⟩,⟨Z1137,(R (R Z4761 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z7280,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z515,(R Z3980 u78 78),Z515,Z515⟩,⟨Z1328,(R Z4895 u78 78),Z1328,Z1328⟩,⟨(R u120 Z2068 120),Z6386,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2974 121),(R Z7696 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z749,Z4170,Z749,Z749⟩,⟨Z1507,(R Z5172 u112 112),Z1507,Z1507⟩,⟨Z2368,Z6678,Z2368,Z2368⟩,Z3199⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3527,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4649 u112 112),Z1023,Z1023⟩,⟨Z1793,Z5724,Z1793,Z1793⟩,⟨(R Z2691 u56 56),(R Z7021 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z322,Z3780,Z322,Z322⟩,⟨Z1172,(R Z4783 u78 78),Z1172,Z1172⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u117 Z2846 117),(R Z7353 u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4023 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1376 91),(R Z4945 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6462,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 Z3026 121),Z7754,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z4236,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1535,Z5266,Z1535,Z1535⟩,⟨Z2421,Z6745,Z2421,Z2421⟩,Z3245⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3594,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨(R u4 Z1834 4),(R Z5840 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z7107,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3833,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u120 Z1218 120),(R Z4821 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2000,Z6190,Z2000,Z2000⟩,⟨(R u120 Z2907 120),Z7513,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z623 u45 45),(R Z4048 u78 78),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u32 Z1405 32),Z5011,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2225,(R Z6530 u64 64),Z2225,Z2225⟩,⟨(R Z3077 u64 64),Z7787,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z877,Z4303,Z877,Z877⟩,⟨Z1569,Z5339,Z1569,Z1569⟩,⟨(R u16 Z2467 16),Z6820,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),Z4490,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5541,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2607,(R Z6877 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z193 1),Z3675,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1119,(R (R Z4744 u78 78) u112 112),Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R (R Z7187 u64 64) u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z461,Z3881,Z461,Z461⟩,⟨Z1300,(R Z4873 u78 78),Z1300,Z1300⟩,⟨Z2027,(R Z6278 u77 77),Z2027,Z2027⟩,⟨(R u121 Z2936 121),(R Z7666 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z711 16),Z4116,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R Z1495 u125 125),(R Z5081 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2284 106),(R Z6626 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3103⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4550,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1752 106),Z5677,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,(R Z6958 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z276 u78 78),Z3729,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,(R Z4766 u78 78),Z1151,Z1151⟩,⟨Z1942,Z6058,Z1942,Z1942⟩,⟨(R u53 Z2818 53),(R Z7291 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z3987 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1336,(R Z4902 u78 78),Z1336,Z1336⟩,⟨(R u106 Z2174 106),Z6406,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7726 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z753 u77 77) u80 80),Z4188,(R (R Z753 u77 77) u80 80),(R (R Z753 u77 77) u80 80)⟩,⟨(R u32 Z1511 32),Z5182,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u109 Z2382 109),Z6694,(R u109 Z2382 109),(R u109 Z2382 109)⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3538,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4656 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,(R Z5737 u112 112),Z1813,Z1813⟩,⟨Z2696,Z7027,Z2696,Z2696⟩⟩,⟨⟨Z330,Z3787,Z330,Z330⟩,⟨Z1177,(R Z4790 u78 78),Z1177,Z1177⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨(R u120 Z2893 120),(R Z7358 u77 77),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4030 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1381 91),(R Z4972 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2196,Z6478,Z2196,Z2196⟩,⟨(R u121 Z3036 121),(R Z7758 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4258,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5292 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u109 Z2441 109),(R Z6768 u77 77),(R u109 Z2441 109),(R u109 Z2441 109)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3614,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,Z4705,Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R Z5845 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z7119,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R Z4838 u78 78),Z1235,Z1235⟩,⟨Z2005,Z6206,Z2005,Z2005⟩,⟨(R u120 Z2911 120),Z7568,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 Z656 16),Z4060,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1418 u27 27),Z5028,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2235,Z6546,Z2235,Z2235⟩,⟨Z3085,Z7827,Z3085,Z3085⟩⟩,⟨⟨Z887,Z4374,Z887,Z887⟩,⟨(R u91 Z1592 91),(R Z5366 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6829,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z4506,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1689 65),(R Z5566 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6883 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3683,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R Z4749 u78 78),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6002,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7253,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z466 u42 42),Z3885,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1311,(R (R Z4884 u78 78) u112 112),Z1311,Z1311⟩,⟨Z2032,Z6354,Z2032,Z2032⟩,⟨Z2946,(R Z7677 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z715 16),Z4126,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R (R Z1499 u77 77) u125 125),Z5113,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125),Z6642,(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4598,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1770,(R Z5691 u112 112),Z1770,Z1770⟩,⟨Z2666,Z6976,Z2666,Z2666⟩⟩,⟨⟨Z301,Z3756,Z301,Z301⟩,⟨Z1156,(R Z4772 u78 78),Z1156,Z1156⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z7332 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z541,(R Z4001 u78 78),Z541,Z541⟩,⟨Z1340,Z4918,Z1340,Z1340⟩,⟨(R u106 Z2178 106),Z6422,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7736,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z757 u77 77),Z4208,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u32 Z1515 32),(R Z5201 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2407,(R Z6710 u64 64),Z2407,Z2407⟩,Z3211⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z4668 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,(R Z5800 u112 112),Z1817,Z1817⟩,⟨(R u120 Z2704 120),Z7044,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3799,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R Z4796 u78 78),Z1181,Z1181⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R u120 Z2899 120),(R (R Z7369 u64 64) u77 77),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4038 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1387 91),(R Z4995 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2207,(R Z6491 u64 64),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7763,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4272,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1555 32),(R Z5297 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2445,(R Z6776 u77 77),Z2445,Z2445⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3632,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,Z4722,Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z5852 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z7136 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3861,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1254 57),(R Z4844 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,Z6222,Z2010,Z2010⟩,⟨(R u57 Z2918 57),(R Z7596 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z664 16),Z4080,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u91 Z1429 91),(R Z5040 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2239 u105 105),(R Z6566 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3090,(R Z7841 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z899,(R Z4394 u112 112),Z899,Z899⟩,⟨(R u91 Z1596 91),(R Z5397 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6841,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z4414,Z913,Z913⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5407,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2581,(R Z6847 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z172 68),Z3641,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R Z4733 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1864 68),Z5954,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z7166 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3874,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4854 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2020,(R Z6246 u77 77),Z2020,Z2020⟩,⟨(R u57 Z2926 57),Z7643,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z670,(R Z4095 u112 112),Z670,Z670⟩,⟨Z1461,Z5050,Z1461,Z1461⟩,⟨(R Z2264 u42 42),(R Z6598 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4528 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2645,Z6908,Z2645,Z2645⟩⟩,⟨⟨Z249,Z3691,Z249,Z249⟩,⟨Z1129,(R Z4756 u78 78),Z1129,Z1129⟩,⟨Z1929,Z6022,Z1929,Z1929⟩,⟨(R u117 Z2785 117),(R Z7264 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3976 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,(R Z4891 u78 78),Z1322,Z1322⟩,⟨(R u120 Z2059 120),Z6374,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),(R Z7687 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,(R Z4162 u112 112),Z722,Z722⟩,⟨(R u32 Z1504 32),(R Z5158 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2362,Z6662,Z2362,Z2362⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4612,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,Z5707,Z1789,Z1789⟩,⟨Z2680,(R Z7000 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z311,Z3775,Z311,Z311⟩,⟨Z1163,(R Z4779 u78 78),Z1163,Z1163⟩,⟨Z1965,(R Z6098 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z7343 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4016 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),Z4932,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6450,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z3010 57),Z7746,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 Z767 16),(R Z4228 u112 112),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1520,Z5255,Z1520,Z1520⟩,⟨Z2418,Z6738,Z2418,Z2418⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4682,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5814,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,Z7085,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z346 4),Z3809,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u56 56),(R Z4817 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1986,(R Z6170 u77 77),Z1986,Z1986⟩,⟨(R u120 Z2904 120),(R (R Z7396 u64 64) u77 77),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z620,(R Z4044 u78 78),Z620,Z620⟩,⟨(R u91 Z1392 91),(R Z5005 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2222,Z6514,Z2222,Z2222⟩,⟨(R Z3073 u64 64),(R Z7775 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z859,Z4291,Z859,Z859⟩,⟨(R u32 Z1563 32),Z5312,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2459,(R Z6805 u64 64),Z2459,Z2459⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z4478,Z917,Z917⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5525 u112 112),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2599,Z6864,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z176 1),Z3647,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R Z4739 u78 78),Z1116,Z1116⟩,⟨(R u53 Z1877 53),Z5974,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2753,(R Z7178 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3878,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z4869 u78 78) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2024,(R Z6266 u77 77),Z2024,Z2024⟩,⟨(R u121 Z2930 121),Z7656,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4110,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1472,(R Z5066 u112 112),Z1472,Z1472⟩,⟨(R u106 Z2270 106),Z6614,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4542,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,(R Z5656 u112 112),Z1744,Z1744⟩,⟨Z2649,(R Z6929 u77 77),Z2649,Z2649⟩⟩,⟨⟨Z264,Z3725,Z264,Z264⟩,⟨Z1143,(R Z4762 u78 78),Z1143,Z1143⟩,⟨Z1938,(R Z6038 u77 77),Z1938,Z1938⟩,⟨(R u117 Z2789 117),Z7283,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z3982 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1331,(R Z4896 u78 78),Z1331,Z1331⟩,⟨(R u120 Z2072 120),Z6394,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7704 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z750,Z4178,Z750,Z750⟩,⟨Z1508,(R Z5175 u112 112),Z1508,Z1508⟩,⟨(R Z2372 u45 45),Z6682,(R Z2372 u45 45),(R Z2372 u45 45)⟩,Z3200⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3530,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4650 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1803,(R Z5733 u112 112),Z1803,Z1803⟩,⟨(R Z2692 u56 56),Z7022,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z327,Z3782,Z327,Z327⟩,⟨Z1174,(R Z4785 u78 78),Z1174,Z1174⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨(R u117 Z2847 117),(R Z7355 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4024 u78 78) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1377 91),Z4946,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2189,Z6466,Z2189,Z2189⟩,⟨(R u121 Z3027 121),Z7755,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z4242,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1544,(R Z5278 u112 112),Z1544,Z1544⟩,⟨(R u109 Z2438 109),(R Z6747 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3247⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,Z4691,Z1088,Z1088⟩,⟨(R u4 Z1836 4),(R Z5841 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z7108,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1221 120),(R Z4823 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2001,Z6194,Z2001,Z2001⟩,⟨(R u120 Z2908 120),Z7522,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u16 Z653 16),Z4050,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u32 Z1407 32),(R Z5022 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨(R Z3078 u64 64),(R Z7790 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z879,Z4306,Z879,Z879⟩,⟨Z1573,(R Z5356 u112 112),Z1573,Z1573⟩,⟨(R u16 Z2469 16),Z6823,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),Z4494,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1659,(R Z5552 u112 112),Z1659,Z1659⟩,⟨Z2608,Z6879,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R Z4745 u78 78),Z1120,Z1120⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5990,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2761 53),(R Z7237 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3882,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1302,(R Z4874 u78 78),Z1302,Z1302⟩,⟨Z2028,(R Z6286 u77 77),Z2028,Z2028⟩,⟨(R u121 Z2938 121),(R Z7672 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z712 16),Z4118,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5086,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R Z2293 u112 112),Z6630,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3104⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4552,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z1755 106),(R Z5687 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,Z6961,Z2661,Z2661⟩⟩,⟨⟨(R Z279 u78 78),Z3730,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1153,(R Z4767 u78 78),Z1153,Z1153⟩,⟨Z1945,Z6062,Z1945,Z1945⟩,⟨(R u53 Z2819 53),(R Z7310 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z532,(R Z3988 u78 78),Z532,Z532⟩,⟨Z1337,(R Z4903 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2175 106),Z6410,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2979 121),(R Z7729 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),Z4190,(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R u32 Z1512 32),Z5186,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u106 Z2391 106),(R Z6698 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4662 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,Z5751,Z1814,Z1814⟩,⟨(R u120 Z2697 120),(R Z7030 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨Z1178,(R (R Z4792 u78 78) u112 112),Z1178,Z1178⟩,⟨Z1974,Z6134,Z1974,Z1974⟩,⟨(R u120 Z2894 120),(R Z7359 u77 77),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4031 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1384 91),Z4977,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7759,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z811,Z4266,Z811,Z811⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5293 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u109 Z2442 109),(R Z6769 u77 77),(R u109 Z2442 109),(R u109 Z2442 109)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3615,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u68 Z1851 68),(R Z5846 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z7127 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3858,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z4840 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2007,Z6210,Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z7577 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z657,Z4074,Z657,Z657⟩,⟨(R u91 Z1422 91),(R Z5036 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2236 u105 105),Z6550,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3086,(R Z7836 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z888,Z4378,Z888,Z888⟩,⟨Z1593,Z5368,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6832,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z4510,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1698 65),(R Z5567 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6891,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3684,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R Z4750 u78 78),Z1125,Z1125⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7254,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,⟨Z1313,(R (R Z4886 u78 78) u112 112),Z1313,Z1313⟩,⟨Z2035,Z6358,Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z7678,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,Z4134,Z716,Z716⟩,⟨Z1500,Z5114,Z1500,Z1500⟩,⟨(R (R u109 (R Z2345 u77 77) 109) u125 125),Z6646,(R (R u109 (R Z2345 u77 77) 109) u125 125),(R (R u109 (R Z2345 u77 77) 109) u125 125)⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4600,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1776,(R Z5692 u112 112),Z1776,Z1776⟩,⟨Z2668,(R Z6981 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨Z1158,(R Z4773 u78 78),Z1158,Z1158⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7333 u77 77),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z546,(R Z4004 u78 78),Z546,Z546⟩,⟨(R u91 Z1368 91),Z4920,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2180 106),Z6426,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2999,Z7737,Z2999,Z2999⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z4210,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 Z1516 32),Z5207,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2408,Z6725,Z2408,Z2408⟩,Z3228⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3568,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z4670 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R Z5801 u112 112),Z1818,Z1818⟩,⟨(R u120 Z2705 120),(R Z7058 u77 77),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3800,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1182,(R Z4797 u78 78),Z1182,Z1182⟩,⟨Z1979,Z6150,Z1979,Z1979⟩,⟨(R u120 Z2900 120),(R (R Z7387 u64 64) u77 77),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4039 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1388 91),Z4999,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2210,Z6494,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7764,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4278,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1556 32),Z5298,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2446,(R Z6777 u77 77),Z2446,Z2446⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,Z4726,Z1104,Z1104⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z7144 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4846 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2012,Z6226,Z2012,Z2012⟩,⟨(R u57 Z2919 57),Z7618,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u16 Z665 16),Z4086,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u91 Z1430 91),(R Z5041 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2241 u105 105),(R Z6567 u64 64),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3091,(R Z7845 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z901,(R Z4396 u112 112),Z901,Z901⟩,⟨(R u91 Z1597 91),(R Z5398 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,Z4418,Z914,Z914⟩,⟨(R u32 Z1611 32),Z5411,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,Z6852,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z173 68),Z3642,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R Z4734 u78 78),Z1113,Z1113⟩,⟨Z1865,Z5958,Z1865,Z1865⟩,⟨(R u117 Z2748 117),(R Z7169 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4856 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2021,(R Z6250 u77 77),Z2021,Z2021⟩,⟨(R u57 Z2927 57),Z7647,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z705,(R Z4096 u112 112),Z705,Z705⟩,⟨Z1469,Z5054,Z1469,Z1469⟩,⟨(R Z2266 u42 42),Z6602,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3097⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1736 u42 42),Z5584,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2646,Z6914,Z2646,Z2646⟩⟩,⟨⟨Z250,Z3692,Z250,Z250⟩,⟨Z1134,(R Z4757 u78 78),Z1134,Z1134⟩,⟨Z1931,(R Z6026 u64 64),Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z7275,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z493,(R Z3977 u78 78),Z493,Z493⟩,⟨Z1325,(R Z4892 u78 78),Z1325,Z1325⟩,⟨(R u120 Z2062 120),Z6378,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2955 57),Z7688,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z723,(R Z4164 u112 112),Z723,Z723⟩,⟨Z1505,Z5160,Z1505,Z1505⟩,⟨Z2363,Z6666,Z2363,Z2363⟩,Z3183⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3503,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4618,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,(R Z5718 u112 112),Z1790,Z1790⟩,⟨Z2681,Z7006,Z2681,Z2681⟩⟩,⟨⟨Z315,Z3776,Z315,Z315⟩,⟨Z1165,(R Z4781 u78 78),Z1165,Z1165⟩,⟨Z1966,Z6102,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7349 u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4021 u78 78) u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1374 91),Z4934,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6454,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z3011 57),(R Z7747 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4230,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1531,Z5259,Z1531,Z1531⟩,⟨Z2419,Z6741,Z2419,Z2419⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4683,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5815,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z7086,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1212 120),(R (R Z4819 u78 78) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1995,Z6178,Z1995,Z1995⟩,⟨(R u120 Z2905 120),(R (R Z7397 u64 64) u77 77),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4046 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1393 91),Z5006,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2223,Z6518,Z2223,Z2223⟩,⟨(R Z3074 u64 64),Z7778,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z864,Z4294,Z864,Z864⟩,⟨Z1567,(R Z5333 u112 112),Z1567,Z1567⟩,⟨(R u16 Z2461 16),Z6814,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R Z4486 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5531,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2601,Z6865,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z180 1),Z3651,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R Z4740 u78 78),Z1117,Z1117⟩,⟨(R u53 Z1881 53),Z5978,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),(R Z7179 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z436 u77 77) u105 105),Z3879,(R (R Z436 u77 77) u105 105),(R (R Z436 u77 77) u105 105)⟩,⟨Z1288,(R Z4870 u78 78),Z1288,Z1288⟩,⟨Z2025,(R Z6270 u77 77),Z2025,Z2025⟩,⟨(R u121 Z2932 121),(R Z7659 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z709 16),Z4112,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1474,Z5072,Z1474,Z1474⟩,⟨(R u106 Z2271 106),Z6618,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3101⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4546,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1746 106),Z5660,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,(R (R Z6931 u64 64) u77 77),Z2658,Z2658⟩⟩,⟨⟨Z270,Z3726,Z270,Z270⟩,⟨Z1146,(R Z4763 u78 78),Z1146,Z1146⟩,⟨Z1939,Z6046,Z1939,Z1939⟩,⟨Z2806,(R Z7286 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z518 u27 27),(R Z3984 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1334,(R Z4897 u78 78),Z1334,Z1334⟩,⟨(R Z2078 u112 112),(R Z6398 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2976 121),Z7719,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z751,Z4182,Z751,Z751⟩,⟨Z1509,(R Z5176 u112 112),Z1509,Z1509⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6686 u64 64),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4652 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,(R Z5735 u112 112),Z1805,Z1805⟩,⟨(R u120 Z2693 120),Z7023,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z328,Z3784,Z328,Z328⟩,⟨Z1175,(R Z4787 u78 78),Z1175,Z1175⟩,⟨Z1971,Z6122,Z1971,Z1971⟩,⟨(R u117 Z2848 117),(R Z7356 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4026 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1378 91),Z4951,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2193,Z6470,Z2193,Z2193⟩,⟨(R u121 Z3028 121),Z7756,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z4250,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5280,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u109 Z2439 109),(R Z6763 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,Z4692,Z1093,Z1093⟩,⟨(R u4 Z1837 4),(R Z5842 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1224 120),(R Z4824 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2003,Z6198,Z2003,Z2003⟩,⟨(R u120 Z2909 120),(R Z7530 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u16 Z654 16),Z4054,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u32 Z1412 32),Z5026,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2233,Z6538,Z2233,Z2233⟩,⟨Z3083,(R Z7793 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z882,Z4310,Z882,Z882⟩,⟨(R u91 Z1590 91),Z5360,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2472 16),Z6825,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),Z4496,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),Z5556,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6880 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z207 65),Z3680,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z4746 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1907 117),Z5994,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7247 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3883,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1305,(R Z4875 u78 78),Z1305,Z1305⟩,⟨Z2029,(R (R Z6290 u64 64) u77 77),Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z7673,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4120,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1497 u77 77) u125 125),Z5087,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u109 Z2323 109),Z6634,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨(R u68 Z999 68),(R Z4594 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,(R Z5688 u112 112),Z1761,Z1761⟩,⟨Z2662,(R Z6970 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R Z280 u78 78),Z3732,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1154,(R Z4768 u78 78),Z1154,Z1154⟩,⟨Z1947,Z6070,Z1947,Z1947⟩,⟨(R u53 Z2820 53),(R (R Z7319 u64 64) u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z3994 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1338,Z4912,Z1338,Z1338⟩,⟨(R u106 Z2176 106),Z6414,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7733,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z755 u77 77) u80 80),Z4198,(R (R Z755 u77 77) u80 80),(R (R Z755 u77 77) u80 80)⟩,⟨(R u32 Z1513 32),Z5191,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4664 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R Z5797 u112 112),Z1815,Z1815⟩,⟨(R u120 Z2699 120),Z7031,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z333,Z3794,Z333,Z333⟩,⟨Z1179,(R Z4793 u78 78),Z1179,Z1179⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u120 Z2895 120),(R (R Z7361 u64 64) u77 77),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4032 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1385 91),Z4978,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2199,(R Z6489 u64 64),Z2199,Z2199⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7760,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4268,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5295 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2443 109),(R Z6774 u77 77),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3291⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3619,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,Z4707,Z1101,Z1101⟩,⟨(R u68 Z1853 68),(R Z5850 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z7128,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3859,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),(R (R Z4842 u78 78) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2008,Z6214,Z2008,Z2008⟩,⟨(R u57 Z2916 57),(R Z7587 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z661,Z4076,Z661,Z661⟩,⟨(R u91 Z1423 91),(R Z5037 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2237 u105 105),Z6562,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3087,Z7837,Z3087,Z3087⟩⟩,⟨⟨Z895,Z4380,Z895,Z895⟩,⟨Z1594,Z5372,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6835,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z4518,Z966,Z966⟩,⟨(R Z1706 u105 105),(R Z5569 u112 112),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2634,(R Z6900 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z225 u77 77),Z3686,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1126,(R Z4751 u78 78),Z1126,Z1126⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6010,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7256 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u106 Z470 106),(R Z3973 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1314,(R (R Z4887 u78 78) u112 112),Z1314,Z1314⟩,⟨Z2052,Z6362,Z2052,Z2052⟩,⟨(R u57 Z2948 57),(R Z7681 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,⟨(R u32 Z1501 32),(R Z5131 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125),(R Z6650 u64 64),(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4602,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,Z5699,Z1782,Z1782⟩,⟨Z2670,(R Z6991 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z303,Z3759,Z303,Z303⟩,⟨Z1160,(R Z4775 u78 78),Z1160,Z1160⟩,⟨Z1959,Z6086,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7334 u77 77),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4008 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1369 91),Z4923,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2181 106),Z6430,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3000 57),Z7738,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z762 16),Z4212,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1517,(R Z5228 u112 112),Z1517,Z1517⟩,⟨Z2409,Z6728,Z2409,Z2409⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3570,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z4671 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z5804,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,(R Z7064 u77 77),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),(R Z4798 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1982,Z6154,Z1982,Z1982⟩,⟨(R u120 Z2901 120),(R (R Z7391 u64 64) u77 77),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4040 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u91 Z1389 91),Z5000,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2212,Z6502,Z2212,Z2212⟩,⟨Z3052,(R Z7765 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),(R Z4286 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1557 32),Z5302,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2447,(R (R Z6778 u64 64) u77 77),Z2447,Z2447⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,Z4728,Z1105,Z1105⟩,⟨(R u68 Z1860 68),Z5861,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z7151 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z4848 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,(R Z6230 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z7619,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z666 16),Z4088,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R Z1446 u96 96),Z5042,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,⟨Z3092,(R Z7847 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z903,Z4398,Z903,Z903⟩,⟨(R u91 Z1598 91),(R Z5400 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,Z6843,Z2560,Z2560⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z915,Z4470,Z915,Z915⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5416,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2585,(R Z6855 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z174 68),Z3644,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R Z4735 u78 78),Z1114,Z1114⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7171 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4857 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2022,(R Z6254 u77 77),Z2022,Z2022⟩,⟨(R u57 Z2928 57),Z7648,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4098,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1470,Z5055,Z1470,Z1470⟩,⟨Z2267,Z6606,Z2267,Z2267⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4534,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1738 u42 42),Z5585,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,(R Z6916 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z254,Z3696,Z254,Z254⟩,⟨Z1135,(R Z4759 u78 78),Z1135,Z1135⟩,⟨Z1935,Z6030,Z1935,Z1935⟩,⟨(R u117 Z2787 117),Z7279,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z3978 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1326,(R Z4893 u78 78),Z1326,Z1326⟩,⟨(R u120 Z2066 120),Z6382,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2973 121),Z7693,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z748,Z4166,Z748,Z748⟩,⟨Z1506,Z5162,Z1506,Z1506⟩,⟨Z2364,(R Z6670 u64 64),Z2364,Z2364⟩,Z3197⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u68 Z1016 68),Z4620,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1792,Z5722,Z1792,Z1792⟩,⟨(R Z2689 u56 56),(R Z7015 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z321,Z3778,Z321,Z321⟩,⟨Z1169,(R Z4782 u78 78),Z1169,Z1169⟩,⟨Z1968,(R Z6106 u77 77),Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R (R Z7352 u64 64) u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4022 u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z4936,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6458,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3013 57),(R Z7753 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4234,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1533,(R Z5261 u112 112),Z1533,Z1533⟩,⟨Z2420,Z6744,Z2420,Z2420⟩,Z3243⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z4689,Z1070,Z1070⟩,⟨(R u4 Z1833 4),(R Z5838 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z7094 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3830,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u120 Z1215 120),(R Z4820 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1998,Z6182,Z1998,Z1998⟩,⟨(R u120 Z2906 120),(R Z7511 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z622 u45 45),(R Z4047 u78 78),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨Z1394,Z5009,Z1394,Z1394⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7783,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z871,Z4302,Z871,Z871⟩,⟨Z1568,Z5338,Z1568,Z1568⟩,⟨(R u16 Z2463 16),(R Z6817 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z4488 u112 112),Z940,Z940⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5535 u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2602,(R Z6873 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3671,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z4742 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1900 117),Z5982,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7185 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨Z1299,(R Z4871 u78 78),Z1299,Z1299⟩,⟨Z2026,(R Z6274 u77 77),Z2026,Z2026⟩,⟨(R u121 Z2934 121),Z7662,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z710 16),Z4114,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1475,Z5074,Z1475,Z1475⟩,⟨(R u106 Z2282 106),Z6622,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4548,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1749 106),(R Z5673 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,Z6949,Z2659,Z2659⟩⟩,⟨⟨(R Z275 u78 78),Z3727,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1150,(R Z4765 u78 78),Z1150,Z1150⟩,⟨Z1940,Z6054,Z1940,Z1940⟩,⟨(R u53 Z2817 53),(R Z7289 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z525 91),(R Z3986 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1335,(R Z4901 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2173 106),Z6402,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2977 121),Z7723,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z752 u77 77) u80 80),Z4186,(R (R Z752 u77 77) u80 80),(R (R Z752 u77 77) u80 80)⟩,⟨Z1510,(R Z5177 u112 112),Z1510,Z1510⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6690,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3204⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4654 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1808,(R Z5736 u112 112),Z1808,Z1808⟩,⟨Z2694,Z7024,Z2694,Z2694⟩⟩,⟨⟨Z329,Z3786,Z329,Z329⟩,⟨Z1176,(R Z4788 u78 78),Z1176,Z1176⟩,⟨Z1972,Z6126,Z1972,Z1972⟩,⟨(R u120 Z2890 120),(R Z7357 u77 77),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4028 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1379 91),Z4970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2194,Z6474,Z2194,Z2194⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7757,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z4252,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R Z1548 u96 96),Z5282,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u109 Z2440 109),(R Z6767 u77 77),(R u109 Z2440 109),(R u109 Z2440 109)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,Z4702,Z1097,Z1097⟩,⟨(R u4 Z1838 4),(R Z5844 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7118,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R Z4825 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2004,Z6202,Z2004,Z2004⟩,⟨(R u120 Z2910 120),(R Z7545 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u16 Z655 16),Z4058,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1413 32),Z5027,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2234,Z6542,Z2234,Z2234⟩,⟨Z3084,(R Z7796 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z885,Z4312,Z885,Z885⟩,⟨(R u91 Z1591 91),Z5362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2475 u64 64),(R Z6828 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,Z4502,Z956,Z956⟩,⟨(R u1 Z1666 1),Z5557,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6882 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z208 65),Z3682,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z4748 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z7248,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z465 u42 42),Z3884,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1310,(R (R Z4883 u78 78) u112 112),Z1310,Z1310⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7674,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u16 Z714 16),Z4122,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z5108 u112 112),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6638,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4596 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R Z5690 u112 112),Z1765,Z1765⟩,⟨Z2665,Z6972,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3749,Z281,Z281⟩,⟨Z1155,(R Z4770 u78 78),Z1155,Z1155⟩,⟨Z1948,Z6074,Z1948,Z1948⟩,⟨(R u53 Z2821 53),(R (R Z7331 u64 64) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z538 91),(R Z3996 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1339,(R Z4914 u112 112),Z1339,Z1339⟩,⟨(R u106 Z2177 106),Z6418,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2981 121),Z7735,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z756 u80 80),Z4206,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1514 32),Z5192,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2406,(R Z6706 u64 64),Z2406,Z2406⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4666 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,(R Z5799 u112 112),Z1816,Z1816⟩,⟨(R u120 Z2703 120),(R Z7036 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1180,(R Z4794 u78 78),Z1180,Z1180⟩,⟨Z1976,Z6142,Z1976,Z1976⟩,⟨(R u120 Z2898 120),(R Z7367 u77 77),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4037 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1386 91),Z4993,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2200,(R Z6490 u64 64),Z2200,Z2200⟩,⟨(R u121 Z3039 121),(R Z7762 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4270,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R Z5296 u112 112),Z1553,Z1553⟩,⟨Z2444,(R Z6775 u77 77),Z2444,Z2444⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3620,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1102,Z4708,Z1102,Z1102⟩,⟨(R u68 Z1854 68),(R Z5851 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7133,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),(R Z4843 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,Z6218,Z2009,Z2009⟩,⟨(R u57 Z2917 57),Z7588,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z663 16),Z4078,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u91 Z1424 91),(R Z5039 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2238 u105 105),(R Z6565 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3089,(R Z7839 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z897,Z4386,Z897,Z897⟩,⟨Z1595,(R Z5383 u112 112),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z4520,Z970,Z970⟩,⟨Z1712,(R Z5570 u112 112),Z1712,Z1712⟩,⟨Z2635,(R Z6901 u77 77),Z2635,Z2635⟩⟩,⟨⟨Z228,Z3689,Z228,Z228⟩,⟨Z1127,(R Z4752 u78 78),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6014,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7261,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3974 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1317,(R (R Z4888 u78 78) u112 112),Z1317,Z1317⟩,⟨(R Z2055 u56 56),Z6366,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2950 57),(R Z7684 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z719,Z4146,Z719,Z719⟩,⟨(R u32 Z1502 32),Z5132,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125),Z6654,(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4604,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨Z2674,Z6992,Z2674,Z2674⟩⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨Z1161,(R (R Z4777 u78 78) u112 112),Z1161,Z1161⟩,⟨Z1961,Z6090,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7339 u77 77),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4013 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1370 91),Z4928,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2182 106),Z6442,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3001 57),Z7739,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z765 16),Z4218,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1518,Z5234,Z1518,Z1518⟩,⟨Z2410,(R Z6730 u64 64),Z2410,Z2410⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z4672 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z5808,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2709 120),(R Z7065 u77 77),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1193 32),(R Z4814 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,⟨(R u120 Z2902 120),(R Z7393 u77 77),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z602,(R Z4041 u78 78),Z602,Z602⟩,⟨(R u91 Z1390 91),Z5001,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2220,Z6506,Z2220,Z2220⟩,⟨Z3068,(R Z7767 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z845 65),(R Z4288 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1561 32),Z5306,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2452 u112 112),Z6796,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,Z4730,Z1107,Z1107⟩,⟨(R u68 Z1862 68),Z5862,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z7154,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z4850 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,(R Z6238 u77 77),Z2014,Z2014⟩,⟨(R u57 Z2921 57),Z7623,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4093 u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1447,Z5046,Z1447,Z1447⟩,⟨Z2248,Z6578,Z2248,Z2248⟩,⟨Z3093,(R Z7850 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨Z1599,(R Z5401 u112 112),Z1599,Z1599⟩,⟨Z2576,Z6844,Z2576,Z2576⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34874 ok34874)
