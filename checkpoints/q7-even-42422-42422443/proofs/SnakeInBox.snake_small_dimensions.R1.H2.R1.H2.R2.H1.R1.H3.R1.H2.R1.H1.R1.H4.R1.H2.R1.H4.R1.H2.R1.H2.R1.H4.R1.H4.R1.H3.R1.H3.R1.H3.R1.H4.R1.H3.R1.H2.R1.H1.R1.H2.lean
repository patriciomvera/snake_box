import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s22657 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 837768490630152197) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 927836088755142700) (lf 12550791339) (lf 12550791339)) (node (lf 131406606491847) (lf 738678309214519308) (lf 131406606491847) (lf 131406606491847)) (node (lf 1761463) (lf 8117450194722365145136) (lf 1761463) (lf 1761463))) (node (node (lf 13624254603) (lf 1135033558861054054) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 8412634130898297126964) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 6936768483318561112078) (lf 136903762043081) (lf 136903762043081)) (lf 3277079)) (node (node (lf 30238650343447) (lf 112157702848540) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 8486466146488078221370) (lf 16980091061) (lf 16980091061)) (node (lf 6376104025) (lf 828750302433181718) (lf 6376104025) (lf 6376104025)) (lf 3375437)) (node (node (lf 1288081172555022350) (lf 1035940071326973982) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14564270277) (lf 9150612001129799385178) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 8191345245313766752282) (lf 1958059) (lf 1958059)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 1135007170581987382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1144008871808729132) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 6936768482219049484300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072701) (lf 7969885255928744820796) (lf 2072701) (lf 2072701))) (node (node (lf 918828891447050372) (lf 95660598870044) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1396146674501828630) (lf 1035926877858742324) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 122060556427466) (lf 720658413683654676) (lf 122060556427466) (lf 122060556427466)) (lf 3211559)) (node (node (lf 3825410069) (lf 125351842578460) (lf 3825410069) (lf 3825410069)) (node (lf 1515697) (lf 1135009369001164858) (lf 1515697) (lf 1515697)) (node (lf 107598382910851810972958756) (lf 7674638250666331865110) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440987)) (node (node (lf 125906229436579) (lf 119854284357662) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 1135033558256975974) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 846777895753318456) (lf 15906676909) (lf 15906676909)) (lf 94567060045854))) (node (node (node (lf 1630343) (lf 981896877879017548) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8412634127599762243630) (lf 1433647) (lf 1433647)) (node (lf 14765719748) (lf 8117504218126684389388) (lf 14765719748) (lf 14765719748)) (lf 8523817073)) (node (node (lf 3288473615) (lf 94565516541980) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 8486421108292781178934) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766861) (lf 990879888884596756) (lf 139103053766861) (lf 139103053766861)) (lf 3211569)) (node (node (lf 50029859676187) (lf 918828887084204062) (lf 50029859676187) (lf 50029859676187)) (node (lf 13758931139) (lf 9150566957436944203852) (lf 13758931139) (lf 13758931139)) (node (lf 15638257831) (lf 8191327228716233981974) (lf 15638257831) (lf 15638257831)) (lf 3539303)) (node (node (lf 6715398561535624495238) (lf 6641611587432091074604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 846766896543399972) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 990906277968969808) (lf 17114718415) (lf 17114718415)) (lf 139646903238686))) (node (node (node (lf 1646725) (lf 1135024762163740679) (lf 1646725) (lf 1646725)) (node (lf 11215841098488869093392) (lf 7527091336166825705524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 6936669404126758780942) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 1543675923) (lf 1116991671687872540) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 1116992771199991862) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938719) (lf 8191201126827155750932) (lf 52232909938719) (lf 52232909938719)) (lf 3440955)) (node (node (lf 51131384569883) (lf 1135006070465789982) (lf 51131384569883) (lf 51131384569883)) (node (lf 1646665) (lf 9371927887421373104206) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 6936714446720102334490) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3252619)) (node (node (lf 12416524455) (lf 819749697698054188) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 6789068428839538032652) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 8191201135623248773156) (lf 811059) (lf 811059)) (lf 1135001672419213317)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972896308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 9371909854331165917228) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 846764700271607820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8120901689) (lf 8560280138883256778800) (lf 8120901689) (lf 8120901689))) (node (node (lf 11476885643) (lf 138547525812336) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 9371864822732938641460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117012018962432152) (lf 7674674275065304383502) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3473693)) (node (node (lf 84022336846697872777953286) (lf 113257214492700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532087) (lf 8486484160886587736122) (lf 1532087) (lf 1532087)) (node (lf 778329) (lf 936836693490270230) (lf 778329) (lf 778329)) (lf 3539277)) (node (node (lf 2617548835) (lf 963883575726948382) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1117012562409291866) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 999889287967916068) (lf 7584194661) (lf 7584194661)) (lf 112155286536197))) (node (node (node (lf 565253) (lf 963872580610506757) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 7527082325669036064814) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 8191147079233580695564) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980476124) (lf 8191345264005464424508) (lf 16980476124) (lf 16980476124))) (node (node (lf 43433863667727) (lf 112155286552604) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639127) (lf 1144013269855240244) (lf 12416639127) (lf 12416639127)) (node (lf 1810525) (lf 720660612706942996) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 10805780631) (lf 1117019159478976540) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 8117396137233185439766) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 1035953265466703902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140421) (lf 1135043453861691504) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413527748780) (lf 936852087324147772) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 102263641554974))) (node (node (node (lf 598033) (lf 1135019265209892940) (lf 598033) (lf 598033)) (node (lf 11142328842871013457934) (lf 9150548926545760272430) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120960776175764) (lf 8191345237617185357836) (lf 120960776175764) (lf 120960776175764)) (lf 1024121)) (node (node (lf 5436219409) (lf 810743593928343580) (lf 5436219409) (lf 5436219409)) (node (lf 11585104750433446281258) (lf 927841586313281590) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6376087639) (lf 7674584206371291693076) (lf 6376087639) (lf 6376087639)) (lf 3424565)) (node (node (lf 120409073868939) (lf 1116987273641295902) (lf 120409073868939) (lf 120409073868939)) (node (lf 8412634141899923931268) (lf 9371972922318135263308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 738678310154043418) (lf 66528037642343) (lf 66528037642343)) (lf 3342697)) (node (node (lf 1384489) (lf 9150368781461153497132) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 882808887701962812) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 999917875270238296) (lf 62129856913457) (lf 62129856913457)) (lf 810742499852582956))) (node (node (node (lf 1384601) (lf 1135026961187028997) (lf 1384601) (lf 1384601)) (node (lf 97318524526737) (lf 9371765743541136310324) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038151) (lf 792721504877281294) (lf 14967038151) (lf 14967038151)) (lf 3260685)) (node (node (lf 10403094675) (lf 100063074762780) (lf 10403094675) (lf 10403094675)) (node (lf 33538661785629) (lf 9372062982216054931510) (lf 33538661785629) (lf 33538661785629)) (node (lf 52232641437727) (lf 8191246162823429537812) (lf 52232641437727) (lf 52232641437727)) (lf 3309885)) (node (node (lf 51131384569869) (lf 100063074762782) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 9298276019115222040654) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 8560081968405024210970) (lf 893003) (lf 893003)) (lf 3219847)) (node (node (lf 15637749925) (lf 7527109346167288709164) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 8191020978444014092300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 7969822193439333613606) (lf 8121131061) (lf 8121131061)) (lf 1144008872412823596)))) (node (node (node (node (lf 1138823) (lf 1144013270325116980) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 9371927868729675431980) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 972865489838211084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712016057) (lf 7969885253729721565240) (lf 16712016057) (lf 16712016057))) (node (node (lf 42334217805837) (lf 1135043454465704056) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442524820) (lf 963869283820683316) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825608357357961242) (lf 7674737325460087685134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490079)) (node (node (lf 963853893275631750) (lf 1117010363385823260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2089143) (lf 9371927876426256826426) (lf 2089143) (lf 2089143)) (node (lf 761937) (lf 1044923084547358742) (lf 761937) (lf 761937)) (lf 3244369)) (node (node (lf 11476983971) (lf 1135020364117164062) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 9372063002007264231514) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 990883188224786470) (lf 8389501029) (lf 8389501029)) (lf 8926396444))) (node (node (node (lf 1613957) (lf 1026922976333217797) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 819750797209681966) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912656949392) (lf 8191183108030599725068) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104060407996) (lf 8191327255104513048646) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 113811198697611) (lf 126450682544156) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524279136309) (lf 7527109351664846848054) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 738678309751390228) (lf 51133398229021) (lf 51133398229021)) (lf 3506477)) (node (node (lf 12416393365) (lf 139646433361948) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 8412679180088710447180) (lf 13624729795) (lf 13624729795)) (node (lf 129757741613220) (lf 8117414151631694954518) (lf 129757741613220) (lf 129757741613220)) (lf 3424613)) (node (node (lf 1368103) (lf 1117019159478976542) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 846753702403866636) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1044938478381236284) (lf 7584210991) (lf 7584210991)) (lf 119855827861534))) (node (node (node (lf 79791760605869320014184452) (lf 113258624057422) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702671) (lf 9371927869829187059758) (lf 11879702671) (lf 11879702671)) (node (lf 48934106488855) (lf 8191020979543525720078) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 14026940559) (lf 1135002771930857500) (lf 14026940559) (lf 14026940559)) (node (lf 11585104749883086422042) (lf 9150566945342316298294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376054863) (lf 8191147083631627206676) (lf 6376054863) (lf 6376054863)) (lf 3473719)) (node (node (lf 119859250946186) (lf 918829986595848222) (lf 119859250946186) (lf 119859250946186)) (node (lf 98531217785703672605851654) (lf 1135019264605814860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 846764701211131930) (lf 136904835916005) (lf 136904835916005)) (lf 3506539)) (node (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 990895278759051324) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584161873) (lf 6936723459416915230756) (lf 7584161873) (lf 7584161873)) (lf 918828890909671468))) (node (node (node (lf 1138699) (lf 125353251962980) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962077846) (lf 891800696679612430) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244303)) (node (node (lf 83417800140907063963435012) (lf 981886979388424220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11658617006051033448476) (lf 8412634134196832010298) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140202699612375) (lf 8191345242015231868948) (lf 140202699612375) (lf 140202699612375)) (lf 3195205)) (node (node (lf 85837127663780156267462668) (lf 1035930175722176542) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973352521) (lf 9371927891819419615318) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 7969840201240773361690) (lf 811083) (lf 811083)) (lf 3473789)) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 122609573945543) (lf 8117243009348296425484) (lf 122609573945543) (lf 122609573945543)) (node (lf 2089209) (lf 8117504232420335550502) (lf 2089209) (lf 2089209)) (lf 95666438012974)))) (node (node (node (node (lf 1597579) (lf 963870384741597238) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1035922479812231212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 6936714439023520940044) (lf 62127843434573) (lf 62127843434573)) (node (lf 1024123) (lf 8191327247407931654200) (lf 1024123) (lf 1024123))) (node (node (lf 112711552835723) (lf 1144052852273938437) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 8486529193584326639668) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 8560226076996030562318) (lf 122610379350219) (lf 122610379350219)) (lf 3260709)) (node (node (lf 1253401) (lf 119854284357660) (lf 1253401) (lf 1253401)) (node (lf 139650460467374) (lf 1035930176393625658) (lf 139650460467374) (lf 139650460467374)) (node (lf 811075) (lf 7674593214670058078230) (lf 811075) (lf 811075)) (lf 3539287)) (node (node (lf 88253503491431971867082756) (lf 1117010363385823262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 1144039658134306916) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 936845490254381104) (lf 8389500973) (lf 8389500973)) (lf 138547525812252))) (node (node (node (lf 581639) (lf 1135009369000722437) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 837765195719196718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832836805) (lf 8191201122429109239820) (lf 14832836805) (lf 14832836805)) (node (lf 2089183) (lf 8560280156475442823248) (lf 2089183) (lf 2089183))) (node (node (lf 927837190414786694) (lf 139646432690204) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639157) (lf 9150422830154240180278) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 846764700808478740) (lf 8389369885) (lf 8389369885)) (lf 3457327)) (node (node (lf 14564139161) (lf 783720896249823262) (lf 14564139161) (lf 14564139161)) (node (lf 55530505183301) (lf 9298122895628379537484) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208364209916567371814) (lf 8117504223624242528278) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3408231)) (node (node (lf 56628540203047) (lf 139646433361950) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 846759199962005526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 990900780410830918) (lf 8523735119) (lf 8523735119)) (lf 136348502523934))) (node (node (node (lf 1646727) (lf 117656670568534) (lf 1646727) (lf 1646727)) (node (lf 16040452239) (lf 1144009971320356910) (lf 16040452239) (lf 16040452239)) (node (lf 12617996333166656798742) (lf 7305586271203111387150) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3383707)) (node (node (lf 11879587985) (lf 918833285130780700) (lf 11879587985) (lf 11879587985)) (node (lf 103366643761306) (lf 9298185933928534933558) (lf 103366643761306) (lf 103366643761306)) (node (lf 6375989279) (lf 8191183112428646236180) (lf 6375989279) (lf 6375989279)) (lf 3277113)) (node (node (lf 33537051025429) (lf 918833285130780702) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 963883577471844430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 972865490777735194) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023)) (node (node (lf 7046832169) (lf 9297969755648862617644) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 720654015100207116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225344864161882050265136) (lf 6936804524210208047140) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1026915279751708677))) (node (node (node (lf 5033287691) (lf 126451354222597) (lf 5033287691) (lf 5033287691)) (node (lf 3959873587) (lf 9297996781644673400884) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 999887087736700942) (lf 8120901657) (lf 8120901657)) (lf 3326229)) (node (node (lf 12147925139) (lf 1116994970222805020) (lf 12147925139) (lf 12147925139)) (node (lf 103916399665325) (lf 9371864826031473524794) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610177982670) (lf 6936669408524805292054) (lf 122610177982670) (lf 122610177982670)) (lf 3211591)) (node (node (lf 52228882915343) (lf 1144016568389681182) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399367) (lf 9298276023513268551766) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 8191237158922709663770) (lf 1958125) (lf 1958125)) (lf 3408255)) (node (node (lf 11745468587) (lf 8486421102795223040044) (lf 11745468587) (lf 11745468587)) (node (lf 122609573945487) (lf 6936669403027247153164) (lf 122609573945487) (lf 122609573945487)) (node (lf 2089191) (lf 6936804530807277813808) (lf 2089191) (lf 2089191)) (lf 1135002772535476270))))) (node (node (node (node (node (lf 155659) (lf 918833285130780677) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 9371873825534146887724) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 747685508469276684) (lf 122609439662223) (lf 122609439662223)) (node (lf 2039929) (lf 8560172052492199690288) (lf 2039929) (lf 2039929))) (node (node (lf 10403045515) (lf 1144040757645852677) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 8486421107193269551156) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 7674638246268285353998) (lf 136903762043033) (lf 136903762043033)) (lf 3375389)) (node (node (lf 47830836387863) (lf 1117004865827602460) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 963872582355566650) (lf 16980091053) (lf 16980091053)) (node (lf 6376104017) (lf 846764700942696470) (lf 6376104017) (lf 6376104017)) (lf 3440973)) (node (node (lf 10551960965571011592206) (lf 112157702848542) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15638012101) (lf 9371972930014716657754) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 828752502127525924) (lf 1663147) (lf 1663147)) (lf 94560953008133))) (node (node (node (lf 106501) (lf 1144014369836744758) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 9298276000423524368428) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 7231916387398939181068) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389369917) (lf 8191246184813662093372) (lf 8389369917) (lf 8389369917))) (node (node (lf 918828891648401540) (lf 98959536406556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1396146124410372118) (lf 9150620987438333214772) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122060556427418) (lf 6936651393026784149524) (lf 122060556427418) (lf 122060556427418)) (lf 3227943)) (node (node (lf 5972893717) (lf 1117018059967332380) (lf 5972893717) (lf 5972893717)) (node (lf 1515681) (lf 1144016568390123578) (lf 1515681) (lf 1515681)) (node (lf 107598678076771388835266596) (lf 8117360108436166410262) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 125905692598437) (lf 1117012562409111582) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504331) (lf 1144040757645934694) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 972878685319921720) (lf 16980484301) (lf 16980484301)) (lf 95666571690014))) (node (node (node (lf 204807) (lf 112157702848517) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 918829989012013102) (lf 26941189316623) (lf 26941189316623)) (node (lf 14765719700) (lf 8191291194421656813580) (lf 14765719700) (lf 14765719700)) (lf 1040505)) (node (node (lf 5435957263) (lf 1116987273641295900) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 918834387058524214) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 999887088139354132) (lf 16980353229) (lf 16980353229)) (lf 3244337)) (node (node (lf 50031738724379) (lf 981879282806915102) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 9298140910026889052236) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 8560262110191096102934) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 8486322021408760414342) (lf 7527055302971760164908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 846767996055027750) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 999913477223727184) (lf 17114718383) (lf 17114718383)) (lf 139647037456414))) (node (node (node (lf 1253521) (lf 1144031962022789206) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 8043600170231632674868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384967) (lf 8191048001141289992206) (lf 14564384967) (lf 14564384967)) (lf 3293449)) (node (node (lf 1812111379) (lf 1135006070465789980) (lf 1812111379) (lf 1812111379)) (node (lf 33539064438813) (lf 1135007169977909302) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451407) (lf 8560136008302017871892) (lf 69825364451407) (lf 69825364451407)) (lf 3473723)) (node (node (lf 33537050976269) (lf 1144013269854748702) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 1117005965339525198) (lf 4899528773) (lf 4899528773)) (node (lf 1117020815994978472) (lf 6936768489915630878746) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424633)) (node (node (lf 15637749927) (lf 9150404810258172526636) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 6936642381429482881036) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 8191291207615796346916) (lf 679987) (lf 679987)) (lf 1135001673023848492)))) (node (node (node (node (lf 1138821) (lf 1135006070465789957) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 8486484153190006341676) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191291231262545068174) (lf 882793497290637324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66527500640313) (lf 8560289146082511536176) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624369291) (lf 139646433361925) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 927840486801653812) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8560117990604973473806) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 1135020364117164060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532079) (lf 981886980865081402) (lf 1532079) (lf 1532079)) (node (lf 778321) (lf 972865490509299734) (lf 778321) (lf 778321)) (lf 3440975)) (node (node (lf 2885984291) (lf 981897974504865822) (lf 2885984291) (lf 2885984291)) (node (lf 5302231115) (lf 1135026961187209306) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 828753601639153702) (lf 8389533805) (lf 8389533805)) (lf 119852807454725))) (node (node (node (lf 1155205) (lf 963872583764852794) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 8043591159733843034158) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 8560081960708442816524) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980476092) (lf 8560226106682844512324) (lf 16980476092) (lf 16980476092))) (node (node (lf 81604190059559036492267526) (lf 113254932398108) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499287) (lf 9298276004821570879540) (lf 1499287) (lf 1499287)) (node (lf 6241869901) (lf 6789095454835348815892) (lf 6241869901) (lf 6241869901)) (lf 3391789)) (node (node (lf 12416393367) (lf 1144040757645852700) (lf 12416393367) (lf 12416393367)) (node (lf 5033746499) (lf 927853680941187148) (lf 5033746499) (lf 5033746499)) (node (lf 129757943210180) (lf 7305757412386998288406) (lf 129757943210180) (lf 129757943210180)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 125351842578462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 1144050653250650224) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 972880884343177276) (lf 1957999) (lf 1957999)) (lf 112159246352414))) (node (node (node (lf 335897) (lf 1144026464464650316) (lf 335897) (lf 335897)) (node (lf 11142328842320922066958) (lf 9298122879135705120814) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761367) (lf 8560280119092047478796) (lf 1761367) (lf 1761367)) (lf 1024113)) (node (node (lf 9731956877) (lf 837765192095219740) (lf 9731956877) (lf 9731956877)) (node (lf 11585104750433446281242) (lf 963870383332311094) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6376087631) (lf 6789194534027151147028) (lf 6376087631) (lf 6376087631)) (lf 3473717)) (node (node (lf 102264984453258) (lf 1135001672419213342) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1035940071998275660) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 747685509408800794) (lf 66528037642341) (lf 66528037642341)) (lf 3359083)) (node (node (lf 2751782949) (lf 9371729710346070769708) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 891816086956720188) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210993) (lf 999920074293493852) (lf 7584210993) (lf 7584210993)) (lf 819749699107340332))) (node (node (node (lf 1646745) (lf 1135026961791287386) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 7527109350565335220276) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 828750301896310798) (lf 122609976533143) (lf 122609976533143)) (lf 3293453)) (node (node (lf 10403111059) (lf 1116992771199516700) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 9372080996614564446262) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 8191291198819703324692) (lf 69825364418591) (lf 69825364418591)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 1116992771199516702) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436416069) (lf 9372081009808703979598) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 6936804518712649908250) (lf 892971) (lf 892971)) (lf 3375485)) (node (node (lf 12416589993) (lf 8043618180232095678508) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644899552838074382) (lf 5682272791614206427148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566565) (lf 8191183122324250886182) (lf 8389566565) (lf 8389566565)) (lf 810743593928343557)))) (node (node (node (node (lf 1204359) (lf 837769595174993974) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 1026915280557473836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092016033906830) (lf 990879888347725836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16711884985) (lf 8191246182614638837816) (lf 16711884985) (lf 16711884985))) (node (node (lf 80999653353768227677749252) (lf 1135043454599921784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101167217803412) (lf 981883682330198068) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584825608357357895706) (lf 7969885230639977381902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522847)) (node (node (lf 7896026202252887867526) (lf 1135024762163740700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2089135) (lf 1026922977138868282) (lf 2089135) (lf 2089135)) (node (lf 729169) (lf 6936714444521079078934) (lf 729169) (lf 729169)) (lf 3408215)) (node (node (lf 93469629776035) (lf 1144027563506122782) (lf 93469629776035) (lf 93469629776035)) (node (lf 13893214411) (lf 1035953266137808996) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 999890387479543846) (lf 7315693645) (lf 7315693645)) (lf 9060614172))) (node (node (node (lf 122887) (lf 102262098051077) (lf 122887) (lf 122887)) (node (lf 130304812884109) (lf 9150404811357684154414) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 7674692288364302270476) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 8191345269503022563398) (lf 2089087) (lf 2089087))) (node (node (lf 783705509597364358) (lf 7516438556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511025036863824265240) (lf 8043618185729653817398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605853) (lf 747685509006147604) (lf 68725718605853) (lf 68725718605853)) (lf 3522861)) (node (node (lf 14563877013) (lf 1135043453861691420) (lf 14563877013) (lf 14563877013)) (node (lf 111063963566275) (lf 8486466156383682871372) (lf 111063963566275) (lf 111063963566275)) (node (lf 1892455) (lf 8191201127926667378710) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 30239724216359) (lf 1144040757645852702) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344237589254090412032012) (lf 846754801915494414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 990899680899203140) (lf 8523735143) (lf 8523735143)) (lf 126452897726494))) (node (node (node (lf 1187975) (lf 113258758275150) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 9371972905825460846638) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 720658413281001486) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 10805715085) (lf 1144009971319816220) (lf 10805715085) (lf 10805715085)) (node (lf 12685107371) (lf 9371927874227233570870) (lf 12685107371) (lf 12685107371)) (node (lf 8523604055) (lf 8560081965106489327636) (lf 8523604055) (lf 8523604055)) (lf 3522871)) (node (node (lf 981886983751221386) (lf 981880382318559262) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821732469624815622) (lf 1144026463994773580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659657) (lf 882793498230161434) (lf 128108608659657) (lf 128108608659657)) (lf 3539307)) (node (node (lf 3825541157) (lf 8043591158634331406380) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 999902478013808700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161841) (lf 6789194542823244169252) (lf 7584161841) (lf 7584161841)) (lf 963864887183458348))) (node (node (node (lf 1006739467) (lf 1135032458745249797) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 8412553066105004310580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 936836692953399310) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 10182728842672787832836) (lf 1026922976333217820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107381) (lf 8486421110491804434490) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 720660612841160726) (lf 140202699612367) (lf 140202699612367)) (lf 3293509)) (node (node (lf 10478164998020038557708) (lf 102262098051102) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7047094345) (lf 1117010363386036310) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 8117414153830718210074) (lf 811051) (lf 811051)) (lf 3506557)) (node (node (lf 3154485291) (lf 9297996777246626889772) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967751) (lf 8191029985643268849676) (lf 131405666967751) (lf 131405666967751)) (node (lf 2040039) (lf 8191291208715307974694) (lf 2040039) (lf 2040039)) (lf 95666572230702)))) (node (node (node (node (lf 1335443) (lf 981884783251111990) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 9371981911925203976236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965263) (lf 8117306059743079727116) (lf 7583965263) (lf 7583965263)) (node (lf 1040507) (lf 8191345261806441168952) (lf 1040507) (lf 1040507))) (node (node (lf 112711552868493) (lf 1144052852743716988) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796967) (lf 1026919678603984948) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610379350171) (lf 8191327224318187470862) (lf 122610379350171) (lf 122610379350171)) (lf 3309861)) (node (node (lf 1677910037) (lf 1135026961187029020) (lf 1677910037) (lf 1677910037)) (node (lf 1548473) (lf 9298194943326812946490) (lf 1548473) (lf 1548473)) (node (lf 811043) (lf 8117315072439892623382) (lf 811043) (lf 811043)) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 1144031961552699422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 9298276031209849946212) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 990888685782925360) (lf 7315497005) (lf 7315497005)) (lf 139646903238684))) (node (node (node (lf 1171591) (lf 1135009369605242938) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 9150422825756193669166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832836757) (lf 8560136003903971360780) (lf 14832836757) (lf 14832836757)) (node (lf 17114718431) (lf 8560289163674697580624) (lf 17114718431) (lf 17114718431))) (node (node (lf 927837190347636870) (lf 810742494416699420) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16711622839) (lf 9297996782744185028662) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 891800697082265620) (lf 68725718491165) (lf 68725718491165)) (lf 3506479)) (node (node (lf 7969822190145161576596) (lf 810742494416699422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11953832472922519257092) (lf 9371909871923351961676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13208364209366475784230) (lf 8191291199919214952470) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3424615)) (node (node (lf 88858040197222780681601030) (lf 1135043453861691422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 846761398985261082) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 999907979665588294) (lf 8523735087) (lf 8523735087)) (lf 138546786844677))) (node (node (node (lf 1187973) (lf 117656804786262) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 9298276001523035996206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12617996332616565440534) (lf 8117243010447808053262) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3178761)) (node (node (lf 14027071633) (lf 981883680853491740) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 9371972910223507357750) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 7674692292762348781588) (lf 8523603999) (lf 8523603999)) (lf 3309881)) (node (node (lf 51129237069845) (lf 981883680853491742) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486430125394151096454) (lf 9298122896727891165262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 990879889287249946) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359091)) (node (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 8190993956846249820172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 7674674287159932289060) (lf 958547) (lf 958547)) (lf 1026915281966759980))) (node (node (node (lf 9597722763) (lf 126452763590758) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 1044923084010487822) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162391)) (node (node (lf 12147957909) (lf 1135009369000722460) (lf 12147957909) (lf 12147957909)) (node (lf 139100906021045) (lf 927843785336537146) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943790294) (lf 8191048005539336503318) (lf 139652943790294) (lf 139652943790294)) (lf 3260743)) (node (node (lf 52228882882575) (lf 927853678659469342) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 9372062999808240975958) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 8191291202118238208026) (lf 1941707) (lf 1941707)) (lf 3441023)) (node (node (lf 12550774955) (lf 918828889500385324) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 7969687071156861091852) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089175) (lf 8191183127821809025072) (lf 2089175) (lf 2089175)) (lf 1135002772669693998))))) (node (node (node (node (node (lf 286731) (lf 981883680853491717) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 963864885774172204) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 792721504743063564) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121032793) (lf 8117504237917893689392) (lf 8121032793) (lf 8121032793))) (node (node (lf 11476787339) (lf 138546787516421) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 918833287546896436) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885001) (lf 8191147080333092323342) (lf 16711885001) (lf 16711885001)) (lf 3391773)) (node (node (lf 30238650327059) (lf 1135019264605519900) (lf 30238650327059) (lf 30238650327059)) (node (lf 139100905971885) (lf 9150548933142830039098) (lf 139100905971885) (lf 139100905971885)) (node (lf 778333) (lf 882793497961725974) (lf 778333) (lf 778333)) (lf 3457357)) (node (node (lf 10805772432) (lf 1117004865827602462) (lf 10805772432) (lf 10805772432)) (node (lf 14564335817) (lf 1035947768579670106) (lf 14564335817) (lf 14564335817)) (node (lf 130857723052202) (lf 846766900637040676) (lf 130857723052202) (lf 130857723052202)) (lf 98959536390149))) (node (node (node (lf 172037) (lf 918836583665713157) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858316945) (lf 7674638245168773726220) (lf 114912858316945) (lf 114912858316945)) (node (lf 114852565098911132447113276) (lf 8191291220809935880252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1171471) (lf 100059182252060) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 1116991671688364084) (lf 12416639127) (lf 12416639127)) (node (lf 120960977551514) (lf 8117243013746342936596) (lf 120960977551514) (lf 120960977551514)) (lf 3260711)) (node (node (lf 5973155865) (lf 1144039658134208540) (lf 5973155865) (lf 5973155865)) (node (lf 1450145) (lf 9298276008120105762874) (lf 1450145) (lf 1450145)) (node (lf 130307766132933) (lf 8191147084731138834454) (lf 130307766132933) (lf 130307766132933)) (lf 3490139)) (node (node (lf 125906229502117) (lf 1135026961187029022) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9298276032309361573990) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 990893083829436472) (lf 16980484269) (lf 16980484269)) (lf 98959536406533))) (node (node (node (lf 204805) (lf 112159112429644) (lf 204805) (lf 204805)) (node (lf 61026184060943) (lf 9371864819434403758126) (lf 61026184060943) (lf 61026184060943)) (node (lf 14497120404) (lf 8560226075896518934540) (lf 14497120404) (lf 14497120404)) (lf 1040497)) (node (node (lf 3288473613) (lf 1135001672419213340) (lf 3288473613) (lf 3288473613)) (node (lf 9150418326558640242840) (lf 9150503894947532996662) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138553297944780) (lf 1044923084413141012) (lf 138553297944780) (lf 138553297944780)) (lf 3309873)) (node (node (lf 50031738740763) (lf 1035922479140667422) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9371927886321861476428) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 8191345243114743496726) (lf 62129454243941) (lf 62129454243941)) (lf 3211625)) (node (node (lf 8486322024707362447494) (lf 8043564137036567134252) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724033677) (lf 846773493613166640) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 1044949473497514064) (lf 16040714415) (lf 16040714415)) (lf 783720896249823237))) (node (node (node (lf 1384593) (lf 119854284357637) (lf 1384593) (lf 1384593)) (node (lf 11216124826914660876304) (lf 819754095744565300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 738678309348737038) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 1812127763) (lf 1144013269854748700) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860077) (lf 1144014369366868022) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 8117450179329202356244) (lf 69825364451359) (lf 69825364451359)) (lf 3506491)) (node (node (lf 51129237020685) (lf 918834384642424862) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436416071) (lf 1135020364117442638) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 7674638252865355120666) (lf 893027) (lf 893027)) (lf 3449251)) (node (node (lf 11879653541) (lf 9297978762848117375020) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 7231790286609372577804) (lf 52232104501263) (lf 52232104501263)) (node (lf 13651140117477859147826) (lf 8191327236412815376420) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 1144008871808172037)))) (node (node (node (node (lf 1204357) (lf 1135006071070359604) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 981879284283686956) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 891800696545394700) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496542763149099064) (lf 7674692312553558081592) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7453250302387237781643) (lf 139646903238768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 9150512901047276126260) (lf 103915996881045) (lf 103915996881045)) (node (lf 52233044189211) (lf 7674692289463813898254) (lf 52233044189211) (lf 52233044189211)) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 1144027563506122780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2089147) (lf 9150566947541339553850) (lf 2089147) (lf 2089147)) (node (lf 6241853521) (lf 990879889018814486) (lf 6241853521) (lf 6241853521)) (lf 3457359)) (node (node (lf 11208532131) (lf 113257214492702) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1144034160576168026) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 846768000148668454) (lf 7584194637) (lf 7584194637)) (lf 125351036682245))) (node (node (node (lf 1220741) (lf 981886979388424197) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 9150395804158429397038) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791199888) (lf 6936804511016068513804) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980345020) (lf 7969930297422576746566) (lf 16980345020) (lf 16980345020))) (node (node (lf 81605370651179753903570950) (lf 117653515780124) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 8117261028144852451348) (lf 8389369947) (lf 8389369947)) (lf 3440941)) (node (node (lf 14563877015) (lf 136347495825436) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 9150512914241415659596) (lf 13356277955) (lf 13356277955)) (node (lf 129757943210148) (lf 7674692293861860409366) (lf 129757943210148) (lf 129757943210148)) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 1117018059967332382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 1144052852273938544) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 990895282852692028) (lf 7584211047) (lf 7584211047)) (lf 113258757996574))) (node (node (node (lf 598041) (lf 1144026464598868044) (lf 598041) (lf 598041)) (node (lf 11879702699) (lf 9150566940944269787182) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 720657313769357326) (lf 52232775721031) (lf 52232775721031)) (lf 991345)) (node (node (lf 10805715087) (lf 95665028186140) (lf 10805715087) (lf 10805715087)) (node (lf 11585104750433446215706) (lf 9150548930943806783542) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8523604059) (lf 6936768486617095995412) (lf 8523604059) (lf 8523604059)) (lf 3522869)) (node (node (lf 119857170497674) (lf 1144008871808172062) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687948871) (lf 9371981929517390020684) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 792721505682587674) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391851)) (node (node (lf 3288670247) (lf 6715425585324827770924) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629957) (lf 936852083230507068) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 1044956070567280732) (lf 62129856716849) (lf 62129856716849)) (lf 837764092583575557))) (node (node (node (lf 1646761) (lf 1144034161046044762) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 7600896326860307644468) (lf 11879702673) (lf 11879702673)) (node (lf 14967038103) (lf 846764700405825550) (lf 14967038103) (lf 14967038103)) (lf 3162383)) (node (node (lf 84672462880915) (lf 1135007169977434140) (lf 84672462880915) (lf 84672462880915)) (node (lf 68723570810909) (lf 7600977394952135344186) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364353055) (lf 8560226080294565445652) (lf 69825364353055) (lf 69825364353055)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 918836583665713182) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5973286981) (lf 981902374027870294) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 8191183115727181119514) (lf 909387) (lf 909387)) (lf 3416479)) (node (node (lf 15637815465) (lf 8486340038001930223660) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945547) (lf 720658413146783756) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566517) (lf 8191201136722760400934) (lf 8389566517) (lf 8389566517)) (lf 837765192095219717)))) (node (node (node (node (lf 1204363) (lf 837769595309211702) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 9150611975841031946284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 999887087602483212) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 8117504242315940200504) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 81000833945388945089052676) (lf 1144050653720461432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103366241058964) (lf 9150566944242804670516) (lf 103366241058964) (lf 103366241058964)) (node (lf 104576584816600607743361050) (lf 8191246159524894654478) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178789)) (node (node (lf 963870386017198214) (lf 1144031961552699420) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12550856879) (lf 9150611983537613340730) (lf 12550856879) (lf 12550856879)) (node (lf 827491) (lf 8117306065240637866006) (lf 827491) (lf 827491)) (lf 3424599)) (node (node (lf 1351717) (lf 981902372551442462) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 9298194966416557129828) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1044926383753330726) (lf 7315693613) (lf 7315693613)) (lf 136348502523932))) (node (node (node (lf 188423) (lf 102263507779642) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 9371765740242601426990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586627) (lf 7969840193544191967244) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884832075870) (lf 8191327260602071187536) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 927820697673220230) (lf 136347495153692) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511308765289750265880) (lf 8486340043499488362550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389369933) (lf 792721505279934484) (lf 8389369933) (lf 8389369933)) (lf 3408175)) (node (node (lf 12416458905) (lf 1144050653250650140) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 963882477960216652) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8117450180428713984022) (lf 57731273252903) (lf 57731273252903)) (lf 3506533)) (node (node (lf 30239724199971) (lf 136347495825438) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114947084) (lf 882783598934523918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 936857584882286662) (lf 7449927759) (lf 7449927759)) (lf 8926396446))) (node (node (node (lf 1253511) (lf 1135020364721520718) (lf 1253511) (lf 1253511)) (node (lf 11745452175) (lf 1116988373153480750) (lf 11745452175) (lf 11745452175)) (node (lf 12617996333166656897094) (lf 6124994650483552600078) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3514795)) (node (node (lf 11879456909) (lf 819754091852234780) (lf 11879456909) (lf 11879456909)) (node (lf 12685107355) (lf 1026920778115612726) (lf 12685107355) (lf 12685107355)) (node (lf 6376054815) (lf 6936804515414115024916) (lf 6376054815) (lf 6376054815)) (lf 3211577)) (node (node (lf 981886983751221386) (lf 95665028186142) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 9372062994310682837068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 891800697484918810) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 7046766629) (lf 810742498443296812) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 1044938474623098940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 6936768495413189017636) (lf 62129454063665) (lf 62129454063665)) (lf 981879282806915077))) (node (node (node (lf 1812045835) (lf 1135032459349426276) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 837768494254080052) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 972865489972428814) (lf 8120901719) (lf 8120901719)) (lf 3195157)) (node (node (lf 10182836929063844724740) (lf 1035930175722176540) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107373) (lf 918836586081779770) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579599) (lf 6051225692985136201750) (lf 140202699579599) (lf 140202699579599)) (lf 3342661)) (node (node (lf 17044242358287) (lf 1116994970222805022) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047159881) (lf 1135024762163953750) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 8191201130125690634266) (lf 614443) (lf 614443)) (lf 3539325)) (node (node (lf 3959791659) (lf 9371783753541599313964) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 720660612170072076) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040023) (lf 8191327237512327004198) (lf 2040023) (lf 2040023)) (lf 1116988374025961518)))) (node (node (node (node (lf 1597587) (lf 100064484524086) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1116987273641852972) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 8191093036038052151308) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 8560289150480558047288) (lf 1007707) (lf 1007707))) (node (node (lf 774698310208405636) (lf 1144052852877934716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 9150611980239078457396) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 8560262105793049591822) (lf 121510733373595) (lf 121510733373595)) (lf 3326245)) (node (node (lf 3825410071) (lf 1144034160575987740) (lf 3825410071) (lf 3825410071)) (node (lf 1548465) (lf 9371981919621785370682) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 8191102048734865047574) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 1026940568519524382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 9372063007504822370404) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 999895885037682736) (lf 16980484325) (lf 16980484325)) (lf 139647037456412))) (node (node (node (lf 1237127) (lf 1144016568389681157) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 9297996778346138517550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564237461) (lf 8117450174931155845132) (lf 14564237461) (lf 14564237461)) (node (lf 8523849841) (lf 8560289168072744091736) (lf 8523849841) (lf 8523849841))) (node (node (lf 1187857) (lf 837764092583575580) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 8043699250522946633782) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 936836693356052500) (lf 14832853197) (lf 14832853197)) (lf 3522863)) (node (node (lf 1269787) (lf 819749693805658142) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8486484170782192386124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 8560226081394077073430) (lf 16040927463) (lf 16040927463)) (lf 3457383)) (node (node (lf 88859811084653856798556166) (lf 1144050653250650142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 103364831240252) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1044943975939375174) (lf 7449731119) (lf 7449731119)) (lf 138547391594526))) (node (node (node (lf 1253509) (lf 1135024762163740677) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9372062977818008420398) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8191029986742780477454) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 14027202705) (lf 1026919677798285340) (lf 14027202705) (lf 14027202705)) (node (lf 33539064504365) (lf 1035927977370370102) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938767) (lf 7969840197942238478356) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)) (node (node (lf 33537051025421) (lf 98963563118622) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466154191170060422) (lf 9371909873022863589454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 999887088542007322) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424627)) (node (node (lf 11342766245) (lf 7527091331768779194412) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 720657313635139596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 8191183121224739258404) (lf 958515) (lf 958515)) (lf 94565516541957))) (node (node (node (lf 10403029131) (lf 126452897808486) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 7896125296833490157620) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 7674584203072756809742) (lf 16711885015) (lf 16711885015)) (lf 3211543)) (node (node (lf 810731505810817156) (lf 1144016568389681180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 9298086856935755857978) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943790286) (lf 747685509140365334) (lf 139652943790286) (lf 139652943790286)) (lf 3293511)) (node (node (lf 1288081172555055126) (lf 981896874993221662) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15638012103) (lf 9372081014206750490710) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 8560226083593100328986) (lf 1941675) (lf 1941675)) (lf 3473791)) (node (node (lf 11611234443) (lf 9150503889449974857772) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 8117261023746805940236) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089143) (lf 8191201142220318539824) (lf 2089143) (lf 2089143)) (lf 1144009971790233646))))) (node (node (node (node (node (lf 286739) (lf 98963563118597) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 131406606491791) (lf 828750301762093068) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121032761) (lf 8191291214212866113584) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624270987) (lf 138547391594608) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 9150503893848021368884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711884953) (lf 8560081961807954444302) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 47832447049751) (lf 1144026463994478620) (lf 47832447049751) (lf 47832447049751)) (node (lf 1135011022429913260) (lf 8412697184591615311930) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376071249) (lf 891800697216483350) (lf 6376071249) (lf 6376071249)) (lf 3490125)) (node (node (lf 1335331) (lf 1135019264605519902) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 9298194960918998990938) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 990882088713158692) (lf 1941613) (lf 1941613)) (lf 102258473926661))) (node (node (node (lf 303109) (lf 918836587491065914) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 9372080991117006307372) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 8117360102938608271372) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104127525053) (lf 8191327249606954909756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 25840603766799) (lf 102258473943068) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639143) (lf 1135006070466281524) (lf 12416639143) (lf 12416639143)) (node (lf 122060489179290) (lf 8191029990041315360788) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 10268893333) (lf 126451354222620) (lf 10268893333) (lf 10268893333)) (node (lf 103366442483872) (lf 9372062984415078187066) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 8560081966206000955414) (lf 128108474179749) (lf 128108474179749)) (lf 3539291)) (node (node (lf 6641602578041397330052) (lf 1144034160575987742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 9372081023002843512934) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 999900283084193848) (lf 15906480301) (lf 15906480301)) (lf 98965106622494))) (node (node (node (lf 335889) (lf 1135019264605519877) (lf 335889) (lf 335889)) (node (lf 11142328842871013457958) (lf 927837188266770478) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14765555860) (lf 8117540246923703418892) (lf 14765555860) (lf 14765555860)) (lf 8389599345)) (node (node (lf 5435957261) (lf 1144008871808172060) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9371864823832450269238) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6493992585651732906004) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 120409073868947) (lf 94565516541982) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369609413) (lf 1026932872743518284) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 8560289131788860375062) (lf 66527500755045) (lf 66527500755045)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 783720900679024684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960662733) (lf 846777891659677752) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712428351662) (lf 990910676015480920) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 810742494416699397))) (node (node (node (lf 1646737) (lf 119855693824090) (lf 1646737) (lf 1646737)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 14564384919) (lf 747685508603494414) (lf 14564384919) (lf 14564384919)) (lf 3195149)) (node (node (lf 10134659219) (lf 837769590141796380) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 9298276005921082507318) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 8191237155624174780436) (lf 69825364418639) (lf 69825364418639)) (lf 3522875)) (node (node (lf 51131384569877) (lf 981884780365135902) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286983) (lf 1144027563506401358) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 8191147086930162090010) (lf 1007725) (lf 1007725)) (lf 3187075)) (node (node (lf 12416524453) (lf 9371765739143089799212) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 8117234002149041668108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131109) (lf 8191147093527231856678) (lf 8121131109) (lf 8121131109)) (lf 1144008872278605868)))) (node (node (node (node (lf 1335429) (lf 1144013269854748677) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 9150566939844758159404) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297806) (lf 936836692819181580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712016089) (lf 8191201146618365050936) (lf 16712016089) (lf 16712016089))) (node (node (lf 1155085) (lf 139647037456496) (lf 1155085) (lf 1155085)) (node (lf 103366442524836) (lf 9298086853637220974644) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357961290) (lf 8191201123528620867598) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408159)) (node (node (lf 819738705199775878) (lf 117655261069340) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499311) (lf 9298140900131284402234) (lf 1499311) (lf 1499311)) (node (lf 761945) (lf 999887088273571862) (lf 761945) (lf 761945)) (lf 3490127)) (node (node (lf 11476967587) (lf 1117005965339246622) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 9298276025712291807322) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 972868789715271718) (lf 7584194605) (lf 7584194605)) (lf 7516422149))) (node (node (node (lf 1351813) (lf 981886982274367546) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 7527091332868290822190) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912791167120) (lf 8117396131735627300876) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104060407996) (lf 8191291226307494019142) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 113811198713999) (lf 119852807471132) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772813337) (lf 9372080995515052818484) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 8191048004439824875540) (lf 6241869853) (lf 6241869853)) (lf 3457325)) (node (node (lf 10805780629) (lf 138546787516444) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 9371873843126332932172) (lf 13624713411) (lf 13624713411)) (node (lf 127558718357668) (lf 7969840199041750106134) (lf 127558718357668) (lf 127558718357668)) (lf 3391845)) (node (node (lf 8412526040113757855876) (lf 126451354222622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51132727140365) (lf 9372081032898448162936) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 999902482107449404) (lf 8523751535) (lf 8523751535)) (lf 117656804573214))) (node (node (node (lf 598057) (lf 981897977524863054) (lf 598057) (lf 598057)) (node (lf 11879702695) (lf 9298140893534214635566) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 7674512145478718750734) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 11879456911) (lf 1116988373152940060) (lf 11879456911) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 981884781841825846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087583) (lf 7674638249566820237332) (lf 6376087583) (lf 6376087583)) (lf 3424567)) (node (node (lf 119859250946194) (lf 837765192095219742) (lf 119859250946194) (lf 119859250946194)) (node (lf 98530627489893313900199942) (lf 1117004865827897420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 828750302701617178) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457387)) (node (node (lf 3825541159) (lf 6862999537914772619308) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 972880880249536572) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194609) (lf 1044957170078908510) (lf 7584194609) (lf 7584194609)) (lf 918828887084204037))) (node (node (node (lf 7379454317793767374980) (lf 1144034161180262490) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 7896044232040197341236) (lf 11879686313) (lf 11879686313)) (node (lf 14430036119) (lf 882793497424855054) (lf 14430036119) (lf 14430036119)) (lf 3211535)) (node (node (lf 1220629) (lf 1144014369366392860) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 8043699252721969889338) (lf 68723570745373) (lf 68723570745373)) (node (lf 122610245099727) (lf 8191327227616722354196) (lf 122610245099727) (lf 122610245099727)) (lf 3178821)) (node (node (lf 10478164998020038606860) (lf 1026922976333217822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7047028805) (lf 9298140915524447191126) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 7674692296060883664922) (lf 909355) (lf 909355)) (lf 3441021)) (node (node (lf 15637881001) (lf 837764096207568940) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 6124994649384040972300) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 8560136018197622521894) (lf 7852564533) (lf 7852564533)) (lf 837765197262700590)))) (node (node (node (node (lf 1335435) (lf 918834388467810358) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 9371972904725949218860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465229) (lf 1044923083876270092) (lf 5436465229) (lf 5436465229)) (node (lf 136904768684216) (lf 8191291218610912624696) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 81000834017446539126980612) (lf 1144050653854679160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846777897163456660) (lf 9371927873127721943092) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584825607806998102042) (lf 8117504219226196017166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195173)) (node (node (lf 963870385950048390) (lf 1035947767908483100) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114292399) (lf 9371972912422530613306) (lf 17114292399) (lf 17114292399)) (node (lf 843875) (lf 6936723451720333836310) (lf 843875) (lf 843875)) (lf 3473751)) (node (node (lf 55528894341157) (lf 117655261069342) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1117018059967430756) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 846773497706807344) (lf 8389501005) (lf 8389501005)) (lf 138546786828293))) (node (node (node (lf 319495) (lf 102263641997370) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 8412553062806469427246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 8117414146134136815628) (lf 6107586579) (lf 6107586579)) (node (lf 2089199) (lf 8191345275000580702288) (lf 2089199) (lf 2089199))) (node (node (lf 7600842263877932630150) (lf 138546786844700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289616048152) (lf 837769593765707830) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241755165) (lf 828750302298963988) (lf 6241755165) (lf 6241755165)) (lf 3440943)) (node (node (lf 14563942553) (lf 1144052852273938460) (lf 14563942553) (lf 14563942553)) (node (lf 55530505150531) (lf 9150548943038434689100) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208364209916567371846) (lf 8191246163922941165590) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3539301)) (node (node (lf 56628540137507) (lf 138546787516446) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939107644646129676) (lf 846758100450377748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 972886381901316166) (lf 7449927727) (lf 7449927727)) (lf 9060614174))) (node (node (node (lf 1384583) (lf 1144027564110495822) (lf 1384583) (lf 1384583)) (node (lf 11745419407) (lf 1135002771931398190) (lf 11745419407) (lf 11745419407)) (node (lf 12617996333166656897046) (lf 6936651389728249266190) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3547567)) (node (node (lf 14026940557) (lf 837768490630152220) (lf 14026940557) (lf 14026940557)) (node (lf 12550758555) (lf 9150611981338590085174) (lf 12550758555) (lf 12550758555)) (node (lf 8523604047) (lf 7674674278363839266836) (lf 8523604047) (lf 8523604047)) (lf 3227961)) (node (node (lf 15944730714125) (lf 1144009971319816222) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 8043744299713359953998) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 936836693758705690) (lf 136904835899561) (lf 136904835899561)) (lf 3408241)) (node (node (lf 3825606697) (lf 9150395803058917769260) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 1044943973456347206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 8191147092427720228900) (lf 7583965233) (lf 7583965233)) (lf 981879285692973100))) (node (node (node (lf 1812062219) (lf 1144039658604183652) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 9150422829054728552500) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 990879888481943566) (lf 8120901705) (lf 8120901705)) (lf 3277077)) (node (node (lf 10268876947) (lf 102262098051100) (lf 10268876947) (lf 10268876947)) (node (lf 16980091067) (lf 9150503897146556252218) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088654) (lf 6493947550754970746902) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3162439)) (node (node (lf 52228882915351) (lf 1135009369000722462) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512069) (lf 1144031961552912470) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 8560136011600552755226) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)) (node (node (lf 3959808043) (lf 7600977387255553949740) (lf 3959808043) (lf 3959808043)) (node (lf 131406606508239) (lf 6789095450437302304780) (lf 131406606508239) (lf 131406606508239)) (node (lf 2039991) (lf 8191345251910836518950) (lf 2039991) (lf 2039991)) (lf 1116988374160179246)))) (node (node (node (node (lf 1597603) (lf 100064618741814) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 1135001672419770412) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965261) (lf 8191102043237306908684) (lf 7583965261) (lf 7583965261)) (node (lf 1007675) (lf 8191237177614407335996) (lf 1007675) (lf 1007675))) (node (node (lf 918813498284261508) (lf 94560953024540) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1396146674501828646) (lf 9371972909123995729972) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 122610245001371) (lf 8191345238716696985614) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 5972893719) (lf 1035953265466703900) (lf 5972893719) (lf 5972893719)) (node (lf 1548449) (lf 1116994970223247418) (lf 1548449) (lf 1548449)) (node (lf 107598678076773038304280612) (lf 6936768487716607623190) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835)) (node (node (lf 125905692565667) (lf 1035947767908483102) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893197963) (lf 1117019159479058534) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1044931881311469616) (lf 15906676941) (lf 15906676941)) (lf 94560953024517))) (node (node (node (lf 1368199) (lf 981896874993221637) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 8043699246124900122670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832672917) (lf 8191246158425383026700) (lf 14832672917) (lf 14832672917)) (lf 1040509)) (node (node (lf 1140973581) (lf 918828887084204060) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 8412634131997808754742) (lf 16711622837) (lf 16711622837)) (node (lf 16980353243) (lf 972865490375082004) (lf 16980353243) (lf 16980353243)) (lf 3178801)) (node (node (lf 32437673631771) (lf 837764092583575582) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953940559313576148996) (lf 981896876469731404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 8117540252421261557782) (lf 15638257863) (lf 15638257863)) (lf 3506535)) (node (node (lf 88859811120682653817520134) (lf 1144052852273938462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 120957017284700) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 972891879459455056) (lf 16040911055) (lf 16040911055)) (lf 138547525812254))) (node (node (node (lf 1384581) (lf 1135024762768031830) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 9372080992216517935150) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967054551) (lf 720660612304289806) (lf 14967054551) (lf 14967054551)) (lf 3227913)) (node (node (lf 1204243) (lf 98963563118620) (lf 1204243) (lf 1204243)) (node (lf 33539064504349) (lf 9150620988537844842550) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 8117414150532183326740) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 51129237069837) (lf 1116991671687872542) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093574) (lf 981897975981359182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150634525732254580904) (lf 1044923084815794202) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506547)) (node (node (lf 11879653543) (lf 8043600165833586163756) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7674692301558441803812) (lf 811091) (lf 811091)) (lf 94566926385196))) (node (node (node (lf 11476770955) (lf 1117019159478976517) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 8043699249423435006004) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384921) (lf 7305658328797149446158) (lf 14564384921) (lf 14564384921)) (lf 3227927)) (node (node (lf 1237015) (lf 981896874993221660) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 9371873833230728282170) (lf 12685058221) (lf 12685058221)) (node (lf 139652943757518) (lf 792721505414152214) (lf 139652943757518) (lf 139652943757518)) (lf 3342663)) (node (node (lf 1288081172555055118) (lf 1026932871938015262) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14027399365) (lf 1026940569324912730) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 8560262112390119358490) (lf 1958091) (lf 1958091)) (lf 3506559)) (node (node (lf 11745452195) (lf 9371864818334892130348) (lf 11745452195) (lf 11745452195)) (node (lf 122609439694991) (lf 8191048000041778364428) (lf 122609439694991) (lf 122609439694991)) (node (lf 1892567) (lf 7674728336952530599984) (lf 1892567) (lf 1892567)) (lf 1144009971924451374))))))
set_option maxRecDepth 524288 in
private def p22657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c565658add0b822b241a6896909d20d7c31d8e129e270c340a74f118e3e1db4347817e9e1f10cc567464f8c9e0022785cae31e163c362f8863f15c93c2e570864915c53c260598085010e1612783c49b029d0cc6208840f06620d72782cbed1942055c6794f039b52144c6d54f0187da10a277fc0d107de3bf604380b4842b16540cb82149aa7010423846358b6e18d21f4c38b082e0fa2551c019073e2a8a682cd8919860a0c6d34c6f98be2f640ab8c4c98c731bc68281751aa531466318c5102ae2f6a77dcd5b1a1a05d463b4dd98022004c0a64297857e0a5a36ec5170b6e06e429c46598cb21b726e8c73b048d1b3e08387650d9e0a82689cdd91a260a746e846af8eb21aba77ccd4d196a055c6024e5383ee394a659cd4b1806055c6594ef78866137c248470d8eb21c3277acc0902ae3542164c61f03ee0b22399c2870e631ccc3ac86ca8d5b1cc43b286ac9de71ae43714e679cce1792774cee900a13bbe3ac87328cbf197c0284eed825601ba33dc7670cf519d63b486749dd3199c32e4ed581c2042a762c4c9099613345ae4b5796ae2dc42688b6096af134c26b8b569d5b04b40874aad8dae1b0a551c35d08252a763b286ce950f17bc3aec7650eba1792336c7670cd9299e39e86e28a6f115475685368ccf1da433349d7826e0364037471181b601ba32fc65f0ec21c420a8c0d100dd053e0a88015029d1d4630e8279028a398424886e70dda1c9a38ac7650e291d3e3a78ec314ed1c3e395870e8e9f3ba455585a513ae07d42ce8a9d0a2a168c5438aa50c3e161c7628aad0bf217f45518a670b5a09e43a88a95071a15dc3a787590dc639844af47519dd22aac3a88e718af63902546c0dd00dd28b630f8143096239c23a8caa50ea2191455647519daa2a542638ee9155616944eb81f50b3a2a7428a85a3150e2a9430f8587145a13cc4af8a8d082e0e2c2bb87510e561c3c7764ed59dd22aac2d18a871daa3bba778c6ed0dcd3bbe7748aab0b462a1c1c684c70b4a275c0fa859d153a1454552861f0b0e3bc455685af1ddd3bc67748aab0b462a1c1c684c70b4a275c0fa859d153a1454552861f0b0e28b4777c5770e9e1d643918493028a257a516c5b114593bb61f480a9145b0c4c5164eeb8da21cf63ac873c9dd3192c5524ea98aee3aa4371476b885a1daa773c61f05913b9621984c9091d3b8e30f8145099e124a757c5171d5d3b8608382a29dbf0d3429b4edd87260f4a76dc38300dd3b661cb84bd09493b5e76b82d88cc319840284ed78b06129236bc7610dad3b5625888e09da707a42b046db8e521b6a768c43308ad196632c86a89d9f1d3c2bb4ecd868e0f4a38ec7770e393b0e7628ec29d9708140a482d89d93019c03581849d8f03ac08b4ec58c8a2a92761c30d15593b061cf839b00413afe16283268a77145c29d4ebd87263a4a75dcebb0aed1d2e32c874b0aed3916383872b0d611c963928e451cd53aee3a8848f0cab19543924eb98eda1c7a1ccc399072a008275bc01d029908de17e85a5046d1c163ac87049d27169c7494eb58b3a14b235ec5a11d25195e32b86bc8e771adc3b2873a9d6707dc1234eb183e6097c123474d8e9a15da757c34d0a753ab639e87590e2d3aae2bb87231d531d643a74ea783ee09e41684ea5897e18a2751c3b50e3a1ddc3804e0b8bae17447054ea18e3a1ddc3b546b98eb21ae274fc2b500a21b64330c7550cc13a7601781dd031a06aa74dc10f0c02044274cc02d026201ba74bc18d03513a562cf855c9d2707ec2c24e9181d203f2747c14b029a0b5c746c49f0b093a2e074813101f93a26033806500a6070c00f835c9d0f0de41f8842e9d0b01041be806e9d07174c2eb8dc49d0308b404e4e7f81d20a2c07e4e7d813a027c2d38236813b00ac04e46978ed21a5a007c03f001d39ee0ee803f031a070a73cc24f1cf1003e0e1800f00dd39e601f81df03891bde3b386f69cef0b440c186df8dbe1db43474e758c321b7437286590caa1dac39284910926176c2b486249ce702a40bf4e6f8c3e0e340a18e6f0cb21b7438e8e71859e178c24a4e6f8d0605ba736c59d0c550b0616082c300dd39ae30d86349cd30e1c03745658aca15ac2f282c91ccf1d743b286e09ccb186c7328e550c691c0e35687031ca215d41db4a19943226ba72bc09118850d6e72584a707420d6a216c7770db9109e2138067085939462cd8e569c9b10ec1484b938b4a0c0c31546318b4618c250ccba309b639445cf8b930c7e2e84316862b0b462d2c50c86590e3a12a430d8927097e2e140a08e4c9ccb186c09f82e303ea0b3250cc62b0b4a28642d18b4b0c5a12a43418927012239940a084bf170939960b7816b05d203bc5508e63857e0a42730c14505a1397e083817c9cbb16943154e5b834a39661a3853097272e8c5c98b190c7e0bdc5d04b93972618fc5d04e558ef2393e3b686de97270b6c30d8e4f0dba196434186a906060c0450c8aa1124e07d409f8e550c52161c2ce85a317262d2c0cb8e578122086272ac4a902de02442618b4a9c9f393c09f89269ca709dc1644e518c862e8a727c2db059a0b2c0fa827714320c145504e4d871a124a725c39d094d1d363b6874c9c9309e41674e478c3a05141664e458caa1dfa721c09102dd390625f84a09c7f13441c5834d07cd156e0fb81f5139115662ac806d0ab5) (ReplayFast.packedGroup 6 0x28c432985b71c9239842c385a5158627840f98e528cf72b744b48d43066201a433d8ecf15c60c4c57285b3154616742ae84870c2d19be328866e99230c4c27f467b95ba25a46a1833100c601a451885b70be22b9431f8ae3154616742d2855d04e6185c09b8e3e8ca728c4565806315ba25a4564835f085e02e41a680a91922144c638813719250436086867b0ca53c2e57086431e152f5e5eb8f0b8bf62b92766c59f1d993bde04180b49aff09b4135806e86630cc44b48d7f1ded3c26255838d0ea53c0625e84a09def350c56e8de915c23b3c57185f115ca16cc5eb8acb1cd6123e3bc8eb9154615ec2d18ac31c822b3c21984ab091d37a63218de89d9f18fc6f4c31315c935fe76789691a862b746f48d7f15ca13ec2d9863f15c62a8c2d289e1097e18b4772c2f71ccb23a47328ab69dab398456184ab0c5623a416d8303028205bc04889e09bd313d46f44ecf9afe2b945eb84fe9d77167c1a3852a8983168c26086289aff0c4c1984761882e1d82198c9690662350e26d84d515ca17ec5654c9d81a202e240fc5a30c550cc64b483311d9e3aec5708a310c8619245728ae3103e17ec56584891c9211d42ce8e190ab2181c71e481f95c21924571864315ca2b7428b896907f213d427981151596122456784750866207c7368ad50ab2151c64e8d4302ea3c4c6bf4ebb95c2192475d8ae29d9f3c34571833115ba28c42db89690be22b9455185a30862036c06e8e3f9c7e0c9a75dc4271cc3168c2618628891f0e342474331866217ec7304eb183ae3a7a73fc1e5035d39f60f6855c9c9318ac31482db06020bdc5328ab70eb61b9432a8e489cef0e3c2474e6f861a2adc733c2e10c4a1dac3ad4e619bd20cc2724c4a91d4a130c4748acf158638760a0838d0925384632e86c504c937a65728bd78bea1c2e3218ae08c0b07dc168453783da158222ac70b0e2a1152296c0cf0171029e0538e46881715fc2054331959625a426a8f0b1c9217c45708add146216dc19885790af6161c2ce85a30b4a156456a8ac313c2151c0f9852d15962b7428b835f15920d3476f838b17ae3982296cacb0a2e394c70e84090c120d2c29b8e411e1d0cc67858e490be22b8456e83310a86151c56a852b0c5214b473d84390e7e18143038de90a6a384239fc32d06b90cc67858add146216dc4b48331159202a439f43319e16392473785f115c22b745658a310a2e25a419884f3159e10cc315881f8c3a0b6c18182f7060227844748ab714ca07cc0a08277059a17a47334331903e0cc43b48065019a15846e74e6f8be22b8456e8a310b6e207c4b485c1159202a439f86071e291cfe56e8acb069a145c76f873f0e1e0fac1c78ea5159d39863a687389ca713cc567861d08660e342558eba9c9328c44b48ae515ba3c2c56584eb0c6a1de4727877d0c3616dc28b8aa30af6161c2d185a5158627840f98747071a2b3c25f862d094a0b6c17b813d059a2ada723c64f0ca538fe17b8318954718ac17b830311d22adc73289e0945b12c473747778c3e39da3b6c1f51c8d1da601d8f088ecf004455145378a2e14da3b2c38d1459159e0158e7c8acb159c2b2435b80820d6a3b1c61f1cc11d862da8e3e8ebf0eec78046358c3618d23adc61f1ca51d6601a8ed48eab186c77b47538c3a3b923a4c5b11d611cbe0988e7e859b187c16640f1804a03c20cdc02703350676013819c8333009c0cc433d80520cf219dc02906750cfe014833e812f008c04b40938046024a04ac0230129043601a810c821700d40854109806a042207ac02501e902ae01980aa815b00cc05641bd806e06f20dfc037037d06ee01b81ba81e70094079472b8c3e39221a8c03906a10d4e01c8352869f00e41a7435580720d5229cc5170a711aae3b686aa8d0b1db434246fb8eda1cba331c7770cc500263aa80088d4b1d5435246998eaa1a62334c7550cd11bb63aa86fa8d471d84351467f8ec219fa369c6ed0da51b3637686cc8d671bb435946938dda1a4a346c6ed0d191c1e39587068d231cac348468b8e561a2a3a3c7591d9d1bd63b287628d931d9436446eb8dd61bd2394c6eb0e911bfe37586fe8de31ca43a346e98e521ba2362c7290d891a9e39486a68d371ca434d46518ed2194234fc7690de1193e3b3864e8ccb1d9c34f45e58ebe1792331c75b0bc915de3a9857680a31994028465d8cc6014232dc65d00a1194e32d80508013194c00446518ca20022373c6e70dda3c663c08e6a8e3f13940a282cb0bc6186c16685750ade39ac3bc876d0e3e125a168c61f05a10b2e30f82ca859f187c16746258c321892249c61d0925125e30e8496891f187424744918c3a124224ac61d0929147e28a851e8a43145429045238a2a148a77ec03b1df93ab601e8eac9d3700f474d423783f608da763c03d1d8d3a5e0ee8e969d1700b47454e91805a3a4278bc07d1d01070601f81c0838700fc0e141c7807e071a1aec04106b90d66020835886bf01041af41c5807e07120d4c02f035118c62608630814300ac050409f8056027a07ec02d01f902de01d80b6817700ec05d4111807a0442089c03d0225045e01e8116822b00f408a40b9807602e2059c03b016502d601d80b4814700ac051410f807a043a0d3c02f034d06be01781ae835700bc0d541ad805e06b21a4c03106913bfe01d8efe9c8f0b940a28e751c8d)) (q (ReplayFast.packedGroup 6 0x18ac2be82d883ab07543304e1d8c862e22334c6690ced2cae1c683b688f7198423d471b8e3a1a0a23dc71b08f52bee2d282fd0c55194e075811089eb09d4150433595f6105c57a416b89ea2cac0b5848b095213ec2618f2d1726387419a84930ada0e3457a890113f60b8c3294e1d97261c9c3468e1d1e523cf4300827c9e5317d43218b1e9c3b2c8c5a9893114420b8c3aa416b891613ec0b584a9098617d47948643066b2d4c70e893082d719543bf848b09f60bdc25484c30c56161c2d285f502d639ac2dd830b1e8d05ae24584fb0e4e1a34391870514422d4c498838d028202441db816b066a03bc22f84449e8f190c52a4f39832e17bc28f4f358aea0b42595c4f516550ae615c82909e230b843ad4b2b89163cd227acf59091612a479c830d1e223d7c27a8f47028a130c5954f4789522c0c2198f469ebf18847968f5e9e23122c79c861d0e4e3bc47888279028a3a9c165876305b607d41898e5d138d3c4618687270d2612a41898a391e5a3c427afc4a91656124c261838f16c93d76180862a9eb707dc3b14f59862209f27abc1f904753d560fc85849ea7065c1434f29925a38745a74b2b9e52124c27a8b2a9e7b09e479e4f51871a3b8a7a7c30b14ad3c5678a817c9e9b06e47704f4b9aea1b5e18f8d5c8d871b0c36b82b69e6317b42cc8f309e93150c36e4f479e5a12427a2c5270ab93d0e13c82e71cdd0cc62f683309e4709e47914f418c7e26e279fc127021d3ce631c8f3589f63cd479c8bac9e7b1c9c32a8ef10efe1d8c79dc56f1cd53ce62fa8f378c862ea279ac6391e5e13ea799c1b90dba3bae775829e9e630bac3124f2f8bea3cae3248f2a9e5b05140a088f69e5718fc5d54f29892612441c6843316692cae1c7838d16553c9e05485bd04913c9613c8ee087d302a42de83e89e4709d453a4f218b0608ea78fc1071da13c46788817d15f6041c27a8b029e3b39d41654f1b825a0452788c38f01523c442494f158d261c9a789c0d307ad3c3e7878aa705be2c82787c2ed05ce29d2785c43303ee1d42772c1e103893b56032806903093b3e76782ed05d2287a767caa705de2752755c2d70b0939c603184309cdf04fc1654e4985aa053a117c22f0b0937a6094810e9b7707d413b82ce8cbf07d416644218cbe10826a1c07f01392b76258849295971a2c0b745518aa23aea564c39d1c812a8e720857b1d491d5625581411c851c2e32a849084fb1d54572870b0be609f2518c32d06b1278625e867b1d760d1c1c484890266111a4b4c34908811d860f181c08eab17e413e44c18e4a1d52198c2ed0c4909f613e876114620cc4570839d0c923904571433195ba09f42f88ae50b6628c44b48d43066201ac033863f15c613045518ac30b4a278447481850146024460a4a31959e18744b48d4315ba145c5648ae10c92190c6f48ae315ca28c42fd85b715960c347308e49156e2b0c2c381f7071a3aac7844ac992d2350c56e85f115ca16cc2fa8acb0e4a36ea3b0c76115c22b244b48d4304fa0cc40338add1bd228c405c80a91e162b2c1a68475192a0dec64d47618ec22b3c56e8ac90b6a25a46a1827d0be22b9431f8e6f15c5399619d86eb00a11d8656e8ac90b6a25a46a185f5159617c4572863f15c62a8c6dd85a30e462b0c38687609c7b167431446f58ed2103213ec27d15ca1bd438543458b3e0d1429546f595ba09f457285b30c7e1bd45714dc5897e18b237acae5098e25a42fa84fb154615f42d289e11dca18b424d82d91cc918362fa84fe84fb2b7428b89690bf62b2c2f88ae10c9211d45718dc509e62b3c30e84331cc22b0c78487230e421c9c77786f50d1a3b542c3859d15aa179c2a3875d0c1a147c0ca827d14ca0c04156828e8bcb19542f24dc595c2192457184f915922b84198806b00ce2b747528e610b3a2b0c2138ad50ab2105c2a381851b892f5e04180b28acb04ac08743318aca0cc456e89691ce22f5c5708d430c92190c6f48ae315ca28c4724859d0bf62b54565854708ea38f409c84889ce325a46a1856515ba17d42f88ae50b6618fc5718e7115ba16cc5658d431b7619543bf8e3e9ce32b3c737ce71154538b60fd82d897af07bc2b0471f8d8a1972373c13101f9194e373871e8acb0cc42b28bd705862b843218ae509ea194a5ebc3310aca04e409a806315ba2b2421782c315c23c2c565835f069a11d47878e2c8acb0cc41568add17ae159457086490c862b8c57284f509e62b2c567847512d239845618f090e421c9c37a868d1daa167456a85e70a8e18322b2cbd7066217d4565856515c6184c2f884fb073a0afc25f84431d1612922b2c63f1d9e2b9451884f3057e2b3c5328433095a0c342f68ab71cde09dc170856497af2b745648bd715960d7c27c84ff069a17c457084890c9211d457184c11592109c56184171c593c3e2898db69e1b020c05d4ea18cba1b141314e53834a0a3a649cea10c4919ee25e848f868e1102198cbd7159625a46a1833100c62b7433d8c93091e2b8432486431bd22b8c5728a310b8239242bd85a308621024207835d003202ca247cd430be22b942d9863f15c6123c71fc5b31cd536ee31f8ae31a863c2455185a31585324e565806315ba2b241af842f069a38bc2898dbb026e38c233dc67b15c2190c572833117ae194e1898ae10c862b943248ae315ba2b2c4b48d430a2e) (q (ReplayFast.packedGroup 6 0x41ae3258f2a8abf07a42af506987f2327219dc1e9067514a61bf8528a03f04dc800500781f211127fac127200d3fce0f7901e9dbf0e0c7fa4ea78b6a3b7a342c12b0d091cbe30f8ea68d7f00b4397466d8182098c33686be9197234c4654f9180f63fca0eec1dd1f2128c61bb8a309d2f00bc74b50678286124a832c1e5034d418e06b80a28abf0e0c2af50619db213f282fc57b081d41762e2840c8677149c0d5400180020cea82dc0d51c6141660678bd6a0af018c217505581ae0f2476d5053826e3e1a37dc1370309022e0f686fa8113022c0448584a0a303740f68272a09f036c218500981ae4022294c3c30a520d22826c01f0351412e1fc904981a210a2388c1290e21411e2e185849ee3019c7b850458b3a18ba78ccf191cbd40f61798e629e331a4c78c43d3a07a0f4a0bfd04502fd3bde0668ef6a08b1a443bf504380320074820c14b094940fe16f82ca9c6b034c718c07d013902360fe808c9937326c71a83e31c6140f62d3809d07a93cf608d8f3c854b04ac152810ea0773b541934095875e05940398094a073156472cc59f1cb1025605f8094a06f08842c250358796027a819c32906c60cea818c37b00dd40be0978184a05b100c6c646ff8dfe0142815c30d09f53f8e06b8fe2a0470fe406880b488bb0dec09b845d204540a609b902781a60612812c283056d08fe1fa80b4846b08d42be823ea0473d1c1ae46db826e1b6a2afc5270abd408600a809ca03f04e430a82c4a03b0df41ae501b8712122280cc1a71f7a06aa80bc0d3079e027a80ac0d3013d404e2258114a023034c04e500f83de01ba648cc91017140364da8649136d402e2bd841286b30dec1ac40cb80f6032c04f5009878a027a803c0e70221401676d80e900fa3c040a64e8583d23a12246c48d02f2057c45750038f861f040375001870a12227ffc07d0acd3ff6006801300dd3fee005801100dd0cbe19783489ff317d42f9835c9fef01fc04085849feb149c1a44fb983ba3ee27f5c0251fd5025e03983ad012d3fce065809c8db700ac069806e87df0fbc1fd8584880b1a7c37c43fd88160e4c2048f670b8a3f9210dc3fd080a1612078c0e3050603c2109c2130ad6086a159c65d0db60aca7f8c3ff1df93fbe27d84ff073a12927f6c1cb03120672734c4031ded1d6623e84448e73046c070817702b61d6237dc0dd1cd1147e28f86fb0e713fae3308fe98cee03ca7f3c0cb1fcb01ec059423d805e00ac11e4fe38792027a7f0c01100a6027a7efc7470dc60b3a7eec68b0dc9247e2a4854b123d3f6e54d85471541108609384208cdb19b4055442181ce03f21f0c3e108413f6600a809e9faf005407e4fd5859e15d424a4fd389923f4621984909f9f0dfc1a44fcd8b4a18a27e5c923125a15144944fc986fe035c1e284309edf035c7b74fc78e3e09827e2c0d708513f0e03580690ab93f063938ef105953efe06e842e9f7b16842954fbb873a103a7dcc18d034d3ede09780fc9f6b14c40f4852a9f6704cc7484de1987237841068dfc9e27036c7894fb1819a2f5a7d7c583094d3eb622283cf0885234e46988cc9dbf145c76f4fab84ea198a7d4c1071a1d234e322830d11a53e9e2d0823a9f4b12fc3174fa3818a098404986670d813e863a586a89f3f1c1c39a4f9d83d206ba7cdc3010c593e661c183489f2f13cc2134f9583ea3b9a7c9c5a31eb93e460c681c09cb7169c72d4f8f872e0e841a44f8d8d2205f22abc59f07a60f6c29580d70aae15540374f8b8dba06e43a086d305453e26213843101a2104a7c3c0db03093e1614181989f0701ec065809d013e36340598f55872617147aa4f81824e3a6a7bfc14b061602ca7bec0e101e90f762ae85f30ac50f561ee857b07a93dee1e883bf0b093de610182d888230e1c218440b881610427bbc5611eeb01a42444f7381ba10c27b8c06309113dbe1e484309edb035c2174f6b8212001c0dd4f6986fa0d7a780c3971e013d9e2bc857f07b13d562d38f549ecb04dc2444f5f80da01942174f4f8c2a15821e5c3bd079616127a3c5f309113cf607080f28eb303cc7a387588cd319a40794f3781c6055c0794edb80fa027a726c29d031206fa6c6c07b019602d23b6cec11e791cfe0188eda8d0b0a9408a42a1899e1db2124c1f7049108061bb873e830307dc73986df059905ae0b584bf0301071e0488172830305ac18684a9038e3d7c27f8f65125e2dd472682db05e60bd45538a1f061209f425e8b511e6e02442cd8275020e1df43bd87790efe1abc54e86850d223b841508173030206c46c68283014a295c10d82010b8a097412d4f379e5a3d3a726c309061609f452b8f2d0efa1dec39e8a9d1e6e393455382751dc206e47a4c5f3143139367a482bf1c993d9631f81c69e930afc2f986171e9228627afc1c70bea18fc79b4f318c7e24ba0e3c16b09360c342548bad12623d7c0e382f305ea2aa45108f310ee21dbc3b986af153a1a2c18482f514420bcc55482db16ee24c4254827d020e12f45a9809102e636341858a589ec7034c0514d8d84ea07cc15082831ca1071e184830b1e5609f45bb810714b209f416c81fb040628842f982ef1432071c0dc8d171b1a3d8609481149ebf0c347978bac9eb3033405c4f478cea19f279ec5bf0b09387603e814c82d705ac1868b8d09f617d470e4f2d8b7639aa17dc2fb1e53) (ReplayFast.packedGroup 6 0x12542cd85df0ec945660488c388f03170420944df89be10cc3c0849705a21de479d5157a1d60b3a7d2c5a51f4945562d28ea48ad313ac73543b983ee0b321d9c3b90ad20eca2b8c4330ae13bce172859903ea1b943b984b3028618942ee82ce848f0b240dc8ef3048d454e0f782c483c307740e081e1051d45460f481a8a29f03e40764eafa0f606b2723c5b51d5d0ce6017802d05250cde1888ae284130ce419b8e468333178c248418b83a208240c58198a29b04fc167514b85e60b628a4c6b91d652d8626c8b60a28f07d4395514581aa3b6a872c4cf1ab9430e38286888a771a6436c445b8a76116a4d8c54513613e5e1898a549737041c3bb4b1d81ba10aa58dd0c30e45130626f84c0963315242a28b9a961317042044b0188122bce1bd835c91eb23d458d864b163127b61ce84f3094125c6764904e91eb25c458484bf11ea39847528af30af6169425b84a509422c644f6908d083e19140488b1d1f2e310255ac3f70b0925c64b88b1d0c8a2c624b8cab515e612ac4b84ab59cc22c6c256863f163a25c61888ab511ea25c4267814121ca1c9c349817d020e2c02872c49108662c02807c387201d2c062fd8b009ed70dfc7c441ff83fe4302386c39721c9054e00b801b02a51a8e27d840887d71c341f5467f8cfe1a8c7b54225844a3ee28a1c5f502294506114905aa27f04bc748513d8142028c8468a511ec6005403180fd213544ee6038165196d1c0e048859b0e0544e6050908d040a0b6289bc015226b018c07e51338c3a3c2421985e48e670ba43994e778866137473b5131828612dc89891330e1144c61c68143096e44c4249872722671a340b75131828612dc285816f22521a0c2b5842d0e5544be25b814302dd2cae2588b2aa25b0e343a343438b3e0d0a79cc5951e713d3e1c48f4ea25701942b15129871a12ac1da47338b2a3ce40cb8732a24f0b7c17189da853f09e414f82c8a24b07dc75482c8a247174c5e24e73827e136439786df1ce544860f28326a1b715242a38a9a9fbb167486d4a038122280a737c13f1cde3f7472146598cb23942214c063085139be13c8e6ea23f195c12542c984f20b2288eca0d060a2a4a88dc57b0c5d40fe1968348892f393c75c84969e6b050c81f44979e6a125a866c597219944661a48446a1fb179c13c82b1032e3e5416e90fd0dc1445e09f89a0a22b13946ba5113a226275416f88c0a2270b7417188de8f033bc43c086e50caa10cc26f8e6b0ada125a24ac143096212522dcc5b9151544460fc825a95972b2c372510f80ca018c162510d8e7a1b727d3c1fb1f4d442e0938112a2130ba40f9825f042d13d615884f4a12707dc171809104be3b9c32c9092a20f07dc3b5475b885a1d6a882c27905a1440e2798e4aa2030a2c193476b9dce1dac31250ff8afe096a87ec6c9050d43ee0318272a0df04d40c2471785c641ba14fc1b90dc22a7414f453b8a761c5a87cc54914cf1cbc53386dc9e57180c3238f2a8bc30b8c0fa858f0bc143de2c4825f1e7243d63568214a1e701f480a50f184ee0a22877c3011cd943b60cb8f390e631cc414450eb9fba05c2396c089029515ce216872c8ae3051430f8f5b0ae61b842b88496a1d3160411d5085a1064214250507d8a2e41f2873c0cd01693a7674e825a860b1694182862aa1cb13c425350e3805e00b414a4181827e0602870c39307ad437e0b18bf4a1bb167429850db806200bc29850d9819a1da286bc3a3014143561cb83d88bc3178416750d3828a04fc48e50d18b3e0f5a867c157182543361c58746a19705d464f50c983761a9434050c783721d2229cc5ad0a9214e2862c17105121b243434fd980c63f62861c73d1d4d0d0e00f8343212143062e2839d0b093f5638e842d1fa942fe03580690ac51d7634586b08ae315c43ae50bd8286269a85dc2470e7614e22b9c61f0e421c9c3ae8ef10ae60b4285ccdcf18f605ec68850b7827e051448d50b5803200740a550b387260f620aac01d02a917862f08746842f02442cd8216a16336746a6817719fd31d6685817b18e942be6368d0302f636ba152c0eb054942b60b181651b5942ae63b8d0d02f6372a854cda71a0205ec63550a79942330c0bd8c4ca14b30545ec817b17d9428e0ac8d4e85f307ec17c82d89f5f3ebc16c50a18a962e9284fc0a9190512561c6849495a73fdc04f4a5181aa028a18acad3062a294284dd09b1b353ade00c8eb6a13b35340ae8c04a13732d40ad8d4ca133035c71846f58b02160c37a5097825a044284acfb50ac214aa849c58f042d42462988fb5034d14ee39e853a8ecb0e342bb87471de21c8c3b2508f8caa124a846c07d0141422e0fb8279211306e414f8247210f1ae436846858d0a04540938290a10b0e8c010508387421282840ce4f05a141fe83d8f789ba306e46e89076a0fb07dc2db8fdf8c3e3f7a3a5c5930a2a065c0f982e90e961aa4728417f8b7613b4054817f1cd541ee00b801b02993e8612f81f31f42085a83cc09105d2306228fc5890a8a147c83b4eeb83723bac83bc5450db941d613b82df1cdd3e5613b82dd1f2941ce1bf84309c8712dc7214f1989d63c62838c4eb1cbd3e060738f809eef0e247bb506f84f23e52388c03d0e2103c609080f0812f030c04b50438742410a836c12f1f0d3e160e98f849e9f07bc7a7416b898e05aa1f4c4d907d1)))) (q (q (ReplayFast.packedGroup 6 0x18743b24287a1ea19141438b930fbd177e17181970cb23e52143cfdd0bbe0a1c43845df9cc22112143c7910b2a145486987d103e616ec30d828710ce0e343a387230bbe202433a8834850f398486981f30b76186c0cb874b05d239441c686a90eb60a1a3e8c00f0fe11f2e13c9092875f0ebc6ff47c9850a0a0c61647c185ea08d233ac02d005e0bcc14a466390b217fc43d41f9908a00bc018859f0a61003e3e0863f21ae1f0400781f9052e191440441f9a1ea1f02007c7c1001e434c87a400f83f21f0487a803121ae00b43ac90f7061e00ac0178e610f9214542f78197001e206440b881b20f244cc17b82771025003e3e0803121ae00b43ac800f0cc610cc32288668cc7191442c4287805600bc420882f05ee41e2007c2750f8200c486b802d0eb21f240cb85ef0a2a398487b82e900ba003418781130c66186c02d802f00be018454386630dc21c843638717050e17cc156800f1a260bdc413867510551f263e0864521d907e60fc803121ae00b43ac830f0fc61f2c3e98fdd1cc2434c14b87db0fa21f5c3e485150bde09d489941f98f8207e487a4ef59dea32e287bc7c10c8a1e4287ac63f0c8a221a14bc02d005e0a5a876cfdd10e121d643a854b110d043601a810ca1af1f0486b8b88945b02440fa8a2ca1af190c3e0c3130f82225644a864d1119434e016803121a50a5e1808296950f14545434823832e41e23e0c031005a1d6418987c109f6017402d818521ad1f06189800d00ba00c4016875902221f04431805b0056111c3cd818521ae126c78281071045375e1078dd6a1af0c4c018802d0eb2218c3e0800d00ba04448428823861e208a864c05d005a00c403090c8a1a712fc22350cf997e30440ab8d58a19317ec2448444a17b05e40ba8d0e98a731e40bb8c529b07360c1428da0a10b13547d4506f828a3f067e08490a0bf33048678d5a909f169c11c44ed904220341588890847b3ce416e90f483f30c0c0fc85a50479138e27184e509da213a271c7ad09c61ec281fc377207d3fb612182609faf01940348fd701391a6e32288f6809308746a140478312012402386a70d361bc40df8fed0562153a26fc27909bd04268648108a0b3094405950318bde43b27fdc5d31ff5402e0f78e989ff7181c0bf4fa58616053a7d1c1cd041e090c7d14f97825e409a329c1290ca51a960999000856b12bc25684ab120906ee08e829d03760ad435286d89e7f0f2483148ff923612d447f4b43896e12e45a14f2f81a641ba78ec25120b13a1603a80c50125098e06485d704c506ee0e7829d037539062a3854502fd38de86990bd117138ce0a284cf095a3c726ddc1e30385327e60f8aaf14f60b9c4724c1f983e0bb416f8b28983f24dc17088fc97b7090418c4baf975e2ca417788fc975f0b9417189368ae73ce42b98f9497573fec04e4ba9870a10ba5cfc1f321ed2e6e6e385131b812dce5cb8b6396c63cac5b94b978c862e26322817e96e719345d64b63a0d62eba0a8c38502a11aae35586b4969f15e482f4b1f829e052c00b908495c315e48054acb9c6e327c1f18e328f030e743c04ac98b820e4c2094a5586f60e1420446759e122c2c3228b1081eb00bc742400782420adc36a86750d2e03d4003819c936b134c2668b6c932f26d44cb8a55175a26e426384d915922d9a52ac4c714aa0e7472084db136d295626d84d71319265e4da863f14a9139e4cb84eb09ce26324cbc99709da2d6252ac9b91e5e13545bb466f81222d4a056c66f01592876321817e936b0c344b984d50bf62c0a496c29d037d1ade0738f3e85fb010481842c98592268c26d8b908593133426789bc82ff05fc1648b8905fa3c045a7417f8d6e2c7c18689b517561adc58f816b125a04f41648b8906160c2452a8ae10b763c640bf8b7309de2d8a496c2c917121adc58f8ed705ee2e5a17ec6b7163e0b245c48acb05fa0c3418583091756295457089b50b7605ac735877f0d222e6c1ce84ef16e641c409e84a485fb0bf450e8ba9173e02444964ba985fa0e941648b89211a435c2534b9f95960bf450e86b7163e0b245c48c15064a0c7c186830b18523ebc61c8a551f6241ac1058bdb175230741218e6d1d2e307a5cdc2fd143a24b404884b7074a2d8c213841718823d8c6e042fd8d6e2c7c5cd82fd05923e945c44b9b8d6e2c7c5cbcba9061a41aa565c9b509b613545d585fb16e52a9617180911596197a35bc2c917121adc5d484bf1d4a398471e862d0af616945a78b9705b60c042528a1d125a2a9409e81f5032e19646dd46b78d6e41aa392cee1210e092a386c27917351b7e36f817c8d6f3e5c2fd86b70dc22a744da8b730bfa17e45708b9f03723c9235bc6b70bf22e7a35bc6b706222b8235bc5b7136a07dc1648b8903721cbc09e910316c602a412586b70d762a743878f2507d22dcc3868b4e859324b439282c9061a2c7c0a1915f136a1b94267915c85931c945d4830d163e24b417381430e4a12bc188831315c226d452a82c9099e39d2392c92d0e4a2c7c0a18bab099a41ac5d4915b0e4e3bc48af4dbb85b60c0c1808a1d1b762a928afc92d0286197c50e8305154a3cd613b8f348cbf0b8c32f4725975641ac5d484cd125a0c2c4da8a55028216ec392915aa2bb19548adc92d095e124c1c6915a95bb0e3456e42478b6e091a8adce61169d177e0fa82e30c3a) (q (ReplayFast.packedGroup 6 0x8c01285da8d07165c34186250c9617b440346838ee21dbc38286c9076620cc40385b58bda1cc2290c8470c96210a1dbc2db0046009c0128b9306020bdc73083b70c5238f42c386830b6a14843a9c1f50e07086435881738d1605ca290c8251066148441843b785b600a401184bf076e20b441287870f9a0e342cd8b2b0e021c743a985f510510ede0118029004a0edc381880510061f1c0a1859b02e2430c59543b78046009c014878b0f121e0c1c6859b03ea086472283b68e0709dc0118027004a1c0c3ff87d48e07008c0138029004a1f64343870302e2050c41f47d983ea09dc01380250d920a2422a883f1ca21ac438383b30fb120360fa82188a4314847cf83b3804600a41d9480983423e3a3ffc14308aa43123ecc0230052210c3c788650b362caa290c5890a411f5e06a82728f1b0d342748c948e63009c01282e121e11a0e01380250f8e1f643e685ef04ee1cc429145b5804a1e3c3c387850f1a151413b87d68a43009c01485450a41137626e85b50be221fa2edc7090d1a05ca2dac64d10f10ece20f83b28a47009c01485ef0a45137643c8645110511562ee85db004600940a181711faa1a0a1f3c023005200941a38e59187a3394116828d2122005c00d91351d010ee60118025027e43ac1dc438f818a07347748e8482a30d342da84dd071e10cc22a83e68017002c0a842fd80160bf23fec00b163d1c4600587108117002c04545578016155a3b6c00b0ed91fe60058d7e8feb002c4eb47f180163b021ccc00b07310086005802080df002c03743af8b7613021d4c3a9075e38141d68e00875f0ec41d743a9984e30941d48c228fd30eb45f847e78b663c623f1c20f1c211f7e8a886168fb7002c1c28a8c8f8316c43e041f9826e07e22efc1f50bbd15c613b85708377073c0dd47338bde1cca3ebc5952061016e01c805a847b07d411e47d3895e2d0a3e8c4e11e3d08fe068823e8f87033c82c478189e61e02098c1310266185a2f0c61f0bc11f062c78fa08113022474746f58afa1bd23dec5ad1ba11ed61718e6e8f23002c1c481ed13ad089614682248ecb089c82d463594e60ba4479462f85de0bac47242378076010411b840b098e138c3b2879109f60e74206905d0b7e1dac3da87f3143218d43bc8e4f0c7e222431782db0f260ee417b8836877304fc1dc47b58c8a1d923c8c2370eca00ec02084e30bea18fc321862911251dae32287b68ecb223c331803b008208dc27186288cc7192c44e44e38af215ec20642378eca1f0c42b8237109a105c271889d111e18a4316831d007e00ec2bc857d0b4a096c3f487ff04be427a271c7650c96223a11bc76b0eca215c3e184d909c60e5c2528237113a1e443068662846f014c00980110b4618c411b90d48f2312e43ce476b8eca225c326888e8ecb18fc32284e31112004c00886290c5a15ec17b90408e3f073438f8fec8e930eb46d94237a2823c5c0a5823701391d1e2288c9a8d9f34dc1f18d3a8a1b14346e144e380aa014c0c284fd0e8e138c3a486cf0f591d2601d803d0d5642aa3a3c86f10ae132c367c6630d5714446e14663808200ec56544ed880e0ffc2c2446188c23c6a236c12b055211b408a433981a210ba160c07b20290a5e00582c0850f135c26589a683fb002c807405b86d2016a0fccec90911075601180c70cb905560f9825f0e921aac10b40f180ce01942b040b7896a12dc49b406184ea0ac43a3405f8032055202ec5a703fa026411c405b804e0752017c545005b17cc47a402b8b4a08d411d818f0355003e005803d1dd900360ab80f08017002c19c831b21c5002e01682870016016c007800d016e0a5c02e802f00be018418881f9058a198c0158855109222443de84ed0152396443a8563191500ae325802a8cc707e4015800f052e198c3fc45718bda15c20fcc5f1050d00c61708f11048e1b8c2e9910c80570a5c44381f910e216443b285ed001a003c3f8802d108a0a1c02d802b0062018421783d509520c3473388348ae30b8488341f983f200b6016800d10a20a5c3258854805b00b400785710fe1198e32387f48ae30a5c007864b0ff100b602d8061001a0e94215800b001e02dc3b2802d005e15c43318c7d189e0a141418c8d06363222331c0a90cc60a5c32587bc8ae310642b8866381521ed22b8c2970832221c2cb87650bda18642de800b00b6003c00680b7006215c441a827705c207dc788876b0dc60ea45da90cc8ae30c34143c297050e15c22f4c58307ad0036143800d052e15c644d864b111900360068663052e192c2f88890801b198c3c8800d0d9e097414b800f0ff2097c3f1802b005e1f02006c7650bd20a5c007800d00161b3c3fc883b0f7a09dc0a585fb2206217c43584e10ae11b3e32386638be205fc14b8887001e1fc43b287b50622207413a82b1061a20d41708f11053e1b8436786628f231d9400787910fa21fc4188830d103a20d417082470bf221ea3e8c64b0f211e6e325864902fd1e463c88297062217c42764791852e221c00787f90b620c4418688211076422c2fc88808ecb202414b864b10191d6e0c28326848f07dc12347478bde3d4a14bc2970be2432414bc287112a0a1c3a3829710211d1e14390d310da39844258031005a1d644318f090e461abc7ee8877001e1ff45c9879b0fce07cc0cb82e91ca119d60dc8e468cb3) (ReplayFast.packedGroup 6 0x133c5b844d389a6269c264899a89a7134c266899482031a0c3bc81011726393c7ca867f117d0406341877d0d1209d435481010bee2ac2080ceef05ee0c247368ac3157e17cc0808ac08d532e4c4f4830913b91a265c986a90d1227ea354c6830be61aa42f886ad0c8a2be2356c5f70bea1a0c3bd8a9d0efa3bbc03082f7061616bc316862b1cda15f416c813d0d5a04043588abe8d5b12a459984c1097e2cf2354c77b153a2bd45a58309158617d41858b3513063d3452146838be61ab435482770d5a1a0c2f88b4c8d071a0c7ca86e1153a1ab43648b53062617ec5218983166a0c447a68ac28d931a0c35685f10d9a0b745a486c90bea2cea366c5450ae51b262ce8e3d0952241c7528b45028613242198fc08d632cc44bf8f4d14811ab631986b10c8a2cfc26686ac8d6319143198aa3098e1ab671f8f488d5301842f88af88d1327a4343c64500c11a0e5c989fb0c8a17c44ff467fa0ea2502338c4d5020e1b7a2c6c68b0b19197e26c84d516b9135e26b899309a2266a26bc4db09ae134c4c446599d8a2d5a312c4d7099a136c4c5438f9bba33647098e17186235b46f58dfb00720d941068157071d17762ee8121063e330a2eec31f1b4d1636048912e862b07d42cd865885f7095477f8584854b3ce43568e508413191426687791d7227ec1c684ab092619144608141128d06a60d48a170c8a284a0d4c1a90be228520d4c64d14250416249865507cd04062a28f3880c30c2403081010b1a0c3417b8ae50c9a2ba4316907f0c490186080830d00c20c24534410185ee0c340308101020a207c5444105861a0404030858d05ee39b45c989db1552107c54b84ab153e164c1c68963099e23940a080911d46124a080c58d1f363e4c18282fb05ee39b4186907f2272189432f81050352082418a810116a619345aa410185320c2c83f81e109520a940488100862b24d43268930854b28842ee8a1084130c545ce41a9937219344de410583520af48904101851e0a54152832101f210fc0a6807101062f646018c0517da302c6008033018206240e58105020200a4104465f9daa0c8c0d4828e8c4b0bdc7368b93057e398c21d87df051d018617b8e6d00c116567128ceb050a378a2b5c84d083e223a030c5951726163418680611422065c17b881f168a09ec83f891d035a15aa030c59505ee0c2440f8b93061a187403089e715ca2b1c1c6830b146a16c43a588ee80c3165417b862d0952207c5c9830d00c228844ff85dd871a231c18589cb129a050426784930e461c9c39e869320ee05f450d81070bfe2822030c06105ee16542f78515103e2e4c13d858d061a065c185907f035a177431288d30a3e17cc495462585d21894522825f1baa0c946c2462585d218741c69079012242343e085b512ad1776498856b16a5165617b881f061a2d245cc8b93142e16345c1862b0b0e249420f809122521c2435991090616294a030cafb0b1a0c342ee859517062e4448e82e900c22e322cac30d0b2a2e7418683148b2b165430e85dd061a0bdc28a881f0c4a2d5449a817f071a0ba404887c106162972312c2b10bde145413a864d16a624c4899873316ee151c2ff8ba28b2b0c342ca830915b516562ee85db09520c3417b859506122ba440f8ac711de0e3457280910a96107c79c8f9f076917761868a25061a193451043158c9a2e62030c54b1e721cdc3668061173e0c522edc2f70c5916d60a082e91ac11666510864d1449163617b8dc48ad70ba41d282071b0a3d8c83c454180d639c2291c1e903de0a4a290c36d067d13763248b7a84d302bc134911083cf07ac0f38234839b3fdc81a4109895e419a055c57b0afe0efc7fb9014800b0f9c266870a8007073433f86710156000c002810885a309e40a182d0859b050c16644558286197a166c77f0dca0b321f3c6430c8a05fc2f984cd0efe191471f863314310ee617b830114e90ede18088de859b3cec16643b38c962e4c5be423d84be08f21cac409070e3e221a1c5411cf50cc630e912c84330e5419941c781fa006c0d341738b3e16147498205068600820b8c4dd076e05c40b988850c8a0c3444c41738c9618fc186888a82e313741db82db004600940e382190b4e0bfc1dc81710f0e20041d9833102e61dca1d9c58b106505c626e83b7038e08642d382ff07720b6c0b887850bda16d4364876f0c4a162c3c7417189ba0edc0e382190b4e0bfc1dc82db02e204f40a1813f07660f9c2da86c70d9210b43b783310ad63b9a1f3ced910090ece13b87a482e3008c01281710d0e1a3436487750b6a0f9c1d985dd0c4a162c40343e783ee1fac31f8313101d0ee616d8023004e00943cb8839101609dc1dc817107661a24343856b1dde1b24291828910e6115443484bd07cd0ee609f87ba8767008c012915684330edc16d82190f2e20e43f081f5110a008c01380250b1e1c0a10cc3b3043207d40f987ed062618fc41e42198b32008c01382190d521abc21687710c4a1774773858c838f13741db82db0046009c012852105fe071c42387cf0f1220942cc875287671e0c3e6863f0fca0c4c3e283b90f3d071e1d981c70c961f720e3c58d0b2e008c01381c7101916363258832838f1ac434580250c96071c3c743b38046009c41c88850fc207d42c683b31c8a0862290c4dd076e0b6c29086830f2e176c1d988848bb7))) (q (ReplayFast.packedGroup 6 0x3f0c07e83830aba078c03284310ede180c3078443095205c4108903f1cfa17741c7831f039217c41978d051cc200b410482b70e060e5436a861b0b56171434b8e6b0e621de40038215071a14542c98d9d03161d32109c2130bea16747528762842738f421c80051cc217d421f859d1d4a14745c983010422084c10bc5f109f5084e301831b000f084c20880db1b4e330c0038d88842708541098e190a26385a10acde30a263792109c00719d6144c677400783a60a0c00342118a4e3e72104c42705b600b4381820914d60cd472b89ce84130824108864514c9084613c8e6b0ef2393c38b82cb0286274a104c5af0b7100b601683b6820304046248be902b62ffa080c1011b020594657410182ae057c678402f820200bc54241bb896e04fc5524197872616fc20641098e461c9c38286af1de20ed410b85cd0bc1041601f81e300dd001631684bf000900be3228a88805b19144724005805a39b4002802f0be22e0a017ce6d005a1c2c002c109020a065c0168211000a18ac2be81bb05d2177c16c8b0b042600bc2ba82a483770424082802d123206ec34388f083771b342f98916821300b45c98a0d0be21914508402d805a01842668b93005a01841858109037616bc2dd89c6837739ac40f8b93041104260848515000a18ac0168b93037639b47bc81ad0616018410881050b0e065c10a82cd0b6a234c2dd81f306621df473542cd805a0844084830b00c20414166864512a90b361c6861d0b761d2c36f4215805a13340304109805a001403081bb0c5a39b45c986870d9224844d5814102d64452016c211000a06ec7368109042a00b41668b1716260c4c51b896f071a18744798635012205045dd87c0859b00b410a81090422041473682dd1f2a1b942c685f1124900b610a81090c3a0414108802d04ee3e542ef86e10be217d45438433122900b6082821502120b340cb85ef11fa23dc18983111196239c28f802c859b08441c68109020a065c10a82e9042619fc1898a3912e607cc3aa875d1ca108560848215020a084431585871cda0b3458988f301220f9c20f870722510b361c6869b05d2084c1f3868b0eaa25ca109c09105d2065c31585870c5a12a40178f390e6a1cdc38386b3076a175c1094215820a084431585871cda0b740fa8f950dc61b9435782cd0a2a177c2b98215066217cc2e485b3124d0b362c686451241042631684a9020a08441c68109085a13341668b930c8a2302166c14305be423c166442d82122e4c32289ee82132e4c08485f113e904260828b9304220e3431684a90be2231c79a86e50caa3b8c4a64105842206ec31585871cda2e4c08281a913a6275428a838d085a273c084845513b504261c6810888ab187418983111382273449d81f70b6209e47548f5a821306ec5c988bb07ce133432a8108885b06ec5c981050d0e2752082c1bb020a2a4c40f8b9311b610b43228a9706260c44398442d837604143438a92820b08441c6861d037618ac2c3862d095239b45c981050982191421688dd11ca235c28a8313062207d446488d5114616c47548708885b107c1c68091076a1c0438e842d1e12115453d85fb14dd130653a88df222628b2082c211071a06ec31684a900c2191446f895d099e05040824211800a06ec40f8211098204043568a850b2a1a1c535459591b2050c1718d710a2635444b88d6e898306ec40f84c0842306ec40f82110983040453f4211842213040dd881f0202191454244c18376207c030810114d605144ac4211842206ec40f81010be22a22108c1bb0c5a12a440f810108fa2a142608a7c800b19642ca8211027a06ec31684a9103e1d4c26683e7000a19542198493071a11f453e46598b2a06ec54986450ea513062d784c08b2b1d4c31982110b2a11f42694595972618b473681bb1d5e1dcc40f8101042210ec846862b0af615e475b84851ff23e2420485950cb2107c20b86a314011dce3a98633042211f427d46a385d24562108c62d103e04f42548211098e1a8c3b98101071a124c32a83e70ea51dce3518211098e18b40dd813d0952207c3a983e7000a19542198493071a17d453e475380c2053a351c2110c5a3c1c34386a28e6707d488246ad8376207c5c9810113a11a8e0b589a084231ab431585791cda06ec3518e8b103e15ec39987530422104a3b8c16319851dbe2fa87638be2134a3adc5f509a51d4e0688fa517ad1cce315857b0af239b440f8409042340fc222420b9bc21ccc105821118511cce6eb8c1c8e6329c44e98a7f14c628ac3e58a928d5b1a8c19185f10c5a1ab440f84271b86144c6e446a39cda185c2f98fc303763a44351838308891a8e73686170be63f0c2ae8e7d00ca1d6a0ddc2bf0c5a0a4421d86170be639b414781e90aba3b240dd4659883e105c48441bb857e18b431582910876185c2f98e6d051e07a42ae8387172645442fa801f203a061c2fb80f922163a5c2f884bf0af615e430183270d62090435184f70cb2343c6c981bb1b4d1c2e3228b7e8e1309e40fa8762862b145418a47039512239453d8a9713b629a4893809122611b7e32288b28d9306a454d82e912411ac6033806d04e51ab625f85f50cb10cd619a841f08362bb2354c93f13d6050445e46898d12175c2e98d7c8d1335942e88d688d07174c703431585c60c5233fc0611645134e26984db09aa) (q (ReplayFast.packedGroup 6 0x38aa381c5d30fbd1986330870290f342ac8528165214d21de2e885d71c16349c0bd8c868fb31f342eb8ef88f9b355c3ec8cbc84ff09fc3e64875831e1612425c84b1a4121ce32587be90e3192c471486f871215840f4903890db059c0ad8d5090d7169c1118584902f3984385427f902e332c13f8cc690d31a9421e83d48063228c45388a5116e228401888b090cf055c0ad8159186d21962d3823a904f15fc2bc80db01a6209a417ce05105e030464b4827904e3c4a431c2bf051d215e0e78dee8e0f215c383485f98f6357c0ba8d1090b332046b181751a3d215e2e981751a792156189827290a334b464681751add213684d85d7103b20746e04807900e36b2417c82f1c091c262eb87088e0b0ad441c46479322191c4c746358e0a174c31a484b8ba634f230dc64d0c35211e2f886c3108e212636485f91eed211e2f881f8908b0c4c3c346c3870a150424445ef8d86174c2f74419916a191c45b41519156106445788ad02a222c241dc64b0c9a24ca41cc83b107120d641a84ac908708a452848418bae370241dc5d7107520fe1c28430907b320c2e98c989077174470448399c0a174c71c48358bae20d2256c8391a9912ae2558987095a25f241ccc6902ea33fa3bec5d70ef9207640e8cbc906f192c46848359a1231cc0ba8d56906710cc83746c99d061b2215ac7d3056920162e0877f0ed202cc2bd801914aa2bcc402483187263b32417cd391c2a37c464b8003823a000a2f4c57d0bd120b60b0816917e920ae77e84a6905335dc671815718751066455841911511df66ab8c0f02ae1df2413c4391ecd12461cc84910f890ad615a88fe904b126c262482182b2356a40ec15b1aad206e6888dcf02ee357a40cc0e72215205e3e682850502374a001c29d00051a6e01a869a822704b408947858f0a3702409c1390589204665e8163181d163677a858d21be32a2407c06d1ee920362d09094901708042234807982605746ad48058b823e2458447d59b361f5465a421d843a08ac2c248038022052a400c5fd1e351ffe6d88cc502ce37323f6c57b1e411fae2bc90e88fcb1f943f58bdd02d233023f5c167215a304a3f2cc09215a32e23f0cdb1198a058c60b47df998a305c0ab8d5e8fbb247c7e5422f86f60d7a10fc21f045d1f660ab8c0e891b15d43668c171b9a31ec6e7848d1abd1f560b28c048fa3059460b45c38b86096a3e7c7f108191f366ea8df905063332383cd650e0e320a118c231206d1f1e86d854b15311f1619980208ea71d4c6588cb704fe32e23d2c7c50f4a336c1418dde8f8b1e94140827f19911eee58c90a117291e966ed8cd7050a38323cfc039006e00cc63f479787123b4a3c7c0250052008c5f2469b80721a6a3c5c025004e008c5ef47898a8a152c56f477f88160dec3bf46cd8d9a26b42a489a88d9b152c4d844b58d9a31ca255c4ab096a26923c3c6b1003a12223c2cd9b0baa37323b9c0350ee51e0e2b0855903d243723bfc5c10737103c205839b06b91dd63ba8cbc8d5b0324356477d997a10ec6e04775996a17546624773806e00cc62a475d807e077c03747539b060a041418d848e9b00cc62d474b8c96193452d47178e2e32a239bc5fb0b911c2e325870a8e6b048408d8d008e4b0dac19f4717994205d4626470b8c9a26ea384c5d11a4d1c1e0ba8d208e0b30ac2e88c248e0731a405f8c048dbf107c20d897a8d9b34240bd8dc28d9336642e88d9e8d87334c2e88cce8d6731a467f817b1b391abe3228a248d47148c35145258a4a16a2130c6c304c11ab60608c728d4717e42b0469b80663162330c0c1018a2f62089c0eb0225000601482b70daa1b6434f80010cc1196621890730cb11a1e06b84308cff3dbc7e48659870a111231ac5d71889186e3cd8ae68bdf175c67645e1805239922efc4cf16c11776608815d1ab11736288850b189117263228b628b7b074c81245b9878e15022dac4750fa116560bf841f08362cb22c9cc6d1aa205d4681458d82b205745ee40038486000a104c2091ab915d62ba90bd18a515d662f8cf302f635722b4c6431261147e2558f5089bf23ec260c8f70c9a001447c44918682008222ac5f911e90cbe0dc84e9069a0cba216c64b11ed0fae32688ce87cf0e641eb43b791da18fc47743b5828a137a1cac13501b607f21c7c43309c2124219ac4bf13d90cbe05485bd1dc21c94368857507d5002e01d800a859b094429642cb86fe3dca0c7c18f034d0a960918125196d085600a80b28427149c8268ede83470f1406b837f025e40248318fe100de00640d18fce842309f4158817e803b01a487d4007a0ea39542b440059cc2001418082f7003a12fc0168e3d208608441098617000e1102109c487090a3a4488c42119d16184c221401d8be20072104c50b1aad007600285f509f6134c00e85f7063e082478d8d0e8413001418f831b003a17d426984fb0602185c00384450842343a00ec5f509a617dc730801d09f6001417b814f17261b5c0f182090c8a38dc588814111f9082613e8107140a2c0c0dd890e83c705c432286df1342062e0a1897282e338dc4bc405f882e2802017c06d086100b625f8ea50af61292003c611000a39841098f9905ee001c25f9042800f39842f885f5003a13ec003401d800a0c040174007800a2e4c73082131f32006405082f700be007418085f70be6) (ReplayFast.packedGroup 6 0x141443f450d8a1a3722280c5010a0636fa43fc50f1b9121ee2878daa90f309f43cd8b2114ae26dc7398b648ad315a40bf40998132124225cc4b9095e2e2a43bccc3182a055c6ae486f895e12dc59f486d988633ac0ab8d7a90d721ac3248643126d21ae499863f126921a66a290cb1b01212e6cd80c5182521261c2904a907b0ac414f44cd89b6133240bc03b0082102a406cf311261133626689a0882f260c20b898c900b223c31f888886af0c741ab477f8c9619145b5477d8a1637022d6c24d04a6161223fc5af0b5a26ca1abc31f100a0d5c23f838908fa10ec21c8e49097e1df42b08559101a0b5429183068efb11f42fc85c886af11fc1c488050efa11f421c884b0196117c23385ff0aea1e0c385419786ae065a3bec805095211fc1c4847d08761dfc3be8439107617fc3c1477d8efa3be23bfc47d08fe20144248389086217fc078473786520d8c1a946419a0e05d46aa447f907a11fc7c3880508fa20f41c28f6f109620fc06885fb0bfe21a439b84bf0c820bdc0a78467095a174c3bf4641900a12fc21d86cd0c820bdc0a78ef9102e357a434c439070a14ac2bc857b08be118c7c4484b900a11f4424c4c30e6d211e3228934908b055c344483d863e1b223bfc81b0efe217a40bc5d3182e055c66247098e12212a402c47d100a205c71e8736900b0c7c364845f100a11f439b480588c620123bfc3f90efd20860758e1c900b39842138805107d205e2ff8558900b18a40688ae08c4b22d432188b8850f0a1c31289928b7b04842de465f89b6197a355c5050d55072e0e58e4c9007046c7be421383d2084a38fc0370e3d2006322864b15d5177e31285de8fff17dc8a147679fee1d9a3fec64511711eee0f481928f0f19143258a5e8eff03445d445359a6e351c29a8d1c8c8322e432088b48ecf21ac04e43d387260f4a331c6450cc51a0e70586831c751c1e38388388e93192c32289368e0f17bc0b286348e0b3e0c32346c39b9e36742ea8dc28c8f372c6ae815f182905866d78d5d02c2372a2fec5fd0c8e33040b08ca88c8f17f443688208bfb32e44368dac8acf372c6ae815b198514be3a48c12891b417c2468bf502ca32a2246c15f02b62f720c8c0170322159a1d8c3b110f511ce6ad8d0d02ee372a1cfc0d117ad00c60188639073e0c4c23985f10bf23f9c352877e88e700c421d85f110d20e7c31c8646883304fc0a08b0e873f00c47fa8419006210ec21e86390bf217c41cf8537059a21147de8fcd11051066192839e87fb03a470e439f883217c431c85f910de0e7c1fe8d8d00623fd43598816883318e4018843b0be20ff47b881330bf2027c76d80a31eee005425180fd060a1c141c28fc4873f0ff41cf803087fb00c421d843d0be218e42fc8ff506260ff44378f011d760f5480f8c9d061a053c24643fd8c720c4c0188ff5087617c42fc813307fa3e6c71e862d15463a4407e8559002a02ec18f848c87fb18e4018843b087a17c42fc813307fa0e1480f83bd08563ddc0328ff50bf211cc20c84a3091911ce406852f08e644040e34473901a14bc14681c687fb18e418980311fea17c42fc83fd1eee3dc405c86b30e150ff62f885f91eee18e41898f59006210ec2398ff50bf20ff420cc0e9061a102640187fc87fb18d441c84a30d12057c43b43bd870a41221cfc133204d054615f8326806320040188639073e0ef40a883fd07a20efc20c8fe7081215d418684bd029d10261fe81510be210221fec0310c7217e41fe85f10d861dfc1898fe68a6f0e2429b43fd873e0ef40a885f10f0d0f9625384c482a300c41de80d50c7217e40a883e5073e17c431c85f902a221bc1de82cd1cc23aec441415182a217c401883bd073e18e42fe80d50c720b341fe415180620ef406a86390bf205441f2863902a2191e2f885fd8bf21b0c189880488330934823415182a20e7c2f883bd0bf221bc18e8e6108321ffc75d86cc82a30ef401880d51db60e7c31c83bd107a1b7c2fc8473103a128c0a843fd9db615d21dec639006217c41cf83bd0bf23ddc7c186b287cb0f941e2844687cb202c1fe43bd877a17c41f2840989861c2a1f2c5f100623dc40518b930e150ef62fc880b0e0e0e1431c80310be23dc42fc83131fce0ef42e085fc877b1c1c1c28639006217c47b8842b077a0f94186840887cb1c1c31c80310be20e7c7b88385085617e443783131fce398432384192136174c1f247078be20e7c42445fd95921d9c04f44098942053a1cfd029006320042f88847006218e418985f910de398475d8f7103f2220c05c80b30b820e4c00c876915e60f1c20440318c720c4c2f885f9108e21bc7308ebb00620e7c7b88bd70e16192c3dd881a873f00c442385f10c7217e44378ebb1cc20e7c3ee90b908310e7e43c86cd0fa100c64238e610c723c0418985f10bf221bc80f839f1eb217f4186832506460c7c31a85ef10720a440b28031029e1c1a3e8cdcd0fa23312423c8010be21b0c31c85f90be20c4c42388059ee220121cfc5c1203e1dfc06680b300320e7c58048478be2211c43f88810f0f18e416683130bf23ddc3c3843917263ef4441c64b0e161eec85c488190fe211c31c82cd062617c43c38fcd107621e4385487f864a211a1f2cdcf18f60f946de46b38d66174c85c48778e0e054241ec38516391c1e34488770e0e20f243dce030bae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c448847b06ce30346aa8157197511fe77c88cf0f9a175c0bf860908be433a0afc639205e00ac1938307084201fc0a784fd09f617fc4de847f1c7a23c42ac89a902be1b242e9852b87f2217a23fc02b205e0c9c4de84fb084213f418385ff029e189c21f87830a5626a436483f9062b11fc25685cb062911fe23f83148f0715643c185311f6a271e03581c691cf09f41088f2315262a9c7198a74805718e403f8b73060640ec015486f8b4e1094859843f21c120760a189a28edb1c2c806407f8c7201fc4e38b7280ff273418d89d1139a0c1c4cd814f137a3f8405180a120c6005c00a807f0eda38f484d88e7103a225c2eb817f10de181c6e6476d860e13f4313876d01e21b244d449d1939a273e1818b72939b13ec0a78b731cda2e4c4cd85fd1e7e17fc2ac88d10d9228647208b971731272e7a789ad0ab126564e585fc832306440e04845932a21123e9c4c50fa61434416402f8c0200ba0afc5590d9a37346af815f182d13b612a84ec9397012426249c79cc22e4c7b149c186361f924bdc00512f61d624dece61060d26ce2f789a8805739b40154979986235b40ab8cd8904739b446d855911a217440bf860712f23682402c64d0e9e191441189170b3220345aa46638cc620124d8c31d0b190c56322864d062a245a4d6c347088926ae3e480fc934f269c5c649a982fe190c5108b8d1646269e4068b5293373984479485783b6215a4c9c0d5132526564ca815d02c632aa4cacbe102b22fda4c9c04915a526460319020931f33c40b18c48931b36940908cc0839b035c0e6435b88e217fc1ad4979a14632da46bc12111ad25c66d589791b5d24ce28390ce91af047465148a191ae22844b8488d844608cc2c2482d986e24cc6b94807900e20b444643f581a20fd2001cd0f1b3a369c6c9800318f1261e4c38d4c91b725f46d442a5854a2632286c8db120e14324b1c06b01f90fd61fa8962931b368c0908cbe890700940148ce68903120c240806e931735c461a815719b926266b78cdb02ae30ca4c3c1591969260e0ae8c0e832306340c8497d9aae056465e48d191a236c24bdc3cf098925e62838da892e3235c547496386f210ba38fc0c10e3d255e71384511a6525366ba8ce102ae30e24a0cfdb02fd012606a80491ef524ce0ab8cde92430f04222491f999a30840ab8d6290eb3e740f4859f10e9247628585131c3120361718a2c89bb203426e8b7c9047283c5c0882316811436173850c922f2dcc0308b230c9a2c9a46dc90711b629e2483c2e905be0bb44f948ff8c8a23de31f8b748c5f18fc5534495892a18bc17689da868b15541a2444d889a114c69748f3814244dc05148d5802e2352478cd4d1b36057c60247c19b4a1f046a748e79a9e36940ad8cb691bb44ec6d247c182be301a2c7c091071a1f02198c5170b6e0cc224acaaf05d2289a084c58f03ea050c24a84b1071a0244084431596aa28945ce83151721236e16f82e313b11b5632886d491b3388c710844f1a55235e17682e714d923562cf834721211256219849491a70dbc19f48d19abe0564662426183ae09822abc3470aad233e65b8c0702ae353a3b8cdaf0ee23052465c02d16e502067808edb013e020425340038182000a464cd671852055c66848bf9cba2dca3f8c7f10f891ff625f87fc917b18ac5b94845985a33540ab8d6a8bdf17bc4228634917735440bb8d02917331b40bc8d50916b01cc7d148b19b4a33041418d868f9301ac82b46df97c61f2460c44178dbe105a454c8a91b92142c6df47e383ae1f8a076cf79040a03b401048af87060412456c251063122ae6fe8c8f048637b2454c5130a12370a453c5131a1122762848d5c9127144c6ab4891807200cc638488d9812057c6a84687870e1a1a443c29d1be91f763ee856890f7047c43d43cb81ae0f2c831487b824a3402044c87f011213ea1e5cd430795203631f864316f11ff688d84a4884723dc49782e51181022628780890845168e3fe88b28847229425240898c5a143c04485a3213220342d64297884a108c14b480d8fca223474545a3914a02242d1887f113a3a4c44c85ad0fca1afc22082cb046916b63a4880c8b4702245b982bf0b4621ec6d645a39136191432588868787168c86a4219a22627bc1748a748113143c04483c3061608621e1c089216a411440f8fcf0881086619386311f9a2222044c50f114e229404483c3064e037443f8e87113a08642d6859f0a82224a2d4c9370c5e231a1e1c8a70112229419380dd10fe3a1c44e84ff043209ac2d685a908460f74448421981ba22944448273063207940ef8149028e0b5c755819300420f0c10c48a7861e0224193801d112522961cb839d084d228616f8afc913b0fdc27f40898112143a3bac1670ee9226e78788df125e0b8447b40899136169c43f832709fe0fdc04480dd04de108c07580e902763ff244dc54116e60c9c04586169133035c76d489780ce44aa44ac9ef05d629d23ddc7bb07b9224e04588918c2e2dca446c2bf16e5222e08e8d0a85770aec30b402f8a82443c01782c491131ac47b94887983e2aba286c2ef139d096e2be825a8a0314042864885a07e3daa441c3f109fd143e2878b9a90ff21fc441450d9b8e372c2838dc08a031404286442980d610a2441cdcb0a12371a440cfef0945143e288850f1b7d1cb6074872c90ff) (q (ReplayFast.packedGroup 6 0x141258b931185092e0dc81f70b6e09e415190f90a7215243a08f331f16195c158824b02ea228c182889e85472e4c46042478a2e130430f800503ea0c4c1f585b70372398441b859b048e1cec1518577071a0e2c48c833512110a8e13c86570da63bc412582a30e5e05d4459473b83721cea123c1f502fe097c12387bd05b639b4491483783722404481873b8a721cec86344c1861a13021f5c8cd07d6233400288369117077414744e5936a13944dc41ad835a005c050487b82d2429243cccc3189a05e465441719c6e23f40b88b108b7f3eec20585bf15e5208e78e832689cb208c27284eb16d921be0028948831705040c5444d91b211344ab435da20617ec2fc8313061a2f5c437835d0f0121be85a88288fa31f4430490a88ceb2454477890d0cea24aa12ccc9d04b20bea42fc2d5064d21560a0814312ed210e7248770907f04ac3ff45b386520d4a2d7c5af0b662e82208c16b136d017602e8411129520a61d084a690472e342708b768bc70bcc148445b8bc6116a3eac7d5171d207658d8e76901f07dc0f9893e900b433c30488ce8ffb04fc0a08b0c8fdb0c4447443c384be0f0a3eacb2516f22b9c7858a5a8fa70c4c5264171828205c23e8cc751b911e2e0418f7e8ba31b242e888d110861f7a2e8c5d10d92236c42187cc8efb032c3be85748f0708ac528477d822a3f6408b410985c60422398c09b10dd1cb6282877c876719141d946bd8936376232cc3f91921189e02a80530309186e1c28f728bdf18fc48945dd88d604522b1c1e9051d09962eb82648a63016402984308a4b28945aa8b27101a2e42286c5810afa1cb223dc63908f513be30d827c88ff318c1b683631b6d11ee015830116e511a62eb847e88230ba44b043cd86ae3dc21e1d09d1b2d0c563f582350fda1af40d5421d879a1492109cd4f18d605d4680402b8056057e1868b73172e018202ec2ed05de24ea017c8931ab100ae0158213005a0874109805d00560f0c0af802f032e201c21d8b7309e63b64213841084270f0c10e802f1d223ecc85a8f0700d601a4031831504250f0e015802f04ce45541e1441184323c0c449851313050f0e0158b7309e60c441e143159cc211ea10ec02f064a00ac017805d00fe0874208802f0056017403f822b043a11a418a85fc88d300ac02e821d08d1104676c8a50843b00bc015805d00fe416c24d849f0a1a18ec10e407f8b1a126c3f2405d863a00be02e84111e5e104402e802b005e01fc88784ef1db2028a277c07f005613bc279831317260f0a277c4ef117d01fe015802f00ba0c6c1888468805f00ac24d805d0a6213c42798311005e01fc28745318056126c20884ef0a1b2dcc3188fcd211913be18d805c882318e420844698ffa2dca208c46900ba3a2c015849b064627021e1c76d0f3621e4326874b0c362c947398b68817302ec89b80b8842308444ae405d8c7211a41e1802b00ba126c2218ec90a1a3d921e1c05d005614c427785dd216a126c2b187d511ba2dcc20883c316e638f47fd87d1217e3e6480d8444882300ac2ee849b00ba158c5b988dd0faa38f47fd87d1112e398420845638056177424d853109de01742b18e311ee2110a2eec02b0ac60c9c01683068a6300ac234805d0a61158e4e783268a63126c27f850d88be110a23fc9871b2d0176015805d08d23ecc74890b5093601ac5b9847b9c7a25a2234c8cb00550f4643d888b1b45017601583d1227e3ecc74880e90cf6398402e43d19db200aa02ec32700d2052c1838017035601720afced911e500ae015832102bd0ee640e8974858b0d5c018419781b240ba0afc02b029e0c9418e815f015e17f406a82c501463e4479f83d1062a053c27e84fb032e208c5b942c58056057c16243158c76264a162c14f015e0c7419282c50c762e4c4ca42c5829e02bc115831d1179057e015831d02be0b1431c8b731cc239b43158e7f100a26a2162c31d0c7222fa10cc5dd1b55057e01580d502be266c7eb821390aa2dca0afc02b063a08ac31c88bc815f0c944d8407f9ebe1f24162402f901e204a015c02b063600ac191802b0c7213ec2ff8b731cba39b4730802f13521564364402b8c7200ac03f815f015e086418f84fb089613f4015807f02be02bc10c8307017a01940a788cf091a3be431381d708fe034421283f707da0fc42c2818f1ff61f7c44b8213087214c210cc14f064e211406d8219112e39b45b983110cb108662f7817f0432181c41440af8c72057c031802b07720c1c7308065038e108427e84fb0bfe03c475a831f0bfe053c23480af062a26a2234c60106310ee60af832701b6033431c84fd09f62dcc315846909c5057e015807f02be0ee476a8ec90df611ec18f8431029e21142868e6d0ac617bc0bf82190c12262a286c14f0fa511ee01589bd07721bec23d815f005601fc0a7884506220c4c730814f0a1a1db448f898b11ce1824325874b04be288a32cc14f0a1a1db448f89890bae239a16fc2e905be27c21dcc47b02be00ac03f814f064e233c77c830706220c4c32c8783219e20fc3e685d704220ee43988a85101a27523c1c60902fe144c2e987cd08221f7a32cc02b137a0c9a23dc15f005601fc27d847b1daa3b2432c8431029e17fc2b089b28cb339845b9447b89f6057c015807f029e0c9c183847f1cc21962109c8cf219e0a9422286090426) (ReplayFast.packedGroup 6 0x440a5803b00aa014c0c2803d0622012418984ad0b72168c09f803f0486317a182c305086318e40e74305839e1654015847b002600440a5803b00a6010402c86631eba207c2bc857b0862103418284fe886b0fdc0e6442b891a0b543f241cf839e205c02a8053007600f40c285310aea3c046ec41cf839e01540298059030a10bc45443179af6175c6b341cf839e3c0402a80530026004401d803d029a06142ba41cf862e015402980410076016431384310912102c2fd81ce862f0c5c2988816862f00f401d86270aea17d400980110296073c2fc8435062e21f442d87f30b4a214a0e7c05900a610ac01e803b0aea004404f81cf087612d431284db0ad518962ca80130022052c16a87708977165425d84b30f563b643d845a3802600440a5805500a606142d1803e8c0f0c340a5403f807e00ec01e8cfd18ce05d46a545df80a601642188e610cc5043608e810c8bb30154029805700b2400c31e87be8b731fcc325864d0ff600143fb45a58152010401d878c8b4723d440a81b90fdd166e3a38e2e8b2b16543cc82470f3a001432187948b2b192c3c945898c22454a2b6c59f212915a6044913f088515663cd8aab0e9e18a43cd8aab097e3b0c0a78a9514ee257c470813f0f362aac3a784cf00561b5c31545378eca1f92270c2ab08ad0c160028305048e11e62b488470c9a15a2182c00509c2130c23c802d005618e418289a90a4b193432285248a5720344a444f1848e168a277c2370f9d1386316802d0bf613f427084430c521674002847b1f0217fc2ac86250fba0c7c295850e89c317ec316847d06ae11ec2b44497819a40ba23cc2f71e5111de2ba8f8110f1115e2338f1a886f11ec6e2443588fa00c2209c2f310c503ae0758de887f31adc14843e9870e018c3af87c90b722ad20e7c05300b210c411b410d839e0a74086412586e2049432e43919fc63dbc1bcc01512c50ce61fc833886bb0e1c082409582ca19a404a42d1878a43ca143c3f11461097600f833a8433041c10c42498d9e3172115c5df050d086613a8f8a836b210c43b41b38be639ea084c5b7037242ea053cd3b1c2e0a746f940498bf618e40538049063a0c4c19281091cba17c43b64109803a1ac47df85f1091222a2053c04909de08ac190831d06260c9405381090a6e13cc1ae4109809217c4084864d134504262fd822b009217c418e864d13321db47308e5d048e26140848948814f09744aa81f70bf226bc2db81b91d660de435a89a11166393c16840498be217ec1f4879b045613bc18984f10092293c5b790b70e5e1b8454e82791e9a17e45c34049809213c43cd822b09de0c9405381b300622dd20d9c63910fd029e0a28279020e138421984970d1e05f2024c4a909e20fa43cd831306220c340248b8f099e1f52024c4a909e20fa43cd822b09de09e4189825d009211d423c84771496218442e8b6f03ee133c7ad87510dc61b9421a84370d721954771856d07223acc12481b3036a029a024c4f1082617041f4879b045613bc13c831d06260c34192845714962dbc7ad86e50caa147c1518049029e244c39d843b0431115e27784f107d21e6c11582790626041c26a8457149e051476884330a8b125c389445789de13c41f4879b045609e412e8457086617e45c385b703723d348438eb288af08ac277810709e20fa43cd827908ae1c4c72790b70c0913c620985c107d208ac18e8313061a0c94278862d1cc218ac2cd814f048e169409f82191112224a278c62d0b3610ec0a7858d048d104e192830d06220c4c1f4852d09f2053c2ba81151e3601ac7df88a887d30c746e2831d045613bc3cd8413098e13c42798311064a09742c48595027a3b641f485448b2b07dc13c86050dc61b9435c86911e4e397c5ad44f5820e13d22c4c3130f361d2c52b454596b6242c083802b027e1a1467943e983ee39cc79389050d761c3c1f444138a6e0d741888f01084e17e41908325115215142098595096915162fd8f1a86bb17041ae453786263c74881852c882742a43e886070a6e42e21bcc5c109e60de21aec78106ba3eea1bcd103073a208c207841306bb03741bc835c89df17c4188827d064a0c34189831d045615142c485d9062213ba2a2c54504fa13bc2ecce6d0a93193456b454589de17ec13e8545146616c44b5825d159a13542a485d9158a18c47c988eb029e04fc0158d5c8bb3107c2ec87571d72147c6e28ad08a9309f42fc87888a8b193413e422b86220c3411585451576001455c864d156d15163258ab68a67192c51e422b8be21e6c18e8313061a09742fc88f5045625dc4a78e6d172625bc4b9880f0f7908ae18685f911ea0c4473c863906420c741898325045614cc73685590a9239042a28b128a93206c41190b88a672c942998a3c845718dc2fd831d06260c4418683250d6e3b1c08a801d1cba08aa2a2c5490a8a2c5239dc31d064a17f4057859b932601243c1422b91f617f4057899304562c8451e8b2513e61cec22a45778c9a28e2299c1b90a66362c30486070aee14dc6c745778372365229cc03d1aa513067cd802b15450e2e30f912483330b9c73a81f51de60b3c32a8198866b09dc0fa914c85470a8c59c864b16690a8e59a80050c9a2cda123c5f9000a091c494864d124d091e12387ed0c9a091c002831111d5091e123824b86260faa123c2470982))) (q (ReplayFast.packedGroup 6 0x345dc80350a36146400780df01d2193c2b48bba801f00a43758fb7001a2ee401a8043205e065c05e8bc500a2075c0e88bc705162f02006c2ab009a0aac5de800f17a604a40068bc90a2e3d8422580370df21cdc5e58465179e141c7c38bcc806f0aac5de80eb1776038c0068bc90052146c28c85150d3e047c5e78465179600e41b18651067a01dc03a83a517660b045d8400f977a04a40068bc90556145c2ee8f6108c22f2c2258bcf06ce16cc20280ca801b2ef40228bbb05561adc5db800f178a04a47b08de9003600dc5ea805500f62f1c1488699067619dc5e0800d0097409c5d8403785563d8422581290d6e2edc012800f178a00dc5e680c90a32145c28a81d906e61754025854d179e1d0c28386f717a60d4c2ee8bca80f7006c5db8055178e0a440eb812306762f0202ac6110b120a542ff855e808b0aac0758bbc806f2ef41bf8ed50e21003e155803706fe003c5e38bbd02521c4403781c903ca2f545e08045179e04643a286970246013635b8bb6808b0aac78d80dd025a0f0c037875d039207945ea8bc3008a2f02007c1eb001d00de01b8bbc808f01ec3e1403786422f1c1558037179e0e040cc8055009a2f5442b81e517862f0478d8045804e145c28a80450096011c37e403781b204a41908bc7179a010c28d851706e2076c3ae803f178607240f681e5006e2f545e08119004e1d0c39486f100a219940ea80c3037a2ec45d982411fc9076e1b881290556146428b838306ee2f545e581190e861bdc8098352837f10f45db400f86fe037400741238a361454141819c80b307b402c411f8a32145429041198a2e145430581db06ea153a065c5190a2a0cfa026c1df00a9012e2328bcb0072010c02283690dfd011628c8517089611945e5836906a5010e5de804d0096146428a8119008603ac5dc811b023a2edc5e385390d3a1bac15440438232010c5e38121023a2edc35b8bb880872eec0218bb702362ee40918bcf0232115a021c119009a146428b856b0df2010c5dc881908960d4c2378bca80870114021804d0096146c28c8515023e03945e78571037e1a5434e864f0dd601dc03a8bb31762032c1d2833d054d15c62b587450232013402585170a2a3fcc3098bd5102615340f591228ad7013402585190a2a1a5c34f81bf08422ee4154c11f067e2f3c153c43d179106fe28d851504f60a2c154411985320114021804b0a36146428b81191772046c08e8bb7178e0a9c5e181bf0d421a5c29c8bbb01ca19442b4c07700ea155e5d98f83176114e628d8515227e1afc29c42a782322ee408e82a7178d14e613d82a9833a2f0208cc1191d36039c5db812105522f1a043c087094d0d361a6845b8a721d221a6c5f10a7220ea197c32f020e13a41a6845a8a7319340028247108d119e23385f7200114ce0b28f3c8a63243c298864b122514c62988247122914c62f780050c862442278c5c11d79138e0028b26801300247f444bb931e38a225ac061000a2e5a248c14115b912061c98e950b0910de21b8aa288e30504259838e88d715dc51d8a39000a14ca0acc1591b5d10c6382856701de11da0b3c167215d09a62e28268885f1f1c2ac423d8a9608f21f3c46b11050f762c0857d01a21da21e1c12d03f90e5627883948733091c1cac8b70c9622ca008c0110ad10c16008839485f3004424042f780221fc214bc0110aad03b600880ec8133004404c427380220a5a044c0110111092600887c4846f00442484173802205ca0fec0110fb5073e00886da833300443c8414b802207f2045c011201501be008808a80b3004439f405780221fe202ac0110fe9014e00883988083004474c40218022008201fc01100dd00f6008843f01f20f9a01dc6a5088d004e4538d0a802300ec02080130296102c01f87ad00a6004402a84d1039e00c401e4055802200fc3d74053807e0154029805700b20664801403d8296004c020803b007a106c2cd8248839f00fc3db414b80aa014c01f87b700ae01640a5805500a6061401f80110f5e1edc00980410bf21ecc0e787ad08360d346da41cf8b2a004c11b80410076138c315800508f5066601f876a802317d42ca801108f614e41ab817f0bf6190c4474011802200fc38587b68023189c01f859500a6004402b8059103e39b404f83dd0bfe06643f086cd0f6d0666009803b008218ac271862d007a10ec6e284710bf613f2009c03f0f6e015402b805300b2010401d842f002637643c0814b8c8a400a009c627029600fc2ca805500a6004c008819901fa1e9c0e787b70f520c6c139800506061ee404e880506ae4002139c03f0f6e1efc25d858b0ae21e8c18985d88333066411b8fcd098614c20ccc03f0b2a014c008809d0332073c05783011df21edc3d085d904be0c4c3d1419983320c0411bc03f10e61eda0ccc59500a6004404e814b100e10ec254803f0b2a1ea43d082e3046e131c298881f097a1efc3d88143033108de01f8041007a11c422687ae839f16542c685fd07923f820a5c30d007e014c02b87b706160c243d1814b04e62e4c2ec414b807e1edc2ca80530022052c17c82f3013a0f0c3d0414b807e1edc2ec805500ae001417b8ebe807f10c401f805300ae052c18582731726198a0a5c03f00aa014c0c281cf007600f42ef823702d620d435e81ce807f0c1401f80050cc500fe2fc85950026) (q (ReplayFast.packedGroup 6 0x19c00c807103a200cc16d813f0692043433683a707560dac122838b0636263445882b31b49048e7cd80051ec6048c620802b0b99048e7b18f9b1c7a036c76a902f035e2f9c0918c1a82330e947cd8e3d0232049c7b18325184e00142e985d71896310485f8f868247048c7c341279826418c420913c824704d409b8c2f188e18241418558823f304c0d68d868233176c1d280050c5a18a42bd8119161611ec25041198916062c0a78bfd1ec6356a086cdb31ec630f2085c27903ee16dc0dc86dd14ce3e2c3a08175223d041621d88a881eb12542d440f381a2196206ec2d301b900ee01d842281db04b423340e585ba0cd2062c0c50fc5038e16d875281c318742c740dd85ae03b206ac76715a5032e0298172819317bc48a40c7890a121c01f40c38c5e2aa2056c80104f9011601d8645008902562fa881880eb14940bf405580aa01d2037c06f03fa185a03dc6450c962e9a03bc975000a25da03ac9b90c9626fa02ac6430c7e19140bf8005136d0146325864d0c8a138c594404d8ffa0ee2022cbaf13ea0b9c513404185be156201dc03b05ce0b8c50f403b93de0bbc590403982e200e431e804a80731064020400b9f0600e424b8d5b009a201c18d804d0016201c43f847b0c7217d427f84fb07fe1292005c04d0f8200e421e8f811a1a039408e8db3008a0fd46dc832906c6002c225845f08e6042c33e86810d3e1bb4819834f074a0f7c1de400b809a00e4403843d1b660fd46dc8363065204cc00581c91f02343401a803b0be2014442486470946134a028c3a50bc20c7442540458072013409980451b72118c1bd8f4706be100c3968646808b013401c8f811a1a1f04022844b08a6191c31c8fee808b3704403843d1b660dac1ea8029023a039401a8c130a5e031c151810d06ae117c6c88647008a0f82027c3fb05f60f741f7404d892e00e2025c18b222e2c2a022c1d303ae361c11288f080871aa40a1813f1285010642a89a48073123401c831f105a219c0ae8be6807332b45fe80ef011e058c416831f091900de0699004802f014c868400186da0002007c2bd22420a3a006c00d00d6003c2cf83471f6a3aec2b08487135900361a3859f1d763ed40068387084a00fa006c3470b3e43847c8800d09863aec1c9803706fa005a01bc347001e3aec4d6860f0ad9003e006859f068e3ed475d800f070e158472c8ebb070e167c1a38fb5084a00fc07d80371f72063c09781270082130c25e839310ea0fbc2fa83e90b8a134c8288327060e217c001c575000500de1c985c110e9003e1a3800d1cb2167c7da90e1001e071c75d84c3006e0354069828b051a0c9a01bcf9107262eac07a80178aaa10342e08b72801f018c07d88d5013900362cf83471f6a3aec1c983db1dba035c04e83871756005c2b08487212203ec2244009801e2f2401b804b176e01445e78039177a01545e8800917620b440278bba801301445e7804b176e01545e88037177a036c01c800d1772038402280350086146c28c851702ca14cc004867300e201cc37b8bb3047e013405a4055806e2ef40078bc906fe0f048274051806e414c5de404b977a41b401b4039889600dc0078bc9001a00e45dc4045806e003c5e48025004e008c5db8bc11762068c5de4039889e11445e98287179500de5de800f179201145e78381179a00345dc80350086146c28c813700962eec07280511762008c03a864f0ce600dc5d980cd007e00e479b8bb6806f00345dc80e502ea00da01cc5190a3600345dc804b177603940288bb1004600d403a86510d422f34063800f179201145e78381008601940e4865b00720dcc5ea4051808a2f3c0078bc9037e003c5e48045179e10e45e8800d1772012c5dd80e5179a00d4021851b0a3200940ad800900e201dc5d9804f089601442818bd280a3003c5e4843901a63fbc18980b2809f00345dc80350086146c0ad80e5004a14640048077176603cc33986f700e2145c39c8bd321ce40b4026c3df06aa2f2a025c045179e04dc0258045179e003c5e4843917a200345dc843d176e038409b8381179a00d4021851b0a2e031c0b2809501e62ecc33980cd1f62199401f8241039206f47f58bc306e622bc5ea40458a262f3201bc0c3001e2f240068bb9006a010c28d85190ca200dc33e83df07c6042c5e5844b146100de28d85190159003e28c8515001e00dc2908bce806f003c28c8515067e01345e68385177a04dc06d803f039201145db836f06c600dc5ea8bcb0d420c1407a8697178e048c5e0404d801e146428a8724808b003c28c8515008a234c5ea4045801e146428a833f071204cc28d8515009e0dac1b18bcd179601bc5e28bbd006e036c350803f01ea1a5c5e0819d033609ec103820d1fae2ec2007c00f177900e60068bb90a36145c099808b020a2f1c4968bc2801f1bcc353800f006f00345dc851706da0dac1b78363179e2f345ea8bcb026e036c1ae830501ea2f0c5e381cb1781003e37586790dde1bdc014800d177200d428d85190a2e003c5db80e11e7a193c0388037177600e45d8807317663bdc06683df06a22f2c734823f17a62f3428386fb179d00e600786eb0cf200345dc8bb71e7a146401486ef006a146c070864f100600dc5dd80431f0638d45d99027026a2f1c1418bc1044e2f140eb80c100a100de5db815700ee155a007c6ef0052) (ReplayFast.packedGroup 6 0x25c0cb8141099e0b8c249831308d61c8c0f9833108a9025e072838d0bf20c4c326827d12e626bc4aa827905c641f203bc005048e010400c83111726013424583a500c20024015814f0bf20c4c03b8091012e0384072c64d0315038601585f901c2082444e85411e7e2fec2fd900081c30c941918ec91daa3d8c5fb904f0ac218d410840978282133c8728f6317fd01de2458009005a01dc26790e5064619346b6827d0562275203bc947127e251449c90f912790136123804100320c4402684bf00121934567404d8012193402680770bf2039404b8b93008228342b980e081cb00242a585471709038688e87b51341025e03b8061001219345854077808212fc00c404d809a3e6c25f90ef001219345bf404d80820134123804100c20c4403b8b93097e2acc4b381bb13bd01de18985f900ee39b45c982db097e01040308009012e23d423589eb037205545854097812e1ed44ad8953107a267a04bc9d3141620f44e240778082018425f8b93160e26743da81a8809b0064123404180c2010403b8e61048e025c0268af11cda16744b680051d4a00ac577814f099e050436b404d812e0024026830301c22a044bf81a901ca1b8454e83110bf606b427a82a281c30b6c00480050b3a3a94188802b029e17e41898123024e03844ac8981107a2542093cb3d024e0a7c51f4123957a2594070c143099e1b5a026ce6d009a002204bc00921de3e4c026c64d168d01060308041001239843268af4808301dc73082470c3e00242f38515000a025c1888f9b095210dc2fd82a3009a09e43268b3f028610cc0204097848e14740048005062217e418980e11726025a070c12314c225645148a83027e299a04bc09713ba09f411e8a2e812f0ac413b90fd13f627e477589c280ef39845a980758c9a0022026c64d158501062f28fd2801339840028009048e2e2449a4009800a10dc25a80051726188403a80090ab200ac020804d012e0c4c07089f1161a065c03b40e1800a09dc2ad82cf0dca19543458e43000a283c28f886e812f053c02682c91e950026002807517263d740bf85870012025c17186af00ea2e4c002800902fe3d742c3809705c6283c0a1831113c617ec5038f090e4e3bc439783131391025e20f89f1161a024489487010e3a19147848b270bf62c12004c00502fe0c0403a8b930c4200242928311012e27c4586831301c211aa04bc17f0a4a12dc0de8a0f13c609e42fd8097099e20cc50341bd82fe203456887cb0fa501d60028b9316822bdc4fe8143095e0b8c0fa807506222b1439586e50caa3f4c2fd82a280bf107c02f41af8b32245c29289a6835b2b540d6864b15b106b6002854880db01b40328523007e022c2b141a38b0608141018248833b07bc2b1419b8be63f0a0ccc5f50be202220cbc4cf09221c6c3aa419184ba3b7a0c7c8c90bae21b20b9ca03165d059625d8ce102ca30e20b8c57904b5056e18581c0825b144c48e88871a8100de0fd82d91daa02fc06981fb1ffe0c8c879812d006e178c0ad801b135a06aa0adc0bf01a601f4040814c82b335146fb829d1c3504b681480be824f29fc55e82b1168104964cb84e4824710bc4a04121a15621ec857411f882e12ac41740bf861a07ec11d8b93046a2dcc05f81e705860afc16c8e91062a0c8c00f8613088a14a445440bf972607ec1848b7310ca08d419385f506163d8405681dd017e0ecc060c8f716ed02fe1938ec9209e01542d684d5020e029c6998bf30a2614440b18d411a8a10ec6534097930a01dc29589a2812735740ac847680e701cc5af84c916b101ce26884cb16d900d605f8035064a343201ac0730612025c65280c11a463b5c16b8c5b1a62343401a8bf1046a3e9c3f581631d3a024a04bc0c11dae025c745885e8183030414883231a19030676b80971a1902fe76b830b1f623432049c3eb03ba02fa039ced71a4634c4039820f17e238d468640739dae05241638d2318b634c468680c1012e40446528bf102c601cc45a80931a3619ac37482f104f60a147dc8d14817f090c68d40359a46316c0608035004a34c410380d3064643cc69481210502075c76a80bf1f8e0acc38f82410532064468d40bf86c2073c69f837106da34e41e28d34812f3e5c5f883251a4603a4191811f063e34c46948c5b017e41b469c81d7041e099436086670d8a008c62d8035012e049469a843d1a7d047e066878a806b00d43a641199d760d1c2cf8ecd07b60e1c7b6410d9cc2046446240a1898612f4050891b0c962462050c11f024617dc08f80a1021a231c09188ef0616049c1f587410be6195c49890c71255049e050811f11de043409185f506160fac2f98931125619d483b80711249048e261886a823f0c34086c0a1098612a40868937023e14c41cc84c9086623ec46281f50ea20c44476411f8986043405085fb126d043608f84a9021a046208fc0a111fa19242f888f88233192c460410d85420e52050c633098616b2038c5510019009e05088e3004e01c432188e4814301c431f88e480e3237c123887080870e5c14b84870cf500667e68018804f00142ac4019896e009c00c402d896a010a013c31f0c5900662ed8019000a13040a74019803202446ad802d008500661d28f9b1c7a04640918c13177e047c0938f83211a418c051899b014244f40ca80270d5a31dc2fe8d5b1b82)))) (q (q (ReplayFast.packedGroup 6 0x7e4011830d004a031476a8325064604040188127061241ec0ad830d058e183c341827d050a0562018c02303f204dc0c280cd1daa03140328f8701a60c34012803106b2040483d8ec9087206bc2f4832506120c34012832300ca178c09b860f1e8e40644278683042200ca080c101087206bc2f48103863e0b62018c0c503f2008c1868025024e0c2409b818501a63e1c03283251d6e00c405680c1020e2fcc653815719f5031609b8ec9018a0e84841843906663d1c11740c583f2008c1868025026e061406980cd1daa3b247c3832506b2183c341830d004a0c2419180650bc60c9409b8f47063e00cc05f821080670c94185831f038a0b3a011c1f90be204dc0c280cd1f0e00cc85a814f0b7e008c012c65f09ad008e0198653026e061406690b51f0e053c2df83591e0207e406980bd064a040c011860f0d05008e032818f00aa1a6c032832300462fa45f98c43187e30c4012811b06ca075c5ed8ea080471a6c30180650646008c18f81bf023a05940b18cd919d633a41b280c482cb05947118e0f1c4a10e41b281d703363a7a0dfcca702c634ca08ec11d023633620c7c32519a230a40b1831f1bf9040e2fb81f8806707e409b818501a63e1c0328325064600cc2518e4b1e02049c21c85f10bee040c0fa865f031d040e0df827d00aa0c7c0cd829104b100ce0fc85f1064a019409b8f87030a034c01881f90c06033405e832309a60404464886d18a225e421c8033024e120c0258055018235e467d810306d6041c75840318062134c0c741bf89ce06fa167c8ab191e389471183e3148d066e6998e251c3e30e4083819a8333184c0cc42c984fe030a092cf791daa0c9418a830d009a0b242fa82cf024a09943228210824b049448f42cf9dae3fbc3ad810085933b5476490530e22413c16480dd05b10b261a08444824b0b1c4c485d700aa04940b5894c8547160c87f425d80aa07bc125c5f1001107d6325864503e90816192805504ce398c35b88ad0b2601140a141e38d56372a0dfc9b916ee13a45b340358c4600d2061c0c30367192c32281be82870aa41a682030496050c21684de82fb041c26a817c835b08140d98a490c7e06b20d9c20502862c14186825c835b0c4c5bd40d9872a2424493890f01b20faa090c57505aa048206cc1b90b6e0cba03ac055099e2e32032c6fb00ce04bc244843b0df6034c06d843d07aa019409786130be217cc2fb802d00ea44fc07e801b03863fbc05684a303c501d637d860f0bee00b4309843b087a036406d85f70be617c406983d500ea3fbc09e80ad00aa06b415180c1075220e431a85d3076106b61ea81070e1228640de81ad0fce02da0d6cd390fd234d203ac0f901b2036c2fb85f101a60f540668075035a102443182c7036602b40ac85050a22029a0acc839024a05620f1c23f09a6056203ac4a300ea08fc2698d8110d2078a0decb530c7e06f2160c24703b618fc52c417389b2136c0b942bd83a609e40f042b99f5a06ba15ac7cd126621da159c8bb1b5d03862db9088800b00140704019800a006203dc00500f5030600280c0818700140614045800a011202ec00500b900e60028038815b001405642b1800a0eda02ac00500a90aa600285ac854f00141f242a1800a16ba07ac00501e90a7e0028c9e852f0014208421d800a087214ac0050ed90a1e00288a0850b001425c4277800a241a132c0050929097600284dc84b7001447f4259800a226a01dc00500750926002877e848f00143c34245800a200211fc005056908f60028824816f001405b4225800a0cda108c0051d9d083e0028b5a840b00145bc4203800a24ba0fec005154d07d600289be83e7001457541ef800a26da0f6c00516f907ae0028b2883cf00145ba41e1800a2b8a0efc00516c9076e0028a5683b300145d641d5800a289a0e9c005164107460028b8a839700145d041c9800a0c1a0dfc005155d06f60028b508377001450f41af800a1312043c087017506b6074913f05e61022005c00b1df506a600289e70c7e27920b0c00509b613545be411f80fa0b5405f4075823e05840d4856700ea138428041a989460c342694161823e3e0403a84a305e60c342698160823f0014251832506160bcc184830d06460fe47bc82d903c2134c148857d0b02160c7cb840f07b2047c15a886881930014064419b875a0a8a027c04f04b1065e3378a2080bf017c4fb841b13f5050e0a18241058e055418c418b8dca041c26a813f1f1905562f8879a808712f402141438bee1e6a09cc19b0261049e2fb8f1a821717d427d40098c96049c326800902160c34592410b8c9a002409381390c9a00240a18b7903162e940aa812713760c4457382790215062e2fc812682ab049c32680090b6204e61898a5a82173d3408581b902721b420a1c5fb024d04e62e99148824f193400485c8824712cc0a08c93071d039611387d681c3190c5d640a1819a3bdc4154097870e036c01f40779fea0ae434240758aea0e52030c2bf009b00145b940418272185480d402d81ce3ab200cc0a1098900160048643003200b40028478803300b400c80751726288200cc041003212fc030802d040e01041d28005035d00b603080771eba17ec2c3824700820c445c9804d0916002404b802d01c219344a340e189620e3426784930e421c54326827d0b6a281204bc4b1071a) (q (ReplayFast.packedGroup 6 0x1402c844480a739640d083471d76001402b805301f2401c02cc3890c1e05fc3518f2a80af00b41a38ebb1cb2167c2c2853d00ae0a34222860f1eed015e75d853d00b2396c00680570231016675d8e59051618444e540578082396c01d8ebb0a7a00b40068f69052210ec02480558c6e0132024c02d0be217dc08d8819089a0302020ce590342396c0168ebb068e167c020855100e23da42f8860f200e014c0d185850616171a020cebb009214fc0168ebb068e0bcc02a80f9200e010414840558b3e39641a38ebb0342012402981a30a7a1612024ce5903423aec0f483470ac21e5c1c3837d200e005c0d1823700fa452a016c5f5004b1e6c00240078bea17ec0264005800a001c2fa804c800f17ec002c007000a078400ec5f70099001e112800583de079c14c800703b2135418681d30be200140bf4007800e00b40f38025003a076a016c1e709d600940ed8f2d0ef2393c14c81d3057a00b4302402583ce0a6418581d3057a080c09f90711e321a3c2b79080800f079c27581fd04ea00940e582a11c7e1dec54e8f4d03b60c2c0e98007040500962f98a1c803b0094179801c804b0744101802503b6079c1da830b03a500960e881e702820a141d7401d803a04f476b82971f5d00762dd8f18800b09f413c81ef03ce11d400e800503a20094016c13f0405009613c8107004a11641a5831303b607dc38680a501521e040ef402589aa041c38987191c9e1a4c3698605220a1ccc0c18f2503b607c40dd80a50362099c2e1401d89aa10cc2da81450a89003e024804d004a003c18480c2801f0c8418e804900b2009414882c1013e007402a804d064a02b418c888b07f2104c00780e500de00b402685f50be602dc044843b020e06e41548d1b1a2e05a45f740258092013402c831d1cc6016407d830f0d6e00940678049015a0154026832500ae0e24016c5f5015e02da012c0cf00920c3c0568251049e094c185826b04da01540268059063a0c8430b82910be60be40b2802d011202dc1028107087603a407184ff004a14d2071c4ef20ba102c24f8152819f09ac024804d00b20c74190806f019e04c414840cf80920134135832100de1f242a0806b049a094c2f98480818717dc18c409f84de0164024831d06420c94026809f0bea17dc73186170be602dc40c80ad1ca63f0c0378055015f041c009409f809209bc0268271018d022603d8a1880ff04940934059808e012402640478112012418e8321064a030c15480470842163403f8752808f0124154808900b2061418e83250b260acc0678251008e14b483484031fe2101c05980af0dea161400a80fd0272168400e40898bea01640c28049063a0c841928f1d01c642bc27d849b01123ecc04f40e38bea17dc763409f81860aa429b875280ff089c0729065061e006c2fa811680b301fc07a819b03f609c4137831d06420c9404f80c70c2e0b6441083fd02760164222409f80fe03d40cd8271063a038c765809e81c703d4138826f00920c7419280c70bea12f4044407f81ea066c138826f00920c741908325035205740fd80c305b2185c154807f1d2217d409c808909f6010c11e407f80fe1f94071907f0676056a0aec0f5033607ec18e832105b23c74184818500920c9406181bd02ba063a0dec0c305520bb405686b70bea02dc0b08fa8835303d4138826f018d066e0248030831f42a414090a681eb03d40c786450422080a07ac04901e9063e02480f50c7a084401382eb11810616024805482cb04cc17e415d8bea3b1a0adc49b005613ec17c844481cb0794072415582aa07420abc31f1f5d01867c182b300c216320a6c14d0876056c454414d863e020a09bccf517d6083467b408380c2125c21d815b12e1018624b82db1f060184403808301d205340808eff0941018624b82db02ae208c745813700c1055e0ab815b9dfe0a9c0acc3c7009d055e24b8209092e3e0c0ae8c150a16303a02ec26509b6017209bc08301d2181a093c05116450496322863f03a5047632281ba8237010c03884f682031cb40f14075899a01d205ec055015a041c05bc0c10123096c32581ec80cb007c011c143061a0aa200fc1f9003e008c2f884fe804707e42fb802280630a7c32282588047024400f84f3073a00c40fc81270c0604dc0c280d3019a02f476a8f8700ca0c9419180b70ee60c7c18c824104d241740b881ff02023fbc76c84390f1e046c13d8277034e0b244c485d7004606f208dc845008a247c4c488d703ae0adc5568262820342d422e40b78122007c279839d006207e409b81851f0e033418c905d0be63a22048c01f0c7213ea018c01f205607e400f8127061204dc0c2830b01a617cc0328f8709e602442d588270062126c3078ed5038a0c9402a8707027a09f450c81bd0182041c78c8a59016e06e468d4091803e0e740fc8137030a033406985f300ca3e1c206880b093600c619180650bc60c7c0924023908a1e9413f81d7083a008c70882af0351008e04882e90dbd007e0fc8137030a3b547c380230062007c2f981371f0e0614066840b1d9201941cd880b104e06ba00fc0cd08162d3c192812706120c8c03285e3061a0b1c06985bf1f763c0400f832d0b0201543079019047204044cb827d04220c7c0cd4101864a1a0c062c64b02c100c6018802300670c3402a403180ca04dc7c3818501a6) (ReplayFast.packedGroup 6 0x4e01581430076004c246847b063a010c025860f0a1d004e01d814308f6004c21080470672408c1c38385002a185c15d856480971b240014013863a00ec0a180131df2011c19c83870e06000a023c31d0fb2000a009c14308f600ec21d8043002617d42fb85f1017900ae01d8031028600cc01f8daf00561634210843b0b263c0c021c33906f2408a015c033028600ec0188daf00563e0c2c9883f004d00fe01d8031028600cc40385fd08423e0c2c9403b80620c7c01d8033007e05e40bd8cf902523e1c2858d6e807f00c418f803b007e00cc630817718ae04a47c3850b191900ee01d80311e9600fc01d8143006200cc18f8c8f02ea34cc2108129204e253201fc003007e00ec0a180310012011c0258d750392010c19283168097002401d804b014217c4115404b801200ec725876e808f012c725804680970284023c5f10071010e7c387c90a820f1c1fd8f5521b100fe01f80cd0df6125c221403f807e01060048002807f00f401f812f088500fe18f8031064a00cc7c385f50bee3d8401a8002807b17d4032403b828600ac01d85f1018500ee18f814300563b2476a80310066000c01d871106260c3c2fa8051048a024409f810719f100ee001814306260c94018803300a204fc6b185d71add00d642c85d710a100c6001824b006100b672584a3006a050c019802d1f0611dc077803c805b00cc01d847701de00b201dc4a709463bfc082802d85b6050c0168876806b050c01a8f830106163201ac1430066024c01a84d9050d00d601988b9012500b6016803309b2135426381431c96128c18f80350be217ec0d68649041d00d601984d909b600d409f8afe805b131c0a18033007600b40778477094e128c77f8104805b131c019802d0aea3e0c782850b0a1205dc6ab8d591db2392c1de402d898e00b401eced90102000c06b85d11152183c1e6402d898e00cc0168c6f02f222742708d58805b131c72584a7005a3bfc15a830f08ad00ee0a18033117622e42108f830b1900d60198d51064a131c76c8e4b094e15ec2c180ab047605cc5fc40338006192c12e40258b7a14ec7c24011914a0eec0d7400d9a4a359c0ba8c84800b045408b80630429000e01f80050022003400184b3004900360028033001a0b9c0124033800a00f4002802500660044245830904fa050431184e50182041c78a8fd0805b3c34043400d801a2c8a012c00d1261000e0068931004a00340198011091600140a0807500822ddc27d847102461c9c2f685eb0d1a2aa45cc816d02de000c077808f032e06bc17f84ba804b003400285970b222d4c0018b98802300940218033008e0b1c4cb802d00760a6418680111db222040b584a71c96055c3be830b074602ec2f9857501b2206443b4011808e0b542f98043008e052401d8299005a00cc763830d006a0b1c4cb830b001e012c0328ec91daa0c8c89f8fb1088a00440e286170402405c25e816b032202fc827820b014e102c02f404b801e011c185830d0be62864021814700760a6401680331d8e00d41638997009605ac02686130dce18447728445040214d408380c0809b217c023404b8332217a024c38300da3d1201ac047061a00b40608047061a0c2c16080470be60c2c02182c7132e00ec0198107061a286414c841303ba00b481e8ff505e600140dc8d1d1a2e05ac01a40338066011e01f807f007600b4002800d16ee26e40a1818b1e85010e002863f02aa2e32020c03d000900fe2f88024807b17d4835403b84fa0076188801c804f003c1934017801e0542006c63f0009000e0018ebb068e11143078ebb068e000c2228e5900821e5a001c03b005a396475d81e9068e167c00b800d0842009c2a8804300e2067c398808b007e04bc07b803d21c208b4113822101320ff400182590286012c6a84003833e167c06585f709e2086c2008e7b09a6000a01ec017004e01c472c8ebb03d21cc4063848f001a00fc07b819f008600ec1a3803d029e07ec06583e907e60bdc023811e807b005c01380711cb23aec0f48731018e123c1e4800d007e03dc097819f008600ec1c98347007a3af412c81430096087c6a8403d87e60fec04682f6804f3aec72c81e90092003600b83471d7639642cf83870aaa154c41890e100a6003200bc0ef007600b475d802713c200f4026806b06fa005c748801509f2019c76480b508ee0a52029c3bf00aa08c2026c0271d7639640f48048807b009c72c8ebb03d200f4024c561008317e4026403d9cb23aec0f4803b138d009e016804300e600b475d85511ed2010c1a2803b1cb207a4013801701ce03dc074803f0be217dc30884f7068600f430780ad025a029a01ec4f7000a025c06885751e81005e72c819f068e02644d58016804f00ec002803d042204341758026807b00ec75d80430aa200b42a18005007a2a445498aa1151620742598026807b00f472c8ebb008615440168195000a17b407785430c320c3450c851701820c24056827505121b2c363873d1f563a9c2198b5e807b00ec002803d112a0b8417289d4807b396475d81e90076010c01681c9038e04cc09787c909f225c201dce5b068e167c02985810b0600ec76683cb07b500ee02980411cb600b41a38ebb1cb200ec02b843b051a00f42a880711ed2012201ece590342396c1a38ebb0b3e01342fc856d01e20e1c6a1803c80af))) (q (ReplayFast.packedGroup 6 0x16344bd84fa8033007401985f5003200e42c68f830b2601dc00f8e2d000100e600c85f5006617c400e8ec71a0600de122810701210066019800d003100be006832305220002016c033005e208401690a6805700cc01188351f061f6200fc0231fea045c08a89910b1900667318000801b057c191800d007a185a006c5f500060034184830d0be6150c1858010801b0c7c006830906163de43b0854306460c341fc85f5207a0674081812f012e17cc0f88003048a091c048807b0212041c0dc85d71a31004e31e811c801b17d4006841306160c24191830d00ca185c2a185f30022000a006cec91daa004c16b831f0646003c1868019052206ac0d385a1006e0c5400690f3039e034c03e86170a4e17d427d84ff1d1a0fdc1e9401986160c240098ed5038203ac18f8323001e0c3489f906d025e000c2fa8065006217cc30b80490882003400ac0411bce37ec00a8d2480270c8c009913f1daa3b242fa841300ca06842f9855d0c2d005614e824480270c7c1858323061a0a4418480030bea17cc03286170a86004603d82450366024410c8246801b126c08540078026009a002c015000e00147c08011088600340d7401589c20012006c445078222a2003c0050252003418480070229003600282ab000a0004191831f07f1001600a8005000200640068f8701f604d4148400d803200541928005000200440198323000600ac00f8497051e00242fa85f10bee134c1a180410019007e0028001007e005200cc31f002b001400880330aea00540078003001217d40a185f109a600e43828159062d00560d7823f08e500161848007061a00440198005001e007c2ba8f8300c202fc00c8014803f0c34002830b001e3de400884d300663b5403283230382007c006803b01b6000c020c2450bae029a01dc011205e0b6406e8443088a0d040d7401f86160334059808505b10016179831d00520c34185831f0636001400140158022134c0198431019242141584011894e00ec008839d07463b541928ec921ce055c00f835b0bf618042ff80150036070c1518318803f055c00083a31d920c944528829003e0aac7b0401f8b0600cc8a78323063e0084001828f005606340d087ba802300440208143003e00ea020c15700750046020800100223eba020c4a3087600ec18f803f86460a4201dc8a5073a00fc01d80330aea0b34001802b0c1e002201fc8a5115100ee1558457073a0e5c02085f522863d8421488a8802b3e041d188290042005401f80010c02044484b806b025600ea01fc309002b20a41d180211f020e741cb8565021e3ab4035842900760054000403b85262024222401582ae22a2002c033048e116c04881b3000a4214122400580663fd408b8005022a006c00a847700d2018c0e081a7013a32cc4678ef904860a0c632403180660314001402f88561084090402d82ce42aa015c6830d1205dc384402985fe0bd400040138006003c1918033002615d4858800901a2174c161814b1035004e01983230636003c001801300023a2c186830b073e00240d9845b0d6642bc85382730bea0bb4343816302c23052009c2bf0011000600180090be20004061800880030c4c0d981430066014483a86e50d220c3c1228001001204f4322864b02fa17d40f6400b8eea1e12000c03b001600b400080310066000c009803f00560acc0d7842100120f3c3ac87628027000c01d800b005a000401981c90452004c01481af079e3e0c2ba84210d92002430784448053004c01d800b0201004e0008f83006600ec000800b005a009400181430aea10840098566804b0f240d7400b8002131c01581c90076002c2108025045200cc7c188350005009600084c70056072411182330052002c0e683910afe0fdc25284fc8017131c0158001039208cc111800b004a00a631d81cc804b0004263802b0392088c119814308f6002c012843509fd00960008fc90eb1002e00184c70056050c23d81c9000208a401d86c9109a002c24c888d0c1e18ec01d80330286014409f802e801708cc0d783bf079e026c3ac84f909f6170406a40018076050c005858d0002050c01d800b005a21dc00180138ede0022008c357000500062638001008d002e0a1803b084200cc008800b004a14140094025828600ec21080330022201c2ba814308f617d42f88fee8023108401d8031028600cc21d8011004a164c2ba81c9063a11ec18d82070cc212b4301821307a2000c0eb8835087e0fc4631869b08fe00a47e38eb104820a642f88318804b004401d8421006200cc00984c7117600b40e481af087e169c1c9804f07ad004601d8011002602e4263802d062608aa008c03b0286108401880330b2615d418e847b000620d421385f120c10006015814308f6180c01d8013063a19840e48033091a3be4021871706361cd44678f0518de05d402680250c1a1c5c7828c6f02ea0c7477c831b119e075c39a848d08f6180c33080030c760b140088427043e433c1d283c11a92318c1418000804b3c140ba820707da0fdc1f8821f0c82352414185bd004a098436c81870312090402d8cb30ec21f7a026c02b0286072401d803100660c44001830f00a200440d98247050606046a4824907ee087a021c143005611ec026804301da1182026c5410ffd010e0a1803b12421232009c03b0286004c323814d10ed) (q (ReplayFast.packedGroup 4 0x1f7c002846d119e075c00e8461054a17c41f38245070e0ce42e585cf01fe00a4263803305b6180c2fa9143022e17cc1f4801b01be01ec6dd8fc303e20b4c28b8cb30f3e4244028829b036e09ec09f8fdf0eee0adc6aa807906561b52006c00b000a0074230800700520ae425e801d0146018c8a1400b827a001c16d802905aa00cc2fa85f10c8a192c00e81ed03aa07ac0f98671228d001e0058007002e0002003c00b004e0c34003801d055a0afc7458033061617d42f982470366091400882d900f609d42e981f101c1002e00e83230066003400085f1001617d4032861706860a3a005c033001a002c0a7810b0009002e2fa8007092e04bc192801d0066003418c81711f2e3d5c7c38323012a00c400a84ff218214340228034800f00cc017801f0032001c25e87e50886111c7e4860f001e002a003c02d004a00ec00f849b003a109c01c847d0226001a01cc025003e00ec24d90550ee2006401c803d093a111401f85f10032398c02e403f817e08d43f58001034a221201ed14510220b2c30d8444807700943f28899005900e620a802d804e003c30886c8804b16342fe80190cfe25f40078468803f00cc0178039061a007c007903d0bea13ec269802d036a0094361860f057100e60a785f1003d00b600087e51f0600b200fc0050bfa) (ReplayFast.packedGroup 3 0x8c00180090be217d4000800b1fde0012000c007063e001c005801d001a1adc00780010bea17c41468029063a00cc0088835006e01440098f3f027e04da008c01d000e002c00686b7000a003c00085f1063217d410b849909fe0a34014831d01e6100c27680b104ae0954025821d03260ccc8a78020801f001c00e800d00660c34179830b08760c6c30b85430bea17cc008400d801600cc003801d063a00a400685f10056004c79f8ef904be091c18580510bea04fc01b8cf2801b001c18e800b001a1f6400e9143001e1502009c0130c960752007c00d000e0c7400587d907821e3c1e38ef90ba6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22657 : (runProg 6 (evenMask 217) (s22657,get4 s22657 0) p22657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h79 h95 h96 h106 h112 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22657 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4257,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),(R Z5144 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2020,(R Z6779 u16 16),Z2020,Z2020⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7663,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R u65 Z208 65),Z4702,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z5357,Z1300,Z1300⟩,⟨Z2276,Z6972,Z2276,Z2276⟩,Z3427⟩,⟨⟨Z499,(R (R Z4845 u78 78) u120 120),Z499,Z499⟩,⟨(R u96 Z1539 96),Z5554,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u48 Z2455 48),(R Z7191 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3671⟩,⟨⟨(R (R Z730 u16 16) u31 31),(R Z4997 u79 79),(R (R Z730 u16 16) u31 31),(R (R Z730 u16 16) u31 31)⟩,⟨(R u68 Z1859 68),Z5825,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z7392,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5189 u120 120),Z1108,Z1108⟩,⟨Z2053,Z6819,Z2053,Z2053⟩,⟨Z3158,Z7749,Z3158,Z3158⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4734 u78 78) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z5408 u120 120),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7038 u16 16),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3500⟩,⟨⟨(R u4 Z560 4),(R (R Z4890 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5582 u120 120),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2583,Z7232,Z2583,Z2583⟩,Z3737⟩,⟨⟨Z899,(R (R Z5032 u79 79) u120 120),Z899,Z899⟩,⟨(R u117 Z1914 117),(R Z5864 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),(R Z7434 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4052 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4482,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5252,Z1129,Z1129⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6870,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z4764 u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1438 96),Z5449,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2382,(R Z7078 u16 16),Z2382,Z2382⟩,Z3546⟩,⟨⟨Z603,(R Z4909 u79 79),Z603,Z603⟩,⟨(R u106 Z1743 106),Z5684,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u123 Z2648 123),Z7284,(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3792⟩,⟨⟨Z964,Z5057,Z964,Z964⟩,⟨Z1961,Z6361,Z1961,Z1961⟩,⟨(R u117 Z2846 117),(R Z7475 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4615,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),Z5315,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z6922,Z2222,Z2222⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z4796 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1507,(R Z5503 u120 120),Z1507,Z1507⟩,⟨Z2414,Z7134,Z2414,Z2414⟩,Z3593⟩,⟨⟨Z662,(R Z4950 u79 79),Z662,Z662⟩,⟨Z1818,Z5731,Z1818,Z1818⟩,⟨(R Z2717 u120 120),Z7310,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3854⟩,⟨⟨(R u68 Z1004 68),(R Z5098 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,Z6737,Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7528,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z5164,Z1077,Z1077⟩,⟨Z2024,(R Z6783 u16 16),Z2024,Z2024⟩,⟨(R u64 Z3071 64),Z7683,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4716 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1313,Z5362,Z1313,Z1313⟩,⟨(R Z2293 u112 112),Z6986,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3455⟩,⟨⟨Z514,(R (R Z4855 u78 78) u120 120),Z514,Z514⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5561,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z7196 u16 16),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3679⟩,⟨⟨(R u1 Z814 1),(R Z5003 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R Z5832 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),(R Z7408 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4385,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,Z5196,Z1116,Z1116⟩,⟨(R Z2078 u112 112),Z6826,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7763,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z301,(R (R Z4739 u78 78) u79 79),Z301,Z301⟩,⟨(R u123 Z1377 123),(R Z5414 u120 120),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2348,(R Z7053 u16 16),Z2348,Z2348⟩,Z3527⟩,⟨⟨(R u68 Z577 68),(R Z4895 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z7244,Z2605,Z2605⟩,Z3756⟩,⟨⟨Z913,(R Z5042 u79 79),Z913,Z913⟩,⟨Z1935,(R Z5869 u120 120),Z1935,Z1935⟩,⟨(R Z2805 u120 120),(R Z7447 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R Z4068 u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4506,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1153 u31 31),Z5282,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6878,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R u4 Z353 4),(R Z4768 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1469 u31 31),(R Z5460 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u48 Z2402 48),Z7089,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3566⟩,⟨⟨Z645,(R Z4918 u79 79),Z645,Z645⟩,⟨Z1761,Z5697,Z1761,Z1761⟩,⟨Z2671,(R Z7293 u16 16),Z2671,Z2671⟩,Z3800⟩,⟨⟨Z970,Z5070,Z970,Z970⟩,⟨Z1965,Z6537,Z1965,Z1965⟩,⟨Z2866,(R Z7480 u16 16),Z2866,Z2866⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4641,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1211,Z5326,Z1211,Z1211⟩,⟨(R u123 Z2232 123),(R Z6934 u16 16),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3376⟩,⟨⟨(R u65 Z418 65),(R (R Z4809 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1517,Z5507,Z1517,Z1517⟩,⟨Z2419,Z7155,Z2419,Z2419⟩,Z3603⟩,⟨⟨Z672,(R (R Z4962 u79 79) u120 120),Z672,Z672⟩,⟨(R u4 Z1828 4),Z5750,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z7341,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3868⟩,⟨⟨(R u68 Z1012 68),Z5103,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,Z6745,Z2001,Z2001⟩,⟨(R u57 Z2950 57),Z7583,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z5171,Z1093,Z1093⟩,⟨Z2028,(R Z6788 u16 16),Z2028,Z2028⟩,⟨(R u123 Z3087 123),Z7713,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z248,Z4722,Z248,Z248⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5386 u120 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2318,Z7016,Z2318,Z2318⟩,Z3465⟩,⟨⟨(R Z541 u79 79),(R Z4873 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5565,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z7200 u16 16),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),(R Z5010 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),Z5836,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z7419 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4397,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R Z5218 u120 120),Z1121,Z1121⟩,⟨(R (R Z2082 u112 112) u120 120),Z6836,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7824,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z323,(R (R Z4746 u78 78) u79 79),Z323,Z323⟩,⟨Z1398,Z5419,Z1398,Z1398⟩,⟨Z2357,(R Z7068 u16 16),Z2357,Z2357⟩,Z3533⟩,⟨⟨(R u68 Z586 68),(R (R Z4900 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z5674,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7253,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3778⟩,⟨⟨Z917,(R Z5048 u79 79),Z917,Z917⟩,⟨Z1942,Z5989,Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z7451 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4538 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u95 Z1163 95),Z5291,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2198,Z6898,Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u68 Z367 68),(R Z4782 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1473 u31 31),Z5485,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u48 Z2406 48),Z7115,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3577⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4925 u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1788,(R Z5703 u120 120),Z1788,Z1788⟩,⟨Z2694,(R Z7297 u16 16),Z2694,Z2694⟩,Z3808⟩,⟨⟨(R u4 Z982 4),Z5076,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z6553,Z1970,Z1970⟩,⟨(R u64 Z2876 64),Z7491,(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z4142⟩⟩,⟨⟨⟨Z175,(R Z4678 u120 120),Z175,Z175⟩,⟨(R u96 Z1222 96),Z5332,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2237 u105 105),(R Z6939 u16 16),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3385⟩,⟨⟨Z461,(R Z4818 u78 78),Z461,Z461⟩,⟨(R Z1521 u32 32),Z5526,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2439,Z7167,Z2439,Z2439⟩,Z3633⟩,⟨⟨Z677,(R Z4974 u79 79),Z677,Z677⟩,⟨(R u4 Z1836 4),Z5795,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z7357,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3877⟩,⟨⟨Z1023,Z5112,Z1023,Z1023⟩,⟨Z2008,Z6760,Z2008,Z2008⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7619,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4334,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5183 u120 120),Z1101,Z1101⟩,⟨Z2033,Z6796,Z2033,Z2033⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7724,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z264,Z4729,Z264,Z264⟩,⟨Z1341,Z5403,Z1341,Z1341⟩,⟨Z2323,Z7025,Z2323,Z2323⟩,Z3493⟩,⟨⟨Z546,(R (R Z4879 u78 78) u120 120),Z546,Z546⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z5577 u120 120),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7221,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3724⟩,⟨⟨Z885,(R Z5026 u79 79),Z885,Z885⟩,⟨(R u117 Z1907 117),(R Z5859 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7428 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4413,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R Z5231 u120 120),Z1125,Z1125⟩,⟨(R u106 Z2173 106),Z6845,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u123 (R u95 Z3256 95) 123),Z7838,(R u123 (R u95 Z3256 95) 123),(R u123 (R u95 Z3256 95) 123)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4750 u78 78) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1421 96),Z5428,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2364 48),(R Z7072 u16 16),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3540⟩,⟨⟨(R u68 Z592 68),(R Z4904 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1724,Z5678,Z1724,Z1724⟩,⟨(R Z2635 u59 59),Z7279,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3786⟩,⟨⟨Z935,(R (R Z5053 u79 79) u120 120),Z935,Z935⟩,⟨Z1950,Z6193,Z1950,Z1950⟩,⟨(R u53 Z2820 53),(R Z7470 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4112 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4606 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u95 Z1175 95),(R Z5309 u120 120),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2214 u59 59),Z6910,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3341⟩,⟨⟨(R u68 Z377 68),(R Z4787 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5497,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u48 Z2410 48),Z7125,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3585⟩,⟨⟨Z658,(R Z4940 u79 79),Z658,Z658⟩,⟨Z1813,(R Z5721 u120 120),Z1813,Z1813⟩,⟨(R Z2713 u120 120),(R Z7302 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3830⟩,⟨⟨(R u4 Z989 4),Z5086,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,(R Z6716 u16 16),Z1974,Z1974⟩,⟨Z2882,Z7512,Z2882,Z2882⟩,Z4165⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4693 u120 120),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u57 Z1248 57),Z5338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2261 48),(R Z6943 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3420⟩,⟨⟨(R u106 Z476 106),(R Z4823 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1531,Z5531,Z1531,Z1531⟩,⟨(R (R Z2449 u79 79) u112 112),Z7178,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3644⟩,⟨⟨Z720,(R Z4978 u79 79),Z720,Z720⟩,⟨(R u68 Z1851 68),Z5814,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z7374,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩,⟨⟨(R u117 Z1053 117),Z5133,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2012,Z6769,Z2012,Z2012⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7633,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4265,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),Z5147,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,(R Z6780 u16 16),Z2021,Z2021⟩,⟨Z3052,Z7665,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z212 65),Z4705,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z5358,Z1302,Z1302⟩,⟨Z2278,Z6976,Z2278,Z2278⟩,Z3451⟩,⟨⟨Z500,(R Z4846 u78 78),Z500,Z500⟩,⟨(R u96 Z1541 96),(R Z5555 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u48 Z2456 48),(R Z7192 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3674⟩,⟨⟨(R Z731 u31 31),(R (R Z4998 u79 79) u120 120),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u68 Z1860 68),Z5827,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7400 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4366,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,Z5190,Z1110,Z1110⟩,⟨Z2057,Z6821,Z2057,Z2057⟩,⟨(R u64 Z3174 64),Z7751,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4735 u78 78) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1367 u31 31) u59 59),Z5409,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7043,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3501⟩,⟨⟨(R u4 Z561 4),(R Z4891 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5583 u120 120),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2585,Z7234,Z2585,Z2585⟩,Z3738⟩,⟨⟨Z903,(R Z5033 u79 79),Z903,Z903⟩,⟨(R u117 Z1917 117),(R Z5865 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z7439 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4497 u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R Z5254 u120 120),Z1135,Z1135⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6871,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R u4 Z341 4),(R Z4765 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1439 96),(R Z5450 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2391 106),(R Z7079 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3547⟩,⟨⟨Z609,(R Z4913 u79 79),Z609,Z609⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨Z2666,Z7285,Z2666,Z2666⟩,Z3793⟩,⟨⟨Z967,Z5061,Z967,Z967⟩,⟨Z1962,Z6409,Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R Z7476 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4618,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),Z5319,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u123 Z2223 123),Z6929,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z4797 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1508,(R Z5504 u120 120),Z1508,Z1508⟩,⟨Z2415,Z7135,Z2415,Z2415⟩,Z3594⟩,⟨⟨Z669,(R Z4951 u79 79),Z669,Z669⟩,⟨(R u4 Z1822 4),(R Z5747 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u120 120),Z7333,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3860⟩,⟨⟨(R u68 Z1006 68),Z5099,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z6738,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7554,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4305,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,Z5167,Z1087,Z1087⟩,⟨Z2025,(R Z6785 u16 16),Z2025,Z2025⟩,⟨Z3072,Z7685,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z219 65),(R Z4717 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1328,(R Z5369 u120 120),Z1328,Z1328⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,Z3456⟩,⟨⟨Z515,(R Z4857 u78 78),Z515,Z515⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5562 u120 120),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z7197 u16 16),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3683⟩,⟨⟨(R u1 Z817 1),(R Z5004 u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1874 53),(R Z5833 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z7412 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4017 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4386,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨(R Z2079 u120 120),Z6827,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7806,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z302,(R (R Z4740 u78 78) u79 79),Z302,Z302⟩,⟨(R u123 (R u95 Z1386 95) 123),Z5415,(R u123 (R u95 Z1386 95) 123),(R u123 (R u95 Z1386 95) 123)⟩,⟨(R u48 Z2350 48),Z7057,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3528⟩,⟨⟨(R u68 Z580 68),(R Z4897 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1672 1),(R Z5659 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7250,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3763⟩,⟨⟨Z914,(R (R Z5043 u79 79) u120 120),Z914,Z914⟩,⟨Z1936,(R Z5870 u120 120),Z1936,Z1936⟩,⟨Z2806,(R Z7448 u16 16),Z2806,Z2806⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4510,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1155 u31 31),Z5283,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R u68 Z361 68),(R Z4770 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u31 31),(R Z5477 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u48 Z2403 48),Z7107,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3568⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4919 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1765,(R Z5698 u120 120),Z1765,Z1765⟩,⟨Z2677,(R Z7294 u16 16),Z2677,Z2677⟩,Z3801⟩,⟨⟨(R u4 Z973 4),Z5072,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z6541,Z1966,Z1966⟩,⟨(R u64 Z2868 64),(R Z7483 u16 16),(R u64 Z2868 64),(R u64 Z2868 64)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4642,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),Z5328,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,(R Z6935 u16 16),Z2233,Z2233⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R Z4810 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1518,Z5508,Z1518,Z1518⟩,⟨Z2420,Z7160,Z2420,Z2420⟩,Z3613⟩,⟨⟨(R Z674 u16 16),(R Z4963 u79 79),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u4 Z1831 4),Z5752,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7343,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3873⟩,⟨⟨(R u68 Z1013 68),Z5107,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2003,Z6748,Z2003,Z2003⟩,⟨(R u57 Z2951 57),Z7585,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4314,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R Z5179 u120 120),Z1097,Z1097⟩,⟨Z2029,(R Z6789 u16 16),Z2029,Z2029⟩,⟨(R u123 Z3088 123),Z7715,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z249,Z4724,Z249,Z249⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5393 u120 120),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2319,Z7017,Z2319,Z2319⟩,Z3467⟩,⟨⟨Z543,(R Z4874 u78 78),Z543,Z543⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5573 u120 120),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7205,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3718⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5011 u79 79),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u117 Z1900 117),(R Z5853 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7420 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4405 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1122,Z5219,Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6842,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7827,Z3211,Z3211⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4747 u78 78) u79 79) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1415 u32 32),Z5423,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2358,(R Z7069 u16 16),Z2358,Z2358⟩,Z3534⟩,⟨⟨(R u68 Z587 68),(R Z4901 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5675,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2613,Z7254,Z2613,Z2613⟩,Z3780⟩,⟨⟨Z922,(R Z5050 u79 79),Z922,Z922⟩,⟨Z1946,Z6061,Z1946,Z1946⟩,⟨(R u53 Z2817 53),(R Z7464 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4540 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u95 Z1164 95),Z5302,(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2207,(R Z6902 u16 16),Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u68 Z371 68),(R Z4783 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u95 Z1475 95),Z5487,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u48 Z2407 48),Z7116,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3579⟩,⟨⟨(R Z650 u78 78),(R Z4929 u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1789,(R Z5704 u120 120),Z1789,Z1789⟩,⟨Z2695,(R Z7299 u16 16),Z2695,Z2695⟩,Z3809⟩,⟨⟨(R u4 Z984 4),Z5080,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z6557,Z1971,Z1971⟩,⟨(R u64 Z2877 64),Z7501,(R u64 Z2877 64),(R u64 Z2877 64)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4685,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1231 u120 120),Z5334,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2242,(R Z6940 u16 16),Z2242,Z2242⟩,Z3412⟩,⟨⟨(R Z462 u42 42),(R Z4820 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1527 96),Z5527,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2441,(R Z7173 u16 16),Z2441,Z2441⟩,Z3639⟩,⟨⟨(R Z678 u16 16),(R (R Z4975 u79 79) u120 120),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u4 Z1837 4),(R Z5811 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z7358,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3878⟩,⟨⟨(R u53 Z1027 53),Z5113,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2009,Z6761,Z2009,Z2009⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7620,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4338,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5186,Z1102,Z1102⟩,⟨(R u48 Z2038 48),Z6802,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7727,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z270,Z4730,Z270,Z270⟩,⟨Z1343,(R Z5404 u120 120),Z1343,Z1343⟩,⟨Z2325,Z7028,Z2325,Z2325⟩,Z3495⟩,⟨⟨(R u4 Z548 4),(R Z4881 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5579,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7223,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3729⟩,⟨⟨Z887,(R Z5028 u79 79),Z887,Z887⟩,⟨(R u117 Z1909 117),Z5860,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z7430 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4414,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z5232,Z1126,Z1126⟩,⟨(R u106 Z2175 106),Z6846,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u95 Z3257 95),Z7840,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4752 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1427 96),Z5429,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2368,(R Z7075 u16 16),Z2368,Z2368⟩,Z3542⟩,⟨⟨Z595,(R Z4905 u79 79),Z595,Z595⟩,⟨(R Z1734 u42 42),Z5679,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2639 u59 59),Z7280,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3787⟩,⟨⟨Z938,(R Z5054 u79 79),Z938,Z938⟩,⟨Z1952,Z6253,Z1952,Z1952⟩,⟨(R u53 Z2821 53),(R Z7471 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4113 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4608 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,Z5310,Z1178,Z1178⟩,⟨(R Z2215 u59 59),Z6913,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3351⟩,⟨⟨(R u68 Z378 68),(R Z4791 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R u48 Z2411 48),Z7131,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3586⟩,⟨⟨Z659,(R Z4944 u79 79),Z659,Z659⟩,⟨Z1814,Z5723,Z1814,Z1814⟩,⟨(R Z2714 u120 120),(R Z7303 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3833⟩,⟨⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z6728,Z1975,Z1975⟩,⟨(R u57 Z2917 57),Z7516,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4694 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨(R Z2266 u42 42),(R Z6944 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3422⟩,⟨⟨(R u106 Z482 106),(R Z4824 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1533,(R Z5538 u120 120),Z1533,Z1533⟩,⟨(R (R Z2450 u79 79) u112 112),Z7185,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3647⟩,⟨⟨Z723,(R Z4991 u79 79),Z723,Z723⟩,⟨(R u68 Z1853 68),Z5815,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7385,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩,⟨⟨(R u117 Z1058 117),(R Z5134 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2013,Z6774,Z2013,Z2013⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7640,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4281,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z5161 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,(R Z6781 u16 16),Z2022,Z2022⟩,⟨(R u64 Z3069 64),Z7674,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4713 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,(R Z5359 u120 120),Z1305,Z1305⟩,⟨(R u106 Z2282 106),Z6979,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3452⟩,⟨⟨Z505,(R Z4847 u78 78),Z505,Z505⟩,⟨Z1544,Z5556,Z1544,Z1544⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z7194 u16 16),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3675⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4999 u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1862 68),(R Z5828 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7401 u16 16),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4373,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨Z2060,Z6823,Z2060,Z2060⟩,⟨Z3183,Z7756,Z3183,Z3183⟩⟩,⟨⟨Z281,(R (R Z4736 u78 78) u79 79),Z281,Z281⟩,⟨(R u95 Z1373 95),(R Z5412 u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7049,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3503⟩,⟨⟨(R u4 Z566 4),(R Z4893 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5584,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2598,Z7235,Z2598,Z2598⟩,Z3739⟩,⟨⟨Z908,(R Z5034 u79 79),Z908,Z908⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z7440 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4057 u79 79)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4498 u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1139,Z5257,Z1139,Z1139⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6872,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u4 Z346 4),(R Z4766 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1444,Z5451,Z1444,Z1444⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7080 u16 16),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3550⟩,⟨⟨Z615,(R Z4916 u79 79),Z615,Z615⟩,⟨Z1750,Z5686,Z1750,Z1750⟩,⟨Z2667,Z7287,Z2667,Z2667⟩,Z3794⟩,⟨⟨Z968,Z5065,Z968,Z968⟩,⟨Z1963,Z6453,Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R Z7477 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4121⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4633 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z5323 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R Z6932 u16 16),Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R Z4798 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1509,(R Z5505 u120 120),Z1509,Z1509⟩,⟨Z2417,Z7148,Z2417,Z2417⟩,Z3595⟩,⟨⟨Z670,(R Z4954 u79 79),Z670,Z670⟩,⟨(R u4 Z1825 4),(R Z5748 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z7337,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3861⟩,⟨⟨(R u68 Z1008 68),Z5100,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z6740,Z1995,Z1995⟩,⟨(R (R u57 Z2929 57) u59 59),Z7558,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5168 u120 120),Z1088,Z1088⟩,⟨Z2026,(R Z6786 u16 16),Z2026,Z2026⟩,⟨(R Z3076 u59 59),Z7691,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z225,(R Z4718 u120 120),Z225,Z225⟩,⟨Z1331,Z5370,Z1331,Z1331⟩,⟨Z2299,Z6995,Z2299,Z2299⟩,Z3458⟩,⟨⟨Z517,(R Z4858 u78 78),Z517,Z517⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5563,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u48 Z2465 48),(R Z7198 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3684⟩,⟨⟨(R u65 Z840 65),(R (R Z5008 u79 79) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),(R Z5834 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),(R Z7413 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4389,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,Z5205,Z1119,Z1119⟩,⟨(R (R Z2080 u112 112) u120 120),Z6829,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7818,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z303,(R (R Z4742 u78 78) u79 79),Z303,Z303⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u48 Z2351 48),Z7064,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3530⟩,⟨⟨(R u68 Z581 68),(R (R Z4898 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7251,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3775⟩,⟨⟨Z915,(R Z5044 u79 79),Z915,Z915⟩,⟨Z1937,(R Z5871 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R Z7449 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4512,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u95 Z1157 95),Z5289,(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2194,(R Z6886 u16 16),Z2194,Z2194⟩,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z4780 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u31 31),Z5478,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u48 Z2404 48),Z7108,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3570⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4920 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨Z2689,(R Z7295 u16 16),Z2689,Z2689⟩,Z3803⟩,⟨⟨(R u4 Z976 4),Z5073,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1967,Z6545,Z1967,Z1967⟩,⟨Z2869,(R Z7484 u16 16),Z2869,Z2869⟩,Z4133⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4646,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),Z5329,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u123 Z2234 123),(R Z6936 u16 16),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3382⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4811 u78 78),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1519,Z5521,Z1519,Z1519⟩,⟨Z2421,Z7161,Z2421,Z2421⟩,Z3620⟩,⟨⟨(R Z675 u16 16),(R Z4967 u79 79),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u4 Z1833 4),(R Z5792 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7350,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3875⟩,⟨⟨(R u68 Z1015 68),Z5110,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2005,(R Z6749 u16 16),Z2005,Z2005⟩,⟨(R u57 Z2953 57),Z7594,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5180,Z1098,Z1098⟩,⟨Z2030,(R Z6790 u16 16),Z2030,Z2030⟩,⟨Z3098,Z7719,Z3098,Z3098⟩⟩,⟨⟨Z250,Z4726,Z250,Z250⟩,⟨(R (R Z1339 u89 89) u122 122),Z5394,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2320,Z7019,Z2320,Z2320⟩,Z3488⟩,⟨⟨(R Z544 u79 79),(R Z4875 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u95 Z1590 95),Z5574,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7211,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩,⟨⟨Z864,(R Z5021 u79 79),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5855,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z7421 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,Z5221,Z1123,Z1123⟩,⟨(R u57 Z2100 57),Z6843,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3237 u31 31) u59 59),Z7834,(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4748 u78 78) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1419 u32 32),Z5426,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2362 48),(R Z7070 u16 16),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3538⟩,⟨⟨(R u68 Z589 68),(R Z4902 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,(R Z5676 u120 120),Z1712,Z1712⟩,⟨Z2623,Z7268,Z2623,Z2623⟩,Z3782⟩,⟨⟨Z928,(R (R Z5051 u79 79) u120 120),Z928,Z928⟩,⟨Z1948,Z6069,Z1948,Z1948⟩,⟨(R u53 Z2818 53),(R Z7468 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4106 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4546,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u95 Z1169 95),(R Z5307 u120 120),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2210 u59 59),Z6904,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3337⟩,⟨⟨(R u68 Z372 68),(R Z4784 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u95 Z1476 95),(R Z5495 u120 120),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u48 Z2408 48),Z7118,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3582⟩,⟨⟨(R Z651 u79 79),(R (R Z4933 u79 79) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1791,Z5706,Z1791,Z1791⟩,⟨Z2706,(R Z7300 u16 16),Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u4 Z986 4),(R Z5084 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z6561,Z1972,Z1972⟩,⟨Z2878,Z7502,Z2878,Z2878⟩,Z4157⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z5336 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2248 48),(R Z6941 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3413⟩,⟨⟨(R Z464 u42 42),(R Z4821 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1528 96),(R Z5528 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2444,Z7174,Z2444,Z2444⟩,Z3641⟩,⟨⟨Z716,(R Z4976 u79 79),Z716,Z716⟩,⟨(R u4 Z1838 4),(R Z5812 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z7359,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩,⟨⟨(R u53 Z1032 53),Z5114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,(R Z6764 u16 16),Z2010,Z2010⟩,⟨(R u123 (R u121 Z3028 121) 123),Z7624,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4354 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5187 u120 120),Z1105,Z1105⟩,⟨(R u48 Z2041 48),Z6803,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7730,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4732,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1349,Z5405,Z1349,Z1349⟩,⟨Z2330,Z7029,Z2330,Z2330⟩,Z3496⟩,⟨⟨(R u4 Z554 4),(R Z4882 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5580,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2560,Z7224,Z2560,Z2560⟩,Z3733⟩,⟨⟨Z888,(R Z5030 u79 79),Z888,Z888⟩,⟨(R u117 Z1911 117),Z5861,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),(R Z7431 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4417,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,Z5233,Z1127,Z1127⟩,⟨(R u106 Z2177 106),Z6859,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u64 Z3266 64),Z7846,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z334,(R Z4754 u78 78),Z334,Z334⟩,⟨(R u96 Z1431 96),Z5446,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2379 106),(R Z7076 u16 16),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3543⟩,⟨⟨Z599,(R Z4906 u79 79),Z599,Z599⟩,⟨Z1735,Z5682,Z1735,Z1735⟩,⟨(R u123 Z2644 123),Z7281,(R u123 Z2644 123),(R u123 Z2644 123)⟩,Z3789⟩,⟨⟨Z940,(R Z5055 u79 79),Z940,Z940⟩,⟨Z1954,(R Z6309 u16 16),Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z7472 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4114 u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4613,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5311,Z1182,Z1182⟩,⟨Z2220,Z6914,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u68 Z379 68),(R Z4793 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1505,(R Z5499 u120 120),Z1505,Z1505⟩,⟨Z2412,Z7132,Z2412,Z2412⟩,Z3589⟩,⟨⟨Z660,(R (R Z4948 u79 79) u120 120),Z660,Z660⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨(R Z2715 u120 120),(R Z7304 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3837⟩,⟨⟨(R u68 Z999 68),Z5090,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,(R Z6733 u16 16),Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z7519,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4696 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1290,Z5354,Z1290,Z1290⟩,⟨(R u106 Z2271 106),Z6953,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3424⟩,⟨⟨(R Z487 u78 78),(R Z4825 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1535,Z5540,Z1535,Z1535⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7189 u16 16),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3649⟩,⟨⟨(R (R Z728 u16 16) u31 31),(R Z4994 u79 79),(R (R Z728 u16 16) u31 31),(R (R Z728 u16 16) u31 31)⟩,⟨(R u68 Z1854 68),Z5816,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z7386,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩,⟨⟨(R u117 Z1059 117),Z5135,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2016,Z6775,Z2016,Z2016⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7649,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4297 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5162,Z1076,Z1076⟩,⟨Z2023,(R Z6782 u16 16),Z2023,Z2023⟩,⟨(R u64 Z3070 64),Z7675,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4714 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,Z5360,Z1310,Z1310⟩,⟨(R u106 Z2284 106),Z6980,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3454⟩,⟨⟨Z512,(R Z4848 u78 78),Z512,Z512⟩,⟨(R Z1551 u78 78),Z5560,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u48 Z2459 48),(R Z7195 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3677⟩,⟨⟨Z811,(R Z5000 u79 79),Z811,Z811⟩,⟨(R u68 Z1863 68),Z5830,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z7407 u16 16),Z2753,Z2753⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4374,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5192,Z1114,Z1114⟩,⟨(R (R Z2077 u112 112) u120 120),Z6825,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3204,Z7760,Z3204,Z3204⟩⟩,⟨⟨Z289,(R (R Z4737 u78 78) u79 79),Z289,Z289⟩,⟨(R u123 Z1376 123),(R Z5413 u120 120),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7050,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3505⟩,⟨⟨(R u68 Z574 68),(R (R Z4894 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5585,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2602,Z7236,Z2602,Z2602⟩,Z3741⟩,⟨⟨Z911,(R Z5035 u79 79),Z911,Z911⟩,⟨Z1925,Z5868,Z1925,Z1925⟩,⟨(R u117 Z2789 117),(R Z7441 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4060 u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4505,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1151 u31 31),(R Z5264 u120 120),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6874,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u4 Z347 4),(R Z4767 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5453,Z1447,Z1447⟩,⟨Z2401,Z7083,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z644,(R (R Z4917 u79 79) u120 120),Z644,Z644⟩,⟨(R u106 Z1755 106),(R Z5694 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z7290,Z2668,Z2668⟩,Z3799⟩,⟨⟨Z969,(R Z5069 u120 120),Z969,Z969⟩,⟨Z1964,Z6493,Z1964,Z1964⟩,⟨(R Z2857 u120 120),(R Z7479 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4125⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4634 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1210 96),Z5324,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u123 Z2225 123),(R Z6933 u16 16),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R Z4799 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨Z2418,Z7149,Z2418,Z2418⟩,Z3596⟩,⟨⟨Z671,(R Z4958 u79 79),Z671,Z671⟩,⟨(R u4 Z1827 4),(R Z5749 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z7340,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3866⟩,⟨⟨(R u68 Z1010 68),Z5101,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,Z6744,Z1998,Z1998⟩,⟨(R u57 Z2948 57),Z7575,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4309,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,Z5169,Z1090,Z1090⟩,⟨Z2027,(R Z6787 u16 16),Z2027,Z2027⟩,⟨(R u123 Z3086 123),Z7694,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z228,(R Z4720 u120 120),Z228,Z228⟩,⟨(R (R Z1336 u89 89) u122 122),Z5371,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2316,Z6998,Z2316,Z2316⟩,Z3462⟩,⟨⟨(R Z540 u79 79),(R (R Z4872 u78 78) u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5564,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u64 (R u48 Z2466 48) 64),(R Z7199 u16 16),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3686⟩,⟨⟨(R u65 Z843 65),(R Z5009 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z5835,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),(R Z7418 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4390,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z5210,Z1120,Z1120⟩,⟨(R (R Z2081 u112 112) u120 120),Z6835,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7820,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z317,(R (R Z4743 u78 78) u79 79),Z317,Z317⟩,⟨Z1397,Z5417,Z1397,Z1397⟩,⟨(R u48 Z2352 48),Z7065,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3531⟩,⟨⟨(R u68 Z583 68),(R (R Z4899 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),Z5662,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7252,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3776⟩,⟨⟨Z916,(R (R Z5047 u79 79) u120 120),Z916,Z916⟩,⟨Z1939,Z5872,Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R Z7450 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4524,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u95 Z1160 95),Z5290,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,Z3317⟩,⟨⟨(R u68 Z366 68),(R Z4781 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1472,(R Z5484 u120 120),Z1472,Z1472⟩,⟨(R u48 Z2405 48),Z7112,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3575⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4923 u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1787,(R Z5702 u120 120),Z1787,Z1787⟩,⟨Z2690,(R Z7296 u16 16),Z2690,Z2690⟩,Z3806⟩,⟨⟨(R u4 Z978 4),Z5074,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z6549,Z1968,Z1968⟩,⟨(R u64 Z2874 64),(R Z7486 u16 16),(R u64 Z2874 64),(R u64 Z2874 64)⟩,Z4141⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4648,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),Z5331,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u123 Z2235 123),(R Z6938 u16 16),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3384⟩,⟨⟨Z440,(R Z4812 u78 78),Z440,Z440⟩,⟨Z1520,Z5524,Z1520,Z1520⟩,⟨Z2438,Z7164,Z2438,Z2438⟩,Z3632⟩,⟨⟨(R Z676 u16 16),(R Z4973 u79 79),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u4 Z1834 4),Z5794,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7356,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3876⟩,⟨⟨(R u68 Z1016 68),(R Z5111 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2007,Z6751,Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z7595,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,Z5182,Z1100,Z1100⟩,⟨(R u48 Z2032 48),(R Z6791 u16 16),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7720,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z251,Z4728,Z251,Z251⟩,⟨(R Z1340 u122 122),Z5396,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2321,Z7023,Z2321,Z2321⟩,Z3489⟩,⟨⟨(R Z545 u79 79),(R Z4878 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u95 Z1594 95),Z5576,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7217,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩,⟨⟨Z882,(R (R Z5025 u79 79) u120 120),Z882,Z882⟩,⟨(R u117 Z1905 117),(R Z5857 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R Z7424 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4408 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,Z5229,Z1124,Z1124⟩,⟨(R u57 Z2102 57),Z6844,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u123 (R u95 Z3255 95) 123),Z7837,(R u123 (R u95 Z3255 95) 123),(R u123 (R u95 Z3255 95) 123)⟩⟩,⟨⟨Z330,(R (R Z4749 u78 78) u79 79),Z330,Z330⟩,⟨(R Z1420 u32 32),(R Z5427 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2363 48),(R Z7071 u16 16),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3539⟩,⟨⟨(R u68 Z590 68),(R Z4903 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1718,Z5677,Z1718,Z1718⟩,⟨(R Z2634 u59 59),Z7275,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3783⟩,⟨⟨Z932,(R (R Z5052 u79 79) u120 120),Z932,Z932⟩,⟨Z1949,Z6129,Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R Z7469 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4108 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4552,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u95 Z1172 95),(R Z5308 u120 120),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2212 u59 59),Z6907,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3339⟩,⟨⟨(R u68 Z373 68),(R Z4785 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u95 Z1487 95),Z5496,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u48 Z2409 48),Z7122,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3583⟩,⟨⟨Z657,(R Z4936 u79 79),Z657,Z657⟩,⟨Z1808,Z5717,Z1808,Z1808⟩,⟨Z2707,(R Z7301 u16 16),Z2707,Z2707⟩,Z3827⟩,⟨⟨(R u4 Z987 4),Z5085,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z6647,Z1973,Z1973⟩,⟨(R u64 Z2879 64),Z7509,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4690,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),Z5337,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2259 48),(R Z6942 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3417⟩,⟨⟨(R u106 Z470 106),(R (R Z4822 u78 78) u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1530 96),Z5529,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2448 u112 112),Z7176,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3642⟩,⟨⟨Z718,(R Z4977 u79 79),Z718,Z718⟩,⟨(R u68 Z1848 68),(R Z5813 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7360,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩,⟨⟨(R u53 Z1038 53),Z5127,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2011,Z6768,Z2011,Z2011⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7627,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4356 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R Z5188 u120 120),Z1107,Z1107⟩,⟨(R u48 Z2044 48),Z6815,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7745,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4733 u78 78) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1363 u31 31) u59 59),Z5407,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z2336,Z7031,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u4 Z555 4),(R Z4889 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5581 u120 120),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2582,Z7228,Z2582,Z2582⟩,Z3735⟩,⟨⟨Z897,(R Z5031 u79 79),Z897,Z897⟩,⟨(R u117 Z1913 117),(R Z5863 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z7432 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4049 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4481,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,Z5250,Z1128,Z1128⟩,⟨(R u106 Z2180 106),Z6866,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R u4 Z335 4),(R Z4756 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1433 96),Z5448,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2380 106),(R Z7077 u16 16),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3545⟩,⟨⟨Z602,(R Z4907 u79 79),Z602,Z602⟩,⟨(R Z1736 u42 42),(R Z5683 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u123 Z2647 123),Z7283,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3791⟩,⟨⟨Z941,(R Z5056 u79 79),Z941,Z941⟩,⟨Z1959,(R Z6333 u16 16),Z1959,Z1959⟩,⟨(R u117 Z2844 117),(R Z7474 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4614,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,Z5312,Z1186,Z1186⟩,⟨(R u123 Z2221 123),(R Z6917 u16 16),(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3353⟩,⟨⟨Z387,(R (R Z4795 u78 78) u120 120),Z387,Z387⟩,⟨Z1506,Z5500,Z1506,Z1506⟩,⟨Z2413,Z7133,Z2413,Z2413⟩,Z3591⟩,⟨⟨Z661,(R Z4949 u79 79),Z661,Z661⟩,⟨Z1816,(R Z5728 u120 120),Z1816,Z1816⟩,⟨Z2716,(R Z7305 u16 16),Z2716,Z2716⟩,Z3840⟩,⟨⟨(R u68 Z1002 68),Z5094,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7525,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4697,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z5355,Z1299,Z1299⟩,⟨(R u106 Z2272 106),Z6964,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3425⟩,⟨⟨Z493,(R Z4841 u78 78),Z493,Z493⟩,⟨(R u96 Z1537 96),Z5541,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7190 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3651⟩,⟨⟨(R (R Z729 u16 16) u31 31),(R Z4996 u79 79),(R (R Z729 u16 16) u31 31),(R (R Z729 u16 16) u31 31)⟩,⟨(R u68 Z1857 68),(R Z5824 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z7390,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3885⟩,⟨⟨(R u117 Z1062 117),Z5137,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2018,Z6776,Z2018,Z2018⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7661,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩,Z4252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22657 ok22657)
