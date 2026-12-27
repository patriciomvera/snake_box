import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s37711 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1148555359906676926) (lf 1022435874480783408) (lf 286725)) (node (lf 810742502000967812) (lf 1080958477629521964) (lf 1044926379994693664) (lf 810742502000967812)) (node (lf 4228358177) (lf 1135006072748081204) (lf 4228358177) (lf 4228358177)) (node (lf 51133398294605) (lf 1135009369001066554) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1646745) (lf 3375405) (lf 127558583386192) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 981884780365135877) (lf 8191210142822503530532) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 7600869300864496861228) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 8855473099850629562452) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5570207763) (lf 3408215) (lf 675618011578810382) (lf 5570207763)) (node (lf 33538930286629) (lf 981897977524863054) (lf 8560289146082511536176) (lf 33538930286629)) (node (lf 131406606491847) (lf 1144016568389681198) (lf 131406606491847) (lf 131406606491847)) (node (lf 9224444023323630321834) (lf 1130504671069667342) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550627467) (lf 3441023) (lf 8560117993903508357140) (lf 12550627467)) (node (lf 1531963) (lf 131948912345093) (lf 1044956066809086032) (lf 1531963)) (node (lf 9003002018649834291348) (lf 1144013269855141940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 1022438072027676698) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 3178761) (lf 1022438074040942648) (lf 1597575)) (node (lf 1035920284480454790) (lf 116557158711342) (lf 999900278654697504) (lf 1035920284480454790)) (node (lf 466977) (lf 1080966175754420282) (lf 466977) (lf 466977)) (node (lf 1810637) (lf 9371900864724097204300) (lf 1810637) (lf 1810637))) (node (node (lf 13624369291) (lf 3408183) (lf 6493929530858903093260) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 963872580610506757) (lf 8117396146029278461990) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 837764095402262572) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 9372026971011221946454) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981044251920580612) (lf 3318163) (lf 747675608838094862) (lf 10182981044251920580612)) (node (lf 103916265447589) (lf 963886877550231636) (lf 8560172056890246201400) (lf 103916265447589)) (node (lf 12396716465226540187664) (lf 119853479051310) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980484269) (lf 1022401787740766228) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832279693) (lf 94568604295212) (lf 82468741054486) (lf 14832279693)) (node (lf 9224227824150620029098) (lf 1144040757645852677) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 8855364996966898057270) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072821) (lf 124807857881120) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1613957) (lf 3178773) (lf 1022439173821022268) (lf 1613957)) (node (lf 11879653543) (lf 138547391594542) (lf 108857020432416) (lf 11879653543)) (node (lf 55531042054213) (lf 1144027565653999694) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038159) (lf 9372026965513663807564) (lf 14967038159) (lf 14967038159))) (node (node (lf 1171471) (lf 3359043) (lf 738667310071709708) (lf 1171471)) (node (lf 3288719405) (lf 927853682484691020) (lf 7010591507102250238000) (lf 3288719405)) (node (lf 51132458688525) (lf 9371900847131911159852) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404873) (lf 9298240003512342544486) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782145171) (lf 3342697) (lf 8117423154432903200782) (lf 118209782145171)) (node (lf 34638441930775) (lf 1144030862645379156) (lf 8560172059089269456956) (lf 34638441930775)) (node (lf 14698569923) (lf 8043618184630142189620) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 1022435872601735188) (lf 17114718439) (lf 17114718439))) (node (node (lf 122608365592719) (lf 131951999451141) (lf 8117414151631694954518) (lf 122608365592719)) (node (lf 103916399665325) (lf 810742501530304556) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564384981) (lf 1144014369366769718) (lf 14564384981) (lf 14564384981)) (node (lf 16376463576) (lf 1022421580024102948) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 598041) (lf 3293473) (lf 1130522266879852612) (lf 598041)) (node (lf 3959775267) (lf 1080962874132037637) (lf 7010555471708161441828) (lf 3959775267)) (node (lf 98531217821735768226848774) (lf 1144034162723766362) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967087321) (lf 9371981930616901648462) (lf 14967087321) (lf 14967087321))) (node (node (lf 3288473615) (lf 3539277) (lf 846753701128798220) (lf 3288473615)) (node (lf 92484965266054652776169490) (lf 1080976069681348684) (lf 7305766433879904206896) (lf 92484965266054652776169490)) (node (lf 1062962225558880396) (lf 837768490630152238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811051) (lf 1130507969470382092) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 3506547) (lf 1044916484389994516) (lf 10268893333)) (node (lf 105015642742935) (lf 119853479051269) (lf 8191246185913173721150) (lf 105015642742935)) (node (lf 119311307530437) (lf 9371873829932193398836) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990128) (lf 1022425977131155478) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11476983971) (lf 927836086473162757) (lf 7305793443383040573466) (lf 11476983971)) (node (lf 8523341871) (lf 113260301500462) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 8043735281518988918842) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389501021) (lf 124805710479398) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 286731) (lf 1040497) (lf 1022439173015715888) (lf 286731)) (node (lf 56628540153895) (lf 1135001673158066220) (lf 882802288551657504) (lf 56628540153895)) (node (lf 516153) (lf 954863187164561462) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 9371981919621785370682) (lf 14832853205) (lf 14832853205))) (node (node (lf 1006739467) (lf 3522861) (lf 639588115048153100) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1035927978913873974) (lf 8560262117887677497380) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 8855247897879028072492) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 9372026969911710318676) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3211609) (lf 738668406630514702) (lf 12013707411)) (node (lf 64324987297813) (lf 1035941170838618117) (lf 846777890384609336) (lf 64324987297813)) (node (lf 999912930287337614) (lf 1144026463994478638) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194637) (lf 882783598934523918) (lf 7584194637) (lf 7584194637))) (node (node (lf 120407194820755) (lf 3244417) (lf 7969840197942238478356) (lf 120407194820755)) (node (lf 94902964506261946789871642) (lf 138547391594596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 65427317923927) (lf 9372026952319524274228) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056371) (lf 137999849668640) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1044959920468590648) (lf 1335443)) (node (lf 1384489) (lf 119852807602181) (lf 103359462211616) (lf 1384489)) (node (lf 97322144410151951708749891) (lf 954875281792467020) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353237) (lf 9371909871923351961676) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887652990688889487364) (lf 3227961) (lf 738667307118886924) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 102263641899066) (lf 8117414160427787976742) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 9371783753541599313964) (lf 14698520779) (lf 14698520779)) (node (lf 1071984270166999238) (lf 1144034160576069722) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14295408787) (lf 3424613) (lf 7231916388498450808846) (lf 14295408787)) (node (lf 134702591025317) (lf 1035944469373550597) (lf 1044936275599687736) (lf 134702591025317)) (node (lf 6107603027) (lf 1144034160575987758) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 1022408384810631188) (lf 7584211047) (lf 7584211047))) (node (node (lf 120956615032972) (lf 100066162434102) (lf 7305658333195195957270) (lf 120956615032972)) (node (lf 9224227823600260169882) (lf 1135039056419192944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976533143) (lf 8855392018564662329398) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 124809065988128) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 581639) (lf 3293461) (lf 1130512370872401982) (lf 581639)) (node (lf 12416524453) (lf 819754097153851444) (lf 127550328799264) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 1035944473131794516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 9298113889528636407886) (lf 14966972575) (lf 14966972575))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 7231916387398939181068) (lf 81605370723237347941498886)) (node (lf 132503030833321) (lf 963882476215304197) (lf 8117396151526836600880) (lf 132503030833321)) (node (lf 51132727140365) (lf 8855419034664868462636) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145161) (lf 124807858315334) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026202252887867526) (lf 3457387) (lf 8191237152325639897102) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 117656804687958) (lf 8560181066288524214332) (lf 34638307581975)) (node (lf 48933972369429) (lf 9297996781644673400884) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913489) (lf 1044916485665652756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459918) (lf 138549069389948) (lf 1044917583902015510) (lf 999903581552459918)) (node (lf 139100906021037) (lf 927836091842150444) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384921) (lf 9298239977124063477814) (lf 14564384921) (lf 14564384921)) (node (lf 15571026104) (lf 1022438072698765348) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1187975) (lf 3457315) (lf 124807857963078) (lf 1187975)) (node (lf 12550774955) (lf 1135006070465789957) (lf 8117360116132747804708) (lf 12550774955)) (node (lf 127008023109831) (lf 139648580960356) (lf 127008023109831) (lf 127008023109831)) (node (lf 1818844) (lf 8043744303011894837332) (lf 1818844) (lf 1818844))) (node (node (lf 5435957261) (lf 3178833) (lf 855760900383555596) (lf 5435957261)) (node (lf 12148170899) (lf 1135019265344110668) (lf 8560145030894435418160) (lf 12148170899)) (node (lf 1695823) (lf 1144013269854748718) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 124803965648908) (lf 1941731) (lf 1941731))) (node (node (lf 14563877013) (lf 3187075) (lf 7305649324896429572116) (lf 14563877013)) (node (lf 855785096552431766) (lf 1035947770123173978) (lf 8191345265104976052286) (lf 855785096552431766)) (node (lf 121510599237829) (lf 9371900851529957670964) (lf 121510599237829) (lf 121510599237829)) (node (lf 958563) (lf 1022435872735952918) (lf 958563) (lf 958563))) (node (node (lf 1351717) (lf 954857687928700972) (lf 747687700647411744) (lf 1351717)) (node (lf 69823216672815) (lf 138549069316142) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825607806998102042) (lf 9371900854828492554298) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703836) (lf 1022418282294476848) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 1022421581366280248) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1144008872412823596) (lf 999895880608120864) (lf 88859811084653856798556166)) (node (lf 4094107697) (lf 1080963976731164726) (lf 4094107697) (lf 4094107697)) (node (lf 139103053766869) (lf 7822347340931912024140) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1812062219) (lf 3457327) (lf 639588118269378572) (lf 1812062219)) (node (lf 103915460059301) (lf 1135007170581987382) (lf 7010555472807673069606) (lf 103915460059301)) (node (lf 14564270277) (lf 7527091331768779194412) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 9371927891819419615318) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3342681) (lf 882783596853854222) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 1080977169327194190) (lf 7231979461982978293816) (lf 93091568007182266614972436)) (node (lf 8781650092016033906830) (lf 981901273039798318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 124804099866638) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618172539877081226) (lf 98965106622469) (lf 8191210134026410508308) (lf 8043618172539877081226)) (node (lf 94905178115550791936065562) (lf 139647037456484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641372183) (lf 8855274924974350483510) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126034062429536434) (lf 138001057775648) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 1089541) (lf 3244301) (lf 882808889312575548) (lf 1089541)) (node (lf 7046766631) (lf 9060515886) (lf 882809985133166624) (lf 7046766631)) (node (lf 13624729795) (lf 1080976071359070284) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 9298140910026889052236) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887797121270329483268) (lf 3473723) (lf 882782497342226444) (lf 9887797121270329483268)) (node (lf 25841409253391) (lf 1080966174210916410) (lf 8117423167627042734118) (lf 25841409253391)) (node (lf 13893197963) (lf 9298077842039919706156) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 9298239996915272777818) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 7231952417295469838350) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 1080980467727859796) (lf 7969849227131725791292) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 1135039055815114798) (lf 6107586579) (lf 6107586579)) (node (lf 7449927759) (lf 1022421578950361108) (lf 7449927759) (lf 7449927759))) (node (node (lf 120958896734348) (lf 113260301967438) (lf 792716003158392854) (lf 120958896734348)) (node (lf 8389107771) (lf 1144046255673950320) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962077846) (lf 8855401025763917086774) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523800631) (lf 124809468690464) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1630343) (lf 3227927) (lf 1130522266477199422) (lf 1630343)) (node (lf 15637881001) (lf 963869285364187188) (lf 6789149506826970382372) (lf 15637881001)) (node (lf 954875284611965060) (lf 981902377114878038) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 140202699612367) (lf 981897975176052814) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 711647915559436422) (lf 3227975) (lf 8191147079233580695564) (lf 711647915559436422)) (node (lf 1080961228892078224) (lf 981896877879017548) (lf 7231970450385677025328) (lf 1080961228892078224)) (node (lf 100344827885064449117683724) (lf 1080958476085919788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1007725) (lf 124803965255692) (lf 1007725) (lf 1007725))) (node (node (lf 2214797335) (lf 3375473) (lf 7969669061156398088212) (lf 2214797335)) (node (lf 105015777091763) (lf 1080981567373705302) (lf 8117540273311982485564) (lf 105015777091763)) (node (lf 48933972254741) (lf 8043699249423435006004) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 1022413882503069718) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1335331) (lf 139648581034110) (lf 1044919782924877850) (lf 1335331)) (node (lf 16980091053) (lf 94568604008492) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 8043699252721969889338) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 1022418281623388198) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3260709) (lf 1130524466037358662) (lf 1187973)) (node (lf 1417261) (lf 1144013269854748677) (lf 828752496758816804) (lf 1417261)) (node (lf 8486466157489772093574) (lf 1144046257351671920) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 981901273710936148) (lf 827491) (lf 827491))) (node (node (lf 9731956877) (lf 3293521) (lf 882782498147827724) (lf 9731956877)) (node (lf 12550824099) (lf 1144026464598868044) (lf 8560172052492199690288) (lf 12550824099)) (node (lf 61029271347279) (lf 1144014369366392878) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958115) (lf 1044959917515800588) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707979) (lf 3416479) (lf 6789194534027151147028) (lf 50031738707979)) (node (lf 3825639449) (lf 1135026961791287386) (lf 8560181070686570725444) (lf 3825639449)) (node (lf 134704738771093) (lf 9298122882434240004148) (lf 134704738771093) (lf 134704738771093)) (node (lf 974947) (lf 137999044313114) (lf 974947) (lf 974947))) (node (node (lf 55528894341157) (lf 981879285692973100) (lf 882795691481792544) (lf 55528894341157)) (node (lf 140200551833759) (lf 918833290633904180) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 9371909862027747311674) (lf 122610245066907) (lf 122610245066907)) (node (lf 9335178535360133824700) (lf 1130506872374657072) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1022425979412856888) (lf 1597573)) (node (lf 127004935774371) (lf 102263641554990) (lf 882806686598234144) (lf 127004935774371)) (node (lf 499761) (lf 927843788423544890) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 7896161338824648720460) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3424565) (lf 7231790286609372577804) (lf 10403045515)) (node (lf 103915728511117) (lf 918836587491065914) (lf 8560081975002093977638) (lf 103915728511117)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 65427989127239) (lf 8855473100950141190230) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1220629) (lf 3473755) (lf 7231862345302922264590) (lf 1220629)) (node (lf 101716973740197) (lf 1144027563976278094) (lf 8560145035292481929272) (lf 101716973740197)) (node (lf 62127843418185) (lf 981902372551442478) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980517101) (lf 1022439170734014478) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684845197) (lf 138547525812229) (lf 1044916484390387732) (lf 12684845197)) (node (lf 105016045559963) (lf 1135033558256893957) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 8043699250522946633782) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 138001460477984) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 565253) (lf 3211535) (lf 138001326407740) (lf 565253)) (node (lf 3825606697) (lf 131948911902725) (lf 891820483057057824) (lf 3825606697)) (node (lf 1613893) (lf 963883580558852174) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1144026463994675276) (lf 14967070935) (lf 14967070935))) (node (node (lf 11611021453) (lf 3375425) (lf 6125057699778824273932) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 1144016568860000314) (lf 990883183661285414) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9371873825534146887724) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 1144040757645852772) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84023517546404981246148614) (lf 3539303) (lf 846754800640425998) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 1135023663390621780) (lf 882808886426894396) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9297978767246163886132) (lf 14295916691) (lf 14295916691)) (node (lf 7449731119) (lf 1022425976996937748) (lf 7449731119) (lf 7449731119))) (node (node (lf 122608365592731) (lf 10604019717) (lf 8117396137233185439766) (lf 122608365592731)) (node (lf 4094074925) (lf 1144052852743716988) (lf 4094074925) (lf 4094074925)) (node (lf 1549287205854937112) (lf 9298140897932261146678) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16443580633) (lf 1022413883442593828) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 598021) (lf 3178785) (lf 1022425980218163268) (lf 598021)) (node (lf 3959791659) (lf 98964972798004) (lf 747687703466000420) (lf 3959791659)) (node (lf 56630687948871) (lf 119857371447386) (lf 56630687948871) (lf 56630687948871)) (node (lf 122609976598687) (lf 1135020364117344334) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 927828394254614662) (lf 3391821) (lf 8117396131735627300876) (lf 927828394254614662)) (node (lf 1466419) (lf 1035940071326973957) (lf 8117414165925346115632) (lf 1466419)) (node (lf 121509793800333) (lf 9371981911925203976236) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007727) (lf 1022408384273760268) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 3359091) (lf 846758097832902676) (lf 3825410069)) (node (lf 105015777091735) (lf 1135024762902249558) (lf 8117450202418946539582) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 9371864822732938641460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1022421579084578838) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87650737709102135901454371) (lf 819749699107340332) (lf 792718202181648410) (lf 87650737709102135901454371)) (node (lf 4228341807) (lf 98966650126382) (lf 4228341807) (lf 4228341807)) (node (lf 52233044189267) (lf 9371864826031473524794) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056411) (lf 1130507971215212582) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3227943) (lf 138003205521488) (lf 1253521)) (node (lf 33538393350157) (lf 918834388467810358) (lf 7231970443788607258660) (lf 33538393350157)) (node (lf 5436416071) (lf 1135001672419229740) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 9371927890719907987540) (lf 1892579) (lf 1892579))) (node (node (lf 1204243) (lf 3473749) (lf 8560262104693537964044) (lf 1204243)) (node (lf 31339638579221) (lf 963883575726948357) (lf 999895880608383024) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 981886979388424238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 137998239006734) (lf 1859787) (lf 1859787))) (node (node (lf 12550660251) (lf 3539325) (lf 792714903646765076) (lf 12550660251)) (node (lf 12416639129) (lf 1144034161180262490) (lf 8560262135479863541828) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 9298140896832749518900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 679987) (lf 1022420479841370138) (lf 679987) (lf 679987))) (node (node (lf 99517413499043) (lf 1035922481221517356) (lf 792724797103849504) (lf 99517413499043)) (node (lf 139650796044446) (lf 981883685417205812) (lf 139650796044446) (lf 139650796044446)) (node (lf 9224371956933029609626) (lf 9298140900131284402234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140203773386943) (lf 882802292242808880) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 548869) (lf 1148555359906676926) (lf 990888681689284656) (lf 548869)) (node (lf 810742502202318980) (lf 1135001672419213317) (lf 828759092217905184) (lf 810742502202318980)) (node (lf 516157) (lf 1144013272002838580) (lf 516157) (lf 516157)) (node (lf 68725718605909) (lf 1144016568390025274) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1646761) (lf 3440941) (lf 1130525566756962392) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 981884783385329718) (lf 8560172045895129923620) (lf 90673421184014633310388236)) (node (lf 7047028805) (lf 7822230229749414133804) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 9298194957620464107604) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812127763) (lf 3424599) (lf 6124994650483552600078) (lf 1812127763)) (node (lf 33538930286613) (lf 113256409186309) (lf 7010609525898806263864) (lf 33538930286613)) (node (lf 122609439662223) (lf 954875276826345518) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 1022420479036063758) (lf 1941613) (lf 1941613))) (node (node (lf 14698111115) (lf 3473791) (lf 7010609506107596963860) (lf 14698111115)) (node (lf 34638710399003) (lf 131950321729636) (lf 1044957166320730192) (lf 34638710399003)) (node (lf 1761367) (lf 9298194940028278063156) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1044959918455324698) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 3211529) (lf 1130524465097834552) (lf 1204363)) (node (lf 8486322021408760414342) (lf 116557292929070) (lf 1044936275599491104) (lf 8486322021408760414342)) (node (lf 401441) (lf 1135009371282964538) (lf 401441) (lf 401441)) (node (lf 2072797) (lf 8043744298613848326220) (lf 2072797) (lf 2072797))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 7231799293808627335180) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 981886979388424197) (lf 8560118003799113007142) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 8486340038001930223660) (lf 6107521035) (lf 6107521035)) (node (lf 108203214755541699262988326) (lf 9372081014206750490710) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 8117315068041846112270) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 981901273039798277) (lf 8560181064089500958776) (lf 103916265447573)) (node (lf 12396716465226405969936) (lf 1035947767908483118) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906480301) (lf 124804502126612) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832607381) (lf 10604290094) (lf 972859988789952534) (lf 14832607381)) (node (lf 9224227824150620029082) (lf 1144040758115811430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 9298086854736732602422) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 138001997414432) (lf 2007253) (lf 2007253)))) (node (node (node (lf 122887) (lf 3195157) (lf 1044959920737026108) (lf 122887)) (node (lf 12416524455) (lf 138547525812270) (lf 1044943972181000224) (lf 12416524455)) (node (lf 55531042086981) (lf 963886879093735508) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 9372081008709192351820) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863536651) (lf 3424579) (lf 8560027917512914272268) (lf 43433863536651)) (node (lf 62125695688749) (lf 954875276826345477) (lf 7231952435987167510576) (lf 62125695688749)) (node (lf 51132727140421) (lf 8855401020266358947884) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404841) (lf 9372026979807314968678) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782210711) (lf 3359083) (lf 8191210130727875624974) (lf 118209782210711)) (node (lf 65425170178103) (lf 981902372551442437) (lf 891816085681651772) (lf 65425170178103)) (node (lf 14698569875) (lf 837768493448773684) (lf 14698569875) (lf 14698569875)) (node (lf 16040911055) (lf 1022438071625023508) (lf 16040911055) (lf 16040911055))) (node (node (lf 855771350710796430) (lf 131951999623280) (lf 8117423158830949711894) (lf 855771350710796430)) (node (lf 12685107381) (lf 819749700785061932) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 8855473083357955145782) (lf 14564384981) (lf 14564384981)) (node (lf 16376463544) (lf 1130507971080994852) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 598057) (lf 3326241) (lf 1022438074846249028) (lf 598057)) (node (lf 3959775243) (lf 1080962875541815348) (lf 7231916400593078714404) (lf 3959775243)) (node (lf 127007486189767) (lf 126454441230436) (lf 127007486189767) (lf 127007486189767)) (node (lf 14899970264) (lf 9298239990318203011150) (lf 14899970264) (lf 14899970264))) (node (node (lf 5435957263) (lf 3408207) (lf 8191201122429109239820) (lf 5435957263)) (node (lf 12282405043) (lf 1080976069815566412) (lf 855780691592855600) (lf 12282405043)) (node (lf 1062970472097464460) (lf 981883680853491758) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 614443) (lf 1022424876948422668) (lf 614443) (lf 614443))) (node (node (lf 12416393367) (lf 3539315) (lf 6125057704176870785044) (lf 12416393367)) (node (lf 855785096552530086) (lf 119855693725786) (lf 990896377800818750) (lf 855785096552530086)) (node (lf 119311307530389) (lf 954862083760619572) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124957360) (lf 1130512368188047382) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013854883) (lf 927836090164428844) (lf 8191237158922709663770) (lf 12013854883)) (node (lf 34638576148527) (lf 116558836432942) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961242) (lf 8486457139288823463994) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389500989) (lf 137999850012710) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 548875) (lf 1024113) (lf 1044959919931719728) (lf 548875)) (node (lf 56628003266595) (lf 1144008871808172037) (lf 891809487940616224) (lf 56628003266595)) (node (lf 4228259873) (lf 981884784928833590) (lf 4228259873) (lf 4228259873)) (node (lf 14832853197) (lf 9298239979323086733370) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812045835) (lf 3359023) (lf 6051171644292049518604) (lf 1812045835)) (node (lf 97318390292645) (lf 1080963975053443126) (lf 8560280132286187012132) (lf 97318390292645)) (node (lf 13490512069) (lf 9297969755648862617644) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 9372081013107238862932) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3227993) (lf 792711602964267022) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 1035941173053407310) (lf 8117414170323392626744) (lf 93089501971846011145191444)) (node (lf 1071970524325265550) (lf 1080977167783411758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194605) (lf 1022424877082640398) (lf 7584194605) (lf 7584194605))) (node (node (lf 102815008776331) (lf 3277185) (lf 8117414150532183326740) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 138547525812324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775720983) (lf 9372080995515052818484) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 124806381305888) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1022421581634715708) (lf 1597587)) (node (lf 2751782949) (lf 119855693643822) (lf 990895278289027104) (lf 2751782949)) (node (lf 13356277955) (lf 963882481047224396) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 981896875664425036) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 792710503452639244) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 1035930177802911802) (lf 7231979452087373643814) (lf 34637904994343)) (node (lf 13758980235) (lf 7822338316140471222316) (lf 13758980235) (lf 13758980235)) (node (lf 1071984270166999206) (lf 8855473103149164445786) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 117110136283283) (lf 3457381) (lf 792711605111881742) (lf 117110136283283)) (node (lf 134702591025301) (lf 1035944471454072916) (lf 8560280143281303289912) (lf 134702591025301)) (node (lf 6107619411) (lf 138546787418158) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 1022413882368851988) (lf 7584211023) (lf 7584211023))) (node (node (lf 120958896783508) (lf 102265185689658) (lf 8117315072439892623382) (lf 120958896783508)) (node (lf 1548349) (lf 1135039055815114759) (lf 1548349) (lf 1548349)) (node (lf 999917878962176198) (lf 9298113876334496874550) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16443416757) (lf 138003205521440) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1171591) (lf 3326229) (lf 124807321092158) (lf 1171591)) (node (lf 15637749925) (lf 837768490630152197) (lf 1044956066809085984) (lf 15637749925)) (node (lf 918844288368394372) (lf 1080980469405581396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587295) (lf 9371900865823608832078) (lf 17114587295) (lf 17114587295))) (node (node (lf 9961593105863934074886) (lf 3342661) (lf 7305703363693911605260) (lf 9961593105863934074886)) (node (lf 132503030833297) (lf 963882479369502796) (lf 8191183127821809025072) (lf 132503030833297)) (node (lf 51132458639373) (lf 9298140892434703007788) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145129) (lf 1130481581190922252) (lf 16175145129) (lf 16175145129))) (node (node (lf 7896026205551489900678) (lf 3506539) (lf 990869989521752078) (lf 7896026205551489900678)) (node (lf 65425170161703) (lf 1035945571099918422) (lf 990895278289190972) (lf 65425170161703)) (node (lf 46734814781461) (lf 9371783757939645825076) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194641) (lf 124804636344342) (lf 7584194641) (lf 7584194641))) (node (node (lf 999903581552427150) (lf 138549069406332) (lf 8560280124589605617686) (lf 999903581552427150)) (node (lf 16980091067) (lf 954857689606422572) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 9372026953419035902006) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 1022439172210409508) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1253511) (lf 3178789) (lf 138001997496390) (lf 1253511)) (node (lf 12550758563) (lf 1135006071070359604) (lf 8560081973902582349860) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 1080990365010231398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1818840) (lf 8855401042256591503444) (lf 1818840) (lf 1818840))) (node (node (lf 3288604689) (lf 3211601) (lf 8117423153333391573004) (lf 3288604689)) (node (lf 12550856883) (lf 1144026463994478597) (lf 7305793455477668479024) (lf 12550856883)) (node (lf 44535523139599) (lf 837769590141796398) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056429) (lf 137998105182220) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 3219847) (lf 738671708118220820) (lf 14564139161)) (node (lf 855784546461073558) (lf 1080983764853276677) (lf 8560289153779092930622) (lf 855784546461073558)) (node (lf 121510599237781) (lf 8043744285419708792884) (lf 121510599237781) (lf 121510599237781)) (node (lf 958547) (lf 1022438071759241238) (lf 958547) (lf 958547))) (node (node (lf 55528894275619) (lf 954857688062918700) (lf 792723697592205344) (lf 55528894275619)) (node (lf 105015911309471) (lf 139648580960302) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610379350219) (lf 8043744288718243676218) (lf 122610379350219) (lf 122610379350219)) (node (lf 1139548161054703804) (lf 1130504673351368752) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1130507972423172152) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 98964972404782) (lf 1044931877552914464) (lf 88859811120682653817520134)) (node (lf 4094107681) (lf 1135007172259708982) (lf 4094107681) (lf 4094107681)) (node (lf 14832853205) (lf 8043708269816829296716) (lf 14832853205) (lf 14832853205))) (node (node (lf 9597722763) (lf 3522863) (lf 8190993956846249820172) (lf 9597722763)) (node (lf 103915728511141) (lf 1135007170716205110) (lf 7231916401692590342182) (lf 103915728511141)) (node (lf 15638012101) (lf 7896026213243641315372) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1080981565830103126) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3359067) (lf 78070694543374) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1135020364117164037) (lf 855785089639366712) (lf 93091568025196665124454420)) (node (lf 62127843434573) (lf 1080980466318344238) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 137998239399950) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094669) (lf 119855827861509) (lf 8117450179329202356244) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 1080990361923141637) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 9297996782744185028662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 124807186710560) (lf 2007157) (lf 2007157)))) (node (node (node (lf 106501) (lf 3260685) (lf 1022425979681292348) (lf 106501)) (node (lf 3288670245) (lf 126450682675205) (lf 104458973855776) (lf 3288670245)) (node (lf 14161600707) (lf 1135019266887614540) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 9371927886321861476428) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9731940491) (lf 3506491) (lf 76971182915596) (lf 9731940491)) (node (lf 34637770711055) (lf 1135009369605242938) (lf 8191210143922015158310) (lf 34637770711055)) (node (lf 14698504387) (lf 9371864818334892130348) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 9372026973210245202010) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1237015) (lf 3408231) (lf 828740402130911246) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1080980467862077524) (lf 8117423179721670639676) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1144046255204073518) (lf 14430150867) (lf 14430150867)) (node (lf 7449927727) (lf 1130507970007253012) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014032031895) (lf 116558836850772) (lf 8117360108436166410262) (lf 105014032031895)) (node (lf 33539064504365) (lf 1144046255204073479) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777753) (lf 9298122883533751631926) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 138003608223776) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335879) (lf 3277079) (lf 990896378270679102) (lf 335879)) (node (lf 1400875) (lf 981883680853491717) (lf 6936723459416915230756) (lf 1400875)) (node (lf 1630279) (lf 1080981568917209174) (lf 1630279) (lf 1630279)) (node (lf 122610245034143) (lf 8855419053356566134862) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 7600770206283894702214) (lf 3260743) (lf 8560081960708442816524) (lf 7600770206283894702214)) (node (lf 131953275011216) (lf 112156897542149) (lf 7305757426680649449520) (lf 131953275011216)) (node (lf 100344827939109294114947084) (lf 1135001672419672108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 137998104789004) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 3408241) (lf 738671705165398036) (lf 3825410071)) (node (lf 101717107957927) (lf 1135024762163740677) (lf 8560280145480326545468) (lf 101717107957927)) (node (lf 51132995510293) (lf 918833286741590068) (lf 51132995510293) (lf 51132995510293)) (node (lf 7583965233) (lf 1022418280549646358) (lf 7583965233) (lf 7583965233))) (node (node (lf 2617548835) (lf 94566925844524) (lf 6789194537325686030362) (lf 2617548835)) (node (lf 1135011022429913260) (lf 1080958479173025836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777865) (lf 8486421110491804434490) (lf 1777865) (lf 1777865)) (node (lf 1007675) (lf 1022420480646676518) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3309861) (lf 1022439174492110918) (lf 1253509)) (node (lf 24741897609229) (lf 1144013270325116980) (lf 8117396144929766834212) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 1144052854421438588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 8486484175180238897236) (lf 843875) (lf 843875))) (node (node (lf 11879456911) (lf 3342673) (lf 8117450174931155845132) (lf 11879456911)) (node (lf 12550824083) (lf 954876376337989637) (lf 891809488611885104) (lf 12550824083)) (node (lf 52232238784527) (lf 918836583665713198) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056431) (lf 1130484879860072462) (lf 2056431) (lf 2056431))) (node (node (lf 1270046982567772170) (lf 3441021) (lf 6936768486617095995412) (lf 1270046982567772170)) (node (lf 11511025036863824265240) (lf 1135026961925505114) (lf 972885277557784644) (lf 11511025036863824265240)) (node (lf 121510330671253) (lf 9371909858729212428340) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 1022407285701640218) (lf 974931) (lf 974931))) (node (node (lf 88253503491431971867082756) (lf 94564711235589) (lf 90165322481696) (lf 88253503491431971867082756)) (node (lf 105015844192414) (lf 927840489888661556) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245001371) (lf 981886980059775034) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 855780692867924016) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1130512370469748792) (lf 1138823)) (node (lf 127005875314855) (lf 112159112134702) (lf 891813885987192864) (lf 127005875314855)) (node (lf 499745) (lf 954865386187817018) (lf 499745) (lf 499745)) (node (lf 16980353237) (lf 8486457149184428113996) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3473717) (lf 666609716033650700) (lf 11476787339)) (node (lf 130304812916909) (lf 927843786745823290) (lf 6936804525309719674918) (lf 130304812916909)) (node (lf 5302231115) (lf 9297978762848117375020) (lf 5302231115) (lf 5302231115)) (node (lf 65427989127207) (lf 9298194958719975735382) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 46732801122323) (lf 3490139) (lf 738668409583337486) (lf 46732801122323)) (node (lf 101716973740181) (lf 1144027564110495822) (lf 7305793459875714990136) (lf 101716973740181)) (node (lf 62127843418129) (lf 1080981565829988398) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177933) (lf 1130525561790906382) (lf 16175177933) (lf 16175177933))) (node (node (lf 14832328845) (lf 138547391594503) (lf 7231817313704694988822) (lf 14832328845)) (node (lf 103916399648923) (lf 1135033558861054054) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748167) (lf 8855355989767643299894) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 124807723647008) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1155205) (lf 3244303) (lf 1022435875286089788) (lf 1155205)) (node (lf 7046832169) (lf 131950321729582) (lf 107757508788256) (lf 7046832169)) (node (lf 55530505150531) (lf 981897979068366926) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070927) (lf 9298194953222417596492) (lf 14967070927) (lf 14967070927))) (node (node (lf 13758505101) (lf 3440961) (lf 6936714439023520940044) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 1144016568389681159) (lf 999890383050244134) (lf 91277957943850287122137102)) (node (lf 44535388921925) (lf 8043735273822407524396) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960348811304) (lf 1135039055815114852) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10256777044238889312262) (lf 3211625) (lf 8191201123528620867598) (lf 10256777044238889312262)) (node (lf 9002857885867424645268) (lf 1144030862041055237) (lf 7969876248729490063420) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 9371765743541136310324) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 1130512368053829652) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014031999119) (lf 10604290148) (lf 8560117995003019984918) (lf 105014031999119)) (node (lf 8389107765) (lf 1144052852273938439) (lf 8389107765) (lf 8389107765)) (node (lf 12691760790363645214744) (lf 9371927874227233570870) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443580601) (lf 1022418281489170468) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 204817) (lf 3211553) (lf 124807723745348) (lf 204817)) (node (lf 3020251147) (lf 1035926877187244037) (lf 8560036937906308562980) (lf 3020251147)) (node (lf 98530627489893313900199942) (lf 1035947771666677850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579551) (lf 1144027563506303054) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1187857) (lf 3440973) (lf 8560117989505461846028) (lf 1187857)) (node (lf 3691421747) (lf 1035940073407561804) (lf 8191201142220318539824) (lf 3691421747)) (node (lf 130305886822541) (lf 9298239971626505338924) (lf 130305886822541) (lf 130305886822541)) (node (lf 909387) (lf 1022413881831981068) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 3391859) (lf 882786895388737556) (lf 5972893717)) (node (lf 101717107859607) (lf 1144031961552699397) (lf 8191237178713918963774) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 8043708256622689763380) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507124990184) (lf 1130507970141470742) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11208532131) (lf 837764097616855084) (lf 8117360110635189665818) (lf 11208532131)) (node (lf 8523341883) (lf 100066161770542) (lf 8523341883) (lf 8523341883)) (node (lf 52233044189211) (lf 8855364999165921312826) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056379) (lf 1022424878693253158) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3260711) (lf 120952923586640) (lf 1384593)) (node (lf 33538124849165) (lf 927841587856785462) (lf 846766895268331556) (lf 33538124849165)) (node (lf 5973286983) (lf 1144008871808188460) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 1080980466318475348) (lf 1859779) (lf 1859779))) (node (node (lf 1543675923) (lf 3490133) (lf 6051198666989325418510) (lf 1543675923)) (node (lf 33538661834789) (lf 963883579015348302) (lf 1044931877553176624) (lf 33538661834789)) (node (lf 100949364644900102929465358) (lf 102261292744750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 1130493675953225742) (lf 1859755) (lf 1859755))) (node (node (lf 14698143899) (lf 3359103) (lf 8117360107336654782484) (lf 14698143899)) (node (lf 12416622761) (lf 126450683117573) (lf 8560280149878373056580) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 9371927873127721943092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111830139851395718072385586) (lf 1022421579353014298) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6641602578041397330052) (lf 1035922481355735084) (lf 855775192826560544) (lf 6641602578041397330052)) (node (lf 139650796011678) (lf 98966650519604) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224362949183415074970) (lf 9371927876426256826426) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511707358) (lf 96763667677232) (lf 140204511707358) (lf 140204511707358)))))) (node (node (node (node (node (lf 90119) (lf 8523849841) (lf 1022438073504071728) (lf 90119)) (node (lf 1368103) (lf 1135001673023848492) (lf 846773490995822624) (lf 1368103)) (node (lf 4228325425) (lf 837769596852715574) (lf 4228325425) (lf 4228325425)) (node (lf 68725718605901) (lf 8855473085556978401338) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7379454317793767374980) (lf 3457325) (lf 1044959922884509788) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 100062269456389) (lf 990882084149657636) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 8043591158634331406380) (lf 5973352521) (lf 5973352521)) (node (lf 59930162274341) (lf 9371981933915436531796) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10134659219) (lf 3473751) (lf 7305586271203111387150) (lf 10134659219)) (node (lf 31339638464533) (lf 113258623959118) (lf 7231970454783723536440) (lf 31339638464533)) (node (lf 131405532684431) (lf 981896874993221678) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194661) (lf 1130506870092955662) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698373275) (lf 3506559) (lf 7231970434992514236436) (lf 14698373275)) (node (lf 34638576050203) (lf 131950455947364) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232775721043) (lf 9371981916323250487348) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056419) (lf 124805575901216) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335435) (lf 3227913) (lf 1022439173552586808) (lf 1335435)) (node (lf 1035927981128999046) (lf 117656670355502) (lf 882808885621522464) (lf 1035927981128999046)) (node (lf 11806195463340117327904) (lf 1144016570537721914) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 139103053717709) (lf 8855401037858544992332) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1155085) (lf 3473719) (lf 675616915288408076) (lf 1155085)) (node (lf 8707709976289488486540) (lf 981886982274367546) (lf 7010609516003201613862) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 8855274919476792344620) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 1080983764853358682) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10182981059645284720644) (lf 3375461) (lf 6936768483318561112078) (lf 10182981059645284720644)) (node (lf 134702859493557) (lf 116554944118789) (lf 990893079265935416) (lf 134702859493557)) (node (lf 1728595) (lf 1080983764853276718) (lf 1728595) (lf 1728595)) (node (lf 1135039063399170220) (lf 137998641659924) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14832607373) (lf 10604306478) (lf 1044917583901622294) (lf 14832607373)) (node (lf 9224227824150619963546) (lf 1144040758250029158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631447) (lf 9371873831031705026614) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 15234367520) (lf 2007221) (lf 2007221)))) (node (node (node (lf 188423) (lf 3227925) (lf 1022424880303865918) (lf 188423)) (node (lf 15637749927) (lf 139646903238702) (lf 120952453726240) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 981901277603250260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 8043735292514105196622) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448974183116652550) (lf 3457347) (lf 747674509326467084) (lf 9961448974183116652550)) (node (lf 7583703087) (lf 954875280114745420) (lf 7305739412282139934768) (lf 7583703087)) (node (lf 44535388872717) (lf 9298122878036193493036) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 9372081023002843512934) (lf 15638257865) (lf 15638257865))) (node (node (lf 6715326495144419672198) (lf 3391851) (lf 7305793436785970806798) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 981902375571374166) (lf 8117459208518689669180) (lf 31339772698647)) (node (lf 8043744303020015894674) (lf 8486340042399976734772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718415) (lf 1022439171136667668) (lf 17114718415) (lf 17114718415))) (node (node (lf 999886538786652302) (lf 131951999639664) (lf 8191210135125922136086) (lf 999886538786652302)) (node (lf 139100906021045) (lf 837764099294576684) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777879) (lf 9298194941127789690934) (lf 1777879) (lf 1777879)) (node (lf 16376332472) (lf 1022424878559035428) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 79791760605869320014184452) (lf 3359011) (lf 1022439174357893188) (lf 79791760605869320014184452)) (node (lf 90067113590792198824411146) (lf 1080962874132037639) (lf 7305703376888051138596) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 131951999451236) (lf 127008023060679) (lf 127008023060679)) (node (lf 14899970264) (lf 9372026966613175435342) (lf 14899970264) (lf 14899970264))) (node (node (lf 2214731789) (lf 3440975) (lf 8560136003903971360780) (lf 2214731789)) (node (lf 12550840499) (lf 1135019264605519877) (lf 8117423173124600873008) (lf 12550840499)) (node (lf 8707854107422429315212) (lf 98962757812270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 882782501033508876) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877015) (lf 3252619) (lf 6493992585651732906004) (lf 14563877015)) (node (lf 855785096552530070) (lf 1035947767908483077) (lf 999903577189777470) (lf 855785096552530070)) (node (lf 121510330785989) (lf 8855392017465150701620) (lf 121510330785989) (lf 121510330785989)) (node (lf 132506990739632) (lf 124804636737558) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12013887651) (lf 927836090298646572) (lf 990876586591518746) (lf 12013887651)) (node (lf 69823216705591) (lf 119857371365422) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357895706) (lf 8855392020763685584954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389369917) (lf 1022435873809694758) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 286739) (lf 211114689265776) (lf 1022420481854636088) (lf 286739)) (node (lf 56628540203047) (lf 1144008872278605868) (lf 96762392346656) (lf 56628540203047)) (node (lf 516145) (lf 100066162147382) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 9372026955618059157562) (lf 16980353243) (lf 16980353243))) (node (node (lf 2885787659) (lf 3408175) (lf 7231763265011608305676) (lf 2885787659)) (node (lf 103915728511147) (lf 1080963975187660854) (lf 6789194543922755797030) (lf 103915728511147)) (node (lf 14564270279) (lf 9371756731943835041836) (lf 14564270279) (lf 14564270279)) (node (lf 107598382910851810972958756) (lf 8855419057754612645974) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403111059) (lf 3277145) (lf 828740400520101902) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1080977167783411717) (lf 8191201146618365050936) (lf 93091568025198314593337380)) (node (lf 1071978770998050958) (lf 1135020364117164078) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389501029) (lf 1130511268139532302) (lf 8389501029) (lf 8389501029))) (node (node (lf 120407194820747) (lf 3309953) (lf 8560136008302017871892) (lf 120407194820747)) (node (lf 94905178124558541550665754) (lf 139646433263621) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106488855) (lf 7822257256844736544822) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 138000520839200) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 3178765) (lf 1130507972691607612) (lf 1597603)) (node (lf 3288670247) (lf 119855827861550) (lf 999902477677985824) (lf 3288670247)) (node (lf 13624713411) (lf 981896879556739148) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8486484170782192386124) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 828739301008474124) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1080966172666970117) (lf 7305766428382346068006) (lf 26941189316623)) (node (lf 13893198019) (lf 8043699245025388494892) (lf 13893198019) (lf 13893198019)) (node (lf 1071983720075411622) (lf 9298194960918998990938) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12147957909) (lf 3506533) (lf 8117360104038119899150) (lf 12147957909)) (node (lf 103915996881045) (lf 1035944471588290644) (lf 7231979464182001549372) (lf 103915996881045)) (node (lf 5839151171) (lf 139646433263662) (lf 5839151171) (lf 5839151171)) (node (lf 7584210991) (lf 1022418280415428628) (lf 7584210991) (lf 7584210991))) (node (node (lf 120958896783500) (lf 112160789856261) (lf 6789194535126662774806) (lf 120958896783500)) (node (lf 4094124085) (lf 1135039056553410672) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176150) (lf 9371900852629469298742) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800679) (lf 124809334456352) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1237127) (lf 3162391) (lf 138001460625470) (lf 1237127)) (node (lf 12416589993) (lf 927840488345157684) (lf 1044957166320730144) (lf 12416589993)) (node (lf 954873085387358340) (lf 1135023664934125652) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140202699612375) (lf 8855401038958056620110) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 113810124972175) (lf 3162439) (lf 792710505600253964) (lf 113810124972175)) (node (lf 97318323159184) (lf 963882479503720524) (lf 8560118009296671146032) (lf 97318323159184)) (node (lf 59928551661581) (lf 9371927868729675431980) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 1022398488668962828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1253401) (lf 3539307) (lf 675621310113693716) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1080981565829988357) (lf 999902477678149692) (lf 93696104730989123407855654)) (node (lf 51133264076869) (lf 7600977391653600460852) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161873) (lf 137998775877654) (lf 7584161873) (lf 7584161873))) (node (node (lf 8191210140077751713934) (lf 139648580960261) (lf 792718200034033690) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 963864888861179948) (lf 12685058221) (lf 12685058221)) (node (lf 1777877) (lf 9372080996614564446262) (lf 1777877) (lf 1777877)) (node (lf 1024123) (lf 1044959919126413348) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3195173) (lf 1022435875957178438) (lf 1384583)) (node (lf 12550758539) (lf 1135006070465789959) (lf 7231952429390097743908) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 1135033560538775654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1802456) (lf 9298122900026426048596) (lf 1802456) (lf 1802456))) (node (node (lf 5436088337) (lf 3244369) (lf 8191210129628363997196) (lf 5436088337)) (node (lf 12282388643) (lf 1144026464464650316) (lf 882802289357127728) (lf 12282388643)) (node (lf 52232238784583) (lf 918834384642424878) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 1022435872064864268) (lf 1941707) (lf 1941707))) (node (node (lf 1269787) (lf 3375485) (lf 8560027921910960783380) (lf 1269787)) (node (lf 1515577) (lf 1080983766262743130) (lf 891820483728162884) (lf 1515577)) (node (lf 134704738771141) (lf 963869283015376948) (lf 134704738771141) (lf 134704738771141)) (node (lf 958515) (lf 1044959918186889238) (lf 958515) (lf 958515))) (node (node (lf 55528357437477) (lf 963864887183458348) (lf 828752495148040224) (lf 55528357437477)) (node (lf 140200551866551) (lf 819754098831573044) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610379350171) (lf 8855401027962940342330) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548161054572732) (lf 846773493613166640) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1022424879901212728) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 100064484048942) (lf 846777889042399264) (lf 88859811120685952419553286)) (node (lf 499769) (lf 1144014371514466358) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 9298086866831360507980) (lf 14832853197) (lf 14832853197))) (node (node (lf 10403029131) (lf 3227955) (lf 6051198665889813790732) (lf 10403029131)) (node (lf 97318390243469) (lf 1144014369836744758) (lf 792724799251415078) (lf 97318390243469)) (node (lf 15638143177) (lf 8043600165833586163756) (lf 15638143177) (lf 15638143177)) (node (lf 65428391796839) (lf 1135024762163855446) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14161240211) (lf 3391835) (lf 1044913185855111182) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1135020364721520718) (lf 8117423177522647384120) (lf 93091568025198314593222676)) (node (lf 44535523155985) (lf 1135023662652096558) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389500973) (lf 1130522263255973902) (lf 8389500973) (lf 8389500973))) (node (node (lf 12684845205) (lf 126452897726469) (lf 8560172037099036901396) (lf 12684845205)) (node (lf 105016045559987) (lf 1080990363332509798) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151126) (lf 9371783759039157452854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 138001326243872) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 172037) (lf 3326221) (lf 1130512370738184252) (lf 172037)) (node (lf 3825541157) (lf 126452763508782) (lf 990896377800671264) (lf 3825541157)) (node (lf 14161633475) (lf 1144026466142371916) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 1080976068271964236) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11610988683) (lf 3522875) (lf 990868890009731084) (lf 11610988683)) (node (lf 61027123585063) (lf 1135009369739460666) (lf 891803991053746214) (lf 61027123585063)) (node (lf 14698504331) (lf 8855364991469339918380) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498665) (lf 9372081016405773746266) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10256632912558071889926) (lf 3424615) (lf 8560117990604973473806) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 1135023662652096517) (lf 8191210156016643063868) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 1144052852273938478) (lf 14698586323) (lf 14698586323)) (node (lf 8523735119) (lf 1022424877485293588) (lf 8523735119) (lf 8523735119))) (node (node (lf 122606218076311) (lf 117658348478550) (lf 6936804516513626652694) (lf 122606218076311)) (node (lf 68723570860085) (lf 1144046255808168048) (lf 68723570860085) (lf 68723570860085)) (node (lf 1549287205854937160) (lf 981884781036519478) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 7986798647) (lf 127558583386144) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204805) (lf 3162395) (lf 1022439173955239998) (lf 204805)) (node (lf 3154485291) (lf 981883683873701940) (lf 7010510435711887654948) (lf 3154485291)) (node (lf 56630151028807) (lf 1135024764445753430) (lf 56630151028807) (lf 56630151028807)) (node (lf 140202699612319) (lf 9298140911126400680014) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 927820697673220230) (lf 3342663) (lf 7231952416195958210572) (lf 927820697673220230)) (node (lf 131953274978448) (lf 112159112331340) (lf 846773492338098224) (lf 131953274978448)) (node (lf 100344827939107644646129676) (lf 1144008871808630828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 1022407284762116108) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3441009) (lf 792714901499150356) (lf 5972893719)) (node (lf 101717107957911) (lf 1135024762768031830) (lf 882809985938522174) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 8855355988668131672116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 1022420479572934678) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885984291) (lf 94567060062252) (lf 6936768489915630878746) (lf 2885984291)) (node (lf 1564735) (lf 1135001674701570092) (lf 1564735) (lf 1564735)) (node (lf 1777817) (lf 8855355991966666555450) (lf 1777817) (lf 1777817)) (node (lf 2072827) (lf 1130506871703568422) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3162407) (lf 1044959921408114758) (lf 1384581)) (node (lf 33538393350181) (lf 1144013269854748679) (lf 8560118002699601379364) (lf 33538393350181)) (node (lf 1646665) (lf 981879282806931500) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 8855419056655101018196) (lf 811075) (lf 811075))) (node (node (lf 11879456909) (lf 3375445) (lf 990868890010124300) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 954876379626373198) (lf 8560181059691454447664) (lf 6863008549520194945170)) (node (lf 43435743043599) (lf 927843783054671918) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 1130485979371716622) (lf 1958091) (lf 1958091))) (node (node (lf 10671579283) (lf 3473789) (lf 7010555462912068419604) (lf 10671579283)) (node (lf 12416639157) (lf 1144034160575987717) (lf 999906875724660804) (lf 12416639157)) (node (lf 134704470204565) (lf 981883681524891700) (lf 134704470204565) (lf 134704470204565)) (node (lf 811091) (lf 1022408385213284378) (lf 811091) (lf 811091))) (node (node (lf 88255274378863047984037892) (lf 94566926286892) (lf 990882084149297184) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 954862087652933684) (lf 139650796044470) (lf 139650796044470)) (node (lf 9224371956933029675210) (lf 8486484160886587736122) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523604031) (lf 1130507971886301232) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 124806918438968) (lf 1204359)) (node (lf 127005875298467) (lf 112159246352430) (lf 101160438923296) (lf 127005875298467)) (node (lf 3825606689) (lf 981886983952089146) (lf 3825606689) (lf 3825606689)) (node (lf 1810645) (lf 8855392030659290234956) (lf 1810645) (lf 1810645))) (node (node (lf 13624270987) (lf 3506485) (lf 8117234002149041668108) (lf 13624270987)) (node (lf 130304812884133) (lf 927843786880041018) (lf 7010591501604692099110) (lf 130304812884133)) (node (lf 5167996995) (lf 9371765739143089799212) (lf 5167996995) (lf 5167996995)) (node (lf 57731273252903) (lf 9371981935014948159574) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801155093) (lf 3539291) (lf 7010510423617259749390) (lf 46732801155093)) (node (lf 103915996995733) (lf 963886874261880837) (lf 882806687403638840) (lf 103915996995733)) (node (lf 12396576851988690042896) (lf 1135024762163740718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175177901) (lf 1022399588717477908) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832607387) (lf 139647037456389) (lf 792716001010778134) (lf 14832607387)) (node (lf 105015911276699) (lf 1135033558256893959) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 9298077847537477845046) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 107760394469408) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1220741) (lf 3260687) (lf 1130522266342981692) (lf 1220741)) (node (lf 7046897705) (lf 131950455947310) (lf 990899676335603744) (lf 7046897705)) (node (lf 55531042021443) (lf 1080977170870698062) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587355) (lf 9371981929517390020684) (lf 17114587355) (lf 17114587355))) (node (node (lf 13758734477) (lf 3522881) (lf 7231862344203410636812) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 1144016568994218042) (lf 8560280133385698639910) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 8855392013067104190508) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282160193960214593576) (lf 1144046255204073572) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 118208171548823) (lf 3228009) (lf 8560136005003482988558) (lf 118208171548823)) (node (lf 1499191) (lf 1144030862511161428) (lf 8117450201319434911804) (lf 1499191)) (node (lf 14430134467) (lf 7527109350565335220276) (lf 14430134467) (lf 14430134467)) (node (lf 17114734831) (lf 124804502519828) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606218043535) (lf 10604306532) (lf 7010609507207108591638) (lf 122606218043535)) (node (lf 8389107757) (lf 1144052852877934716) (lf 8389107757) (lf 8389107757)) (node (lf 1549287205854838808) (lf 1080963973644058678) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16443449529) (lf 1022420480512458788) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 335889) (lf 3244321) (lf 138001863278660) (lf 335889)) (node (lf 3959808043) (lf 1035926879268028468) (lf 6789194542823244169252) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 1080983767940464730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699514015) (lf 8855473096552094679118) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1140973581) (lf 3457357) (lf 7010609501709550452748) (lf 1140973581)) (node (lf 3959857203) (lf 1035940073541779532) (lf 8560136023695180660784) (lf 3959857203)) (node (lf 1062970472097464516) (lf 9372026947921477763116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909355) (lf 1130504670935449612) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 3424627) (lf 81369229426708) (lf 3825475609)) (node (lf 105015642841255) (lf 1144031962022789206) (lf 891817185193279550) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 8855364995867386429492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 1022424877619511318) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476967587) (lf 918828887084204037) (lf 8560081968405024210970) (lf 11476967587)) (node (lf 4228309039) (lf 102265185058862) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 9298086856935755857978) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 1022425978204897318) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3309863) (lf 124809334456400) (lf 1646737)) (node (lf 59926403915789) (lf 954863185486839862) (lf 7231979450987862016036) (lf 59926403915789)) (node (lf 7047028807) (lf 6862999537914772619308) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 1135023662652227668) (lf 1859747) (lf 1859747))) (node (node (lf 1812111379) (lf 3539285) (lf 7231790287708884205582) (lf 1812111379)) (node (lf 33538661834773) (lf 981897974504865797) (lf 8191345257408394657840) (lf 33538661834773)) (node (lf 100949364644899552838074382) (lf 1080966172666970158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056395) (lf 1022408384407977998) (lf 2056395) (lf 2056395))) (node (node (lf 12550627475) (lf 3383707) (lf 8560081965106489327636) (lf 12550627475)) (node (lf 12416622745) (lf 126452763508836) (lf 1044943972181082182) (lf 12416622745)) (node (lf 9002984002601856041108) (lf 1080962874132430900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056437) (lf 1022424877887946778) (lf 2056437) (lf 2056437))) (node (node (lf 774711505958748292) (lf 1080958476085460997) (lf 882796790993436704) (lf 774711505958748292)) (node (lf 1144019321196298398) (lf 1035926880945750068) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224371956382669815962) (lf 1035930175722520634) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204511707326) (lf 124806381568048) (lf 140204511707326) (lf 140204511707326)))))) (node (node (node (node (node (lf 155659) (lf 1040509) (lf 999895880944042032) (lf 155659)) (node (lf 56628003282983) (lf 1135001672419213319) (lf 855780690384781344) (lf 56628003282983)) (node (lf 4228325409) (lf 918834390145531958) (lf 4228325409) (lf 4228325409)) (node (lf 68725718556749) (lf 9298194943326812946490) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1138699) (lf 3506477) (lf 1044959923018727518) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 100064484425782) (lf 1044925280483409956) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 810742497637990444) (lf 7047094345) (lf 7047094345)) (node (lf 64328208785445) (lf 9298239993616737894484) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403094675) (lf 3178841) (lf 675618014800035854) (lf 10403094675)) (node (lf 33538661720085) (lf 113258758176846) (lf 7305757431078695960632) (lf 33538661720085)) (node (lf 1071978770998051014) (lf 1135019264605519918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389533805) (lf 1130507969604599822) (lf 8389533805) (lf 8389533805))) (node (node (lf 102815008776339) (lf 3539327) (lf 846758099175309332) (lf 102815008776339)) (node (lf 32439015923739) (lf 138546787418117) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106587159) (lf 9298239976024551850036) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 124805710135328) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597579) (lf 3260681) (lf 1130525564609478712) (lf 1597579)) (node (lf 1035927981061849222) (lf 117656804573230) (lf 891816085010481184) (lf 1035927981061849222)) (node (lf 4765294659) (lf 927853684028194892) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 9298122895628379537484) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3522871) (lf 693631313797922828) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 102263507681338) (lf 7231970444888118886438) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 9297996777246626889772) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 1135026961187111002) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12147925139) (lf 3391845) (lf 7010555459613533536270) (lf 12147925139)) (node (lf 101716973625493) (lf 116557158842452) (lf 999900278654894136) (lf 101716973625493)) (node (lf 5839167571) (lf 1135026961187029038) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1022407285298987028) (lf 1957999) (lf 1957999))) (node (node (lf 103364428988556) (lf 98966650789940) (lf 6936723451720333836310) (lf 103364428988556)) (node (lf 9224218816401005428890) (lf 1135039055815114757) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118211661586583) (lf 8043735279319965663286) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 16844980256) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 319495) (lf 3277077) (lf 1130511271360757822) (lf 319495)) (node (lf 11879653541) (lf 139647037456430) (lf 122052099571744) (lf 11879653541)) (node (lf 97926681115941660810297348) (lf 116558836564052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587343) (lf 8855392031758801862734) (lf 17114587343) (lf 17114587343))) (node (node (lf 9961593089371192508422) (lf 3490115) (lf 6936768482219049484300) (lf 9961593089371192508422)) (node (lf 7583703085) (lf 954875280248963148) (lf 828759093828583472) (lf 7583703085)) (node (lf 59929625501773) (lf 9371909854331165917228) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257833) (lf 9372081028500401651824) (lf 15638257833) (lf 15638257833))) (node (node (lf 7895918115861830975622) (lf 3441003) (lf 882783597659455502) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 117654455762949) (lf 8191246184813662093372) (lf 30239992635415)) (node (lf 1744981) (lf 8855274923874838855732) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1044959918052671508) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459926) (lf 138549069316101) (lf 990874387568263190) (lf 999903581552459926)) (node (lf 12685107373) (lf 918828892587393068) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 9371981917422762115126) (lf 14564384921) (lf 14564384921)) (node (lf 134155989614776) (lf 124805576261668) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1106053) (lf 3424547) (lf 1044959921273897028) (lf 1106053)) (node (lf 11611234467) (lf 1080962875676033076) (lf 792723699739787300) (lf 11611234467)) (node (lf 127007486173379) (lf 138549069316196) (lf 127007486173379) (lf 127007486173379)) (node (lf 14899970264) (lf 9372081009808703979598) (lf 14899970264) (lf 14899970264))) (node (node (lf 3288473613) (lf 3457359) (lf 7231979437793722482700) (lf 3288473613)) (node (lf 12148170915) (lf 1135019265209892940) (lf 8191210149419573297200) (lf 12148170915)) (node (lf 1062970472097415308) (lf 1135006070465789998) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958125) (lf 1022425976460066828) (lf 1958125) (lf 1958125))) (node (node (lf 12416393365) (lf 3449251) (lf 7231862348601457147924) (lf 12416393365)) (node (lf 828762948696850582) (lf 1035947769988956250) (lf 8191327250706466537534) (lf 828762948696850582)) (node (lf 117112149942421) (lf 9298113875234985246772) (lf 117112149942421) (lf 117112149942421)) (node (lf 974965) (lf 137998776270870) (lf 974965) (lf 974965))) (node (node (lf 8338730055520019054755) (lf 954857684640038917) (lf 1044919782925271066) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 131951999451182) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584816600607743361050) (lf 9298113878533520130106) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 1044959919260631078) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 1130506872911527992) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1144008871808172039) (lf 990888681219162144) (lf 88858040197222780681601030)) (node (lf 516129) (lf 1035927980457377846) (lf 516129) (lf 516129)) (node (lf 1810651) (lf 9372080998813587701818) (lf 1810651) (lf 1810651))) (node (node (lf 5033271307) (lf 3440943) (lf 7305550241306580729868) (lf 5033271307)) (node (lf 97318390292621) (lf 1135007169977434117) (lf 6936768496512700645414) (lf 97318390292621)) (node (lf 15638012103) (lf 6863008545114027376684) (lf 15638012103) (lf 15638012103)) (node (lf 107598678058756990325784612) (lf 9298140915524447191126) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 12013723795) (lf 3293529) (lf 846754799298019342) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1080977169192976462) (lf 8560136028093227171896) (lf 93091568025198314593337364)) (node (lf 1071978770998018190) (lf 1144027563506122798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315693645) (lf 1022425976594284558) (lf 7315693645) (lf 7315693645))) (node (node (lf 120409073901723) (lf 94567060045829) (lf 7231979442191768993812) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 139646903238756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65427317907527) (lf 8043618185729653817398) (lf 65427317907527) (lf 65427317907527)) (node (lf 1728691) (lf 124806918242336) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 1022424880169648188) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8926298158) (lf 1044938474622779424) (lf 3825541159)) (node (lf 14161584323) (lf 112160790052940) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 8855419052257054507084) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9887797121270128132100) (lf 3440955) (lf 846753699786391564) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 1080966174076698682) (lf 855775194034716710) (lf 34637904994319)) (node (lf 14698537163) (lf 8855355984270085161004) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 9371981937213971415130) (lf 1908841) (lf 1908841))) (node (node (lf 14295670933) (lf 3539301) (lf 8560081961807954444302) (lf 14295670933)) (node (lf 134702322458773) (lf 1080980466318344197) (lf 855787288662622268) (lf 134702322458773)) (node (lf 6107586627) (lf 1135033558256893998) (lf 6107586627) (lf 6107586627)) (node (lf 8523735143) (lf 1022420479438716948) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282450497676) (lf 112160790339660) (lf 6936768487716607623190) (lf 990895282450497676)) (node (lf 4094124077) (lf 1144046255204073477) (lf 4094124077) (lf 4094124077)) (node (lf 972895731106496662) (lf 8486466144289054965814) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800663) (lf 138003473989664) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1368199) (lf 3211543) (lf 1022435875420307518) (lf 1368199)) (node (lf 15637815465) (lf 963869282075574277) (lf 6494001601647080685604) (lf 15637815465)) (node (lf 954875284410613892) (lf 1144030864188883028) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245099679) (lf 9298122896727891165262) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 113810124955787) (lf 3211591) (lf 8117360102938608271372) (lf 113810124955787)) (node (lf 131953275011240) (lf 981896874993221637) (lf 7010609521500759752752) (lf 131953275011240)) (node (lf 100344827939109294114947140) (lf 1035922479141126188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 1022401787203895308) (lf 893027) (lf 893027))) (node (node (lf 1677910037) (lf 3285391) (lf 6789077440436839301140) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1080981567239487574) (lf 1044938474622943292) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 7822338320538517733428) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584161841) (lf 1022408384944848918) (lf 7584161841) (lf 7584161841))) (node (node (lf 158331889188880) (lf 139648581017726) (lf 84667764310042) (lf 158331889188880)) (node (lf 16980091061) (lf 981879287370694700) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 7822338323837052616762) (lf 14564368537) (lf 14564368537)) (node (lf 1040507) (lf 1022413883576811558) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3227941) (lf 1130522267014070342) (lf 1646727)) (node (lf 837764100167843978) (lf 1135006071204577332) (lf 7305739405685070168100) (lf 837764100167843978)) (node (lf 8486466154191170060422) (lf 1135039058096914544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 9371909876321398472788) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3260753) (lf 7305793435686459179020) (lf 5436219409)) (node (lf 12282388627) (lf 1144026463994478599) (lf 8117450194722365145136) (lf 12282388627)) (node (lf 44535523106831) (lf 1135007169977434158) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 1022438071088152588) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707987) (lf 3391869) (lf 6494001592850987663380) (lf 50031738707987)) (node (lf 3825655861) (lf 1135026961187028997) (lf 8191246189211708604484) (lf 3825655861)) (node (lf 119311307415701) (lf 8855401024664405458996) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007735) (lf 124804904779802) (lf 1007735) (lf 1007735))) (node (node (lf 55528894308389) (lf 981879282806915077) (lf 846766893925957664) (lf 55528894308389)) (node (lf 140200551866527) (lf 837768497341087796) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066955) (lf 9298122885732774887482) (lf 122610245066955) (lf 122610245066955)) (node (lf 1139548160517701820) (lf 1022420481317765168) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1130511270958104632) (lf 1335429)) (node (lf 100616656707747) (lf 102263507337262) (lf 855785088431357984) (lf 100616656707747)) (node (lf 4094042145) (lf 918836589168787514) (lf 4094042145) (lf 4094042145)) (node (lf 16980353243) (lf 9371873843126332932172) (lf 16980353243) (lf 16980353243))) (node (node (lf 11476770955) (lf 3375413) (lf 6493920523659648335884) (lf 11476770955)) (node (lf 130304007577765) (lf 1144014369970962486) (lf 8117360117232259432486) (lf 130304007577765)) (node (lf 1044953874296258756) (lf 819749696892747820) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61029942616103) (lf 1144031961552814166) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 6493992582353198022670) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 1135020364855738446) (lf 8191210153817619808312) (lf 103916265447603)) (node (lf 62127843434513) (lf 1144030862041055278) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315497005) (lf 1130524462279262222) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832328853) (lf 131950455947269) (lf 990873288056635412) (lf 14832328853)) (node (lf 105016045559979) (lf 1080990363466727526) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038389123694614) (lf 7822338321638029361206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566549) (lf 124807320944672) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 303109) (lf 3162383) (lf 124807186874428) (lf 303109)) (node (lf 7046766629) (lf 126452897726510) (lf 999903577189629984) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 954876381304094798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576329145188270158) (lf 1135019264605716556) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 13758472331) (lf 3350935) (lf 1044912086343483404) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 1144016568389681157) (lf 8191246172719034187814) (lf 91277957943850287122169894)) (node (lf 8043708269824413548682) (lf 9298086849239174463532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454243913) (lf 1135033558256894052) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10256777027746147745798) (lf 3457383) (lf 7010609502809062080526) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 1135023663256404052) (lf 8560145037491505184828) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 8043600170231632674868) (lf 14295916739) (lf 14295916739)) (node (lf 8523735087) (lf 882786899080019988) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014032031887) (lf 119857371734106) (lf 828744800177422358) (lf 105014032031887)) (node (lf 68723570860077) (lf 1144052852273938437) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691760790363645214744) (lf 8855419040162426601526) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986667575) (lf 1022408385884373028) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335877) (lf 3277083) (lf 1130525565012131902) (lf 335877)) (node (lf 3020251171) (lf 98962757812229) (lf 7231871364596804927524) (lf 3020251171)) (node (lf 56630151012419) (lf 1144031963700510806) (lf 56630151012419) (lf 56630151012419)) (node (lf 140202699579599) (lf 9371927887421373104206) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 927828394321764486) (lf 3375437) (lf 828739302619283468) (lf 927828394321764486)) (node (lf 1080961228892078224) (lf 112159246549068) (lf 7969840213335401267248) (lf 1080961228892078224)) (node (lf 112713566560397) (lf 9298194935630231552044) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 738667312957390860) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 3482023) (lf 828743699054985236) (lf 2214797333)) (node (lf 105015777091751) (lf 1135024762163740679) (lf 7969876249829001691198) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 9298077846437966217268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 1130506870629826582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422855203) (lf 810742499852582956) (lf 7010555466210603302938) (lf 3422855203)) (node (lf 4228341815) (lf 1144008873956327468) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 9298077849736501100602) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 1022421580158320678) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3211559) (lf 124809065988176) (lf 1646725)) (node (lf 26941055082509) (lf 1144013270459334708) (lf 7010609514903689986084) (lf 26941055082509)) (node (lf 4899528773) (lf 94564711252012) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 9298140914424935563348) (lf 811043) (lf 811043))) (node (node (lf 96766755192972) (lf 3424597) (lf 1044912086343876620) (lf 96766755192972)) (node (lf 1482805) (lf 954876379760590926) (lf 990888681219424304) (lf 1482805)) (node (lf 52232104501263) (lf 954865381221548078) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 124804099473422) (lf 1958059) (lf 1958059))) (node (node (lf 10671579275) (lf 3506557) (lf 7231916391796985692180) (lf 10671579275)) (node (lf 12416639145) (lf 1144034161046044762) (lf 1044942872669454404) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 8855419039062914973748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 1022413882771505178) (lf 811059) (lf 811059))) (node (node (lf 88255274414891845003001860) (lf 1035922479140667397) (lf 1044925280483049504) (lf 88255274414891845003001860)) (node (lf 1144019321196298398) (lf 963869286907691060) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224371956933029675162) (lf 8855419042361449857082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 1022424879364341808) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 138001057972280) (lf 1335431)) (node (lf 819747502366670982) (lf 113258757996590) (lf 990893079265738784) (lf 819747502366670982)) (node (lf 466993) (lf 1035930179480633402) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 9298113888429124780108) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476885643) (lf 3522869) (lf 8559955859918876213260) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 954865384510095418) (lf 7231952430489609371686) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 8043618180232095678508) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 9298239994716249522262) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182836929063844724740) (lf 3162463) (lf 7305658328797149446158) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 963886877416013908) (lf 8117450199120411656248) (lf 99517816152213)) (node (lf 12396716465226540220432) (lf 1144031961552699438) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980484301) (lf 1130485979774369812) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 94568604278828) (lf 828744798566613014) (lf 12684796045)) (node (lf 105015911211163) (lf 1135033558995271782) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881991) (lf 9371864823832450269238) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 138001863180320) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1351813) (lf 3326223) (lf 1022438074309378108) (lf 1351813)) (node (lf 11342766245) (lf 138546786975749) (lf 1044942872669356064) (lf 11342766245)) (node (lf 55530505183301) (lf 1135020366399242318) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 9298239989218691383372) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 7305649320498383061004) (lf 7527046280383705464964)) (node (lf 1450033) (lf 927853682350473292) (lf 6936804530807277813808) (lf 1450033)) (node (lf 42336231399437) (lf 9298113870836938735660) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 1144052852273938532) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488019) (lf 3309929) (lf 7305766415188206534670) (lf 100615985488019)) (node (lf 34638441930791) (lf 1144030862041055239) (lf 8191237177614407335996) (lf 34638441930791)) (node (lf 14430134419) (lf 7600896326860307644468) (lf 14430134419) (lf 14430134419)) (node (lf 16175194319) (lf 137998642053140) (lf 16175194319) (lf 16175194319))) (node (node (lf 122608365592727) (lf 126454441500774) (lf 846759198686937110) (lf 122608365592727)) (node (lf 68723570810925) (lf 94568603566124) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549287205720621080) (lf 1135007169977810998) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 15638143161) (lf 1130506871569350692) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 335897) (lf 3277089) (lf 1022435875822960708) (lf 335897)) (node (lf 3154468875) (lf 1035926879402246196) (lf 6936768495413189017636) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 1135026963469008986) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9371950412022486253726) (lf 9298194954321929224270) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 2214731791) (lf 3490125) (lf 7231970430594467725324) (lf 2214731791)) (node (lf 3959873587) (lf 1080976068271767557) (lf 7231979457584931782704) (lf 3959873587)) (node (lf 990904631520952460) (lf 9372080991117006307372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811083) (lf 1022420478901846028) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 3473779) (lf 972858889278324756) (lf 5972959257)) (node (lf 105015642841239) (lf 1144031962157006934) (lf 8117459209618201296958) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 9298086853637220974644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587504) (lf 1130511268676403222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013838499) (lf 918828890909671468) (lf 8191210137324945391642) (lf 12013838499)) (node (lf 8523341879) (lf 112160789856302) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 9371873833230728282170) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389566525) (lf 1130512369261789222) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1384601) (lf 3244331) (lf 124809468690512) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 963870384875814966) (lf 855774094523088932) (lf 90671650296583557193433100)) (node (lf 5436416069) (lf 7527082324569524437036) (lf 5436416069) (lf 5436416069)) (node (lf 59930430971973) (lf 1144030862041186388) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3422724115) (lf 3359063) (lf 666610815545278478) (lf 3422724115)) (node (lf 29140480991253) (lf 981897977390645326) (lf 8560280138883256778800) (lf 29140480991253)) (node (lf 113813078204559) (lf 1135009369000722478) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 1130494775464869902) (lf 1663147) (lf 1663147))) (node (node (lf 14698111123) (lf 3408255) (lf 828743700665794580) (lf 14698111123)) (node (lf 833265998702641304) (lf 126452897726564) (lf 1044953867785797712) (lf 833265998702641304)) (node (lf 9003002017000365523092) (lf 1135006070466183220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 1022435873004388378) (lf 2007267) (lf 2007267))) (node (node (lf 810740302977712260) (lf 1080958477495304236) (lf 91264834125856) (lf 810740302977712260)) (node (lf 4228358201) (lf 1080962877219536948) (lf 4228358201) (lf 4228358201)) (node (lf 1810525) (lf 1080966172667314234) (lf 1810525) (lf 1810525)) (node (lf 140204511576254) (lf 96765278289968) (lf 140204511576254) (lf 140204511576254)))))))
set_option maxRecDepth 524288 in
private def p37711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fd67fa90490fae1f6c1e98375100e380c6e083d729653fd67c6949f0d92094482487d70de61d84165949c9f1b52a4a4f87bf0d7e094482487d70fb601ac0a6837d06f20f4ca578f8d1fea108ca59c3f51f3152ae3eb87db07ea52aaa57c2710fae1f6c14c829307ea0894a589051295e3f62a58c7d70fb6201c70183d91a5952be023904d1dc23f0c242803301d2074c03281f5295b21b44114ff58fb60de43eb8f8d1fe952a6a4f90490de652a43b04ff587ea3fd27c6c40d081e3e32a55c2251fb152a635f86c904a20db41d587d70f961f6ca5483d306ea201c7018cd51b823ae412c83d705be1ed4104834d07164e7445054a98fae0b2ca53949d0fae1f6c1bc83f5100e380c6e08eb907ae08247ec54a7809e4f341108379002e4f82a51d4a310495296242815f0b7e148c48594a392ca23b2a50c2cb0109527e379875aa93b201ca4d486f92ca21baa4dcb8f17220212824d04918cd523e3eb87db07f141263eb8ebf0fb63804a4787d91d4e1f2c3be94970f861f1435786bf1d6e19cc39787ad2092396431987f71306255c49b94650b8a3a52824d0490de61f5c75f87db0efa525c3e287c30d961b2435f8eb70ec21eb43978b8b17121e2437e85d5010a03cc165850d1a560fd4669862d293306fca04820506cd525e3eb8ebf0fb63804a4787cb0de61d6c35786bf0f7e3adc3d6872f0ce619ac31686450c921fdc74a8e59292b260ca49d47328c941263eb8ebf0fb63804a478b8b0de63e6421090130eb61b2435f87bf1d6e19ac32286491d2a11c472c8459209152460b58084a91f0f9c695548d8f0e17142d6548b8c66393aa44c259076e0e3aa43c7d50c524e2aa42c53b086611aa2c0c36b06c604340b181468af315e43c08580a9071f642fc86f5100552060bc9397878e4e5aa3fc2f305e212aaa3ec8b5117e2472a3dc7d70e821ff2a07c7d9281d50363ea940ca8f3259c4815477917e22d2a3ac8a528e7255c49b54158dca505445854138fa60f94a09547185820ae2a37c4690d5151b69dc896ca8d71f4c1eb9412a83719cca0d546981e6034aa33c6f90f1617eaa32c4590d3d4eae1e587db2755518e38c87eaa8c3129426e545f89260212a2ec6af0eb5516e3ed9387074e4e2417882f328655166250852b0bc121564b48854904f209c03253878fb61bfc135826d270d515e2958594903f207c44054558e361d6aa29c9490dc9514639e87faa8631f6c3c782f105e650c42fe496f8fb6183c0c285f90bee1bfc3c783a8902f205c4b7544f82f214daa26c723017a0a92a25c97d122551263d386290fd9187e1e587db0c3d200639e8800a88f1cfc9f145398f4e15ea29bc7db05d60fac1d142d38a6e14e401742cf85a601ec167544582860daaa21c73f0e01510625884ad005d1a9633986a491271294449543f8cf219f4110543d903e250c372543b8dca0adc4a28971111950e6372896d12fa250a48dc2410599206e40d891aa86f02f4153543592e22452a19c4b5286312cc01744ab8956129c01753b7a76e2452a17c6b10d4150b6a0f8980a85719ec33e802ea85314ec32785fca74b25d446ec95711b9187e30f93a4a84f061c0c5802e91271c8c9f148198a5218042f044f58ce622b44588817103222344998949057a1a9427a86e4903b207444954098f9e0954a04542588220d32a11c6a12843223ca0fc9671269507612e82b6a7234e44372541b88b21a92482c93712ae2412a0cc0f505a950261f082c10fee502415b54178dca2464a0ac9571291504e16f838aa823149c2c9540f8f4e18443f4540d8c361e9c3f453018ea61d34980540b922625f44b6489192ae2242a04c89112ae260aa03c0d901ae008c03c8146a80b04140985403809e087a413c94f104d5006215846ca7ff00fc11f81db03fd0cee1ac837e86630cc43c1833aa7fb013c120821ea7f7210c9fcc96b10b54fde29d85f6a7eb042c0848790a7e70b941d053f185c60d929f7c5990f21158608a85610be215129f6c03d02ce02129efc6a7091e4f7a9f5c1db03f94fa63d28334a7cf090411f82a0a7cb4f9491f847f249148e691c847908ee48ea91cd24108fe48e29f2c487090648ea9f1c7db04d21c028fbd3e3240208ac8fb53e3846208dc8f453df809e4f7a9f0c04f048602128acc193033245629efc223005a11ba9eec051091e02129edc74f0ea649229ecc29905ad4f5e33c87d70f214f561bf93d38f4a0ce29e8c32106fd21b64b5886ca79f013c111801701094f360278241044923364b488cca797192c33353c984d20a9c0cd83a6a78f4f143f3896d103e22ac4ac838b0dc21dea9e2c6cf0daa4f0e3bd838b278325744b388aea77f18249dec5cd0ccd4eee29a860927431f6431d93a0831b237c372881b129506260c4818d005d4ee64be88aaa76f205c4bf5385a70a17f29dad32d21ba131499753998ce21e743889398a767050c2d653b185ca0ce29d7c9130a52110c40f88f50aa94eb63ea872107a24eae3d087eaa75321444b2883aa74f04bc0d553a58e3e1fba45ec81d11794e8e24887c0a74312bc2fa539f92fe4e764b888aca7370b741c5539983e21a429cbc26907494e5641b896911d14e4e372897f272325c44a2538f8fa214a430185e0a71b10ac24587a3089925ee4be897aa7171e9c3f853898bf61e3c1d353878bf64e162a08543005d) (ReplayFast.packedGroup 6 0x7b47d1815f20d603b424286bf0d5e19b42ff8f3b1eaf408c2de4f3b8fae1f6c7ab8f63206a41bc3ca870d0ce21f643eb87cb0f0e1df483887e7034625d44b68f3b12ae25f449589130d1210e42a8857d1ce63a1431994589ec7201c1d88e089eaf41bc83587950e1a19c43e587310f665194498897d124a25b43448eff0fce106c7d14eff88721f5c3c386fd0efa17fc261854d09ba15dc4038e2095071bcc3ca870d0d7e1abc33887d70f961e1c37e877d009a012c028850b1eae0eac54187bf0b5e403ca60873115121164835906f0f665194498897d124a25b434487e7087217fc261854d09ba15dc56343478e621ed4a328933068e256e4b8895b0ef52a264038b5e95071bf402586f300a2142c027804d0fb21f5c3c4877d0f8a0d9c5418a891ece3bd47b184ef1dfd2a2637e804b0de601442858a89201f1f5c77fc80716352a26544804f00963f7c1a28fe309de3bfa7efd01f09de3c02544c051009e406c1a28fde950716cc54b8a83151229ec39786330b8a29fc295845912093d5e37e804b0de60144285804f009a1e24a668367299e40e48078f051faa40d47ab834509de29eaa67c3b10fae1f6ca6754cd8fae1f6c3df94cd0762533e4038abca99b1e1c02680510b5e1bf402586f30a1640e481e8f05206a3d5c277858d15f5532e0e78feb9fd62142a64c039298f1544a5e8121298b2424a61c96b108553064038ba4a97f32341da8ca8a97b12042df54bb80ca02a4a5cd017104552de07d813683db1bcc0f68760a96b05940a253f9a7f220baa59c3d71b9952c61ed83d91a6952be3d687b51b99228e4b388a2a9531e74a4ec967291725743bd504992ca242a823c969106d408e0e7890b1fd7259442e4f5b9eb6522c7474f5b8c6218d472a41eda93e1afc3658aa71f1a1f5c3ed877d1fd61f1481181ed00d601e40a6816702c60de4a4c82cd07ea52ac828904d1f323d6c799848501da03ec82382932091411e7998035008e09c47e1949d04560a640328ee1104625ac41788430162411c090549987b60f7c6c954958f5a1cbc2d785ad0c5a114c3fb942d0d3d3f66316866a83db1b2c35f877d0f8a408c3ed81ed06ea4f347ec94951c0e33fc6c983e1295152569e68fd9010a03cc07a80db0fae1f6c1fa82f707b652ac828904d1f323b847838047090a106c0af8033011240b419083231f863ccc1158065104625ac417884301560494823c4b90886151c22890469fb31f5c3ed83f5173e290c54983e11fb107b635786710f961e1c37e86f30fb607b404293dd009a012c55a8b9f148629bc2d7850b0e5e1eb41f0825d075a0b745ac8b170716519445ad473116107b63ed80db059603cc1e9820303da329c6a481f107723efa0f6c7db07a61f2c1ed81ed19ae31e4645872f0f5a09741d682dd071622d445f866b130e18b43fb41ed875e3e5481c903d1f7e3c140af8485006e07b4021902780ca20944b2885d039d408e3eb87db1c1e2ef481380850596337c1d7949506ea408aa4ac7d70fb6383c69a83d91d8a2ef4a548dcca04f1f5c69a8ec50fb6383c03c8379294e37341fa83d91fb1408e1e982031b1607c47df49058f66164c482869e9fd73e34a4f86cb0fae3fac5de87d91d6a1efc37e86f30baa17142e680851d463a2c07a80f32046198428690270c5e399a811c7d70fb23ad437e84e32046404e3008e429fd7527c3df86bf0d961abc55386711f1a1f6437e86f30baa17142e694af29623fac0429499059603d48138ead0cc2138c811845120253fae3d787cb0dfa1bcc3ed804b009e014455a8b9f1fd6142c39787f7292a2c5aa4cc6f30dfa1f64a5794b10ce2021416580f5204e198427184512046404c71d86011d05524e475901792d620ba809c72f0f5e1f5c3c487db20263e447cf8ed30812132c7cc8cb11a0e0fd4a4c83f8a0271cbc3d787d70f961f6c210840f2026405c76e87f707f2132c4c1864929263852811d02308423ebaa58c7d70f121f6c5ac8e9b010a1cbc3d682cb198a3474a04820d040a36cc1b3836307f206fc813d02708423ecaa57c62d295e18c43198b591c9e0214079850ca95f18b45b98e8f010a18d4079850d1ca9525e07980849fd71e241ea83e507ce0d8c6774fd9841a3f62553cf8d0de652bc553824d0d961d727c6c6f315531b243ad4aa78de61d84a578feb1f1a1f6ca4b94b1077a0ec46508aa9154e5282a58c7d70de61f6c4038b910eb61afc3df8f95207a19ac207902d07f206fc32286491eae3a5c238858d2069525ea578feb1f1a1f5c3ed8ebf1c022e245c583db010a0b2c66983af205a525c1fc54af9f1a52bc80784211f2952be20d84151f213fd605c82a49a870eec1d88d429fd73e347f58ff506f21f5c3ed83f5296252767cc9049883640b27f5c77d1fd61f6c70087d71d7e3e341be83791afe0eb41ed902d292e0fda7fac77d1fd717543e24f8d8efa3e343e285d51fd61df47c687c30d921b2c3e290490fae1bcc3b0949d01e6201c77c8fa70fb21f5c37e86f31d52173473f86031f5e19847fa8fb29fd71df47c687c30f8a412440386c90d961f643eb86fd0de63aa421084231fd617342ea8e7f2936407c30180f320463c0433090271feb14342798e5a9f1b41243eb86f30fb6527c12886c90d7e3e347fa8761100e2e44a4d8eb9081e0b2c69683d306ea3704a54c20d2955)) (q (ReplayFast.packedGroup 6 0x4405484e908ae10f423690ee86e307c4502899b007a00ec018803f00823c1c054882f12d6208c03283711e360a9c1348ab3075a4614341918c9e370eac1e3830f1566225c3e9825d12fa22ac1c54f17807600fc3ae8f158dee0a8a783c03d0076010484f8683213111065cd87a514d61e8c59b803d00821acc2208f07232a0c1499087bd26f212149bb4f139e0a019c00b807504413c3606f80dd2151209601e803b006200fc020883b106e25944b48825105a019408e909522ce110c0554f07807e0104359844125053c1639d875a9df71df4033801700ea0cf477d8b9b043e3b4a780c64b13913bee038807500e60cf403b8693279e1e945358b8906fe0dbc77c820d14813be601f804124a24a8c341929e9da71cec3554ecb8cb651423bec77d17722a9e39e875a95070f541b683ed06ea2acc5208a6b0fa6097416e83ad084a0e2c9dc88b88efb1df44a1cb1512071cfc3ad47cb84aa0ada3bec77d0c6a2d543c3c5c50f811df639a87cf0eb61cec5cd8a410f5a0f843fb898112ce240c3e085c50efa16cc2e285cd16aa2cdc3d794108efb11645aa451f807a00fc8b691690d3a458a1c3c93512ce2392065c7d7154e527c35786bf0196147c5dc8b9b0f5a1cbc3ed8ab30fb22dc401e803b008219c43e587870dfa1df42708ae70e1e127c09d8b370f3614a422186010d1224944be8913128625642f386e5070e1dea28fc0cb007a00ec020949f0d5e2a9c3ec87d70f961e1c37e87db0efa138409d88070f2a1c343388b7715722bb459e86050762110c3f385c90d110dce2e185aa83db255c495413b8b9a15f2065cf8d293e1bcc3b08aa703da2a0c765813b01961b2c7d386bf0fae1d1c403837308123e443df851f010a058c1bc8f4d294e3e241a48da51153192433543738d961f5c3ed87471f320dcc3df851f010a0de41fa451f81b603d4079851f1da63be4474808900863bea1b9c77d1f321f5c3ed87470f8a3e4420a8f950baa02141fa80db059603d4079833d07a63b4c77c82f70112010c063883b106e25944b488a911d21484031806106e5032e765813b1f1a527c3798761154e07b454187d70fb6201c06583f91f31032e3658fa70d7e1f5c3ed874708123e443df8fab090a3c0477c80e30a4223a44b48837184a010c1ec80ca9e031f5c079808502c60de47a694a71f120d2460a4ee18086031a765cf8d154e527c0f686f30ec22a0c09d8ee108423b2a77fc72f0d3d3b8609d877d1f1a527c36586f30ec22a9c0f68a830d7e3b843e24efb92d220dc063451f8a42147c242847908fe12e483790610856112a770c41b081e1f5c3ed87471dc203cc04293ed059a05341bc83f529564144816904d1e66011c242829301da00d42908fc311da08ac779c965104a0192770c7d70fb61d1c7708085029a0de41fa90511e0e413424280e30a42218e47981cf116e218a770c7d70fb60b2c77d8ee1209a3bcc81c4efb85961f5c3ed8f051e0e3bce1e9837507e93b8607a80db0e8e010c77990511dc212140448521272a031a779c2cb01b61f5c3ed874707ea0dd41ab820307a63f5481e8fbf045612140af80371dbb1484a5180649d971b2c3a387bf203e03b42ea808501ea03cc76e8f0100860224063883712d2216447481cf00c21482421c065295a07ca2e4c92912ce25ca2b9c163010904ee2748f8d293e2a9c0f68a830ae6172435f940120ba1df43658fa708e2160c236802d0fae1f6c42182211fc6011c2e287c520f2057c24085bd120e25a442683f5067a0d6409d8f6690873e9c207904c8b933e34a4f86cb03da1bcc3b08aa7150615cc27486bf08e250042e485830fae1f6c77d88430b3e0fe40768ecb1de53bee7c68aa7293e07b4541857309d21afc2388ef58c8a242a765c48502be3d5a485c5c50cd5210ea4685a30cd5172642187870efa18b427985c90f8a16b40b1890a8b931724485d4971df1210e3be88430f8a167c7d948438b061efc7d58f9f1f66121477f85a91f5e3d3402281550b7a241c4b4884d296e04dc7928103032e3dc22b9c4e9154e527c0f68a830de61d8436586af1f1a1f643eb877d1e7601247d187c51086242c23c84ef09da15cc7d58ef91f6603cc32f808527da06f40a68f251d963d32775c969109915ce3be87c5121613b4277847909d21f643eb874701da3bac16580f501e615cc78a8f1b0b1a197c77a81bf081e3c1a775c4e90fb21f5c7758f152106197c0e08ef3881e4142775c77d0f8a02140b1814d27da408c2df85bd0a8e163478f866d0aa23d7c31084509217012483c8fa708f6057c485808527da058c79f8f671d9716342de890712d22134a5b490b82be11ec06d80f501e63bac78980330112073c42d885d12d62594417890b015616fc25c85470886114482e48439f1a527c36586f30ec22a9c0f68a830efa3cec7d187c50d5e1e1c3a385830b5e058c04280db059603d4079857320f23e9c23d815f0b7a242c4b2885d039e3e9a2b9c7950e1a19c43e5847909de3c5477c8ecb02be00cc2de890b121225944b588ed1086148c25c84c9098a3c5c3448f0d1252114422589670a8e15cc01689731de607f43f38125060e3bea7d1c6cb0f7e3e8c80f84211f4d3e8e2778fa31df203cc7efc5d501093e8e2ea808501e610847ef4f3ba93e3cec3df901b08423e8a7b1d47312313cee837949f154e) (q (ReplayFast.packedGroup 6 0x22e40578761128a1cfc1568b1508da4bb427792ea815f29040388075057e0b3445d877d015e1e7453548bb80822a444a1820d14d647f420d83cd254d02be13886af0ce200f4020877d14d607bc5aa899b22b63e749188a83015e0bfc1a88bb911761e443d689670a4a522a5aac77d14d600f402087c516aa463c182931096ab29ac338803b00823bec16c82eb15661f4c12e83ad071622ac4be89250d121c3c57384e109ce12a45b8862713922cdc2948b549df701cc00a80670f220d9c292859d1dae051a4cdc77d13361efc78383511df61e42783c0df007a00ec018804126aa463c873935702ae0224054848504bd3bee2928a6b1dcb272476bc3eb16aa09745594b5587d60fc45598bb90fa60eb416e87ad278525769e0877a928b47f421192929173030403a8067011e1afc00b822114822e6c3c187a50f761ee4535894306c60d9c445873f0575222e5cd80670032010403b8b1508da27240a183f1037e2d545dc8635109b11649b742bb80e6005403382bb028e1156320866a8577019c00c8077028606fc237850e8187032c520882500ea019c04786bf002e08845cd86af00822e2433880710026222c59b87a305762a443be8a6b03de07c44a282bf01864444918884d01a207043df866a818728143d180410ce21abc5cd8a4100ea019c00b822105762a443be8a6b0f3a1ccc06184548577083415d842323f91df601e803f0ef9222e0658a41104a023c35f8b9b0d5e2e243cd88b91116251652080710076004c033803f00821d8437b873f0546035450282c12251222e5208b9b0ce200f401f82bf111629ac15d8a910efb0b8c3be42bb8e661ed410694230575222e0388075059a09c415f8b9b14821ccc033803b002601040f7888b15ce11542709111094a03524a1c2f700e6010403a8a9106fe08341b7929e88ab2e6c4cd8071007a00ec018801300ce0064020807715ce13842528b1508da03548a290fd211a11540ab80e5018d222e3cd867101871c3c344892512fa222c06148b98d5e1e943dd8a6b03e228144268423106d213601e804122b60c1490c4837948219c4038803b0026019c0208837111625f449286890e1e2b9c27084a501aa108489848378e66030e06182b8905f00f401d803f05460aa4129826907562acc3e9946b07162a4416c82dd14d61df61ba83368a3f07c47de408f811e1bc43ad444184563f9a12fd4b900c9082e31084e6818f0194a5c80b0818700ec01f825304ba0e2415340af860a0c1c212408f9e0a1df43d28a6b00ce005c03a88b9044202bc04782dd106e2aca057c0710026019c105408f818e02bc52080c3018e02bc520825f1e0a2e6c399807500ce005c11088b917121df422087a514d61e8c59b87930ce2266c01d8031007e032c28f811d109a20940328a0510463c5c4b582bf105e0ae4447888d12ce25c44ae88ad128a023c221854b0162430c85c8ed70d361dea047c03f008247c420d808e9173031c0578b890efa3c142208b9b0f4a29ac01d80cb03e23c945028f17057e2904399882504be250c15c888b111a25f44b888b9115a25147838305060e10947728efb01da039434190f69dcb1e945358f07060e1e8c59b811d060a07c44cd803b00620194411896b105e023c22185510d0602c478d408f940a00ec020808f1dca437c1c58389878e2aca047ca050ce200c4020808f011602c41c4870f15661b941e390309e0f19c401e8f07011e3c4c34186851e921b92789c671007a010479b91950d021b924a1ca410187030c4a140c79e0a2e6c3be87a514d61e8c59b8041171200f40338017007e01d435a81ef22da4a0c2a892890f7a49d4117822124b502be5c4877d0f4a29ac78980af018e0b745598f25106f00ec01f8f1f04e201c403a8a41059a3c145cd8067003201dc3ae873f08da20da792ca6b05ba2acc01d803f03e23c7e5028f0d84d20dc61e382a6815f01c40098067015e082e105890301a9082e105803b007e422c0729108841700ec01f8f0c815f1df43d28a6b0f462cdc5c4899b007600c40f881eb04160dc4182811b1df6110c21e85510d0600444088965106202bc78dd0db0f7a43e277dc0710076004c03380410eb61bd439f8b1501aa13848a3851515cd0dc601e80411e0e039478d420b8076010406f80dd21621a0c85b40c79e262e243be8f0508823bec3d287a3166e1e4c06580c706e229047828b9b0efa1e9453587a3166e2e244cd8031109a147c08e811b00ca2084411896912d6203c41780a9007600c401f8041217a42e421e820b0021147e038803d0026019c01f90fb0a3e0354282875a909b01c40098067007e01d413882c1059a1d7488b873f01a90dc65208825148229ac0f581f1133601cc01d8031008201d41b88305023a046c0328821104625a44b5880f109a20bc00880a9087a439c86a833b026a428a063c0c714813c6e8ad868322c120961ea83e11772115e39e87fc818f3c4c5c4877d1e0a11043d28a6b0f462cdc3c980cb1392031c0f88457140a0f541ec94811565031e5cd899b007600c40338019007e01dc41280c709d211b428f811d00ca208c4b5882f1e3602a486190bf0d3a42e278dc07100ea09c41668837807e0b0493592650d3a493a22bcb9b133600ec01880670032010403b81f103d60dc408e811b00ca2084411896912d620dc407882f018e) (ReplayFast.packedGroup 6 0x29cc22b83f1134d0e260478807071122ee42a81728bdb01cc17b807506fe019c00b821f152a29145c78ba307ba0b6c1b786710e661ed41068ef9069a1abc45386a1117e24e21c4c06700ea005c1c4821f129201cc17b837f019617b44ed8a9507ea29145d183dd1175276ea2884571337192c1f944f58e661ed410684f4914b09749cd45ed80ea023c03888a5059a17b439e87608bdb17b45c749498d7e3b4a4a2c28d0e010e2604780cb071224d44038b8e926b115c1f889ba8713023c17b807100ea032c1c482cd126a25141e9880700e201d4166870d0ce200fc4a483bf03e247bc211925e9293005c009826f0f9a28344ed89d313f21cf41d8825d05ba0f64399870107161264a0a49458bd6201c2f649438e7e1d8249ac6bf11cf1cec3ae45ed80e201d4166870d0f321f3401e803b007e291450683bb04aa0b040f8828123d6497c444840f117e49844bc83990fce17fc0d445eb87da115a1c4c08f100e032c0478389114a17b422b8a4515720eec1ec85ea8bdb0f54065808f071222941dd85eb28a20fc41dd870d0ce21e643e6803d007600540098aa70d5e1a2c494896712e61f9c2ff85ec8bd71c3433887990f9a291455c825d05ba0e2c455897d124a225c4b686910d160c3418987e70d5e0db42a987c30f462cf21c4c08f01960e2422b85eb11ce201c22b8934926f24dc99b48e78d7e201c5d148ad92ae239a2f5c3bb08ae17ac4038a45157222b41ec8f170d5e12f2456c3bb0e1a19c43e68041148a2ae41ec88ad097a0a3449bc683265917ae1758269078e0e821c4c08f0e1a1e643e6803d0076005400980cb07aa0e2435f85eb146a0eec4528aab04ba0b741c588ab12fa25b43f385ff100e2e8ca2883f10bdb18f449b45eb87121abc1ea808f01960eec40388a5097a514439e83f10bda17ac1468760904b0054009863d032117ae39e803d00761c0441281a90bd6004c00c86470c4212da412c015002617cc0c845ed807a00ec00a80130362069c2f68190897b1c3433887990f9a00ec0208ab9104a291412e82dd07161264455897d124a25b434487e70bfe12f42728aec8713023c1c48807154e24d67828ba2915b00ec020882509321c0439f8b1909c224d21c4c8a5011e032c45683888b37166c3c848ad9e2e0f541468aa7115924de0c881a8915b0eec38686710f9a00ec02088ad0dea1cfc2708807104a2c6449ac49b15d922b61dd870d0ce21f343808499100e209655c8a4504ba0b741c5873328290e2601d803f054e0aee37b875a815f07c415d408f815e023c35f8b9b0d5e2e2433880cb148220944568a6b0712281441bc1f1106d0e2652087330df21bec357803b007e010415383ab09c22b9c1c484bf8e1e1e7433887d304ba0b741c588ab116225f44ab892512921a2437284bf09763ba23bec7a50ef924ae3e9825d07c60e2a45dc20d06de4a72456ca410e661e943be8a910f6a08343508933126a25c44b388ad111e3b5a45cd4750d09229601d803f1e19222e17283c306710aee38886710f3a0ee416d836f0d16082e18682079256255c44d40c384b20ebca3540af815e01d4033808f0d7e005c1108a41173601c401f80c314d61e943be8a91041a47a420d842324a6493c1e682cc818702bc03a8067011e1afc00b822114822e6c039803f05ee030c548837f041a0dbc92840c39712023c3578a41015e20dc502879d0196209401f80c3040e0aec1b6841f041520de3ce86710e220b0412a83b90d160a04417c92912ce220a15dc03b007e0a8c154882f04d20eac4558ab312fa0b7444b830c840f2e243ce82f7011e1e0c3d187bb166e081c22188b915cd082e8f5842124b9081e01f804123e2498c20e926c818701045c4879d0196290441280af00ea019c04786bf002e08845cd867100e200ec15f82cd04e2030c15d8207128a1c3c1058ae6840f00fc02091f124ae1084103899b24d90aee3ce8a410e6619c45aa8b710f7e22ec52080710026019c01f804124fa44644a180d08187023c3ab8b890f3a01d403386bf002e08843c187bb0f720d9c1b188370182030c15d888a906f1e8c59b808f0f761e0c0388075059a0afc0208b890f3a0bdc0658a41104a1afc5cd86af007e22e45738443106e47c2057c08f0d7e2e6c52087330d5e2e2433880cb104a02bc54887b5041a1a844998935126e25c44b38957115a223c452868514d61e9476bced7105e28143e5c2c10f953b5e5208071007600fc03a82bf059a0adc129825d054e0f04559468585b60dbc1a640af971202bc3438685007600fc061877d14d607c450289451dad3b9637b8760928b030c3be8a6b01962904412808f0d7e2e6c399807500ce005c1108041171219c401d8757128a2dc416c82eb15661f4c12e83ad071622c44ab89490dca1264270870115ce0a3425f84bb21c1030e0658a41104a01d4033808f0d7e005c1108b9b00822e24338803b0f061e8c3d287bb166e29ac1b1844301862b9a76bcf150ec12dc63be8a6b0f8a3bec1b14b5585b20bac55987d304ba0eb41c582b91507224445849458f7e22ea4a1c3511dae14943c848bb8cda188430e8ae708862cda45cca6b01962904412807500ce023c35f801704422e6c0208b890ce200ec1b180c389c212a45b885291dc902be0658a41104a01d4033808f0d7e005c1108b9b00822e2400c80770186)))) (q (q (ReplayFast.packedGroup 6 0x20ae4b3882a9133259c44c48f792ce23da465c967125122de45b88ca927f22dc4a04911916e2442479c8b711e5235645b88d49243248449f487d924221f2439c92110e5247e490898c919325ac464480f92d2203a463c969123d21d64b488748ef7258c3bd48c592c21dea461c95f0ef523064ac877a8dcb2534372489592961b9243fc9470dc910a6462842890d3230c2144867918e10a2432c8c108510b8644a82e084cb21fc13241d990d20762415c86703b120a643281d880cb20ac032482390520192410c82300c9204e41080648023204c0084815902a0042408c81100214176221870f0f36135405282a703d21a42828c7290ce650ba48ac97f12e224542f4438b8fa60e2a1c9c7d307250e363e9838c87231f4c1c847e78f9a1f9a3fbc7cf0fed17963e885e48bd31f442f445e18fa217822f1c7d10bc5179e3e885e68d1719c4345468f8ce21a3a346c6710d191a4633886909e7f014479f4f058e3a3c12826c04d2969115e3eb8456a07b012ca344ed38cf23b4a4a1c71b1285032e3ea80caa0730144a4250358fb64e5a818c7db290120063eb8800a05b1f54a3150238fae514280fc23f2805406e3ea938aa01f1f54a244fe7807a50127f1c05128013f7e3ec94289fab1f649fb4fc38fb64fca7e0c23f27d53efe12293de8443013c1104223809e088a113c04f044d11be028846e88e70144239446d80a211b2235c05108d511c602884708fff1f5c3ff47fd8fae1ff23fdc7d70ff5200e3eb8802844b013c11241fd807e07f22fcc7d90bf117de3ec85f687531f6c1d445fd8fb217f22fac7d90be917ee3ec85fa8fdb1f543f641e78cfa079a21bc67b086d035602580d481b3012c06c46ad8cf21ab20a3c04d028d05260268148829701340a540d78096035a068c04b01a1034e02580d2817f00ec05f4131807a04c20a2c04d02891aae33c86aa8d5319e435441fb807e07ea101c03f04053ece01f81fe840300fc100444b8082112a224c0410891113e020844e889b01042264451808211421d0c7db07410e8e3ed83a2874b1f6c1d243a78fb60e9a3f8c7d50fe11fbe3ea87ee8fd71f543f547e98faa1fa278dc7cd1e3524d601f89349f5f1f64a334fab809e50fa7d3c0412719203e40780109f471f5c32387fa9f3f11e476e409d81a2026c04e87009f3b3e7416282c718f13e7669882c119b53e66237867b08661e427cac791022e3e3229fc6fb04da09ac3c8853d0a7e00ba7c6c6fb1f193e460ad94c89f1b1be4051942a9f130d8c0df83669ee34a3c95f8345235d3d9e7b39215083e48127b3c42108464afa7afc02b004612da7abc435096e008c2a24f4d836206ac04a80be815f0dbc05781f124de1a749284f498e5e1a8279fc43108d93cee3bf87c09e6f30fc31a8c549e671c440f882809e4b47ec210929c9e3f0bac1f594449e371f443e78eb49e2f1cfc33c86bf28dd2a6e54d8f1580a216c2789c67d0df607fc1514f0d8ce219cc75b4f078842483a782c2cb12853bee20f842324413be63d687af1d352e3e0e0866a96e319149d949a386f2268a5aac7a30b861f12555c7370e5e34ba552d23d0d0647d254dc5b10b5a10cc2364a5d8f4604ea52cc66d1493174c7ef4a3582ca058c3e24a138f06275e3e087c302d60dfa2b2c7a30aca1e424d1c3770109252636583770f8524d6036801f03fd244e8a1936509de4d8245ac04d009e0daa455c6730e661ed410686a080cf00f40208066903f207c45548858f0216743e248258ce2249444b868b061a1abc1b687c28bdb1e5438686710f9a249444b896d0d220c4c2a987e6897b19e44a4421f9136023e4ab888480cf17342bc4031811e032c10f803100ce19e425e877d100e28d2033c031043e19e404780cb00ce12f640388b480cf023c0658067100e291422b83f11345019e04783bb0062087c33c8041007e032c0338457100e2e8c55c83d91f8241145c786830979019e0478807011e00c410f80cb00ce24d45c7406787760f54033945107e218b438683bb0f321e2c3bf87cd007a00ec0208825035217fc3f3896d12fa22ac48988a5027618f43238a9f154a2a6c1c4c4a1271d019e37886791746517425e4031843e1bec04780cb0712275c4038b5508ae019c0188b191425019e01d803f07560ef455585ec8063201c5aa83ef1492019c03a943f00622dc41e18a58806300540398067028a01d4a1f8679007a00c401f804114922dc41cc8ef9041a0f0c52e4ef99e523f6c7db8f871e9e3dd434181510842040ca638fe71fa21efc7f24b718cf23f4c555820d14b9275e3be85eb100e29ca2f6c2a713ad0e2610f808f01960e24403877f00e60bdc03a837f0f8a19e42f6945108ae0eec5b88399007a00ec76bc66103512dc601e803f1e5e3ef4182900c8713023c10f80cb0bd6201c1dd8b8f07120f1c5228071007e01d41668a0d03e20b047dc43898df600ec01f8fbd054e07c4506421f811e032c1c4821e96330f0c555c03d007e276e3d293b0843f201c58c806700ea005c555821f129222d64ed806700ea005c10f803f00822a545228b8f17460fd455c83dd0ce21ccc3da820d255649541d8825d0d0651ac45a86a096332d5422b873d00ea01c401e803f16321e94172833907820b343b04b1987de269a524c03d007e2c645244b55807a00fc5398b198f4a222a555c77d146b) (ReplayFast.packedGroup 6 0x2082a8bc6ef0dfe138aa8ac3270261111e0f784468a1f124c38d844a8a13142428755138e82200aa88c3e107b20f746ca48b7888a22dc41a550f8f4a1f02a46c07f2919003609a800d041d54362478470aa171b9c37a84e2aa1322dc425550788fa3bcaa82c08305a9540e1718362aa031ea43f8413982b603ec2c68138a9ff51cc46154e181e25382a7ec1130f2153ee0ef8fb2865f092c01493f5065e3ecaa7cc11f000e02a2a7bc3550f2121be4378831015153d6a618120909321cc42454f1811253c2a79d017107152ae08f94ab026d032604480c8a9e33b84a7888388adb15b422654f1a02e02aaa77c09301e2034aa76c78d06cd53ae134916d078e0b9417882a5054e53a61238fb2a9cf09240fe54e585b60dbc186545f8082517aa71c48501da3b72645cd49075e322a653c3b9075a329aa70c093017d537e310926ea9bb14ec2d654db8a56149c73b54d992ba2292a6bc3571da5535607080df2419534e0488ee0a9a303b4071910aa2cf00d401c803722cd23c649088f0a91f03cca47809ca99f208c49086bca99b14ac2938e78a993045c01754c783a607caa5cc29503f952de07982cc98fb0ef41d883bb18f952d61ab9354a90b09a4a5a9484874b09a41d254b58f060e9aa56c11f2957530c42754a78e6e1fdaa52c899061d528e37783a6a93f0b6c9c65497846e209a9e4c797279143f63cb90fca8d30bac1f6946928dd50263879408a92b0b741d6838ca91b01e416a548b893e1352a44c7a10f81521639083c90fd552060868146a8a30dd4a28547584d20f1c1d0546f87da1ff2a34c6f70751519e1758790a8cb16cc935543f8f4a50faa31c74308d21aa2a2dc1f10f3a1a2aa2cc6e30725514e1da88a4a8a30b8c9f454498f521faaa22c2ed044150fe1ba87c4a86f0b8c1ba8332a85f039405854298a661e42a11c1f106194f661f682eb27b21ff29d9c7132765178e29485e2a82b17343e0540988861a42a03c3fb074550161e18fc287470f0c1d1540185ca14fc7e15311825e4c429fbc8170fcd4fce250873909f94faea208700a7bf14fc1d346df8dbe17829cac7990e2a4e529ecc6f727a30ea40ce83a0a79f024c01753c98e261f9a9e3c71322114f163da87b71d314f0e0b08144a783083415b53b38e2a32ba9cdc7b5041a22ac9cbd47506994e561df87e6a71b19cc3da949c87470b941d1498d8e7226329c5c7ab025e15f29c4cef310754e1629585291cd54d5e0b2814a8ef7227c3bd53558486089299bc7ab025e15ea988c7ab06694bae1728334a2db0f1c8b652a78232069a14ec29d0e014a7e1d78259071d4a76293855487ef0e641fb5293895218542fd528985ca1e42941c2691f8549f6135826d05a542562549094a4eb1d043fd526f8e4602f4271526d8f3e5272935c6af0f8123fe221870f0f36149c2aa88f911ea07b447f86890b261abc22986a8a4cb0614a2d525b91f625da92bc4a90c1606142fd5255885611aa929c4430aaa133c928c8dd11f1493e2998576a4630914a0152198c46198a8fec3ab0fcd47d640d88c4a3e3110c83551e9813203428cac4950f89463e0b18144a31b0944366516d84d20e9a8b4c3c3074d458e126837ea2b7164ca3c8916a26308c47795129a212179288cc09901b13e7e3878f9ea0d718048358598a22f25fca1a8598a22318643365109a8161f9a87ec7150fcd43ee310866ca1f3188c3f650ef8e3e1fa2873c6ed0fd1438634490df8aaa430e47d892ca17f22b448c50b98e3e1faa854c71f0c561fa2851c52b0c0a427e24f85e0a12b182c2fa508d8dea1fea845c9750fcd420e3d087c2a0f3188c3f450718a5241be25085e0a0d7155447b8916a0c318e429d85f49f47093c3664f9f88861a227a4c70d0fcd3bfe3a287fa9d971d147d148e591ca51e42c949a781e6035a4c6c2551251142637a850892fb19843fd4599893e1662412c79d10490d1e339834692e3192c4d3496b8f9e52524b4c0491f3d031e01980c683ff09240ff49678fb64f224b2c7cd278d0276025809c920b19cc4824581916a16024b1c7d927091b4636893c492c303b4a52495f8f6651924acc7372811255e3ed9388929f19cc7a445eb8fae17aa452c7d3114925363398efe92971f5c76549478fa6522219dc16306752506026940690331c8ca1b45998fa220622b0c5990ac124f612493d0926303d49ec46a38ce61a8a1c7c7d3071d1a263388688823f00d408f469f8ce61a7a0fac03703e907de01b81f683e700dc0f9444580721112223c039088d02b601980ac815300cc05440ab806602aa058c033016104e60228138826f011409b4135808a04d2091c0350245031602180c48193010c0644211808e0842109c0470425083e023820e824b00d40924215808e0852090c03502411176024845c88bf012422f445b8092116a230c04908c11a8633986a091b325c446c492792e2249a460c97d118121964be8864905325f4414492392fa24c247fc97d11fd00464a7801090f7253c43d4871929e21c2419c94f106520f64a7883c91df253c47748d3929e234a170c96505c120464b2881091a3259449e487992ca21e2428c96510a121164b28844917f259446848a7917e229a44fc8bf113d222645f888890cf248c43348fb924623ea46fc92311bd24a64ab94528853255c21441d992ae0762434c96710d1)) (q (ReplayFast.packedGroup 6 0xa4b17963703fe4b4cb1587bf088e4b5a22fceeb2bd5111eb1491af045200a40158fef1fe23ecc92f822b251e088c34993f522e658cc21380630b1a117c46794c31192111ab1bd62b00521eec2ddc2292c5d07fe114962b005258bcb159629235e018c02f8229002a00a40158fef1fe2123c3dd87bf2c764fd496b928f22e608ac92f95fb25a215440ff960105ee546c420884b208e2444b1b85baac771a9c1115639ac5608a4014962fa5ba08c4b17557faafe073ab1bd629235e01740158fef1fe2160c2c5846b25b613a4af08791224a0454a6991d4888f018c02f951b0aa2111ab1ac4d92c3e431ab19d5fb25a158c6247846eac570cf402f9629235e03e409a8eeb10b201740e79204ac5308a47f78ff12c6258acb1492beac5758ac1178235251e4ffc92f5631845258c495f81632c560dfab18c229005208bcb17d403251d58b63de951cac530d6c94796290456497ab15cfef1fe21e94a8e5629822200a418cc3191f65589e111928eac4b151c2a8844925a1588e215848b0891588607484c50155587e04580aaac3b0544a658136ac3714d42fd561984860dfab0bc0dd098a13cca78561589220212b09d51d028d58461af8790ac1f1234235560d8b22116a1a8c3510f21582e0e7815722e5274629a85f6939f27444e78084aa0f0124a835609802a007404243298026006c042431986520c643c845a188f213b428e41b5836a1682a7cd01729f1581e26580aaac0b256c49986a4ac0713642b48448ac030c647d9431b82620c6c195c32b0f2157fe3a186aa8b431684af855fd89e63b82afdc493089955ee11f957aabf313bc77054f5806a53d2afbc03502b61214a7a55f5836e47a2af9c29b059d02b604484c50159567638e959c8f4f1e9c3f655f182ca5202af7c3ad07b2229232bc6571dfd404e217844e8a0b404c75a44ff89fe141438044458aa61112af6c1b5290157ae2c68136851303f4182811e84ff09fc36a8288abd305942d081469047011c23e869d104621f410955e780fe020c2ba844d005604c2af2c02d005211340408130abc7054408194cb0269531609085b7a98a16da2d2c5a50222051a826c10d20995786281846a83ef08ac0e981f68137026c06a53fb839e4fec09052558916140c92a55df8e421dfc1e887eaabbb249c4994fe99fd23fbc20e900c9fd3104c20b8fe8abb70264a1555d78df6575aaecc3752b193cb6026804f29d93c9e7938fbb201a0c1c7964f1181be3c42aebc2a72b920a92aeacf2302b63ea2ae9c4c501d202c2ae3c14f01f604d2ae1d5c320ce11fc8404441ab8e11047e654c7860e531a7a0c15f02ae3d02ae8c8470241573e078809301a1573607295cb811602a2ae4c67d29d13c9eae48f2f06023c9aae4c303060a3ef2ae3c23704623edaae2c039006e3f12ae1c4870906416a421c1d3108556f6ade8820ab8303940768ee8ab7f3bcc410883129f3530ca7c55bda9860492addc03500723cd2adcc3272b193bf602380431df956de04980d48b3f12342cf55b590a604daad9c0fd1f2156c649488b1072156be7988551208956b6072808b01524fe69fc81ceab1b19f4ac655aba772225aad4c6831f35569e0a88136ab4b01240228f60ab47033428655a18cfa092c7d950e18e1e110c870559f9f3615447d4559d85961d82acdc67b0ad21132accc679231a3e8cac455979242208a2cfc6790cf6167c23748b98f6a0f74455820d1171565616482510eb9560e01e9582ab2719e473f8e890d623a12ac8c67900de01b4366558fa1021d4c805558d84923ecaac5c79d0d060c32ac4d5891f1e107c7c555898842108c7f4558784820882ac2c25106fd560e08380952855560633c808100fe1b320c1c18302fe00ba2d3c5a70f2155fe42d94c3023d55f612182229fcf05847f3557b83b607ea672c7990f2a3392abcc2f104d60e82abbc6ad24621aa2abac723054d55ce07a84e0839b013402581ccaadf063ca18956eaae312a430585f8aadf063cab683a8a8631e3ca18556d8dfe09ac1368962aad714ac2f45559aab21f9aaa1c4432a8555a61248202aacf0e9c0dc83faaacb1cec35f875a8afb15f426c857aaac71c64a24c3c528914f1e8518605278d50560f8877a8ecb1e8ca0a47638eca1b9c3b1495f8ce6257a816c7a1205955863a684f8aabf0b6c3db88c0aabb483491984052439556e0b1814aaab3248c4b655578c7a1ffaa18c5fd096a50c2aaac53b0b551896312901aa8cf1f6ca3355538c723f52aa8c4af0a0d553e12382ccaa9b18e484a554b858e0a02aa4c2eb0741551e49488c28ef7539416d877aaa8b07b448c55438d12133caa0c8df12594e8e2288493274554fe31e87fa8edb092c1014767892611421a7c76d0ece1dac3c988a328f20d3c2ca836d0b661f12a9ec459120954ee3eb953985c61e42a9bc259071554d612586ccaa670ba40938334aa631ac434453f186ea4fc2a00c7db280154bea948165028e41342ce835f2a4d54b60a383f1029154ae3658031010954a608781112a4f1ee43c855258566083aa91c30503e554860b187bf0f7a1aac1ad951f82925476088810f0f21546e2a880fb0245139e35686cc89bf139c37684de90c703b4431851caa130bc413583a6888b11dc21381212a121112002c0e50066055c09288471066209c00280aaaa333bac09a54f5a9ea) (q (ReplayFast.packedGroup 6 0x20c2c1846b25aa1214af0912509d216ec022813300be03e4a69883b10a23bcc09a803724be092411f8f708d27037405542a9a40a0aa496a452d80460352154c0f901da5872095c03908fe209a002c00525a9034e274846a800b48140028105235e042c084805f01f200ac076856d10d2431c349803925a2034c078812b25ae58742c182a88257007400a81692c29034e349800302564b7401580050212042c2b6920501da04148d78151020e475407c8029224a14b4969857d09de20ec45f885108ba034c09a452d8d2600e496880050056122c2968129089114b6349803925a2122c07c8005020a46bc902802b0212042c2b680ed02a212e4431852d2c39232624680848d27017c0028105235e48140158109021615b4349457d812257e2095c02b000a0424085856d240a03b408291af02a2011402f80f91fde3fc409588131dd6232496995eb0af904ae0028029005600e401b92d124be57ec0958fb29193123c07c805f000a041c8ea8105235e48140158109021615b443490c701da054400e8029208e3bac09a8137067a160cb1d846b1ee213a49f694d301e244922b6c4750ad921a6019869381da0544434456d9fde3fc423f848525a24b5c2b687908a5b13a42c1846a82731ef49fa40d3867a1a4a002c5bb1192001496e852d25ae04e48b9920525aa034c7df92d081a703e49fd803500be008c488807d09164b4c069874d12d124462a792d9021a47540159625053e12e4863808b11db4fe4055484ba2e603e4090884b122216fa22fc5510a9e4b4496c848b053e117c86348c9800a4b7429692d7091204e48b9805f01f246bc02288c925a215442dd94f4919346bc00292dd0a5a4b5c09c9173240a12244648045006a017c96a80ed119f209c48685bc9193011401a805f01f200ac2c1858b0b1a4b6c969848b08d623242748ef329ea4b54476962509721472349c6930d3a589a464d5e125aa038c892452d800a4b7496a8487240a03b429692d3091a04e48b9803500be00ac467846b09d23fb48d7810d02ca4754b0488c9224a010c9c494d29fdb00d402f80ed10d1233e07685a310d246ba464c0f1240a03b48b9803500be21a48d7810d034d21a602290268af7217c0e7452da5aa001496e9205027245cc01a805f01da541c42e920501da582a24ec08b01d2097cb104139827245ca197cfef1fe258b2069c4e909da13bc96d9125037a034a002d17302720012154c58b0b1a4b6c92a92d284fb151c1974005800a45cc015827d0a8e0aa496b832f8aa2153c96892d909261364224427d84fa0aa496b427d81f245cc090884b122216fc24292d4800b45cc07c802b065e00143dc92d702b6048442589110f4657eca5e92d08273055c9024005a2e600140ad815925ae1efc95f4005a18e117c863832f01f245cc0908847106621047758139000a497c01a805f0046007400a802900563fb47f78ff129ea11d446784b9119216ccafb848108f64b44969844905a615ec2ff951d0f2246bc08982ef23aa58ec045928f0152074c13e8011093a133c46d88690a5a04da464d173218e0cbc46784b9027203e402f94f508ea04844208eeb00564b5c46492d1089215a40d848c99fde3fc423b92d32a3a48148d787bf1191233e07c8121108e20cc7f78ff10156022c8ea87ab822a53f22bed52725ad0cbe8b9802b0a8e0aa496b85512c6504e60228139235d0aa63df8f66853f1544b1284d925a107fe14f86ef055100160029204827300a40158049008e4ea4969928f0282123c353846e800b07fc09c91af022245cc02f80290056233c96884932bf6112c19785471f6612e417b87ab000a15f486348cf919e4b529d4c049008e4b4cb1d928e919f45cc7df88cf25ad3efe076815701f215449fd48cf8272111e8d78fef1fe254a20ffcfef1fe207fc22392d082733fbc7f881ff25a204e4223c47f25a904e609c92d322e6053c022803500be111c46780db10263bac3df88c92409233e0a78045006a017c00a93dd119e214c2dd8826919f48140b588c981f204ccad381350b060cf47df8f708b77481407692d4888f4b5c7f88fef02724b4c0ff92d122e6053c022803500be00a47d982f705d2546c423882727d2005406d93dd00520df47d941ff8046007400a8029005657ec1698fb305d21eac3c84139a2e6053c022803500be03e4011801d002a00a4015844702724b5c0ff92d1092657ec225854705a63ecc17b87ab024615f442390c7104e117e07492d483ff053c01481ff01f2117c420413982720cf409980290f7e500c7b8444788f611dc96b832f25a104e60148fb305d245cc09c92d70f7e4fa2197c023003a0054014802b1fde3fc4afd82d31f660ba4a934139829e03e4014802b0272213ca61832f25a257ec2a38fb305ee048a197c139109e530c0a781ffaa360bdc7d9405f80be4afc11e92dd046a497c7f78ff1065e07fa18cd3a9026907fe02f92bf046a497c01482291f66017c17493e880bf00a42dd801d002a00a401181ff05a658ac1148fef1fe204a48b9805f25a658ec947822b0632497a02fd629235e1efc96b858d0f7e4b5c0ff854700c6017c195c0f9298907feb1491af005607fc969844705ee58e419591732bf64b4446487bf25ad0cae22382e91fde3fc4085832a91931634031805f2a3615442db45bbac5616ea223d62b0452) (ReplayFast.packedGroup 6 0x17dc2fc878f0dfe0e9a26bc4d709b61c02b2fc6730f6a597610685b4acab1e6c22196552cb314a4b2c565b83da237482e5659893e179ab2bc8c112495956aa28690aca712442265643836203d47a6563bac8658ec66e56519b9a0f7469a564f82d204c2b26c2430441592e37a85fcac931ac4762564782ca051ab22c24f05ad590e16382c11a655906050809509c558fe29485e6ac7b013402581caac770b1463d56398c5e3a8274eceaf1d3a18bc730563798260f745f444ab89be138c02084aaac6b009c2a25633831e18fcab69431075158be17583eb075158b638e87609b1b36341ed83d71b5936366f483df1b1958ae0828146ac5302f40d656278e1a1e5434554338f1e0ba4a1985fcac4b18fcb0ec60f2c2a060c2fb85f90a8612d401756158a8212cc2fa560b895202f439184e4ac0b00b4219951483cf07e40f3560387f60fd4b00c1792bfb0b948b655f98e7e18ec28655f78e3a09a415055b18fa656c2aa5c3ad0e0a552c40f9536abd71c643908cbcabc30ee416082551e654e26a3786f72711552e0f882592a95575e134871d27cd56de247846aab371294a6f55758c1e4992a23c71d095e511aaa6c53b2a9953a6391957529d20a92894c49f0c0a44a2acacf33111225e2a9bc2dd076654daaa4c6732c0954ae364952aaa63124422853df8fb64f7a4b5c67312d54ea637e93a89fe3055c7f848238462208a18dc16706354fee0ab93faaa4319e4a9054e382be538a29fc7db0a7d3e660288f988b771e5c2dd552382065872a8dc151039d41ae294906aa3e31e6c8f84f138dd23c4aa8ac7412aed540e38c92d085130564144457d81c615f2a80c0e32bf953f60aa95ea815b038c05654c78456531aa78c1512b59535638e9594a9a7055c090486581ba53c2415c2352a4519d633a88648cef19dc41541d98cee0762414c677105110a633a842890cf19d443348a181ea2282353c48f0d4d21161e78844a9a30924b0054c58922580aa5ec6e92bad52e60b39514a90b0dd4a81495f8e62257a1e4c3c92909032606e80c8a923091ca5c547f81c65352a3ec0ef29a14ece38393b2929f1eb44a7494d8f5a25322b0c42f0ac124c61268930813703cc04d53f981e256da375c4912b35189638f862481971bac065501f83b6407a7f1c48b1fc53f0601f8fc0a7531eac0508190a7130fb4aa44d6d85d235b296dc4ab28fe05f41d352d187a21fba94ed47d07214a3e0c980f692230934a4848a1848e0a5416b45b9848e07ea2dac95b11420d32030c5b500c216e22bac3ad1221159e2b385750f214a2602281551de51966118868303a607d22d8c6590b611a9e353846ca4ab1bb428651d58b8a16c2863c71d0ebd42a607991e89fe3154c9fd4fed804211327dfc6e70dee0a827b8c1190361027e050809f0e0135b6173802e92d31cfc252871b0e01244616e95ef2b560c3a434c713093e1814267484b8fb64a22422c62b2a011dbe8b693e30dcb06040be942a813b03cc04e45bb8c0e4a722dbc49b099d15b63d090a88a0316c444285aa89b3315c620862f18c1117e38c940c8633534c0818318888f1dc43b786e4885b0fac1d1432f8f421fb2195c67b08990aa63829530853f14ec32685f484fb1e043e0412388b21ac4482411188fe109c276960c821f058c1ac814481a71124b11842d0a0d00167b3800525ae0aa419791ae80bf1d0cabb40058222160c28082a9235e04148b98035021a4754002808300be00ac08781232c4a153c96a84b925b20a7c86380e92c3e20c441a8ef311e6012428e80d325a5048e15491af0a02041442541118a020aa48d7810522e6001407c810f02224b741258251088e497c95f92d7060a09f42db812284fb001408892dd048a4a3c02385bb25a6111c96b810f0a020aa48d7810522e600d408691d50106017c015845f04fa589441090c70972405cb0f41118b764b4c0878501055246bc0829173006a04348ea80050106017c07c802b02224b5c2b692d1065608fc9478047298a117cb12854f104212e496c90172c690cae2b692d102224b5c2dd92d3021e140415491af020a45cc01a810d23aa0014041805f0056497c195845f2c4a153c25c92d909b2431cb0f8831108a3bcc1448047257e090c947432b82224b5c0878501055246bc082832b22e515b615491af02224b5c08291730aa2043c280832a82231abc2dd92d3055246bc0829173000a020c0158fef1fe20cbc2d192bf08d611bc3a1951d0d563e9c3d2823f25a2497c34183051ad9043e15491af021e0444015856d25a9111e15484468b770aa48d7810f02223fbc7f885bb08f611f496b952725b916ee002807b004616ec89280d1055246bc0dd9205081e4b3a2ddc2a9235e0124280810522e600d402f920501be409a280c2a9235e04148b98fef1fe2056c0ac92d72c5a4afa154cfef1fe20aa40a7815302aa45cc95f813925ad0aa67b382a90b060014041850125ae00ac7f78ff1048609443de81390f5616ec969859125b619840d545bb88d657fc23745018552160c0028083005616342c592d325b611ac280846f0b76090c12886aa8d27022434945bba57e0aa42c692d3000a4b54242805f008a16ec43491d5020e45cc01a882710a6211c0898115026603e47f78ff1026a3dc411f925f0f220c14a8d8fa725a121a6154858b25b61634969802b000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4ca4e8917271d5e8627184df2a16129cafd9454af3f2fe43008bf0a12b18f484a579d8766337abcdc3f30ffd1ea61e787a8af3314a42938e90af2f0f8c5f3418d89360632bcac6ed0fe124ae16f892aaf2705ec0e257918c86408aa55c0fb29555e3e12e838a885710ac2255459a73a50d4a2c578d819a03da9f5c73f0a15274639f93ea8c27184c4e853a78c3a4e9a99bca57266e2d1a439c03710e607daa2cd4590bd15b6638996d8af1719c438787d30e6e097449457898c9219a2bc3c1b90355445e88b87f6a76f439c31993b689635384b3884b10a1915fe21c857e8f531ea487c53378c3a14cc2e09336930f51dc4c388b3103614ac31887f70db617a2bc2c60f2ef55e0e31f89d09afb1fa438c8d7caeaf5d5c45857818e7e5152bbfc4c511d9439e39a86330fed17de2fb85f90f02439abbec7350c6a1fdabbdc63b0cd15de639b9778852f0a2c14b8700aef31cd46865777820e593abbac67329fe22aabb9d47311551196360873b08ca1aa2bb8c6210cd15ade33884432d6d193e307864eaedf05840a4576d84ba51b2bb5c25d0e1a51b2baed75d0fd15d9600e9764a8db0e2ca3687e6aed31e0437685faaecf2264186576580d604c2bb1c24d27d95d86026804b03855d7e020803b09c95296a528972aebb1e042fa54d584923efca6a575b841a22bc451834c8dbf25cc4b6949d28961b7abacc16302915cf612e973caeaf1f4c12c966d893659b2baac24504495d4e7e08366aea31c14161945b2e9f20bc799574d840e0c4aba5c2dd04b207c41c895abab560c4ab92c3cb2e495d2639087eeae8f527448b85e0ae8b1ea43f65743a7722492ba0c7a9079e1fb2b9fc7a9079e1faab9ec739093650f24a3c3b7128e43f2b6bc4a12dad5cee37b82a4ae731c7415256af8ce65aba352c72f0d495cdeabc8220ac171854b055735835606c404a8190ae6706148b655038c2e540ab55c2ed2d553f560c295fc8c9f05ec3274653895e194c2fc464f8c9e3f524a3d46d128d5cc684685f8ae5f19cc3989438ae5b4e743709390ae5717d40ce85fca783095416093c0ae4b185c3f687810f065c92b94c53b0c9a17f214fc29f2e4f1bd4b885725830a185c1d397238dfe17eab90c03f007a0ce2b8fd3b92a6d58ae0b0962a80bf11a402f543b8ce61ccc106943aae3b0834352571b8c6641c2b8cc3cb289d5c2e3e9939d2e154ede9db906eae2f072c0e3809901a910b60bc842caa0b01f4a8246518ca23bfab8ac65b0ffd211638f8844ae271dfc3f55387830a4e1ab88c64d0ff55c3e1f887fcae1b0fc422b570b8dc2256ab4dc6552d355a0638d9680a5b70f3417282690ede20640fc92daa95b03ec0a794acae1304cc2ca45b78e821aa20c6c18d0b6d5c1e1f796f8ae0b0fbc81851f18a5247c2b81c069005d48968579229098a4892b80c4a929bd5bfe3398731094224a2b7ec2eb07d658bc0c588b5030e50aab7dc17907f55be60bc83a2adef32cc1608d08adeb181c3018e32ade71be43c856d585be1e5cb6a563387d658cab78c489119d5ab60c796acaddf578475e569f8f4a0b9429f91688c17182cb4f543385ce50cab14c621079a58a2b76c7430d515bae6b687908dc31b843bb838aadab149cb6a56e9901e20b2a6ec5c529b95b9e099820506d55b962c4949cadc718bc1c447c78f4a0dd43e345e38c06178ab70c5d50b8a0522b1fc6032c7d45a61729168adbf110c2db56ddab5e413ab6dc481119d5b0622196c0adb3126c49456d78e7224a2b6ac7b712c921ee02780510d59214e107887b10a55b4e0ab95acad1314a4b4444d3893e134a28ed4930a395b461e39574ad9f076c1b356cd83b60882b65c3c32ae95b2630781852aa5218e0a8886291db022c07288ecaaff03f408f54ada95a04d2474c0fd02ae55fa463c0350072157231bc637118e23a2b4cc6732d31205643e8814ad8f12bc31d85f8ad8b144c2db56c3a1861a42b60c55d2916046405281a6ad7f1f4c16f80c30f6e2572b5ec4430f3619c424f86010e1207b446e89291f3e1d2426754378f4a50da928d2510ab90e3e1ec825d071d545ea39895ea89b0f3405e951728995aee39d90c6ad735504a4556b78aaa231647d88c4ad6b05ec31f85f6ad6719cc3988928ad6314ec3c855558c725552b57c7312879522e300948aad5b18fcab856ab85de00bab54c16d07215a9e3718390ad4b113426f56a382321572b50c411083a48ba86ad0d709864352b4fc63f2ae258540c4569d8c7e5a6e0bd9570a53b4a74b2c56998f665272a10c2b728421a82a41c17b29055a5e31080bd2a155a56310962890e721cc40a41e785ce079ab47c5290e5a09743e987092cb259bc3b887772d1d5a4e3a086aaad23041c098568f8fa6245c48e949d28ee1b841c9568d89221122b2cc6012cb15a2e0ad88cead1312842f3566f8c02127cb3741e784ce079aa41c63d0c1e520ab1ad63503215a1e01f803b03fd5a1631e9570ad071c243828e36ad031294271567f98460f645f4567d80560642b3dc7ab032159e661183af17a9436699284c521b159563009654acef03d4166565d8ce65972b3ac07f00f20b32b39c49b09a959c607a80beacdf505cb2c566d8e2e24a2b35c24d059959a60fc82a6accf31bc1628be8accb188405e81b0a5070f049415663a3a64b2c2ed92c8acc355b4a1883a689b7) (ReplayFast.packedGroup 6 0x1c3c3ca86050fcd5ef6338870f09362252bddc6ad0d5610c4adb4a8387c624ac1068a83056d5ee612581fc84d70bc413583a8af6f0954160943aa8371cc4a0d57b5848a0da2b9ec73707c21fdab58c7d92d611a96a3986a4aac31cc422c867310fe4e44a0f88e32ac2257ab91c7a5007e00f419b571782f245a299dc7a52a66049ca7393b0977f0b1c5df5189a312154c99d53e7a7ce08920a6c04702995b9e39e9454a8af04cca2b556d873e55b2a69c67129a55b5e3e9973ca6b713740d284e0895312a49ad56c18dfe13722e3c6450f02171c09e85aca0c3183c83056b981e6246ab1ec71d0eb5581e32187faabf3114cacbc73f0a0d541e14380e7050153f64ac8cbea9a71c444c654cb8c1e0614b919168a85312bcafc541389365e2a9e5c19b09b909ce3718272a6d709549c8536988865ec42aa4597adce165a0c6c44303194d9e12e96d6a6cb0e243019108a6c314a422186010ab93efe38e8fbf0ec124de49b9276a6b7185426e4dd3893e1804294870f08861f3c3388d450b3247c448c891703da237449488f71f3e1354267872f0aba08dc24380e902b6374a96dc4432d7250224aec7cf05be2574a0952b38c1e19a2940c6b112bd477e3589376a38b183c9d05191acb224640f688dd21d9450e3038f9f0b921f9a898c5292d8143b62218f9f0e9a21a2824c7232091415e12e8d2ca0ab1d643805049ad2e4b6a7fac621017a1c8cbd04e0987de381e32587fe9c0b192c4214dfd8b9a1e8c3e24df58e7a54fa6f1c499131909ce13984d49ba7565c35d4d458b325514a044ca38a0e307e246846e92271c747fa45d1813e59ea2b3cc1f0ba20d542e887191c0a159c6f1861b101238242e693ca8acf244c6fa85d10e3e374c3908ca31bfa188c3d48d4503e2502433489250c5a159a489c5f70ba1214632e8efe8ba3174470346098a6a18242fa45d18ba2202c702484387e21ffa2e8c8072f4638222dfc5cd0cd9169e29a96b48acf512c2cc44ff8e320d563d09078864b07841b3414d8456210a006c85110f20032092c08901890186211840f083610849739317266a0184092807d01b603d407990ed26ca450c0e48089032a46440ab81cf10b2216c82390171dc21a4cb108913097210ac9ad4125ac7a09349b280ed064a4d9c0af8485039e216c42e94c320920d548c88567024a0bdc27f816302990496092811f0aa203ec9ad91c5008215ca2b3c15f26ca121407681cf10ba41241aa919110b6530cb1e808109fe0bdc09288e90a9e477c0ce936889ff00d40af81cf10ba41241bf833d0ace16fc8e2855106b64d6c959945f008e44c49b54355832a0c8c0e38fe70a8e16fa192d63d049a415c82a816b064a4644191813927da1744098432582d64d94076963d049a00d40ab81cf10b221748238355064a13fc24a848d26d64d84a83823704624a049598321052655ea27fc32901a90c96b1e914303960c94489848d0b46021400c846a864b3b84044832505990d5642f88ef10b2411c0b59365049a13a41aa91430a123b842468089010a00ec876435589d209341aa935b05aa11fc3a3852080c35ed40304325853243b2030c40f08424c5c20d933508464b9c12684ff2322055c82b905500c20bdc1e683250b4e3e9c8e280fb023e530c42d81cf01b60b327d3d51d0289169e207841b266a108498b842325ce01841909281062e0c9417b824d09fe46447d390ed01ca169c8ef8feb833a19a22d3c33d02ae00d482b905501fa578c08f91c5108e0d6ca8e81470f224acc2d3859d008e08ac9b0936708f6209a7d3c1a50cd1018612684ff06fe018487682992ced208e38c85658f421fa2030c33d232203942b2819d26d201848e2856782ae073c7f595c686ab1244020804b01e62442030c0e520ae41541aa835b0b02160c41193670a9e018448490172986534c003960726b6159c3d1942890471ef42ce87908acb0394052833d2322415c82a91df0352578c8e2835506b64acc2b287bd0f2254742ce81468acb055c01a824d20ae41549b395b326b615942b38147005254743dd8fa71f664dac9b0928103a6208a2b3c5670f023e9c2d54567a0ae41543c887c10a7a57ea27fd05720aa059c0ca832323be0dfc19e81a3033e43b407295e3238a0d54b158fe70ace14cc3d185c30aed05360e591c501f6053403c905720aa5c5ca4682cd0e3a0a6414684ff21da4d8407294cb29f95ed62078421262e05ac0b191c500f2108c973824d08364cd41668271053243b4a7891df033a199abd9cf9f08865ae2bd8c5b30cd55ebe1dc9414a70f255c30b9386af5b004442b8172aecf0614b6356fba72a0efc0f8976712e551d6a3a96fb22d95e0e295862f20dd5736304978284bf097cae657ab8c5e4f1abcac71b0ec15df61e7900ea9eb03eca7a56fd893e24a2a6ac2c929a95ad630796b4ad071ebcbbe54098f365022352c7ad0d49537631c94dca9a31becb7e4f9f8f363e7aa2dc7072d05406e388945a83bf077ca6849578c2e0f2c0c283a70f065e544ab420b8e22516c0f8820a8c5318a41e8872120355ea622185baaf4f5c5c07981caaeb70b7cbad892aaebb18f430697a52eba1bd4a9f57a58dce54fabd1c64b20455c4630186071c5d193629d864d2e22183c37a85f48bef188c0bd863f0bed4b461fa81c68dbf1c8496846cf8a52180c36f87e70d9e)) (q (ReplayFast.packedGroup 6 0x1dcaec95910d5e0db437c90791d16362c187972920be537c2218e42861f1bc437c878d0dd23a2c6c5879b2e521dbca6f8e0f1c860eb416e84431f3e24bc44f905b061e04642a45729ae52337a2a4c79b0cf23b145dd95c50de21be43c6866f0dd21dbca6f8e0f1c861f4c16e84431f3e146c7e28f35124a07bc0ad854911821ecc46757d98f161dfcbec4ee7a0d241642628ee6afbb05fc83c880b1d7d41e6374877f20f15f6e40c817f0dd21dfc1bb83752bb2202cbed90791d7d5f6e79d85cd06561be437497dd1f9a419cbed8271058e07c48058d6905ae55cc2218d58afb73cec2e6832b20ce1be437497df177a2ee47458a4908865f6c72157dfabbe15b4660844319655f7637486790efe1ac483c8ec4afb755ccac757d98c3a15dabafc2dd076a0c32ba8cf2b0aa23fdab94c2d7058e07c47dc572783e23f32b90c80b1c855c5633c96f380fa01ec366556d8cf251c43bf956cacc30b1c660565d83063eba195c4910655592e7378e4b0c5e39e2aedc78d0cf219f411083632fa60fe27f4cfe91f263e3c2088f8a975f19f41498385848e07f20bfc819070a2ec40bf8e0d176a1bc437c878d0dd20bdc40c958d175e1dbc75e86f90dd233741dc81f11f7a17342e98e8906563f14221935b1c8156660f88cdc975f2ec40bf8e0d176a1bc437c878d0dd23cec357876f1d7a337441b8d3290331dfc40c417f8efe05fc40cd4710f8a147e24a9598897f5a64457417f82fe0e161ba8d8882ff3af4ab8836d0a3e0afc35a8cdd2bbe3b1c17b84bf297a56341268bb517621e2c37d878d0cfa19ec40c80b51c8200bc0bf819b1ef22ebc0d08117070a0cec8154baf9d7a0b743ce95710f161e345d7830f0232576a0bfd03f0c0a3acc0bf8fae975f3af438686f90f16225c44c93b912e60e443f397bf02da17fc2fd8eb2897f147c15f836d2ae23af41ba8d890d6a3374aef84be8d6b0b743ce825903e23ccc10f830c897f3af433c8ec3097e1acc35a8d8905ba24c41b6957107022ebc5d98ec707a609c4b2e82711d7a1c3416e879d06da2ebc5da8bb317621be433e867b2cc205b40ca81831d66592c77787e71e863eb4072896d02ae4ee477983911062098c05456619d7a1c343ce86f90f1606a42fd81191d663f7cb25c6052c95597638686af0f3a17fc0ce87e71fbe25cc44c958b04be1bac79d425f9f363b8c7be80e502ae097a25fcd8912620db475e879d05ba55c41058cdd0cf23b0c37c8d330e660f6425f964ba9be390228fc51f1d7a0dd4aec8d892c96337440f8d32ac972ed45d8878b0df61e34374867d0cf60a8c0cc80b5033e00bcaedc117027e31c228fc3750a3d55c61d783b12ae1147e75e86fb0dd256346c482a1075a147c66e557199ba577c763556d8f8a12547d154a5821a576aa41c4950d9946568ca86cca8e31dfc3e1543387da5f42a18c67b1f6a1efcafd959ea8030954ba8536b8b8a522292ac80b1d1147f63d29721280109b6136818b2c5d45a606681caa1df1b9c92a4f1f87d65c52353c6a71e3d42360bc962e8d4f050c32291d50b8a2dc43c0853d0f8222a4353505d85820b1c51d4fdfa94a1f9a72ec5c30f81378e191837e9abb1b2436580849a171cfc028804b094a142a43dc74110f52c463d090ee92df1cfc376875a92af123428348d98d7e1aa2453c71526d5193e86290e921ae0d5c12194028c130954a3845f98f620f7c34244db8c12193c2fc96c9114e136c74f863518de398c0c786538c1e194a26dc3cb030a18b430684da914f3b1c5da8bb1270d184e5888b0f005d17e62fc96c90c9d17e62fc86090c9e061463886130ca3183cb63461398a618d461e45f98f9a193c304862d031e201cbaf8bb517620faca1896611a660eacb568e410e26184c74487970c0e1f9c4ba94750c1e5d9c66e963b059e17e48018de31cc9193e30786091c1a19446ed86351842193c6f64651ad8e05ec610460992de18241f7975d1c1618b44ab95710ca237b4b938fde8ca325bc30483ef0f9a33f431692750ace0f541f88d911baa1c4c3288ddb09365edc652820d0f6a19cc39c8ab1155e5f24499893911b2249c40b9391114e094c3428d470f4a50ccb7987fb0a6a1b9c6f28dff0f2e181c8fe905c92af05ec30446518c5a3bfa304cc210ca225bc304862d138a270c637956d12ad18264b78d0b07da18b45f381851aba18b44e289c32cc20eac6088c532ae230c438992750ff631ac37a820d0c1217e4be48c4b0bfe24cc3cb93f69abb4234b944d0b87da30441ea862d1a162c44587956d030a5c948b48e631aba0b6c1b787990f9a18b493a8e5d0f6a59743fd85252c9525bea41862d12dd520ea418c20aebf38346388bb5176255ba9e1c1052785232602888c8a84b1ce416f83d70f6e0834be4893312724e7440e88a712565094a0e53518dfe1bbcbaf4f639ec65f228c5d33d231615449a8481fabde207caf057d78a565a62541c7331505261e3d78986afab093416857d386c606cc1b357d18c861ffabe7c63d2c3951662509783217e13f21c9c6310a56261ca2c839312fe1b743fb57cd85ba1e64a3657cb8d5e257abe4c7b328355bae3d287d90df212d4b7556f38fb25bcc2fe57c78f5a1fdabe2c5f10ff55d6e3da975aa4db14a493657c38a565afa3bbc7750ed21dc43bb896489a71c4c30284d2af8325d40f6901aaf7f) (q (ReplayFast.packedGroup 6 0x50433e825104461abc3a3896102821bc437c878b0cf201340258051133a2a5c5c88ba50a1616bc58d8b5f08b23b248348fdd1e1e41b47b084850412038c2c39289068e26243ca880c92c31b243a387bf0cf2050433e825104462e3c7f28fe10cda3e1c4b081671bc6106c7e949618cf63ca4bec95fb1fb61544ad989611eea106c2628fd303323b625c7d52b2ace5fac36487bf04a21abc0a0867b148a19b433597d92bf6345ca18840f2dba0fec0df95af2cee2e3aab3c6c90f7e09440a086f10df61e34374877f02ce4fb46f1959d0cd61facab38cf118f634d41d083bd1a020f5c815552b8f7e09440a086fb0f1a54ac03c866b2fba378cab383a12a223e5cbf3c41b2055559e37d878d2ace0fd2bf0c1b9074d5f76bf587bf2a5619ac33680f500e219e40a086c90d5e19ecbec95fb2fae50c420796dd07f606fc5c757d98f1619ecbec552b8cf20504bf586c904a21e2c374867b0efe4fb416695df2a5600c451a8a592b5e5f5cbecc61914b95f5e742820d1b5956be3df86af0cf6151ca1895fb2b5e5f62a18d4311e4556be207841b2b5e413cbeb903aab5f56bc2a883fb171e0a6479757d99f36417c207841b2b5e40bcbebc3fb05322e3aba1cff72e57108c7cd410f82c65824087542782821bec3c6867d0cf629146788a4707ae3404a1383a8ae53406cba19536ae4f33541d78e02a97f19f41c24ed59f8e3b542628fc49ea33b8c264905a828341e40a04575a97e0efc1db8d4a82ff068433641419ea22ef42ba814102fe1bc437497dd2e5203d43b05517875a383a7a8cf512fb953b61dd83b11a953d460a0817f0aea3d441ba837702ce00ec3c5867b0efe1b243df94ed034215dc22597eb01ea545c6ae93dd009629dc68583bb163640dc81984ef1e0553b60a0817f0aea3d44364837506ee059c098960901ea53b2aedc03b0df61e34ac183a7297a02d4093942a9ea315d40a0817f0de21ba47a895db2a2e1d72aedc57500765f840bf86f10f1a1ba433e877f20860eec1d883bd2bb60ce4a48875cabb71bc437c878d0dd2352c53b876f19193d462ba803b028205fc37886e91ea253443b0817f0d920de412880f5139d545e07a82992cd53d462ba94ed01ea3d42a76d7eb02fd538e76f902f098a40daa5ec3b1077a32a27b8cef11f9a410c13d8cdf076232a25c7c78b0f1a1e143bf8b8f1f2a06e43354b778e1a450a2bac17f2fc205045bb95d906ee0dd42ba97db1ea305041ba97e102fe1bc437c878b0dd219e43df9729009a012c0288a77174a291c55e850b0b5e57bc58d8b5f2a2e22c22bac36d0df61ba47a8857505460f4c66f8c7d1edb3fbc2118f928aeb0b2c1e98c7b19aa337c6468ca907b20974386879518fa5f342ba85ff1ee13d4606d807d0e8e1e343c286790efe09c41e9965d077a410c7de8edf0f7e00dc13b903b1fde03cc7c98f03206e3eac0af8043090a3f4c11588cf29c6160c2778f9920652dde0a0817f067a1bec3c695db1eda01c403480db2bb253b437283a707520d64a5e8b770846578c7a854bd80d201c43c5878d0f0a1dfc0798f9503461bc4374875b1ee71efc3364f6d9eda0504138966b2fc205fcaec837506f23dcc5228a471a5a33a46ae97269ee705041bc83772fc205fc1608f7320161b24a4d4f83948a291c3724f7382820dd4bf0817f0dd220dc1608a772e52402a7b6d5db02825f840bf86fb0f1a1ba47c18a111ee60ea41ac97291ed93e0e0a08375078e52f27b6cef11eda53c47c1572986f254aaaedd4ed04e2050437d878d2bb60e9c0be81812e0659ac7688f9304f23e2ab81c67d0cf601c4b8155dba9da05041e1958d04e25f840bf878b0df61e343748fb51da23e1413b87bf1f1600c4b3580f300d21b941d48f8d06b2045c0d1866ca9db53b41e38a0d29a22f5aa76c78d0df60e9c0a086e92bb253261538f7394222834372414182825622796c2ad1f0d3b3e122822096ef3dcc7bb82771d9d2d763c586fb0f1a1ba433e867b0546067c05a8199299105060a08b5d1f1e10547c94b5d88365fa20a0c141078e1e340bf81412fce0a64b94836307aa53b437c878b0cf2576c1fc9723177229cc5d18a4515723e240a187cd0f32514c16e972b16ba22bcbeb8b76828353b4bf38f2d0f1a1dfc0a083d32e460cdc0ca8127033e3e34b5c97d906c540a61208faa82835fcca768f2d2fc21bc437c86fb0cf219ec3bf97f12c5e5fd416694b701ea3e340828141205206a4b18850b0f8a183c33084d9204b40942108fb0afeb093c814cfb5084240a2bf9c07500e20b32bf8cf2d0f1a0e64372836300e2246ab2eccdf1b16383c1d7965d1f795fbe66f83af1c1d5fb637283a6afd71bc43748760afd3108480657e782fe1dfc3e1803f1e5a1bc4374867d0efe1b2436597b92b3a1d840428a3529d95f967dc86831fed528633e803f048e52840fe45a38cf219ec2d1846eafc73edc3418fdaabb73cb43c682c905323eacaed83628c33186422557e18d5e5f760bf97db8de21ba43ad54ed8cf219f4ac394ecafb306ec1fc55a9ab523e12aedc6fb0f1a1ba4151972905920d9c1fc95db027e06ec7c657298df61ba415182c91f555926b248ebeae271ba4b89565d9d7e07c466f44e7892a139a2a4c67d0cf65972187c1bd2bd105fe0bf880b02fe206433c97db0f7e0944b8a8375231a11d424997d92fba) (ReplayFast.packedGroup 6 0x419440187f5027505061ef8cea8277050409d83dd02760f54a138bea82cf0f5c6124141828233c40a08a95152e04ec1ea86fb0f1a54441d48187182904ee09d81671b0a56220b3c14102ce2a5454b86e90efe0eac3f581891b9936160b381411b0a41e46e64d8582761dfc3e1814102ce37043ca870d152a2a5c09d86f90dd219ec3bf86af049e1f146fe8a491b5a57ecab991431b3d06261d885871b29059e83c81890756059c09d867b0efe1f0c6fe95fb1bc636146964de38df21ba49ad4d858efe04ec3e186af1bfa34d46848b771a2d336601e867d0cf60264083802e98f71c1c3868ebc933b0964a364825a77220924aad7152c891dbe12282228313062409d900d08423e4a2fac2450f8506260c481672e261bec3c68d3519d20ed46808f83074d0cd62ba8e0f2f3a362a0c4c167148e1e340b386fb03120e9c19a83b11a010cd609d878d0efe0ccc19a95df297e3fa219ac1671a6906263bf813b0f1a0cd43748189032e1fc469a418982761e34b9183b10dca34020b3c1410cf219f4113816707ea3f5c106876f031240ac1d883af1d8a577c66c41898cf219f40a0822702ce0fd47eb820d027640441b78d85075606241e78ec4831319e40a0867d044e059c1fa8fd7041a06243b741678df61e342fa8167074e2ebc4aa820d0cf23ae43c686fb074e04ec1e1916d1b0a33641b781f11f7525563c686fb02ce0e9c2fa82bf0cf219f40a0822702761dfc7e8836f078645b46468d8504aa1ccc15b888f283e255445541678cf219f40a082270276059c7e88fd707323f4c2098f8682cf050433c8167041a2e8c37245f5827656220c4c67917463ae45d2813b0efe1f1412e82df0702050437c878b0cfa19ec3ca870d28da17fc4ce85f51f5e06240da83fd1eb20d14808499d8276050433c8eaf0c0637f4beb49558d5e1f0a3b7c567041a34020a6ccd9193a083463d413b829a04ec3b785cd1e751dbe3bf832b0f811a2e32293c281030204041837e8d0f3e847c3869d1f6919be241848920bd152e33c867d2af91386236905884eb3b8c77685511d9904ee09d814d2fb5059e54b8ba5041a291a09dc1672b1a0c840a6813b2086106c7da413b82ce5634193878b0efe04ec33e8167049207f4aef827502ce00fcac683210cfa09240fe95df0a96564c37c86e91d7a110c72080bd09c1152e8178275176a55c42c38e0c84eb19e440596488317567c7914167829a1be43748167031609342a58bb1176a19bc79d8275149217343ee92552ae63c3a337cebd176a2ec433c8ec3028219f411186f90f1a1e14374877f2fc61a7479d8a490ba6171407a95731f323b9c720454b8f1a1dfc0c5814d1e76174c3c286790b8a3e640a0867d049a088c40582750e9a3f847e3906920b61a743418eb884eb05340a0877f031609344eb81671f9a410c49883231e8e3bc48338f3b0b8a17340a086f90cde1ba42709081098a367c7218e391c4238a4a2497df0d0e152cb5f8dd88317053413a84230316082475e4275a0165f9475e874d1ff90826ad48fb48317108c3a78fb482cf05340a086fb0f1a1ba43bf83ab0fd6059c19c89d700da01d412682a10b0e08220c3c187031650aa0b3c6e907561bec0b3824d054201b401e877f0fd6161c1bd8209875631f4b2e416782ce05340a0837f0412049c1d5803d00d2161c37486fb2e0602cc15382751f1a0d1e167928e84eb1ba437d83ab054e1dfc3f580f32e4e3dc4b1d97e4841305340a0816706fe3cec01e877f0dd20eac3f58209177a2922104c3ab0df61ba41de83b104122af4a5e95db054d082637d878d0dd20e9c0c994c8829b050433c82510f7e0d1cac89581231a5c54a2f847506fe267410483270d160bdc37d86e902fe0a9c16b814d083240020a6c679028219f411186fb0dd20a9c16b8275029a10647fe414dab8a10647dc8edb1f1603a413d815f02991a2e12887bf068e5644b8a958128be05041bf899d04120c9c345877f0dd21fac35786fb206e40ec817854d207e18840d08f0f054e1d4c16b8fee8d171dfc37487eb0f164e2c764451bae423902104c77f0dd226743f5825102820d1cac0837f05ee19e48c6847500ee5644b8a945f0f7e19f4357878b0f1a4f5452e81fd1d921bc437c878d0dd2082428d880b07621dbc706451ba07640bc2a88f2e841307a43bf86e90fd6050433c8ec71d7e3b146e687050f361ed434589251196248c4aa90510412146c4508b8f0ea6378a28dc6791d8a1ca475f8705177609c4add86f90df61ba415284e1057e390c3aa84430a36417c79a8ee302b656fa4cec25102820d1cac0837f05ee19e48c684752b225c54a2f87bf0cfa088c35786f90f161ba41d58323064229744ce82d7126209c4aef84e11d923c3c76c880b1daa390a787cebd1d8e39045bbc79b16ed3b664058ebf1c86110c82f905b2b763afc721851b08863f6c79a815b02993b2692a8e8a933b0d1cac8971504a25604a2f878b02820dfc1918a5d0f7e1ba44ce8de30ea62e3c92a973f1d15378e83b905b1e7a3ff42a892552cc2577c745499d868e5644b8a82512b02517c3c58a5d0f7e3a244ce8b8faea240024cec3472b225c54128958128be1e2c52e8e890d5e108ca1849899e5656cc7bb49619d7a56646c445878df61e34bf642758dd21bec1508fcf1fc23edc7e9875304ea33721a3c7bf0cf2)))) (q (q (ReplayFast.packedGroup 6 0x1e340258093022e05dc8f44093807619f433d827880bb0174074805b1f490176768805bab8206f407680db010e10e42d4825f0096024c81490371fc2016c0fb805d10a607d20fbc67d29223f1c04384390df21ba4ac18f3d298e09c49e580be80bb03b40de80870cfa52447e3805d0d0642042d4804b0076024ca15843904be40dc06d878b0f1a045c09b81f58802412a09bc24f012600ec3c586790cf6034428381c12c624f740b485ac80b703b4043867d037a52447e385a920523f84025803b012650ac07c843904be016c06d86fb0f1a21ac4388847026e3d94a8c81f5067a412cafa80d101aa21441d383f4826f40dc01d81f680bb03b433e81bd29223f1c2d490291fc2012c01d8093285603e4043843904be40dc02d86fb0f1a04dc82583a100ba21ac438884703ea3d940fbc21309c23cf20fac05b0692546202ec1d300ba036c3bf81f703ea09c41df83b3017e42e47004137837a20e412680ed0cfa52447e385a920523f840e9804b0076024ca1580f900b6017406d878b0f1a214ca5b95f501a2141c7b2811704e207049f681f520fe123443590771dd6162c09b483981da06f42d480870872097c41c48538376034209ac853026906f607580ed1ff9021e04381bd0b9a0caa427c0fd27f520fe23c88269073407420990368feb03ccafa44938c32124cad241bd8cda06f40434213809a084a375c15f02a23da230cc049008e3f722d4c0ed1e21141e37886f927f203440e085068b4709449f645a18e9a563a2a5c14f295505de0ba81768a07053ca7a449386b6152a0dec6eb1e7619ec24986192bf50626293855c830f34fc6af83b7190104963f28f928193032483f84ef20e5032627984f720d1021e7cd818720ca06f47be80871e16032479a80df032a064c8178ee3024a02240c494f30151061e0648f35037a3df40c98186837b021c78585a9037a167c7cd905b20b2037c23c857d09de20fc82388f310b214840e7874d02ba419c3df9014837b140c33441879dc6021c78585a90a06418c2cf905b1ea24164094c4ef10c9021e281906301923cd40258cd91efa021c7ae8f9b02a204a47718f5111d904a60c390650096032479a8cd90dd2140c3bf87e90df213743c585fb20c600f433e867b012600bc094866f0c924fe20c3d05b037a021c7ae8ed50096032479a8cd91efa548c7cd4087a0b6012c0648f350b52140c831803d020a061ca159065010e024c7718f5101d202ac41a88f30b42416424685a28cdf19bc34e8c4d0c0a311234ec6010c0e317a337cc33185a180c61445a98cda140e0648f350346378a187c04d00a216ba13cc04b279d084e082942a830f04141874145a02e572a092c27104f609e47e294bf1fed03267cd80c908424052087c2a307a50326ba18f9b030e3c2c1098ee3011203240a28fdb024a011c0879017006a055c5f58fc50456409a109c24d01ea084c14c82cc842719f4a488fc5028a3f6c064886d298640bc18394c704e2140c04a82128a071be4374967109ba066c109cf7d1f3603f4612418781920494a61804b04263f147cd8157030e00ec049942b01f2097c81784e1860e047a12fc6f90dd20a640d284dd29c1061e01a81451fb60324436812504263f14115810f008e3e6c80b8ee3030e40bc270827104be50bc7a8819d20c51386079966a8427012c12680c9202e19f401f958d03fa524417b82711dc653e4ae5814f1efa52947ae418784f6531a064c0c9028b090c7d540c9806a3f6c02380c91eba053c76d810f104204960de905a821f16a482d40c9830e20e40b18503208a084cb958ff70192043c77181251e1606ec06880230289043e41c8503208a084cb958ff7021e11d403b80c9049a058c0c3804d1fb6011c43b8119006a1e3433e94911f8a4f540e9822b126208446ae90670d3a4164246905f20b6056c0de8820824b20e410980dd0249043e064824d02c601340878085037600ec7cd8f0b1dc633ac09240c98cf219ec03e80f301ea3c2c82d8ee3019213a427784e08427140c8228163030e3f6c023803504263fdc11682ad1e1606ec0a2802301a2036c7cd905b02ae20842d4c4852b861efc82f42138a0641140c3824d06760bdc2d482130de21fea2d4c3fb03663e6c7be8ceb11d1140e1ea86f10a061ff409d45038fea4194109cfdb008e24ec01a905b037a084c82f815b090a3b6c4104213a0b6167c3df905920ce570c34e82310e9a1aea0dec0ed1f35061e7ed86f1109e0d648228187037a055c7cd41bd86b2411419e8877006a19f476c8edb1b0a419c3378ecd037a074c7e2803f2b1a09240fe8321250640bc1098f0b01c203747734213809a19e433d94a51efa0e0c2b3869d20b2140c2d48472837b54941098f0b0d3a06f406b850320b1361676c8359208a058c19e804710ee0944aec8fc503a6549478581bd01a2024c1948ee308ea36144104ee79dc652447fb4edb845608b47e28ff7175e378a76cc163009a19e403e8ed9045608b41188fc51fee419ca50918c9db3036c02388210cde419c3df905f090a416a427c33d109e571c7ae4ed58b0619e433d858b0b22417c60f90589d9b011c11888209bc740bc20d8f9a9b0b03a482d4ceb81be03947858ee30376024c06d80d08cdf11d4337847d0b464162612c157023d2faea5f827101510626044950120b505de0bb942a830f) (q (ReplayFast.packedGroup 6 0x4be427b92f289f700ec01f9091223609dc89544cd8e2e126c349807300ce144c2618ba9172a1f343cc83bf2e5e1f9a184c9f9061227a4349807300ce144c5d489ff0f320efc321863d169e5eac5b643098c5a01c4039807513f20b4439c8693007e010427d864f133e09541608fff24ce3fecb36897525da09ec01f92670d2600f48bc830913d2019c26684cb0fce3c024cfc9e90c96267a327c03d0076005c01f909b2182433418282af055a193a27dc07100e601d44fc82d10e72126c4ef801301aa1a4c033803d007600fc02091472122446c87f89f1225613ec2668277060e0c2447193f7140927e639c849b00e201cc4ef801301aa1a4c033803d007600fc020807513f2286c8a39091223643fc4f884cd060e0c24531862d09f6238c40b87e705aa44ac1628ba89437286c5108a6393d21fec28ec6e70a3928860338a2110162722510c64b13d1286e4fc807313d21a4c0338ba913861e6450d862d0cb619545a78b6d278e0ed4b828aae943701cc4e189e913be005c00c807500ee210c93a9403151611b45ca820d256a13dc95d49f993d2277c0398017003201d403b851313f213cc27789c30c96210c93a9403151611b45ca820d256d27e650d807300ce144c5d487130d261e643e68739002601c44ef80d5008227e455782dd076a0974a29946d1162130c78496d89437144c039806717521ce44f483d5143651ec5108b950c5a190c31e8b4f16da11643029458944301c403b89df13d2004c06a803b00320104a89846d0246131484984ed211d286e1ea89e913be01cc00b801900ea01dc27984ef0566270c3259513044211b495b49f980e201cc03a82d5078e5a1a4f8c03b0082451c265909093d32cdc0338bb900e6202c5d849df966e01cc7658bb100ce202c5dc49bb8e8a191c4014971860a47aa349c07314c6019c4058a6a80e72cdc4b88067166e01cc5dc8a411712115c3ce80310e3a281440f95e103e20ee4559888307da2264a728a9080e7019c59b869313762cf45398b3700ea01cc03880772936019c6f18ed5141926ee811862d13be27a459383bb1c022d8c32a89ba93d3277c03380310e3a27a45108de313a527a603380310e3a408c31684570e7a0eec4fc89e91c0254fc4f849f987761e6440f95e103e2378c54f888307da2264a728a7c93bf019c018871b08ae1e644ef8a1b15aa0eec40f95e103e22a6444183ed113253944fc4a739ba62bb24fcc0671ba629e2412d53703e220924b8ca7312e2408a3eac9d313b20d744fc451d80e200ec01f80750dee1cf479444c18cb611aa1aec25d15050b0e3ce942280cf13fc0334125841a5f22091c125228e4524276914480cf2a1c2b680670f422cdc00c807500ee048c59e8ac516625d74765835d15ea2cac23686cd0a261ac49b5937d08b22c7a091c623166e048c5228bb10e5a2a1c2b68aed0e1e019c78887a100e200ec02080750fd21fb439083ab141a0b4412a82c325de43247fc84c10b521ea45394123950e15b403387a1002a006403a80772eba3b2c1ae86cd0f824dac2d985450faa18b428e8123143647c4515451d957e47c457f412380ea01dc3d080672eba0d74366856d150e010439c812315a22db45b384430a390d767658015002e006403b874124ea51ec321854508d64f5cabb835d0d59048e294975d150e15b403387a1002a006403a80770d9a1f049b585b30a8a1f5431691f115c22b2c0918ada8fab420c3d087d50ff61ffc37386f10fd60d443c8831714252a1e2b68b3700e601c400b807500ee526c5178ad51d962c147958b830a2626ec325884324ea500c54382d516fa083416292949e572cdc03a807300e201dca4d97a313753ca616a82a29e232cdc576844316792cde59b86230dbe1ea44048ee70aca0f2c38c8a3b1706298c557881f13fd3c3e38885a8966f201c5208809175200c438e8a0505825fcc38d8ae717120f843f9803f00821a4c59b844324c64b7c0f88a6b16321df41fa4f0b8e7e18ecaa84ef187a240b2773c7a121f13b8e26492ec9db71e843f54ed984d258ba76ac71d0061236639d88d88bf308342fc49df8e361c744ef4ecd85b621da700c6030f2e1c4c88485989bc7110c3038cd89ba71c6c0184d8585fe527269fc7a1075643e2675c2df28d933669ca85c9273132063cd8dd2984b1e549e340678c36019a5f5c2050979140e0228502954b1afc3e049f593fe12f44fc495d8f6225724cec2ff0ab924ee1ed95369263562c9cc48778ce252a2383c70d0e0e2e0a432c7132251214e8f6830724292126552924a90731164a08482b8e1a1c544fa47f18e2a2672349c61d00cd16a6338943d11023cca2b8c79b21c1158e80d83b32e9d147628991de8a0f110c9cc44e1809e01343c7836a88571c643068564870726d431a89b085131a4c277851c84f3122c215425f9056212414441f79fce158c2b88790837b1ed4bba41378e1e550a092c12526ea13bc9b7412589ee13cc9b6405d80ba016c06d808708721be437d878d0dd219f43bf81bd032606840cf8f6f1f5a1fc47c983a703ee52447d284dd01c6130c77b81251bae38dc1c18209026e3e5a0fbc05d037a016c0cf81a11f16038477b8093024e07dcadc95a128e107de374808708721bec15094e128c24fe20facf8b01de3e920dec1bd00b63bdc0718fa4837b017401d80db0f16) (ReplayFast.packedGroup 6 0x4c0bb42138026084a372c0130dc9161e009858696bb004c5ae4549802615225b6c0131ab92d9e00997ce96c7004cb7548c9802623225a7c01324c92cf600996ca966f004c8244b3180264e1a4e8c01313a12cae009956e964f004cb55460b8026182a58fc0132da12c66009969e962b004cb0e4b0f802658ca582c01329a12bfe009964295eb004cb124aed802655d2573c0131ad9244600989108307004c0c14ae1802649f256dc01327bd14fe009853e95ab004c7894ad180263d32565c0131f292b160098f8c94b3004c52c49a38026268a524c01314912afe00994409573004ca1549638026258a559c01327c12abe00993dc805f004c01740858026021254fca9f155e4bdc26292ee955f132c7714a9fa19e433426190c8953339bc6608a958f2a0ef49e34a91841a29f2545d2d525a613bc8924a878e7a0fea050c0a1096d15fe3c5857f010d2a0e009858710951e263ca8f4885e3004c3c482f305e209a44e84a7daf9250b4b4143c1844a4d5412287c885a7004c1e0858705ca1f6c3d282d30f2129e63a082208d9f1f34367483f809220fa539c7d124d9133616e84cc94d70b948fe4a63876a5f32453c7cd114d0e4e3d78392948b1c3cb6f42738daa09ca520c029267528ee3e89366945f1e64b7d4a2b8f2e4d920e9c04703a5130628984c08ac709642b146b587661ad2512c7992ebd059e1ef816694431bd4bdd4a1b8f364d8250bc70f2f65285638792da941b0f8cbad49df8766277a502c70f2ca9270e0a789c280ef0b9403b49ff8c1e5d9a4fec7a525d5212e3d2884a93f31e94af349f58f4a54ca4f8c7a52a750cce3d283328b8714cc2e148738f365ada0e9c1d310e527b638d97a093d31f44b3749e38f9a5b624efc79d2e9527663e896bc93a71be49d449c98e125b124e1c0fb023d267e1ad918e907f03b441f451d898a147232ac14f01f6164432a95b4933759e4473c3b1077a2f12469c40f08124852169c0132bfa0f043d2812f03024ec40fc82d29117004c3d194d104da05e4a33826b05a5213e034801b07a202fa41ec6e70dda142a415c7810b5d205685a9245098a48f229dc051009a14ec2d745c380a201342e185ae8fab1664aa28f9e84bf074c12f4147837e051a19bc7a5066d1df60b185a529ee3e9a383c5b328ad1a7e36188e68cbb1644a914211808e2054108465b81be213a32ac83d11a63b84005845a892315bc248844d085e0c6a327cba70e4227f21b9c53306e516a634f8387870e13e22b9c369288a0d922afd35f228213bc9b145578c6a314228ec0e52c3d13d623f848726e1130624d872b09f10abe15782ad256111b689691230556450219cd5dd12bd0c263d18e5c85d339fc40f8d1684171e741d982590ac6082c202972880ef1e941e0833280eb058c7d387a506fd01ce01b949680e31e94174833880cf157c3b585568083004c0428911049e1f0a01fd21d221a13bc90d403dab0e0d9a01dc013009a15ca018d36321d613149ac4019a2960acc95c40178f2e180c884963e802b1b043ad4013802628bc009803b08da004c01d87950ce2193c50a803d142e00fc22b803120460fcc38e865b0caa274c51297c31455004e03980150612004a00ac0130e8e16a401f803d0082005c03a877d08ae408ca0189d907e6196c32e89f513da50944f1401380821df401d880b007e00f400983f30b5227fc28e87fc802701cc01f885100e200ec38385a90f9a00540098017003209741d883d900ce0b145458613172a13d44954071802e006403b9515098249d2033c03b076201c403a82d50082019c3ea451d8a3a00fa2d4c03f007a00ec02083bd0582202c03985a90efa2a2c1ae8b9528f6266c93a45a980821df401f803d0b521a4ebd183f28b53115c01f40738076202c01f803d00822abc811877d1336115a01fcb37148a01cc50682c1007d01ce020803f057e019e1e69686807f01043be803b007a2cdc55c83b1148a005c03a9403152a0d744058ba3097a2ec201ecb19008100ee02087a5007a00fc4458067156616a401d803f00e60eac1d781ff140901ce34980671566193c5488075002e500c520835d173612f40398ba88d27019c52082c505822ea41848a048c9f1df402045a9afe6019c0398ba906131c74018c067006101ce0338a41058a1d1c038807505aa019c020877d166e2ee45c48747002e01d403b80730d9a1d04abb8067166e2ee47658067166e2ee400c80772c0e11aa039c067152201d400b940314822cdc5dc969317361ac410692988083019c00b801900ea01dc039869313be27a402083090d5e16a45208ba915ce193c5c48a050d62207c5cd8ab30b6e5a4c23594031e3e27222d4c073008216a44058ae08b5301cc32785a9101627fa2d4c07308da1f34327882b0d260efc405825500e627a400989df0d26005400b80190c262e0c39c905d0b5212845b6969b13850c2603980410d260c244cf8ae10c9e27fc41b8b82933f0c24020869300ce202c573864f140a20dc5c4464f80e201d403982d5007600fc39182a30c424d4227dc6e70ff913363cc83b52ed901064ef807300822c3c033880b162911b64058a3a80830104184c0731476019c4058a40808301cc03389f9008227fc4058a0480830c24038807300ea27e4168807713be27a400980d50032010412a927508da048c26684fb0582))) (q (ReplayFast.packedGroup 6 0x13445818ecb0d1d0f162b68033006e2b7c69f82c704fe220c56988cb06150aa627f83150ada0f1456f82c71a7e15b40198037007209fc44188cb05522b4a1e2c033006e00e438b86250c02522c46d88e111ee22243bc879f1dce0eac13f8287058e096455683c514c118967738033006e0eac31287a7281224bc444827f058e2dac4cb8b3115591e9e311856516c22e04bd2868e8c4b0eac38b8033006e096414388831102221c46593b911be50240618b6117022a1430684d1287e18922adc3df276d0c562e685c5062a2c742ad84ff165d156e592830b124a20244918b3b25023b2c57943158b8a16cc2b68037007200d418a879b0e221a4449688df11f6156c03385250a4e14a42ff8ac91686208c9d08b4d09a22be218ac5c50b662d1c27f8b81062a1a3e4048b8c862b15b4569975d1d962d84581851302ed0c461888315174e1a3c5018b870b9a2cd401b80390f361c4434890c30f4d1a3e14189990d1e1f1c52482c90ec51f1e16587628d1f26642ea848f1626173459a85c516a6149c2d986af16da28ccace873d176d123e38e8f0516da240a18ac2830b9a2cd401c848f0f4e23e40f68314891f2cd43cd8b86862b0aa45c34311862a0c42185c70506150aa63cd82a8862b22a44e3431185062c4c247868f108a2d4c18a8a8f0eca2cd43e3889b0622543c53447c78f6651cca0d820d147d0c4601b803506de0b6c3cf8310862b2c4c141868f108a2d4c24787c714d21ecc0198037006a2e1c358879d174e1d943e48b3506da295c52d8ae5142a50245b7892f1bea227c5db831508065a0a52dd6e7176e28fc31a973c94af2cd45c380370072296a422c48f05062c4c4228ba72f221d943e48787176e2e1c59a836d0f021e4c3d287ad14d2295c5478b71138d296e4c181ed28124e645728ff51405295e01b803507be0b6c188889b112e07b44bd940921ce2b94aa68b6e908b0a0c3588b8689a300cc01c849b0e12144c268468f891e2c4c1418b870d1e2494491895f16a61e1c3c089c716e22114547468f806e00e434787930f81123e4e38b870d5e2c4c1418a5b124a248c4af8b530c8a2114547814314ae123c8ea4a5b8d5e00dc01c868d0d1e1c3c3cd8ae522222cd252bc64502862a6a519c72f08b218d448249f7a7ea593a4cac7cd0a5247d41c4496986da1f2247ec3e91521224e0198039093e181426a4845915628fa3d3c039006a16cc2e2855b0a4e2d4a38fc6030ef1189652b8b0305ba5aa4b63430b806e00e4358868c85071c7c4ca862516ca0a0c5cc8b310ace185c4228a5b075a0c2c3d3974913ed21161418b990c4a2d9430b871f2e890c2e1418b990c4a2d945bd89951662159c01b8039006a0b741d6830b113607b49cc8b0913ee1c14a818b928f4f0a0c5cc836d0f42208c3e18b930d5e2deca008a328c4b0a0c5cc86250f4e2ca4300856d15b11e9e31285ff05062e643d3871f85062e6438f83cf14b51c7e38f879d16f51c7e1d58283173200dc01a871f06260b741e585668e3f226c0f68b7b05062e6401c939907a227da312c283173200dc01c80351126159c4228a5b05ba25a456c8b7b0f3a1c7c59486290c4a27dc1d5974d27311c7e4228a5b16f61e741418b9912d22b64315871f1126159c16e8037006a14a446388fd113e0c4c1d587ee970700cc01c803521e6067c8c94969908a296c0198039093e25a426a88db11962dec584c03700721e7434849698e1e2dea449c84505062e64449862904d20f2c0198039006a25a456c80bd0c56427487995e529d125a61418b99112618a45948033006e28545bd489385062e641e5803913ee211452d8893165214a43cf88c711f207b49cc8b7a91270a0c5cc80330072521c312870315b22dec24f84d52a824e62422c2831732211456c8033006e5df45bd8a1516511de629488c68c4f0c4c10f82868b9323dc44c88c70ef20c4a14bc3b1006e00d43cc95ef05ba56aa147c5c917450a0e141880b17250a0e1418b09132a0a5c14787e51126250c3138ad8928700cc01c967291270a5c5dc462787760ef41d88a5b13ee2cdc2b3428f852e0a3c4038ba10e7a54fc5b286050c062b6459484a58b9a43ea14bc70d16f50a3e313897503da2ec2141c03300720a3c56c871305062d943028d3c85070a0c9dd8b2885070a3c56c8713050600dc01c879717361f9c4ba81ed0d222dea147c28f13ee1c541418b83172600cc01b80392f02250c35782bf04fe220c465868d16f50a3e252828317062e4c39f8039010e00cc01b8943019625a414b828f051a42ea313c78916f50a0e5c18b930e7e00e40438b8916ca189c594828313ee2ea456c889317292ea63cb86030a52231c47c88dd006600e4389948a8507189c594879717122d943018529118e23e404788dd17062e4c01c8087006600dc38a83b72916159c56c87db128625a415f82530505189e3138ad90e2600cc5d4803917122d9469ec49f09aa2ee646d88cb17632dec5d1c03700721e543484627894a189c9378ba297532e245b2860515b2566c5d1c3bd13ed2e6e2ff8b831726181c56c968128525a74ae74b8997362e244fb4b9b97062e4c01c8087288e2e561d8856697130eac4ca83b715da159a5c1c8051d962e825bec3bb076234f2472c345295921c6a63830710e2211c4e141778f661164398862f094214ac47284f88027) (q (ReplayFast.packedGroup 6 0x122411e88ce8dfb11e4b0645778f061e3c2bb46f38de61bf4285445d8df21bc42854445829e1112056c477084e13bc056845d11aa20d207dc0fb2b4d2666062877a932f07c4799882f28110bd631885988447009417a41e383c6088a4c9d23b099642ca4c8c2dd05be34ea4c7d27f21d209dc97149438c22503c376961a92631ec43d687af1b5d0f8e1f183e71b3d24ae079808486330d0418c4369809a013c1b442f580460bd2490c04f048a0212487c59d06cd241e16d81bc918b149c462818891c31e6c9d79658904b0b741d9882491b71e6c3cf8d8091270ecc44942078586081c9cc48c7918e1d4c3a791e6918f47643a691dc916f1d3c97c42e99ad233041748de8913f00e401b803321790d363d8834c913b1abc4b4489385ba5ca4a9b86af116222bc3e481ed11320db449845698ad254c2033c443125a23ec033488b8d06120ca6748879b2a0b6c6a5487daf720cca422d27726060c148c1483ba90a3f0438f477b8ef63354403880919a613fc66847a78f4a0dd43e1477b8f4e1dea401c3ed0ffd1dee93a8ccf2046334463b883b0ef6200c650477b858a0d743bd44b389662d8a41dc80319420ec41d68cd30f52321a401ce0917a11e9e3258bd08ef7325c7028bd08ed700b401485448e8b01e41bf471f85c60dd419b420b85ba082a36dc16d0c461a8a36bc7332e3917d6a0182430be91b0e22190df28111a8e3f687ef0f06528a350c45728f646543e1468f87d6222a346c3e30999193e16e88768c4b586c2fd810b0261172638c8aa68b57003419982e7280513461d395090f1a0bcc4e844a58db61b5cba34135ac42131445b40c58faa51948f8400d85c60cca004c22d001a20ec0628007001204d222dc3e7294d0f1612383328673236435f84530f8216cc2c943118e6e347478b977886171cbcbe342fd8ce20c1c17e96570d210a5e13c90132a6216aa141d40d0dce1fea13fc7190eb5086e11f96cc841f086c3618ed280b3093c1208ed280af1f44b7e400184fe000414180590d5e0c2c4038057062212947fa8339041e3b2c14b433989420ce41e28b3b2f222c721e2c0370f2e180c294877911f223d40f6944b2c4e17845c6862d2045083e579820f13c10ce601b895f126650d449396e32c4e2c92188caeb2f4626b2185c2831016015c5c08adf0e1a1e545d1892d11f61c7c2528b2e80b3202c02c8b810e1a1e545d1892d11f61c7c3b28b2e80b30a0c02c86210ec65154b7386f52a16537c05d966b0f92173440382979676282c107c3bd0621016602b8ad30e1a1e545d1892d11f61c7c3b28ac280af19cc40587131126236c4658ba311ae512c5d4860500ae0eec59293372f06428c316863100b1015e389889311b6232c5d188dd12ea235ca258ba9093e18143f3876b0f32201c2f0862d00b25e0c22d8b8d00ae408cb6b8a3880b32e3476590231619015e01c8087171a408c5a68a61155a14cc42540018002015630e85be800718f49df400184fe1a34141827f0672000400183ab077a0ec402a868f100e1a8c5768fd5131d01563cb89931546294c4f78b37159e1c4c02a880716e9015601c8087006a3b2c57e884b1286149492840038f2e0a0c01c8035000601544b9896d11ee4ee403388c7031216cc29287a7100e015c529943f150224ac51440578c1e47141e2830b1fc65554564862515f101563cb87890fce202c403871316c21a84b4e89b880071e5c3e68673007200d400187b30a4e062447a88f7118225cc16c878921fa1f9c40588070e26193c5b040038f2e000c4b988f7118e149402a899314a60f0c5414055ad92532c52740038f2e1f9c40588070e26083c0c296c90d425a145ad40018f2e015402c8057006e00e401a83bb0b9222bc4b987890fce202c36a87450626226c44e947311f6019c46381890b7a1dcc487890710fa248446686bd000600043d38803041f13445a140018776000402b829728d6083a3a2c797077617244b987e70e26201c405939505b20b7416d877b0e8a1e9a2e4c037006a1722268c80b100e1342401c3bb0f2e27fc0c296c915f218945649685100e2d6a3d3caa31542183c2e295552a9a588c185477b87761e5c3e68673006e00e401a87b30a4e06243bd88f511ee23044b982d9272a1f9c40588070e261d145518aad1bea2ada3a2c64f15022dac2f58b748c9f1a840c297332d0a282a19cc2830c9e2c8c3cb8607159e00dc01c880b100e1f845b58b752f223b2cb738b4315fa2d8435783390d21193e3a288071016193a3a2c8072d3a27346fa880b13811a8e55b8df510162ab2327c6a10c0e193a350caeb1bea2b7a347c99115da292a346cb231016201c327cb2f1bea2cea312c71312864e943f3445b8e26250c46d88cb17462c92001c00300b21a84351873108b513465b5979116e90f16aa6909516b50a3e386828f0f110c561f7873d0c96200a188c7970c061de492d90fc861700e45c1933c85531d149d097c52d8d09fe141831104fe0c2c2b68033006e0d5439087190c9e27744f98a1513de5d74154430b84fe0c2c9d689e6861715b422f940d0e42193c4f989dd061624b446f84d113c23b2c154c809141509fe69f84ff05520f1438b83150f4200cc01b827f165e2e048078625125e2224143825907962ab2312c037007249ac346427f806600dc163827f1106221c46588df0616) (ReplayFast.packedGroup 6 0x54bc64b469d8fae1ff43789529093900260d494ef0d3a19bc64392f7248a465c8f291c70f7e296c47495e3264a002419e8ca08d3b275c18c8753060b51f464b917b2366483c8ed87bf11d2578c964833d068a0c1494b901f24d10c6634e83191859275e61b851318510c6634e86031865003e52b910b241646748e692070f7e13bc0078319240512763a98c96862f1e443e1831713ad08be117849c9943407c1829284992f1d3497f4c87a5ee1d3c9c04c7781e60102593c9a3164e1f0c49083669747202c70a446d8d8e0212157c2af08da2e8c97245a1ab1e16843a78ffc98c7103c21092c094af4f6c52b40fb81f6425a60ac3bd180100268e393252572452c0a98008981f06ccaf84bfb87e609bc1768324978b0f0c1f9871f05c65d4a5dfc32b1761164626f80270899152e2c8854a97134fd418f81fd0f2200b42a24aa1aaba2e24550483b90760f4a5dcd13d09de4d225d8c6e90df213725d4c6e90df213925d1c2b3252d214e3c6878b10a52e86082976e97072e0c183830324b904d689c934d268646fc09a918680130d140044b9b85aa1232501c04514052e36589847d204d29e611c8af91de5076e0ed8a7881df03bc86b49458536251235bc6b70d72318a58ec1651719167e127892a88bb091c49542af855e11b2208c59f08b9100658e841087ff100490e923307fe48a25cccad925f245e489590cd25e623548d845ab848216aa5cac6e90df60a9a581cb03261e105c9664b938dd21bec1524b8d8fae584a541c3b12f551236373973a829f2a0c0a7429d891a11c2148c291053902b604386871dee3e947d080ad1da12e2620e840b2625101e2038405083a48da203d2e7080e48425c3c6710ce63ae20b3c167180a0f6c60a4329ac120ca40c84b83a4be4afc1829172869346d49818349253515f689392e10afa475a5c0d27b269e1a0c99c4b23978a0ed45ea447d890611f49b6441382ae2c8a200c413262610049844b2382ba2c8a5b7c15702ba45fa024cb6f0092461c182927a96f74ca4943830523312dd60d4829903552dae5b5915c92e345544b8920296e3491c88984f724812dbe0248303060245aa5b5d21d060a47ca12fc25f22b905de6af8d831af205dc6b84b659a1a347469781771a4d0126938917f060e4c22021c049008e010c88f4b4d804a2d32597c035007200cc84c43539f6653ec59740eb86a63eac3c840e781d6039a5b1d37d08ee4dda209c40708264cba553c15102ba46ea501c0491405053e0a7914d02a6455a32ccb4302a205748d68751237503be85290c10cb243da075c0eb154d039e55380ef01ce42ca5b0c0272cf92d6e1ce87909613488c1a2920089eb11e427a4235961208d411e928a8aff2fb46078c05178630343588562888b49048ae923b2342111492244278efe15fa0e9c34106924a82081d23b2226468490e91cf245249248f9924123fe024408183010d06109c0e94b4d805206425a3c6ef2d812d0e0a8815d236d214e08b8ab88af706640c9885281db03b40228151025615ea59ad17722e245bc117812a961b0114586425fa3fe48748e7825f23e52c7658e9309082e4b1a598c2c5177d1046906921d082248a2256c50d0a1212b42374b1381da073c42e885f1de620fc27a4af9808a2c4a52dc0eb14b516e607680df21fe16e489940e181c2296a429c85315f12a0e0ab8a8281c303bc0704b2581720212438d1a122ba48a48f9887123fd2b665928ad8965f19f43c84b29804e11ba592c47f090e4bc2591d1710ea2460258ec413083a4b52581d6a108264b72435cb0317f5088e11181908cb3057487890a7218a196408183452a3221aa589c049008e46a2586c0470086440a584d273046e4caa581c3bb18cd2bf602782410109214e4298303060a47ba57cd15922ae0c048a9429385260b3a573c299059d140e2818ae700864402579c23704624962573c0352b7928fe30e8a3e813302640db819095cb03a40768ad2829f05640ab814f233d2b3e56791789257012c4954adf865202fa56cd2fb09064bb2569d0b30e9a42da567d2c72362239494a4ac9848e09341984ac3a2561d348974aada1a61d3486640fba1424344865859101f52a9e55380e501da4332553d0ab01d2483206ecaa301ba03a4071908881bb42cc06e91129547039407680df21212a86963840725c52a6e8e8874d239d2a46889874d22292a3e3a382ce950b45743a69160950705740a8914e9503012c078808494b751fca3e912a947f173451f4a57a41a1d349094a53a2fa1d348bc4a3f947e543a527c80b149d28fe7b98a3e949f20245de493192621fda51fc5cd147d292e20c8f66947f1e943e249ef82ae27ba070c0e1222528e6163877a9453479c474919893e7013c4f94a03808644124f9cae7005e076c9e949ef82b6053c8d1415f82a2057c8a849e7858e0b144ea49e18832108c91749dd821a05224e8c75321ed19563a99198893b11fc24e41f783ee1e9432a42398472274411d822d2545274611c928d04624b3211cc22f047a08e494c49cd86b25d624e3c7010be617422dcc2f7060a446c14a85b880130ab400446558b3a584209ac4f70ca9003e0a8814f22a9001e7c88551000e003c09a48d589ee23524e0c52b22b65e0a4dcc0f52fa911562e28454935b180c2f1940b21f916360aa858d0b79235606e8654919f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c2118cd325c5026633080090c7a192c14885cd0132542c5b0968d0dce15943fc874704460b3c5508ae70519088e2e686610132542c32580090c7a0a445b0968d03621fe437886e7036a1f5c1e684e70f720b443d5822308d6549a273c5650f861e0c1b2832d05370a343378030852319840d880090736192c323809922321d0414e86610dce1594a8587f90de2174c2e6862d0fae16cc14886af2a4e1494394429181ba1d1c22883c7059e295c32d8aa1016e334a063c2cf153d026633081b10012191c31e864b0ffa0e645b086610b9a0264b2984df01422cbcb0787b90f421e943bf81b5029e1f5c1e98271128a139c0738a570cb602c441880b714f2013c88c8a0301ee031c1148a48816f108c56c40998cc206c43a388190c96002431e87fd07322d842e987d70f561f0c3a385d50c8e583c148829b059e173432580090c7a2d842e9866103221644b4687fd0132037400d86472c1e1abc0da80f7149208a42738bc7058e02dc2108c97235a03b496340b7829e195405b9239241245542a9850285371f5c004864b0b9a1ff41cc87ab0c7a2d842e9866103221644b4685d10dbe0a6c14684e795ce334454f429193a6092c194971505223f04273446b8be258d2219c7b90fae1eac1ce83ed2a4e10beb02854485a351ecbda8572849f1eac42785a081bf106c7b3400f8f421fac0ce87e88013002431e86470c96198400787d70b9a174c5df80df29de1adc3dc842f13ed037e06f85cd0fae2efc2e9816910f6040c3dc86c713ee292405d842e82071f5c2db846b005610cc09887a51a5d037e2e687d7177e1d1c14e85a501be1ee412789f7085e03d42be40df857e58ac50180010b9a1f5c5df85d302d21d1c35b80f5033e02f457e886305a21f0c11482470f061e944fc8367168e0e9c2bf810313c22c4c4b880df1a7d2786553874d168525c65899027171a2d8a45dc99b1016108462a8c3f18da1164983410382061d3458491a48d6f137c0d6844d190e00acb2745a5ac560a7450185cd0fae2efc2b680e10b4a1efc3dc89f7289a10bc0cf80bb0cb22924125833305ca266c7b346599016272a217d3f509be06b418e8791085e15122d2c0010b9a1f5c5df85d32c5612e452b85a5033e02ec43186590d6e2c0a431c5cd0f7a04e418d89f70a8a0dec0108a488cb305a43e186590f4a409cb2782292c11169652b88c7035a196c64388ed13ee1ef432c457d817a0b4223cca91248613bc92443059662266c96a92d3240a46bc545847910c502de4b8875316d50246598902702ae294a007c5d50ba600242b685cd0c96198400795e926ae1694015844d176227c45c1400f80123b5c3a380bd059e1984323864b1dae002405e94ef0fae003c3fc94ef035602ec05e80b70ada173459880910f7e15f41958305258e10845e843058baa174c49087bf0b9a0c1440589cb189a2924650824b1da915f61cb8bfa801f15b4a3d829d166202443df8aa101221efc0a780e1001e073c42c9047081e15f2048c0e11586231c52b8a5301fa0244474815705ee073c4f0885909af0e0445d432b8656135a76ac9711ba53b4e3a692669cbb30045e083b717dd374e8ce920323f223948aa46cf8f2e1b3a6d7c75323992e0eb15935728d22782180cb8322e20c048b24acb8efe1e343c58aca9b2b3cb477b49e193c206aa52dc0bb035927860d480bd07a5038652d80e08ea31d444f04d3fa20e44cc1a2912080131734004864b0c7a19847738d3f1abb19bc9a5841b248934fe3a3863d001219840d685cd0c963b9c69f8d6d0e9a19bc6ae4d6d8baa174c3dc8aac9abb492c20d93529a7f09dc3df84018cde195420087531a7b106c96c4d2f8f864fd418d4cd588364b52669c74d0ea64bc497a869d225d33462118bd0999f106c20a9202955b03d4a0c806d00812746020806d05a9213e07a80408cb72ab43a789d08cab196c92242778cde127200cca530e9e1952004c7d70012173442780090e8e068c13b8019079a0b3a394c80b18da315461f87292a790a364058c32803300243eb8169034609dc2e6819f0ba61144325962b0c8e18f431681310056008c7af960f207a00643fc8a0301ba1d1caf982cf052609c4146889f0e0219e48148fa308831104ae180ad0cde409c084c1511ed500663eb81690b9a04c4084945b004640f4014819f0ba611441d587fd28f61bc43378139007a4f3400c8031065b202cb1b40198cde333c5ef801926c509de004864b2c5618b43eb85cd0c7a191c668884f033e05a46698131065a19bc87a92f7248a471c8f2928504ee53c2669c10b021219bc24e907d2a4d33462e987d719a2213e83c884e99a3067c2288ae70756516c667c9d7184e30cc5158c2c990f1e9419187c295cf1d4c54f449d893a321a427c7a1079e27da32dc753241d00262e6864b0c7a191c33085d30baa00243d085650dd22c7432d81a90f4203d442780408cb7159439087a10f524e8c0d494ef014a2b9c5e8842325ee44ac8bc91d925da154c32d4bd194ae48343df841f24392b9e4eb8bd1060a3284573979e97a31d441638bd1179e285c5e34ca18e9a108464b855314a61efc8b84c97a5e21efc9614ae794ae1efc3b6875312e10026330874700122b9c0d4469d898a0a22004c6610c8e18f432585cd001257a43eb866f0d3a321c83e95288d3b1f5c34e8753200a) (ReplayFast.packedGroup 6 0x15943ff80b107320f4c37b82a324ea003c24a87472a69003e05880090ff61b9c00780090ffe02c4607816d0b9a1fec37b86e724ea3bfc14e80e5033a0a942b48b2f01de4464501860f01ce295c07b8b3105362b645248229012103be3ff8569165e49d442181b7140617540738a570032055c4b881cf0452018c42e837f044a29e2072c0090cd102c62e680090ff61bd493a8eff053a1ffc05887810f421ef43dc85fd2a6203ec2e985d50cd217fc0d38747059e0f1c14980e5134e04aa072c747059e09c4597927510864f34091825f01ca06ec06e804301de2bcc5b7897081df2dec51440e584be2cbc0a781c515f203bc49580e5045225c2091d3cd0e8e0b3c1388b2f15ca13d409181bb026a1d342109323264244d434e90da826b2b4c3a68a91247e585c9264123829e071457c892b0452409c4108a9b028a2b4a07dc0b10f421ee40d380e714ae196c463801902ae03f404595ad039e09c442c84d707a502c62e6800924ea3bfc14e87ff07aa1d1c0d481a70bfe188c07d80b1059e269c1e39531021f043c091880b186631342218c6682570f54087811316e2202c2108c5518be18bc99341138a260a32087cc2717c22fcc60c8c3f0e12133207dc1a901ce188c0049275000217540d385cd0ff61bc477f829d01f61efca988a570cb6231c0878b1d022609c41e98b3128d2294c1bf935502ae08a457c8970822756b40ab8018821f1fec37b86e71086382449e810e81f706a431180090b9a1fec37887c302262c743b380fb029e039c0049275000217542e98eff053a1d1cb79892115f2037c0e7885f0cb22924114812b107e108498d41138f8606a40738623001249d400085d5034e17343fd86f10dee1b9c77f829d0fae210c704951f07a609c415187670496076c00580fb99a2483421092c681c713dc89540b790160b145b240b18baa02dc079809480172be40a780df039e216442d88cd1dd6405c07195ad0152574c058800b23c2466c8f185130df9038e3a980fa81bf36bc3a991f9240642ac1179208816f1fec37887d71086547c0e240958baa174c4e84077a68604d423b93388013002404a819300ee002404a8197020e05a42e681310c7a192c2e984df0b222efc2b0884b0321026664d8c792736335a03bc009012a064c00480990c8e02dc33e80950012041c0b485cd0262065403b878d01be1efc3a382cf0b41037e3d2887d0f8502de03b8009012a1f5c3a3863d016e0d1c43140b7812a00242e687d7022606e431e80770ff2041c0b481310f4a065407187470f8602dc199878f0e4a037a08fc4c9098642c2081d10f215e0a2491340b78f4a092c5c44077812a00240ca874700ee2e545c995b92ad901de00481130372025408381690b9a06543eb80e3032e06d43a3863d0ba601dc3df94b90922040ca5a8d5d0e9a19bc925928b26f6472c95e822b01d901de3eb81b90ba618f43fc810702d204c43d281950f8601dc2358b610f22583c05b81ff0b561ab47d140778f4a1f0c219953500ed044e04a8009020e05a42e68131032a1f5c0718197036a1d1ca3d87fd053a1bdc3788fc3022618f432585d316c211ac167844906362a84573830482271ff437b86e70f4a12341538247064e1a82071c197032a0cba06fc791073a174205bc31f049653ea04cc64b0c8e446204ac009036a1f5c31e86470c9619842e685d30baa026404a94ef016e2d840c881992c1e00a407c811502260cbcb29822313ea037c25c8bbf01765994a938329040208a407181990b6e22ea071d167029e280c0cc93e5150a15ec222811f108e209c28b80e3030e443a06fc7d70ba6175404a819101be088e00e87bf0f7a093a06fcb610fae02540c88113022a0664197801d0baa174c3a380df0f72549c37897150ffa2c9c1f940df812a06440cc89f529de044c01487470b6e037c07a88a115fe00f457e827107e60ffc1118421065a1d3498c40b78c8e0a443df85d50ba6026413b80090c7a192c3de87d70cc217345df87ab01762accb4980010e8e0664b3289b914ae53bc07081b5161a15b416887f9073a0e7c3c8832b0a8a00840428229016e0242180c74d0ea64b72168ca572712108c20d832d259d09de14887bd0f7e192c04c80090baa174c2e686610c7a066413b429b935e26f44e589b7232226ca13bc32f0e8e2ab413b42918012192c04c829103320a6c3dc966513fa15b42ea85d30e8e2ab47b38b310eda0c0460a8bc08537002404c829103321d1cb3282cf01bd0a4632580990b9a198431e80090e8e066419782911ada1002148c0090c7a192c3308099033227f419781b5029e191ca7785d50ba617343a3845101be5064450822901ea2bfc1388afd22ce5a4c14e822314062c4c6ae42238af621c43a6880b08f2357a06fc0df14ad02662e985cd0cc2192c31e80090fae02643de822305222efc2c8967a8523192c004863d04462d8433080990f7a17343eb968d05220a6c83c83f30f5611ac1a8429b8baa00240da86610b9a174c04c87bf0f7a088c31e864b0c8e2d84b07968d0522274c2db80010ff206c43eb874722320fcc06e8a0306ea0d5c1bb83d3065209c407b829308822512148c64b0c7a1ff43738565101659fc14d4223813219840d8864b0012191c88c80dd0f7a1efc3eb874707320e6ca3d87fd053a1bc43c88561078e0b3c52b865b016e)) (q (ReplayFast.packedGroup 6 0x23f47414503817203da27bc6710fa60b74b2b939889eb05e435144e7901239aa26bc2dd075a5c2a25cc7d30c9d012617183750091129e65f83af1bcd124661183ad18010cb61be832c891b2db43e0447d846e222a23dc4a1122a439a149c6c905250d86364836088f31c74a2143e39a120f8c6ec445d810e132c2618ee888931cf4b1642398e7e144211ac2352af608e2222c087090611dc83a444185221d82219c061246d104e02580510a11087610e802e8823201c626440b87a60b2616482cb0109101e77d92cb08424842200c3db07c22f721ffc6ed0dea1d821e7c7b10ab50e7638b8112873738cc6668d7b1bc63aa21ccce13088639421b0c71b16da02ec144435187ae36ea1a3c3d92f1d0cc63c4870d147625d2196c37b01090cae1ed83e119f90ca660d8bf518522f8c193c71309990c966e88c9f1be6378c6a0431f9c02309c61783058e1a28aa178d39f08b50b46386877a85371c4441242939fda2db2144c28909c50a460258c76851b397c72c80af196d0a2625396a484ef3f041e693fe84bf1e34178400fa6aa003a127c24105a908fe3e896fe845f11ec2c642238c02238210bc991110d076e39f95a2836f1c64ab241878c66155a0bbc3c3148103ee20880fa82bf055c0af41398b8a555209ac23f03b504ae387913082471cc42d4411f8f323f7a089c3dd2f6d04461ee83d91809043e10b836681f71be4378850c81cb0d0419f91aa81bf4c0445b93828163104c5b7409987c20f6c6794095880e4b2c98b840b2441024633d86790df21bc46514035806a205203bd0d50992132c98e4035823e264a007d01f044e0b9c199400b87ea0c94137400980121d1c00580352c56003c03b8193012901de0048035001e002cb15874701ca1fec37887d7034615ac37b86e7059e0a9c03b8139297101de3fd824703b654140d181970dee49d40588fa30f850126ba99436806b00243fd86f70dce002c0b4874710862e8400782cf2a0a19a40cb81a303420a9c22e81c4801f002c07281a3001e1efc031400f8016039400487fb0de21f5c2b581a3034212340318139092252e452b800f14721d4420b8b80801f106c1808cd48017002477f80e5001601dc0b280090ffe54b401594c507aa4fe43a39275053a17fc3eb87fb0de254a404c87a50f421e8c3de803526ae200c1b0800f059e02f4087400f8086003a01ac009001601dc3ff87fb0de202643de87a10f4a0594a9687d72a52303c014804d00461bd44b180e524ea0a742d983ef006a0694a4893f900920244924842126510246405809101be03ba048d22f08424c3a024c74d00920242077cddd075a357a01ac00900ee002c9fc9275053a05943ff952d0052210c11380430ff61bc404c87bd0fae54a4072802b298a003e00c80e114ae08e401a800e81c7108498540b796ea59c203bc00900ee02dc3a3800b01ca066c04ac5d501ea0b3c16a8299049a025205bc0091dfe002c9fc87fb0dce49d414e80770cd2069476d80b70c42044c5b8842325e6038c97c40b7901630fa04ac7fb0ba6025437b8afd01631e0c1b383a72f350246405817680ef002c03b885127f101de07280090016066c0e24063949603ba007c15712e1002e00487fb016200243fd86f10b9a003c05b9531165e1efc3a38077059e1ffc3d2809924ea3bfc14e800b28a24d5457c837b05ee039c52b865b0032055c47488c701f603dc524897113ce018c6698b9880ef00243ff87fb0de2003c3d2809924ea3bfc14e800b016e0dec3df816b0dce1fac17b85cd0dee1d1c1528b9b2a0a24ac06d9531012201dc088919927064df42a591c8822311f420d9113248e49048598a8511aa4682048c09102221d3420d8ad3098a48fa088cba301bf1d3420d8478812302445d1874d2682131487240b78012003c3d2800b24ea1d1c19887c30496520a005c0090ffe1fec378800f0f4a0264058800a81331f5c0b281108017003c1e6874700120b3c17b800b0f7e3fac0738a57118e23a400c400b801e0f341e7800901323fac0049275000206a4307800a81330f345e287fe80171d1c00482cf01ce003c3d287c305ee173493a8eff053a1ffc1ea85b31086002cbaa80b7159d002e3578747059e0bdc005833705b20b9c11380df01320b1c21092cb258a46b432e91d28133037c210880b0131037e3a382cf0ea6374a005c14f0e8e0b3c3b3901f15f2037c0e7885b10be530c00582c7166a10844e191ac80171d1c167800a82235474a9640fb836e4462007c009001e1fec058c6212a15024603b874d1771003e00480b1001e1d1c07287fb0dce1bdc07d82cf033a183c153824701222d347d940918e8e00243ff80b1001e03ec607948d1006458c07292751dfe0a742e6819d0ad2183c31187f501ba05b4048841b00ee275c089874b184e30ec61f8103893e005a07dc74700123bfc07287ff0162003c3fa8c0f24ea0a74421948d01ba458c0a7819d0ad202440e78859119a03ec20d807681f7108420d9307260a46d4088930c8123037491c80fb082a024403b40fba442486c886919f22ae23548564091a44a040a007c00901621fec373800f0f72024407d819d0fd503ee048800f001202c43fd86f70dce067415280fb0f7e2cc407740fb8ff61bdc37387ff033a0a943df874707de03bc7ce8c7d1ecd03be6678f66812306c400487fb0dce) (q (ReplayFast.packedGroup 6 0x62c05a813f2b22094409d97a303b9062e63e84a70836062a09fc77f10a62ae451a9163027e0772128c41b03161d4a116c08720763cbcad98f7881c31bec0a1878d074e19ac37880e12bb209d432583f30ff9038637d86e902860a843c683a71db619ac070813b0c96266c7b640e18de21ba43b0958104a21e340a193d50df60a84336878b010e1e143bf862129c203ac070822d13124002070c2510de21ba43b095812e2a2abc24986f101c21ba43b085510f16021c21c8a5d090200e44048295204e062c68943238902021c01c832282ab1bac0aa451d8902021c7d48fa50a3a3c8a191d6db06463ea2240c08708fe120483b427584ea04ea2a8cf412ba914760038ed08647021c01c88212db6405c83b8f7f0a3a3bb214ac087007203842be8efd1e82409a0a1c66d034619b4335819d0d0e192c09d8143287e0f0c13ac3f5028228a2119c47f000d050e33681a50cd61a1c325813b0c46021c21c86e9033a1e2c52e877f0f8a0c8c37886fb0f1a08cc55481432ec20ea451483d3052a268c0a04143810e10e437d8785037e07040a18acb00d6458c84683d304e21d4c13a818b2b5a3dfc2a88f208ea7201c59c46878cda0694311860f010e10e437c86e926b606743c58a5d0efe1f14191866b0c5a1f0412883ab0de228e4a1f837d079a0f0c4aa8aa912561d4caad864307e61a1a51cc66d034a188c307808708721be4374935b033a1e2c52e877f0f8a0c8c335862d0f8209441d586f10df61e3433c867d04662aa451c87fd075228a41e9829500761adc0b34a3984a21e3419d8753296e167c8b6837907e51d4e3c28acb1366272c4db8e01135d08ce3bf87c10f8a0944119468782ce28a20c5c0870872062a191c66d0cd61dfc3e283ab010e10e437886f90dd21d84343943f064606749ad860f0c460f0c3a9864b02760fd451c47538f16021c21c8a5d0efe1f0437886e90ec219ac31686af0ea630c46378c4b16ee38047524753810e10e44058c4d171e1d4c2118fa4947320241958a288d0f1dfc3e287c10de21ba43b0866d04a2069456a86869453021c8278f312b663dea343c6230efe1f043e295810df656141e9908d27b204ec404880718dd0b5604384390cf23eb47c9868704121f9475b42958de21dfc3e0959d2e29032606481871e3105567d481551e95011602380451e9d08ceb8a82d4845b08cc1168fb682bb0a54aa7415382ba3e3c0a98f4a82bb05440ae8f528133026468483d91bb1027639f809d0ec1280e3ab90548a1f143c3b149f998225e5c61046b78d6e0d923a7c7570eb2027a180c301269e1d3c96a49ef9b5a0f7468b469fafc20e821a4c8071ced074e0e98349237a0d14952457d9b2a3e2a113c22728050dfe3778ee486831cfc8778760844f1a7c11341d386920d0419f91a681cb074c07291b882bf48c4b5d82268287057c2be413d828604f41bf457d93de15f40aa914c8d8b27e4362937f09064dca4fcc48508fe121c9bc49e988da1aaa362c48109124dda236c6c508d9130685f84c082830f6c0a049e7890a16f24f0d44b2f051d1603d87448b0b1614b7249dd85b60dbc39444bf8f3e149c25f48398f6620e22cbc78f0a4a11643d99479283e165a4ebc2590fa65aba4e9c7a324d5274647e8d82938734a4757820d1b7526e64048cc89327264c31986311c99264e72986351d1926465028d8092df19cc399805692c734a41ee8dba928b1ecc3db8dc68b6b19cc16d820d06de0f742da493d8f6e3b3210ed6ed2bfe119c10e4775901238fa3b8c3e904aa12843e887710ee61dd49c990e68ee312843e8906f276e24643b8898c92430f7439993c0922b1c6c27148f18f1238e20c7c63f031d23a61f08d2691c320246ea48d58e6e0f8488b48cd901237da45dcd251d1a3aaca128db6907f20fc73548b7a87e4fc42d9970889af1ebc1ed968309ae25fa450d68f0ed227a20c6c671031922763d78631222d222ea4c94b2910f202474348259a6a202469846c7839627740e442198d8e0864aff46c1904a3ad2231c6c108c505061f0814090fb29243e0487187be363a159c2b327e5219667297aa90c715c475f485d8fa60b743cf94d890b70f641934859841a3d8a421d4251a2120fe6d48d13284a3a02370d3b907b21b84b6b482590123ac240cc5270971205633883308feb14ac0de4751aeae030a2cbc5972f911ca63db820d07ba4e5cbe4472584aa1bf625094172f051af63cc88648d6f59341b541cd87d60bac58288b508d5063e0c781cd16551a8e24d811289af149c26b46a188b2048a34ec89d2cbd1976506841f06b9195629394fe88c7118cb7644d78f3e135a327c7b705be52721f3c4870d7a23c429142f187ce0bc445245b78182182223ec15708f916ae20f8f06862f1e9c3e1837b062d16a685d84c524f11696016960e8b231bb437a875a8b1b1e043e1457f92de4faa2bec15f13de457a235c7a328ce0bac235411182222f741eb8bda88d72b841d44115822a11aa2bdc24903f515ae3c694bf27a5124651f81dd89220ec41dd8bee82c707741c2414b809a058c4d1814a8a9f153c72e45698d7e3b3a087c78f021d15863c183668ab71eec3c8454f96460ecc1df8c228a9b462c8c4854d0a9e46122abc7a52a71152e3cb87950f32358a288ce490a223452168c71505a1145e199878f096617ea288ce6d1b56) (ReplayFast.packedGroup 6 0x12c02686f10cc225f40cb81c50276201c4e5407b80b6001c00e807b010f1734b27407b80ba572401d80131e4e016c01d8007009603ec526867914be014400985c514a2116480c84152065016e02e877f00761f0c00384952ada004c37487eb0de21e3433c867b0b8a175460f844129420b244278333008a161c115403b800e1efc37886e90eb600ec04384391762016cadc80130efe1fac0b5805d0cf219f433d85c50b9a174c60f829100f60dd4abe82d5012603c442740938836011203dc0070ba6173401d805b02d60174009877f2c9e5d94083884f035900ee37d80130f1a001c02d8197074e56e4374877f0fd605ac02e86f10cf219ec2e285d312fa307c148813b007606840348b95008a2b14093822a80b7001c3df805d0cfa004c3c6805b27a6524433c83752afa15ac138877f02d619ec2e285d3183e0a44022841b0159016e043843900b62ec402d805d00262bfc02e80132b9201ec5ca409181ea2b7a01dc00700ba09340b588c90df21e2c3bf85c50ba619845248291007602442fe81c5019226c203dc05d0dd2001c12687bf0de21d6ca0c405b80ba001c00987bf00b61ba4378875b059d016eae486e90efe1fac126816b010e10e43c68b9512ce02e44648493088a016c7918f93041201ec7c2405b80b6106c2078f2f1f7a410cbf3815700e60cec42f951b1ea901ee6a183071afd017602e808708722ec4310805d800e004c02e822f0b8a173403d86e90de21d742d082510a921ba43bf87eb010e09d405984c301263e9203dc6e90de21d7437c878b032e19844be80910bfa168409d89932082402420b8fb080bb004c02e86f10dd21d8411785a1084e06c4128877f0f86001c2e2807b0492050c05c8a5880f719e433d8c1f0de21ba43b085a1084e09442a480870efe1fac37d867d05422b4403d822105aa09d405984c3012740dc20b8ffc80bb08bc2d086f10dd21d8400980070cfa17142e6866112fa094458a80910276264c820841b1f61004e0438439045a004c07c8013000e17340ca81690efe024c2e982910df604fc37c80a3042608b47d786e90aca19e433d85c5183e1bc433480e100ba1d6c084845d0cde192c05a813a821304240c5405d8cf219ec00385c5183e052c116801302d21dfc04985d3052204fc07081950df61be4051821300ba1efc7d181530e8e062c22e81288297021c23b847f20d104a60e7885f11de148c210901c802708b40038427177e1bc437480130eb6004c0038093027e08b40d485d50efe174c14886e90aca19e433d85c5183e1efc07080fb175e1e3419b8427010e19e40a5812902a211745638ac115ba154c22c8f3882a31084810414b8dca102a009c093000e174c33c8fa3027e08b40d485d50efe0a443748565084e19ec2e28c1f03ea2ebc33480e101f6037400980f184a200245274013884e1524009865f001203c404380391f923d0c23e9084827f174c2ea877f0532213c00d967081f3067c5d440938dd21bc4117875f045a021c21c8bb1000e173404981951f5e15942d08275033e03c622e80b39c3a5c4471f4093845a1ba42b280070b9a021c21c86f10ec22ec4334822f0b4209442a480930c9619bc13a4093845a1ba411785a10aca04ec0498199010e10e45d886f10dd21d8413a880708ba38fa049c13b045a001c2e686f10dd21d840438439176208bc2d082510a921dfc3e186690ba617140d48093045a021c21c8bb10de21ba43b0856504ea02cc7d284c3016b201c3ba40938f161e3432f80fb01e2024c0a58116816708b404386f10dd21d8400385cd045e168421c8bb104ea06a412886790cf6171460f877f0f86124c0bf8669027e159401c86fb0f1a02d4059807b04520dec05f897107a6008c0a881570752273478e40b3845a021c21c8bb10352001c09f86690efe08bc3e185cd0de21ba43b085a104a209d452c80b32e06214c07c8155037e3fc41958f30816b174c043867d0cf60f1c05a8b5d017200bc0df89a301f205047f88f3084eb3eb4211900484a3021c5998ae308862e12117c6f10dd21d8428f8006845b068c116877f0f860674117423994862e7c1ae8a92845f08bc11680072ada125437886f90f1619e433d877f0b8a1754330897d183e0a442fe82390276188c4038f5b204908beac4822d833a001c3df86f10dd21d6c0bf86f90f1619e433d85c50cc225f460f80910bfa04ec249822d1326188c4028f5a845b021c01c8fb120fe421c7a28fcb00b61d3423e41f5a05218620c5c0871f5a41f47c0977f1ddd05fe3c587850efe0924190835282ab1bec3c683c306760ea20a1c67d29cd04fe02d81f48253021c5668b2108862d22003c77f000e1f12070c08708723e9476880351f4204a477b4045810e10e4a7190371dbe3c0c0949032800f001c02281970cd901160a1817f035a1874b8980072b7219e433e866b045a0dd4abe813f02aa01140c5822f08360382117c05d0efe1f042408087007219e433d8827064624342c1963108363ea47a5822f1f4108b6adc8fe702aa1bec3c683a7172a062c115cc7d194e322a0c5c08708723e4ca718edf11da3de20bfc17f000d04fe3458ba081c33e141158f86800f050c070800708361472003c481010e40ec81b8edf000e3cba070cf3b0cda066c0a1822d0f1a19f4070949127a61bec1d386e91db61e2c043843914ba)))) (q (q (ReplayFast.packedGroup 6 0x22a46608e211c960ef424f8e7f2f7e08bc4ba414d8c1e053431b45019c6639e46dd8dfb0a0234a231bc80718c10ff63d28aa483bf52f4700414d83be017c335861d0c4217fc0a688070c5a313c61a871d2aca127c2cc8e01074a24641d586af0eb61bdcb2d83b11c050e962cc87d512323ae469697731b8105361d286210c3a0f04403862d07fa313c0a68c348a6f14dc68441df83be19aa2d8c4d90bfa30d216ac807189e13642d886368533201c2ff8e331cf2333475483bd1bc64f246bd8975280e0f0c0f68197053250220efc2d500be183c0ef867d074b2a9435f84bd0f4a1d8c1d287c88cfb0fec1e088070cf9077e1fd81df00bd1a1e38a8713195919f64b189c31e4a47ec20d8423254a4a441e383c30cf759d48b14679900e39e231bc7970a522e1c6cf8e3d1c7232cc3da83bd135a50540b694071ab117f670083bb077a32343bd87a5018916c670083bd17ad162e54c8e7e85ab017c16a8aa50d7e559425e87a50ec61f2438e83a5acea586216ac3fb0c5a017c30786231e36187431085ff078216c40ef858b05a9077e38e8269078e51d41d2817f03be066c15342d59852127c38982d50b730efc68b45b18c5a017c311861d0c4203e40a183c10b17162c4038c348b170fec403814d9c02100c1de841b029a47ea07cc0f928e90efe6d68e8502263302116cd7b045a0efc66645879a0a348463a8de319c514de6cf8e3d0b5e35620c5c7830f81017e0c5818d00bd1406389879707620974675418d8c9619aa02fc60f0c4614dc02f8eb10c1e188c4048eb480bf017c29b818b0c3a1884311818d1d8e3a1c7058d3104ba38fc5d38bab1152398c3198c811d7507e60fc833288d33f642cc418d8c4614dc02f85ff0c4218740c5860f1e3620247078e8b1c8634d412e87090e5a22a47338513031a3afa02fc5370c1e188c360818b0a6e183c3118f1b0c3a18842ff84691d8e38fc743805f0d4e34c474f873707c2227202fc5291d8e37241ef83cf1cc619246988737113a3a7c6988ec71b920f7c0bc8b191b0e017c3cf85af1d8111a62ff86230c4218740c5853710123a2c2c38e4280bf017c23482190a01161e335862d0c921664733891911ba161a29bc60f0a6e202c4038eb28a6f187431085ff0b1614dc40588071c1a3a2472087970e260ec43f3896d277234ccaf7943f1b11055e0ab90268a6f162c0c5861d0c4205e4846842d0a6e094c13483ab1016201c7448e411b1258ec66e89971d79162e30e86211016162c4038e0d1d1239041d88fd91c01162e405818b0c3a18842ff88070b1514062d8813d0a01162e72087131d121e5c294858b1b120eec3f38e0112e618b447b97b10aaa110c75e458b82f21f6c3d283c32bfa2c641678cdd2c763a8403183bd25ae4f1c2c5837d097646ba2cdcdad1a2e1a346b4418b8c1e188c0c58c5f0316202c3078c5c8317166c2fe862318de188431185ff0c6e16e462a8c331d9630fc0c5862f20e2246446e8a4518cd18de30e8623189917f62cd85b91016187431085fc8c330ec41dd8d468bfb312c61887971d9630f462997ab0c5e0eec5ff87a5018a31922e8d3c7188516e6321866a8b5f0b6c34e89068b431f5475f459b8c4605522c3c513148a3afa2bec3e9222d15ae2218c688ab714ac9db45578f3e0f7c16d807b8a5201ec88b45518c8e19aa2a4c3b12da9148e3d986a08a3f061c61d4007800e280a28ec0070e9d146e003859a862f001c18b446b800e11aa285c0070ab513de003961088f3001c23c44d1800e155a262c0072c2512ee003951e83ef001c0fb44a7800e271a252c00713ed01d600380748927001cb584481800e174204fc007013d11fe003884a88fb001c3d5431b800e0c6a23bc0072a39117600389f0888b001ca334441800e54a2213c0072a4d105e003948e8823001c9fa440b800e4fba1dbc00727c50d4e0038700869b001c3c8432b8e2a1c4c659432397ee2ff45f6812517b10c46626971b187d0bf6455820d0d5e25a41a642d5986e2f2c6048be30e6a1c543b842bb8e365592150c6370a410276003873f0dde1bfc04e41f58dde0aea0aac155101207d204ec09d0a150a660f489da852b001c5aa877d04f216ba094c0070e3a4f8c5108129005a009425b428b800e1f5c5ad4275876a2dda12fc71d04d2024a128cc550c62317a124c2e306cd090e7418f9f1d6d058e0b18c7284672ddc74b895f1d7108be73f8cc129a6345a116c7130f9a2e1c7578ea91af6333469489c303e233643c4873304aa496425d9438844f1e64bd5422193e6079a109c3db1839082699784f3226d07d663781bf900e31c20d0d0dd23064cb49988233265d062e61f8513186505fe3c187c482c730fc62a8be9182623f4636415f9c062ddc6f4414b986a052c627415598e6202c638415396ee202c75e4151900e221a0a5cc6916ee31ca0a1c411189d04fe00387bb0ef904ee05a851a807711fc01d412ba7fa089a094d3fd02bd04263ce84f681f7108c63140f98e3a097a078c7af128903ae145816281c31e6c09540c9848603aa059c5b9154502b63ce82fc814706dc18840938fb6134203dc6d9094901763cb899480b718bc4e040458f361b0a01dc4c501d25884a49852280270edc3f840078026017433e803b0f1a01ec19994910efe4fa402d80510096001c37487eb008a024c20d80e08127) (ReplayFast.packedGroup 6 0x52a04ac3f50ec61abc03187dd075606740e380950296061e0c3851e83c71dbc0f1802d0052151421343298d8e5e9c079852d2dc1061e26c81870c6230e2094c5ff01e250fc310861d0c1e152c1e097912e1a17ac2a8845707aa0ca422b83d5204618b42f5970d0e7a50fc094840307620eec6a04403877e0c9438e875b0d5e1f9c4ba947307c62ddc6ba8df3099a34821f1ce131c5a257c711432585a20c942c387e7099a25b46a886e11ab504a6094871d063e2df46a1945d0fa904a63ee8128878303c4335862d0c1e1874310943f0a960f0433c88071c4235a41dd93c71cde191462743c18c3a50fc2a5862d0c4217fc1e083e305d6201c1fe871d078e45b44b3816d03d2178c40d897708060eec70088f0880726446ac43fd8bfa5bdc6598d591a1238e41de82552b2a43f21f1c62d100e53b47008d591bb2342471c82dd01325daa1e0c60f078218da1cdc80707350f0630e943f0a96183c31085ff115219141e0908d0dde1bdc134875b0d0e0c8c35787e712ea51cc4038e330466395a1e0c8071c6635ec6fd885b1a5103c619880f10002183c30e86210c4619ac3258c4d0c5a1e9462f83a598660314633433181e21e9402f8aa506610e767398e691b4e39144218de086771c741db43318002017c335864b0c5a03c43d285510e7a5e44307861d0c421f143e0837d0d5e1234ace8331185217fc19d8c4717962a54621433b85a239cc7388cbb1cd239144af8795077a5562198c7a50f821abc198831f077a26645e34331985a31645e783bd16ed03c6078805f00020cc435f95650f921d8c38e867a86635e8cbc8860f0c3a188c6268c5f182614a43e88c5518022fa463687b70f3e16d2191c3bb077a3212094c54f063d03c602f80012f22183c30e86211d96408cbd1862d0a9603c46148bf5188a152c1dd85d081e303c4811862d02520bf618f83bb17e104a60788457204618b439e85991c022464a3983f30252085e1dd832317e503c639e80f11b3234dc6da83bb1bc62ddc64a86af2c7903c622b83d50e7a0fcc07881298d7e04a43e4867b0ec503c63e68c5117f2316c5f285270b5d000631180f1000231cc311860f01e2000475a86210c3a3c6c02f85ff042e390c74584690f4a2a947628e8b0a5237347218919122e237447b82fd1c1e05e41e180e11d7d0bf648b82df271a1e6c75f42178c3a188c07880011d16362c3cf860f1d6a14a43108e431e36017c10b891708d1085e6c58dcd293e3b1435f84bd154a1f24b0c85c71d7e24f4751400181e218743118001189a03c4311861d000236ac30785ff1cee22a472483cf29b63bd4736400181e2188c17e8c130c4603c417e83df0f62017c3a386210bfe085c19887a5154a0004335862d1866445c36e872f1d6e2e74640433187be1d1c335862d18661ec488b85570dba29b45348c811afd085e10b82fd81e2017c30786210c4617fc17e8db91152368c39a86332e36246448e881b03da51dc4c283310f4a2a946e2830b07aa5be4a4c43319b3a34e4198833b07aa40c464d85071b7d0cee44e830b1b660cec6e243319b2657bc67742fd85fa14a43d880f100be183c31086230bfe22a41988179073a5be458c83d52ef23d6c9db91171c290e762ff86230c42183c02f80f105fa22a478d85290f620f7c9db8d5f1c2a1e7cbbc85290f624edc88b8d0d1eb616d472f833b954a1afc25e85c72c321f22198c5290f6252649db8e150662357c3d28aa51cbe1cbc7ec911686631ec47ec855685fb03c402f860f0c42188c7188f1b1152395424d833105fa35e43d29601154a332c693839d1d590bf63d88d2705fa3f64b9e42fd85b60f7c3d88983130251cc451868505fa081425e8eac86630f7c6fc83311af21e945528ead1bf20fd469383c1041a47ec20d865c866322a472a84d71dea3a3a117c7b10e6e15f210bc0f10c1e05363118c5e81e318742ff814d115208bc19d880701e237a472583b11b1a1ddc68b83311cfd057e0af8dd881e3201c11780f12a22077e67883d71a0103c602f814d03be08bc403833b0cd61c7430786231e3618842ff862d0c8a559407883cd0a022e1c38e849f0e2616641d289190d5e1d6c37b87272cb624a482b8e0281e3085ca7686cf1c0203c4714433b8c4208bc307861d0bfe0cea1dfc7130e1a38aa195c3db10e1077e117805f0c1e188c78d861d0c4217fc19d88070656077c6f48e211a2e166c24f83fd077d077e31085ff0c3a0534117860f0676201c33585ff0c5a19140ef83e3080638020efc1df0a0337646cf85491c510cee40389630a0108be02f814d1152183c0bc822f0a6e40c438e83c72c0645b43c182d902fe2a941b694d529d60cec9fc81c50c8a201c33ecdbb1cae34a475787291d2114de117805f029a22a430786231e36187431085ff100e1a1c7198e79199a395c1de90fd093625d44488dbb12c634a408987390f962fac757422f80be05340bc88a90c1e188c78d861d0c4208bc818871d078e580c8b683d50f060b640bf8aa50f820db4a6a86af29d6152c19d93f9038a18b4403867d0a520e9429b467d9b5a345c9cd8e84845f201c0a6860f0c463c6c30e86210bfe19f4117468d865632cc71c8e171a120ef425094d3211519f61958179115219ac316867d1966385c345c3bd145519f62cc8e011232245c1d583bd11ba23dc070877a845f)) (q (ReplayFast.packedGroup 6 0x201c7598e410e2600bcb7082f328ea34cc167963b19ba0ef49e4800512ea0f0c04796ef1b1100be24f87b70a4e05e40e28d3301723b0c0178e650c5e47c475e402f819a033c042874308da08644f486a9049e17d455984670f021e0c031802f0346045a05cc5b502263624b008cdc813f201c6e540418b8a19842d985ff182200ec7659275008102560a88e8880b3002c02f85cd0b8a19842d985ff0c42183c02c8ecb0ffe49d400483d5012a4f1405c809f0f2e20fc72340b99bda37dc6ed805b0acd027e04a93c505be027c9c283b112c9027e45d8e52812b36446d48db11b3636dc6d087971505016630786210016017c2ff880b0b9a17142d98059100e38347448ea101130f5c2a440599b9636a46d88d9b1b6e18c48f88dbc80834f1462e8c53187a016c635403b8fba0552005c00b0d7e0104ab286ef00b20bac01d87c929ae4f4201dc04100b217ac00586bf2aca1c7438186ef0ec61cec3d387650a96083ca2a88d92c461d1c33085c50ba61754495809121de183c8468187012a00ec1dd83bd100e323201dd13b21c64d3499f8089007502560c385ff07561f9c4b6944b100e08b202cc00b0d7e0104ab2871d0e061d8c39d84bd0f4e1d942a5945511b2588c3ee85ff0c1e01643e4866b29ae59ac1ad83d318fa5ae4a3d80f50fce02540e1819702be068204ac975011e18b463e87dd07a6025420082e907fa318204ad3b5100e078a02cc60f00161afc02087632aca1c7438187650e761e9c2a5820f28aa236406587dd0bfe19842e285d30baa25f4495809121de034463e960f0fce00ac4ba896d0262023ca2581a702da2d8402c83d511a654840e54059900e152c17481e32cb20c92020c00b097a236435f83310cc21714ab287630e3a0164b5c940321de1692005c6210252174c2ea804100c20254164809f0cc2002c1f581790391002e09485cd0ba6010404a85d5059219842e28061013e071c307800a813f03cc14896b902ee06ec4d18560801754c416490230fba17fc06880b918fa002c0bb81c90336027c0afc099081e489204fd335276a201c1048e1680170b4405c8c7d0a961f9c4b693b9204616cc06583d50016027c120837707aa0b442a587e712e623dc4ba808f11ba25b43e187832fa6201c17481e3064a3804070849f1d3a1dec72d89d71c05027e168854b0fce25b4a25897311ee25d40478091100e0ba40f19799064a59642ac816d254d002e1ea8c7d0d5e1b2c3ab87b90f7e1d6404884a5034e05b40d9809f0016001c7ab842705b20e34403815e801709bc176800a8173032c3d384d1017250da068c0cb03460f4c17183750f4e134419b80b98eae1d647ab80eb06a50256030804106fe423409485d5008201843b186cb16da1efc1bf80950e3a02e4281973905460f3413b94fb06ce06ec1b140958fba025404d8062812b1f7403181a307a60694171833701ee09dc0dd836680c301040948661204617542e985cd0b8a032c310860f012a0b24030829904661cfc0e3841701e61bb40688b292b2d08ce2d9829d134e08ca14cc2eb053206742c082412e6d0a6617580cb04d60ea435b86ef0dee13143dc875a8467061c14c82d504660c8c1dd83bd0ef631fc8f88c828467061c9a69347227613bc40382331c950b563d284c500910a661e18807189e08ce2d8839a845b31046308389189d0186164902301961f741fc80d318fa05dc1e981c7030e018491641c78e7e12b20bbc0f305225ae44d1878306c5034e3d284c527e1026e0d1883a812b032c3b187b90f7e131404a82eb088a0d9c3b58568812b032c3b187b9098a1efc365902307f215ca020c1290cc2408c2ea85d30b9a17142d985ff008218843078095279a0b24069817901361cfc25884ad1256167c12385911206565c377846f2e2e00ac09881a707560b442a587e712e623dc4ba808f0f9a201c0e381e3093e16e429481770aa9078e6848d591c72578465941778886127c3bd8d2d1b82044c75c409b82f24f342ea85d30b9a17142d987cd05a2026c0e296e1174200a40118177070a59c42a581e281370b440bc93cd0f9a026c9fc80f312565c5c06a82470a96008c09881e3834e0eac3f3897512e6078c40381c70d1a38042c541e391ee152c16887cd100e2e1cb2597990aaa071c3468443093e1dec72d898d1a59071e1168e3281a7034c39f84ad01e6167c0688591004e307cacb40d3a0461f3416a8298812b183c31080410252198481185d50ba617342e280cb0f9a17fc3b1837f07fe1abc36587b90f7e2db40f184bb012a05e4b8b81db038a12942a58a81034e0eac1e382d10eda1f9c4ba81ed28e6101c403964b01a61a347cf82331cb5034e11683e2812b04a43b187b9019617542e285cd0c1e18843df86af07fe010433090230ba6025424783412b2e53847cc82e5094a034c0ce806281a7069c1d583c0812b408c0c3840680b7116402d40418252198481185d50ba617342e286210c1e025416481c70b220ca439f80d32b2e1434258846f01e624ac015824700820fd43ee87a50f7a04c41e98c7d11a624dc42293b51aa50ca61fa85d50b8a0ca41fa81670866061e0c384d8838f408c1fa80cb0fba1abc3dc859f0976072c47381c6812b183c31081290cc2408c2ea85cd0b8a032c3b183ff0d5e1ee43df8b6d0976025424781db11ce0f063ee81c7900e) (q (ReplayFast.packedGroup 6 0x319c62f804788861c3c33885990faa47c46a28919122e08dc46e805711ee09cc50d8a072d15010e362858308ca125c2298c670886317c2cc80731232011c3528b9c804f1e4c2c1843908a2113c2458475004e00ac415903d133e010c62f8073893e14a42cc906b1232245c46e88f70aba056c2de890d18ce1c3c3ea8d45099e13540748072827b171405787870f020c3c9b597910c8a19b40178c7280c302bc030876280eb201c70f40618b8a02bc3c38781061e1e943e4936b007e032c126814d027a01d41ad84bd00c1053605787870f0217142d686450c5a537422a87a506124dac09fc03f017330cc61682fd185101863368061186502be27f80b9015e3bd401f8139900e30ca05cc0af1dea5e4401f8c34815f13fc48585c5015e5e440de80011dea1afc03085ff0272053405c86af007e032c3168641039e077c0e9813f02fe083c0c38310841f0f541b18205129e24cca1a831083a71abc0e987810f061eec4b583d506c9077e74187d51d6d074e1d28c4c839f16847454187923207b4121881b130a061a0dec5c50cd9061e0a7830b0b410576389854b0fcd053e745830b1d0504e636486bf0272115479f9060829b242c32280af0d7e17143368061029902e62e2803f01961e8c299814f04f202e41b9414f8f46171430e924e8173191414a40af8d5e171401f81df0b8614ec3168645135e26cc4db87d5137901765788b4116f21f545c8403f80ba3bd4065856d057600fc35786cb0d92053c0ae814700ba43ec2e685d50b661c6c05e862101765a741b097892c120a4cbb880210a8a1374316842709320b6478d80af0172061c5838a7b16162c0457b8afb0f361fd20c3c2d10e72061c5a58b2d16fe2da44fd86030ce21c920c3c187168a2d2453f8b210f3614a40de41878ce61ce44af845912662414453852713d502e65188a37143e289c511879b01710176310866d02ba00fc38d85d50b9a017425480bb052501760ae803f0d96017405d8a4880bb051c2b6803f0b9a171415d80cb0042007468589cb0a8a061c21382d9136226fc4d989b7136a19cc3d9805c828f1cf4bca815d007e1b2c07a814682bb00fc364871b0c4243ec2e68288829f00fc0a787bf21f5053e0a78dfd0c4227b20a7c03f0e3615b4065814f009a008400e804f017a188487d97710b9a1efc3dc965306d20d9c26e82eb05c612941e99787041d053e01f86cb0176188452c4147817a0b32059c0f502b900fe2c886210e36137433685cd007e0084b2940af96b2290c5de8b17173e23f4549403f8ec61644310891501ea19b42ea85d315fa17342e286690e3613745248911089a00ac01f89490f060d8c0a38366807f1d8c310866d0baa174c1648591122a1c6c26e85cd01ea2924123844d005a00ac488858d15fa171433482bb2f023f8c21c875b0e4e1bdcb73856d0e8e5b840e9860b007e1e94427403fa7f218b4098814f04960f541fa824f04820eac78d80af1e1a0a4414c82db051a00fc05981cf10c2247c4068ef90a2224c43cf8981293a29cca6d8e8e815f0b44403829d06de0b6c33e82a31972396c0578e60854728ac25085b8853b35846bd8a2b1ad10a661b782919ae2362c67389d11abd092e0e1824b02f20664020822b2379093e31683f504820eac1278291193636fc67795e1105e4e62148c2d1100e36b46d28a2b1b75093e69c88071a75092e0e18179033201041159303108a4a94472918283a7091c32f83fb24ae4a4c020819303322b2411581d3108a2fb2120d2570cbe5c5c0bc8131035508ce26882e3121d08b63218218843f1ccc1069420843b254c3aa421981e2199a107d7350be606aa104c5c5001107e651a84c483bf013478a41cb8772578410f82c2819b1ecc06641bb83460cda0d0d477088d066e1d883891456247436a947728d505deb768051043905060a0815387963b9a0a0c1530f5205040afc80909fe35520a0c141025220240af93ad02ee22bca9b84ff195d05de3d786231046387440c8e3482bf18a422f8caf1c6a1734449414187b60f7c1f0814102a7188c40488231ba905061e58bdf289e33b209ac3cb205904a607d8e29025220247124129822e13fc71340fb81f630aa08bcc2b01f6201c71441138f46111207dc64b20463894079c009031903460bd8652819f1e8c299834c819b116433987d30a5612844ad95492a8e238c15986d0817319cc3d9865512bd026e17381f880835444020409581f60254204840d2405025607d9217083e481a042c2c90e3a09a41e395f7054a092c5924059904a201c4058d32808305040ef403b892a16444ab40058bfe002c02f85b30b8a1734002802f1c0a188401d82eb02f210b4a27916d0756152c40585ff0c424ecc3f3897311ee201c7448ea11c825ea475e403b9c0a173440588071a663a247208e0d07b21c4c1d884cd1b121e9c3578152805f0014005805f0cc21f74017880302a900be002800b00be19842e285d50c4200bc2ff803b0ffe00241ea8bff17ce30841938c30805f1f7402081a32c5650dc9f8802f0fae0fe2020c71f28a20f3401787d707f2026a017c37505c61e9406984c507f20d9c09a87fa800b202c02c800b00be17343ee860f0082382404a80590016017c30780410b8a382400288071d4100163cb800b00be183c02c80411c1218842ea85d30cc216cc3e685ff013e) (ReplayFast.packedGroup 6 0x2af453b8a110ac62e42057ca4707b6286202ec0270002115c3e6806b00d20144036806f15122364a6086730e62201c4e7803f15e25d84389817b02f22de455e86050dfa09745234027815e009c02e803f003600842748df5096e5e8c0008147144e08e45188795048e0ef451697ab1439091e39e8a190676275211cc03f00025e8c6fa8147144e0ec41238239143a2194516424787021a4a0a3c87b0e7a0924811862d07aa051c1f682391356091c4da42498ce219cc5bf4247935e097439c89e311622464a2990a314a9051e00d802109d212dc1f9833b13520b443e6814716fe2b5c351877a828f1f3438689a1135e1a8c4df40af804e201c013805d148e00045af803f15e2014446c8ba5019613a400d8021015e094c12e8255157a28441e381470d5e257c5c88933124e3e7cb138b4103d209e47df84b7000d051e036814728ea580c509414784720bac3b2973300162d02057c03f15e21c4c24d800116be014446c8ba50e6219cc3e689e310fe25d4a0f812512be2a5c35782390eca29dc5a083bb005d009e013805111b201741ea84ff173e2ef4398803f00022ba45ac849b08b218d453e9683130622b427e803f15d22ef43e7805111b22e7c3398a43056224a43878b8a804f1cf401380af1715009e39e805d004e02bc0a38ab52e0e272a0a3c73d004e02bc11c8a9300a223645cf83d5028e087e15f87b500d201b452182cd04ba1c743ad86af043d08e6027804d048d051e39e805111b201ac034801f0042012c036806f0ec21124287871b03fa28245218ae915be0ebc1608a8b153e08e40d1871e804f1cf40578a6f004e0fbc4e540af8e3202bc3b040278e7a24d40358069004201b403781470d5e1724b73875b156a112c574871d03ee2b7c50483d303e2009a0a3c1470e321c7455a820b1411051e39e805111b21d8415f80af156a07dc11c970f139502be034806d1de20b3202ec3d5049201741448b1b160e02bc58b87192e7e04d477885c9149a2a744f286af041502be02e83d504920a2458d8b07004201bc0a38ac1015e112c6fa861d0b862bec3ca87cd00a223645858b01214614ac9e38919122e07b4b4c87650b9a1abc2bc9627025e0bec52640af960e2bdc6fa8b01018a380405787a514990a2602888d916160c2c4c0897f11ee50d41448b17007e00045608afb21462c0413c860f15ee19b42d997a9160d0a2622f882305122bda02ec41309fe19244e58249009601442bf86af27d612bc1498d0b100e015402e429584aa25ba149c64708250a4632489ce84930144025862d0a1218b48118b1b00022bec1c1863104922c02146d70d15250a26315861715821664580424384862e7a13cc60f0b7d093e17588b48497447495684ef255d0926025804d2f25091e1ba824884870144027873b0d5909061ac8477231d085e0d69777036106ee0dd8332841f18f4b9841f7875a29ba0eec1df1b15073e0e781dc83bf53b4a8b41d3a9da362a0e7c60f075618fcb5a817b2b9a06ac2a1964f0ccd06f640394ec819b097406641878a52127c929417d80be199208bc4fb0fd1040e3898102820b041408b8148829b1644acb413fa09a57c41af81f6827b58ac9e18fe70b3a1342095c31d0699045e2ce831a81f703ec1e380bd0c42045cb3295e509bd045e31083c7017a599426f856f0cd903ee1e380bd04d253a205cc2f302fa45b2039d5310cd9010e38a868a805f181c9e4400b805e010c0058073180600fc8118ecb0bd618b43ee81dd063d01ce0058043005e000401f8c0308ae408c765862d00e638046a683051aa501ce811862d0a8e1f741f980b9204618b439e8073077a2f02039c3ab0e3a0edc039802d01425422039c5290c06427c48c94730e3a04ac25e82168017010c0178603000200fcbd18d5914ee35cc389800b2f1235843178a2b075653b420a84190836513c0bc921f241e06ac3a280812ec5010e01780432f46180c000803f00e6045c5788e3907761e24005978912da278470b4073af46180c3cb8001077638049e4897300e62e4474b97ab1cb6002cbc4407391ee18b42949368808700bc3ee8043204618b40398e0110d602be2cc891711ee35141838a1a80e7408c3168ecb0a8e1f7409f4043807e30d4017860300860eec9e4897512e607b447b8c6928120bfc50d4043805e0eec30180011c024f244b988f70f2e1f346348c570ce2110c2c285ba805f000401f802f2f46115c76583d5008601cc05780fb1ad637ac38984cd1a3102be0578d411ab635441d88713279225b43708ce2815f0f541dd80af279225cc4b693b9183a1c4c29387970f9a0b7426695372d3231d4691871d2ac902be6e88d05077e1332039c5470fba19ba021d7a30a8e1f7401f866f0bd65e8c3cb8001007e31442938bf9077e1f341dd87e712e6316449e8c0a805f1e5c3e68001007e3a44b7a97991c6635ec38983bb0fce25d44b9896d03da23dc9dc802f1bf6010c75796991d52110c4ce940880871e5cb7a8e330e261f9c4b988f71af61f3446c84bd04f24ffc75484431bc624f42dd855d199a36ec2d981190e3a0f1c17589670a9900beaf78d28804f16a493d40018b8a02bc3e487870f020c3cbc8866d00020de43b1890b0c8a00bc9b585ff027a18e4316845500c21e943c983090b0600fc62680270d8a010c4d182c901b603d4ab49779113e))))) (q (q (q (ReplayFast.packedGroup 6 0x572c418882d1de621545d98a0f1de22eec13a817280a701947cf892d11f6286c08d8a17124a512cb2c808b0886180429487d50ae2127c3ce8137090a03a4019870f0ce21f4402981d510ae08fcae58831106a23cc29084f109da05cca1e886704c2204211fc7d10ce214a424f84430e1e285c3ea80650f3a180409b8f9f124a24b42b8848511f6512cb2c808b1436046c02981d51316232c4b99395101907cea259659093e1f4411f41d581d200cc47788330a4202a427884ed287a219c12b801080cb19c43e88d591ad2127c300870f11b614a4032862d03aa285c7cf8571026e03a4492892d0b661214a2588fb2cb2286c0ad808b01fa55fc420884710aa23bc41980a903e6148411fc4f102e60964a1e41f38e8e006a0eacd691ab2110c46d85290c02075447c85550b663f6403241d58d5e35a438786010886127c0f688dd2812133ca45823701d2121c0f9808d04e621bc0ea41f39ad2110c38788dd2916127c30084cf01d207b4a04806511b629c453a867100ae276439384f11b12148476e827f11d6362c80b815b11ea23dca2589732c7e1f9c13d95ca82b714a430084431436056c2aa40658e1e35a43008443093e29c453a85990faa47c46a28919122e08dc24488dd11ee133ca458a1b01d2056c410806510da24fc0ea89d91dba08fc35d41d583aa09cc0f942d784b20b742218507132e081c49284052e3d0b56294825905ba277c1c888b1116607b440d93990aa6179a169c52508fd0b2661197a31c150b0e33080f085070a0c68082c919fe13fc16142cd8c7e4aca164c283100e3402161c80919f90a0e1418ecb19e90a0e14197a317b90a0e67e82c319ee0b24141864b17b90b0e67e82c319c21ea4164c80b19fd0b0e67e8209058633e4250879f101633fc2b6948919e61abc3008513026e33ea161c63d0c9a408c67e80092eba33fc002866684cf099cb3442bd8f365b0c2aa400d86ae00320a2c1451211024e0bc826901250aee0b683c8856f1044098407580ea0acc4048e2085670acc03a80090e8e017c333864b18510ace1598e1f004f190c01387fa8567202c03ace1d00ea340c1598e1b2f22386415b8dcf057a365ca1282ba857b1cf4b878c28856f01d470e97911c320acc70d8d030e6617ac6cb820d07ba0adc65587cb111e507c09282bb9d96384215bce1d00ea17ac6cb871d056e353c94183ef18510ade03a8e1d2f22386468182b31c360b6c1b788b90e521abc4818e1080eb388403a8e1d1c420adc0308128856f160c0a042b38566387200ac73b00290ace1598e212f4630a2159c1b700e90ac63e3806f218d0a9615882a51ce90ac61598e7906920a9427f8e74854b0a944048e78854b311415282b085673114152c85105490ac673a82ad9c0a08243258218854b1cf4b87894b0c96200493a83ef07390a8ea3988910e7e1eb4397825507d2083436b88ab057a0adc22986af01820afc41e875e830f061c07d429d87d640c20bec6bf0ec9006e00d817c8433006c10c422d803608b2042c01b0109017e00d805e81e3006c07840f9803603e2002c01b0009097e00d825e8533006c43e4293803611aa148c01b06590a3600d85168513006c1644279803612aa127c01b109d024e00d80928497006c247424980360b4a123c01b0d1d090e00d85a28473006c5b6421f80362d9a107c01b096507ee00d8b4e83ef006c59e418780362cda0c1c01b163d051e00d8b0e81e7006c57a40af80362bb2037c01b122101b600d818280d7006c535406980362b6a02ec01b0a7d014600d8a58809f006c4d1404d80362922025c01b157d009e37383548043000432f401f8c1e083a00ec70f030d006e013801b003a293c034806d0c461ea436f82d710122e4400f806d03f6202453b8a11058e07c40a98ed3028d007600e8bad02a63b9c3d48ab107a2299c5008b85103e28f200ec8071769006e0138293003a006c00f8021009a012c3098009031a26c2025c04d0096013c43d805100ba2e5c55889c507e228f4a128a8c80bb01340288009031a21ec4df84590cd619b4316863d0bfe18844db9783098226ba028cb5101e626d2026c051009a190c8ea404b9c0e2694be8804f00d621ec028804b00ba27144d589b5137e1f4c12e87ff08b218b489f935d09d61d2cab0404f80d621ec03780af1c120a4c4d289b1009e08344df40af87de27141f781530cb101be0378e09135101be1f6824e80d701bc03583d5049e38241ee89a880df01ac70489a480d70f540358e07134901ae1ec83d50ffe192c4d5405d852626c2013c02708ae01740578b1b082601ac034806d00de0a42057c80700ba009c0348051009601b40fb80af09fe2c5c121857f107a1cfc9f586af0ec21bfc166821f14862ad445c83c71f8629ba0fbc4ff015e01440258b171526090c379857f0826342c9f5836909c218b42578b7314861ccc22b8ae9048600840378bbd0f5a445c28587bf1672112c30e857680bb009c02e81f709fe290a0fbc0af009e07dc10684ff048507de27f8243152607dc0008b5883ef02bc027806900a2012c026806d0f66116489f935d055a13cc4e592e12e1a0b345de903127e22ad453781f705e1013e028804f0096092a057c23908ae091c1f08135015d091e035806900da01bc52383dd07b22a5c55e9719139d08e652183dd07c22ef414689ca828f) (ReplayFast.packedGroup 6 0x44340801d12da00dc71093ad1c865bd41da87e6806f00744b688f511ae014c008868300ca07bc340803705ba00cc138879d093e047405585290c02522c50d815b0aaa133c07483070912018441090172b9602a4046929c80c34eb45dd401d80a60044341806503d61a0401b803304e2512c030849f003a2cfc04980ab0c0a0ed408e86bd213e25d40b781710a5e03f2049c01d167e01940298033002201849dc868303d61a0401b82dd04e21e7433887d10126029c460852f0a62177c2ec80ab093e0b741da811d072225d413180fd91ba204426784d5106203a405440a7967e127ca2587730156181408e85e712ea05bc0b888dd099e135424380e901fa572a049c01d167e019402980330022018424f944b0d0607ac340803705ba09c43ce86710fa214ac05588c10c0a04742c785e712ea19d40b7817111ba204426784d5106203a4ae5401d80ca014c019801100c2127ca25868303d61a0401b82dd04e21e7433887d10a5218042cc9659118205bc0b88093014e163c2c48675003a155447c88f711ba25cca45811d01d2572c5dd96e8814f024c032805300660044030944b2cb205c40b782dd0f3a19c43e8852911821664300849f0d0607ac340803704e2029c00e8555090e23e447b88dd12e6522c08e80e92b962eec07ec831117e204433a84ed0d321182053c06500a600440198061289616642d98fd881274eb40194061a75a1e743388e210a521a0c34083810bae390cb7a83b50fce25cc47b855500c21b8c08f406185ba1f4429488c10bae5bd41da87e712e6512c357938f0b0a38a4049943d0d2a38f4a318e170e560182049c25d1a110046049825d1a12029ca25809304c2098c37186d500ca0b7401982710f3a048459f8b3b015618141da811d12ea25cc0f688990d220c4c186843b02b2004408080fd0bcd004600895d0824319c43e88529088618045029409142a351446082bd125a162446f88fb099e056c074814513cd024e03280930a5201d4090896d02690486049852900ea1c3c24f8b3b167e14c4297806505ba014c3ce86710fa24ee4a1e80ab0c0a0ed453187e7072225cc0b88899144a0c4c11e81590242210443a880f10521a5c19f82b50429024e03282dd0f3a19c43e880a701262302053c03300ca24944b680a7281204d6055811d8c0a0ed40ae40a79c42029c084d3ad1c85029e16e83b50bd9024e03282dd00664ee405393ad1c860ed4049838a814f014c33887d1093e1c3ca1e8695014e02ac2218601281228546a28045125a12242c488df099e03a43a484f1054102ae0b98e8a814f1c3c3e88671093e50f4393806528960b7402986af0f3a18141da815d0bce0a3c4ba897302de05c40f6889928121a44189830d167e3a1421d815902421aac420820503b2203a049c381013100ce02980650f3a19c43e8809305d214a40198aef15d632cc6ec871103e20b741d98259021204dc7999507050e08ec09a80a701560474418831313be21e444d889702de07b49dc88c10d2254dc21e881110520d2c15581ae826f0ecc16e81f10e221abc3ce8883011e232c44c89750d220c4c186855306da4e548418e42826b09641d982dd03e21c44294879d1de6204c4188875026a046c09b828711062204465889909724ee418683912a6e05c41a1881f035e1a4433b843d101d06be34d8214826f029c055413584b20ecc16e81f10e221e744ef862702e202aa084c5290912120c35986b9057a38f47208603036e390a053c3b30116128c16a403381260ba4294805300ca1e742218601026a07c46f18507142a3514022892d0066029c31685b311f6056c90c83351c1e2eec16e8109040e1624467413581260ba430084430e1e127c02980650f3a282c5078135066a04dc66f413581260ba43d086230cd218b40624093812604d40a98e42826b32cc0328e210c064e544ba808f03c501860308e40812701940498cc102a63a2c302939512ea023caf08d168127014c03280931416283c0ab8cdf07961b6c5078a0b0c02110c387849f0f3a596450282231232245c0f7848911ba23dc26a84cf02b603a441090170152023409a89d912c1055e30084430e1e127c3ce83bb026f1f9c081897512e607b446e88f728121354434815b03de022c24380e92975024e0328de303e2141c5028a15125a24bc0b680a511f6222450d95e1023234d41e58623035d014e049806500a604dc9d69720826f342441b8cb2823f026453140938126180402987470a5215c42d987d50c5a006a049c05302e61d1c764405380ca1e7402980750e1e07547458605026e0eec3f3897503da589c34481e903de10fc03a860507761f9c4bc88bd12da4ee44ba88dd1d1233046278093023e37a4af78d16823f0f1cafb409387761c743028b3b167e0afc68b95ef1bd209a41e38179289e024c153916d1b5a27bc72580a505b20dbc269811f084a14540ab41d580a605ce0a993ad05d1014e0298e4100ca05cc72185d7001505ce72087191de24eac659820b1bb104debe0939480a701947cf892d11f6286c08d8a17124a512cb2c808b08861804294879d02b6232c4b987d50ae2127c09b84850b6618b407480330e1e19c43e8805302e64e5490c8bbb03aa3b7442b81f282e73e7c49688fb1436046c50b89252896596404586010a521e740ad8571093e04dc24280e90066)) (q (ReplayFast.packedGroup 6 0x319c338870f17d230fc12e8739015a3152046d62b2902069a010c00500421984307862305861874023d43f01510086002860f0c3a008415287cf0586198431186210bfe18b471880471d1e536c3d78d272e7a260c4c081ed11ee50fc6bc8ea70f3a21dc221940905fe0622023c6610002017a010c66100be188c310861d0bfe18b40108641000a023477c87af08c61afcab284bd025239b45a980a31d2a11443b1871d12361b1406d8046811b00843208661115200143118c55011a17fc316852b213e206c4c2973d0042198445480050c462fa2046c0210cc222a400286230c4230ca010c7f30cc2017c3078021100e188c31082c30c3a17fc3168645011a04a470a852b0f5e4edc1f08d06811b17fc24f80e90a561ebc2f0881b130a5cf4686849f0bfe178440d89852e7a1f3c19e8735276e0f6c69597bd011a094c8468de6811b127c2f0891711ee246446e881b0ce21e6c3878d450886286cbde949d03ae135407f808d04e60bfc170826481d32d5c7368e4f16a6166448c891711ba23dc74a87d51a8a47c452280e9046e1454b7841378e3a59aa09ac6ad2b6e1aaa090c8092bd6159208fc541086d047609486011cd9046e31e866e821b304c6038c0916ee3032084c7830f85019e0339408820b1f4c327410182c2041207ec1511d9103ee1c0888a81d31e6c0ad40e5836604fa070c2ef0052043435b40ad8fa21bf2054cebf006e3ad2053cd571bae0bc468340a5806e31a2045c0e5256203948e1834526290036ac393cd043600a4006964e8107020c15286071d59020e30086051d0501fe30e93bc80cb2024657401d803a39fa030c7e90e421dea029c04d00be014201bc013007e004200bc1df03a5004e00b8013002200dc02980fb1c19014e07d80399016383a01bd3ad002f0044310856d002e00dc0f8801d0a521f44167963b0072180c7638d350e5a09541dc88371e1e1abcb24874d0942399caff93ff24cd00e62b681f111b649a49ff82012ad2080c3b69297005a00a40e882352592020c03f92ff089a04c4977917b007210f408d830305f2014c24e8ec680a707c433893950bda25d4460808f0d363ccc12a825b042100de0098ca919ba004430f880b19bd005e0098d4b0022187c0194013802e00740088013006e014c163806080a7007400b801300a6362c2b6801080a7004400e80170026014c030c56d19bd014e008801d002e00dcaa584090d6900de009856d1d8d004e1c088db0e1a180c2ba87e712ea023c4058d8919ba258416e8259145e004c2028280802f004400e88db006e1c3430183b10fce25b49dc944b12e623dc05e87230c42566c0298119035205b400b968905ba3582029c6030a5215642ae85b30872199c272862d09324e3a01bd3ad1d8e1c146c5838103ba004400e867105ba4eb4294959b1cce12843958d35296209741a381a110b9005eb538016806736244058d8a803b02ac00e8de905d235a4008870d24aa02f468b825d07b2298c2ff89ec803b00440a9803f1d9100460198011003a37a401b829d189d00de00e8075002237a4019805300ca36b416d81531d161814387849f0f3a0eec1b797bf12ea25cc46e8899061a562c0f484d51d920294134871d06e1007601980a700ca1e7400e86010a52110c02980a90aaa16cc030849f275a09a41e380370b3218b4b2c816d22da0bac10c40378886246401b88dd2cb6272438e8ec680c300cc05380b9078e09a49d6801d0c02127c29480530d5e019403082eb22da05b40c09659123200dcb2d8e670e3a05dcb248ec680c302b40328529003a18043ce844300a600cc05380a90aba046c3bc93ad0e1e127c00886af0ce21f4407080e91cce01846e6874328c60b6c3548ea308a6557c49e87b7124a235c48b88c32812522cb2c842903d6022cbd640e98066029c00e80650a52180401b965902da45b43c1879d0886014c05494650aa90386032879d003a1804294844300a600cc05380a90aaa16cc9d686af1d8a00dcb2c816d031645b2056c529003a1804032879d0886014c01980a7015215741e38269275a1c3c24f86710fa21ac407080ad01d207b4b2d94090e3a0bfc7638a7312e65efa074c79d0ce225d4461815d05b63732070c0530d6200cc05383c7275a0074300852900ca52bc3da80371b4a372cb2c816d04bd02a61e38269275a1804221870f093e14a413886af0f3a19c43e888f911ea07b446e965b28965024a4584cf0dce1c74b2c81e903de029404580e902da07fc054916d2a1220c416c82eb11a223049fe86ab01c21ac43da8dca81c31c3c24f86010886133c2438ec521da1aea053c033275a0074008827100a6019455b8abb02ae383a049c60101c100de221879d1232245c40d81ed11ee25dca04855d060e057200ec0110066014c0328dd9006e0074341867f275a390c01b879d07761f9c4b9889929ca367c14e8c34806f180c084401d80223764294803300a601943ce801d11ea23dca25897301264eb401b8e4281271b4c38685e70576390a00ec79d275a390c386801d0d22232c4b9803787761f9a00ed3ad1c860f1c294879d0aba155413487db0d5e0c1c17f80370932128470b84791c821ac471e87430d52588c00e4037a75a390c38687e712da512c4b983c70a5219c43e885e10c5a16147148297003b001499e40118066014c032879d0bae) (q (ReplayFast.packedGroup 6 0x17fc411803f00a100ee03685ff104600fc084811b0bfe208c036810900765e24626403b8bfe208c03681091d061fcc01d80011cda1ecc01f80751c92126c22c8635023e1abc3b3950d12be048ca0f84c313024c6c204814e823f17fc411800100da04247368635007e01d424d87cf00763a0c3d986730ec61f242ea85d30512345465f973d0e2e26344c1403b80da17fc4118109007e00ec08dce8b00a3408cbd1811a807701b408485ff104601446d5803b054a3a0c0008e6d0fe618c41ef814f1306260445185111a2a17e41518d67197e020e1be824a80a317fc1bb805100da17fc411810906ea39f46b3803f00ea00ec152849f0fa219b43df86690ec61f1c05182bf197e3a2c68a8aab07720954787403b8bfe00ec1ba83790cda1efc2c880830ec500ee084806d0bfe208c6fa8e8b00760004288410980da00fc03a8605054a17fc334863f1bea208c0a140d38b1a1f2408496b50bf617540c2948107f20d92041c0830bf609f42e9815a81071e9c3b18823007e0614b48866d0ba60a240a2403b80021cfc31d8f0b0cc6585401d846e80db151c2ff8823019600fc00081130baa174c0369789023e1ee43df86bf0cd218fc0a68289049e020c09e842701a63d5c2b481e1000d04f617182eb027905362ff882300da044c08f86690baa08e43df837f00c602540e0850301ee067c0a6908d07a61c7c171827701a50536036811f0bfe19a435f97890105047e3b181130baa174c14485ff00da151cbc48823000219a40fa811f01ea05340ab84bd0105055e9e693fd0b4a23620a6c7a7211a04f61e9821681a717fc036978901a5047e08985d50ba617fc036978900de2bf408480d3897a3e24041406d8bfe208c01f831901a600040898547027a1d8c3df80950f72032c0fc86bf0d5e17fc33483ff007e54c44118df52f0a543408f806d0bf61e3c1fd8367040a02541ea83ab0a8e0532036c5f100da0fdc176834c827b034c09cc1570225034e08985d30baa151c2ff8823019600fc14480d30cde37d457f813d027203d40c99671016601bc14684b502b504e62ff85470cde07ec4cd83f92a62085c0248041265a4374265813881a7044c1d585d50ba60a242a385ff1046032c01f80010cde37d40ac942902c2061433483d307f204543d280d302c60c5a0b0c5d30baa00fc0b783c302c105be14480cb02b612d42c896710f7212940d4415b8bf618943c0815a82c317542e98159285237d41d582891046032c01f800107a60fe4069816102c71abc35f814b100e058a0b0c7a5190e056e12781a882b3269c85496c682af018c3df876282a317fc336414d8296201c62a8c3f029629f4636414587a62bfa09cc1391869020e2ff8823007e000431f97a3010604a40a681451c29053640396f4828b390c6ce8d0711fa38ea041c5470c02181c0418e8f1d6a349c72a88fd1b7104fe14490c6823b17542e98289089102b627f8045800a198481185cd0b6600fc022860f015a3ad47458e4323e23afa056c001007e16cc2e685d50ba617fc3308005008a183c09f8151204616cca6d87af015a0a9403a909f122e206ca3c89850b2a164c099845311b23a0c0a7805b07aa39248b48239029902b63d794db0b660564144811d1c6e38c46588d070ce21c4439b825512b20f84b9e80ad040a260c70a84bd112216dc0e3411d8b66536c0ac82890f5e047439f81570eb6053487784532d72504425e890128f22aaca1a89810b3223a43fb411d8f5e16cca98811d097a1cec47f82050ef62564695411d88e204740a291f10886213472a4145828a3a9a0acc7630d5e1afc0ab811d1466385472c91f11ca9055e35786bf038e04742cf872f120a0ffcafc41519d1e04a473691f11d29051602d8e58827f011400285cd0b6600fc6198c4d18be47c46334045800a000409f860f04a204fc00286610bfe174c2ea85cd0b6600fc000860f1eb6092c0a28e8f1d2a04a47368cc50a5219c43cd84430ae2011438785550d5e07c447c81f51ae22374b8b87a7291609cc6f78db304f625720a2c7cf0bfe16cc31894db0f5e0a947188ea7199621cc2b8804505b21abc0f481f10ec616446bc81db00de06ea09fc0050cc2408c2ff85d50b9a16cc01f80011d16390c751860f0a4e3ad4639862f1cce092c75f80a919be1e6c22185710aaa1abc47a81f50f4e4ee4b8b8dcd0186383a08ecead1d6e47c471d41138cda008433540ff88b20e1c09240db8c8a006a051c64b17d2190c3258c5501fe036c22b83d50e7a18b432380a31866044c09f962d17aa0b0408e413f8c96036c089862d0c8e190c0518c2304ba315407f873908ae0f5439e8c33057e047438e875b0d5e04fcab28c6c827f14ac24f87d112be148c49994352722131c2f0411d9846097439c849f0fa259e45ea87170dc22204142972d111a238ca0e8205015a132427c845308b21ab463641138ce2319a07fc64b0c8e30fa06dc64b0c8e30fc3258be90c96191c3218c330c5a028c62a863d00421ce46118c6f2cce097438480090a26036c33780e9a0f602b206dcc6f0a261c24611873909221b844a889d30ea9028e619849f28d251bc1f682eb02da16043a08205014624642f485e52ad61494089811c814730fc62a94732f9231b2010c5ff0cc20b0c31086230c1e017c00280211c0a5e443238c5f18661cf4a3787470592) (ReplayFast.packedGroup 6 0x591a063c01118e502ce0088d351b9a049476240ab8ce21edc3ce97ae814b1f4c395849b2e5a0872032c16727e2019203bc5270f360412032c0dd1805018619583511bf5009e45895ee80230044013811300124eb43d480110f4215b4311882302a6045c1ea806100aa159437387fb0c960cbc1d5812e80c335546ea8e35053632ba01ac5b300b5004e01a842100ed0046008861b0b7d00462b687a9018e004c008806500c213fc4048e3480cb15b40af406182a6031c2b680130f5200442b693ad09fe05049b586af00ca082c47040138f52031c3ee80130bfe00ec300856502a602ac390806109ce1ebc29581211012359473d8cbd097222bc49d4061802617fc063860102a600ec07540138c46041c09680c70f52175c2b288230e061c8405280610166047c00980ed1c063a5c12c97891cb61cac28980e880c320243d480c701da0cbc1d585650e42208c3d080611a8e35bc6448d7d14ca298412c86311901018609585290f5e0bd448c8917123a07b4a3b80610a0e12e406f406180c224ec6ff40a5865e0eac2b2872110461ea406380a502a62024097c14517fd04b63d480c70b8a00049b586230d5e199c31686450faa02944048c6481d703ac0228c1a81d74dac35780010f521f7407580aa824320246f241078f521f7405581530f4213fc31188090242359473d8de507b60a6a075c809024235941058e7a81cf0f6c1f08282818f031c0738c6101ce031c0a982130c460cbc1d5856d02a64eb44119741018e20246648d771d4a37dc08380eb0b9a0a92063c42b018d04ae7498ded05ae330a063c0e70256031c306812d075604bcaa98141026e5c949d6813f101205166258bd318ca0b5c61040c78c1a04ac09793ad026e051431c8141022654c41978199006a108c063407780ee436498f41458c1a19a209fc60d2e82208c4048bfe825f1834588412b81ce04aa096c7ed2ed21fba095c60d065e04ac9d6860d2e825c9409b82e9075631a40968ca91a96141c49788892bc20a0a096c2e917ae0b5c601412b8ada30d2073c5f701ce03b46fd8ea90f5235ec9d68ccd103e34a2073c0e701db188c1e584f481cf1ea407384ff0bee188c19783ab0ada4eb407682a50b9a26e4083c3db10123a944498d7681db0f6c4dc88091d4a35dc075c2d72a9638ba073c4ff0bee233206fd3ad194903761ed8bee816309040fc888509ed00660108113015a037430e80ed1012187406e86210c46183c03a80ed000a242c2e980eb18e6041c74597991d46390c5db8bbb0b6617fc00c840700c618bc0d181a51cce039cbc68053045202c435788628163295c0588421204e1464963401998e61efc06f8a570c5e106c7338301033a068c0d280192f1a09c414883d2820f04ac083806282571efc52b841b0602041e1e180a881db188c07680051d8d03b607586230c4200147438e3f00ea16cc4858e9f0c6247c475d40eb8c46183c072c0e51012202c75a40e59d66201c7584039901200e206ec6230c1e053c765805f24ea17fc0028075121616cc0048e9f1d823ac4731805b8f66016a02fc66100bd036e1e68723017a099c13c40cf8f4a04aa059c77b006e3332050ca3b12310236083831a80d730340358dbd011a5e8c6e0408d80d636f440384ff1b7d01ae4048dc1041203c43364069875206641d040458b8a036a006c00d06fe0b941d387630f4a1f6c022962d02261efc213847d06664c44bdc8185005a00042a24045801a0b941bf83a71f860114a1f8179150d01161bf8fc305ca0e9c39e87630d921b2c3ed87bf13fa0ccc0bc812d010a03940a2400d808a04bc172800d074e07d4075833300bb1efc089400d808a00341728179025a065c0c9808d00ba01a4364808500920fec7e180eb1ee60cca034c05d02f207d43d3814c80bb05e4022812d032600340468185032e041c172813f0e8e1e943ed803f0e7a17ac22b93a321520a2c1cf80dd0a8a10d4217802d000e0cec112838500a2017420d934b255247049a9933d046203b202ec035248a492c8fb884907cd003617287a50fb6124c1a6805d00d214f4006803f2046195c050840b000e1f02006c06b0f4a0b9403487db019e05e4059851b11b20fec0068375046502cea1f83fa808b0b949e99563022602cc02286688167008405981b0829f0084811414d87f63f0a0a2c04903fa0fecabc413f849a0f1209ec2390ec504de29a86110b9a403c29c81951285048e2d98112823f3acc01b8ebc8237046c73188091ccd046e40588071cc9042670688071c15034e66e880719b503260bc81ac80fb0944639401994ae231c00c96d30cb501d602f866c8023004471c4051807617340a8403b80da17fc01f800100ea00ec25e88d90d7e014430282a51bea01f42c687c927421d8cb07843101a6055a03ec5ff007601b401f807500a2181415288d9097a032c00081092aca1c74b5c9429023601f481c866d02ae1ef4064411b826e5592084c03b0d7e1d8a028c113007612f408485ff104601b40008e6d00a23a2c3d782050e761afc2e982b1197e19a468a862d12b104262ff882300da00ec08482a5000239b40288e8b0f5e12f4102873b0d7e16343e493a10baa174c724813f0c6a32fc4ac8d14821317fc411806d00a23a2c0008e6d0c6217fc411800100da39b40288e8b0f5e00ec25e82052aca345438e94fc80a3)))) (q (q (ReplayFast.packedGroup 6 0x1b60368049001e02ac1d88083020901b600287e50836105490f40678092003c1d880670162201c70197010c1e01b40308443083601cc91e40158e761c7435f8113002a0ac43e140b1801e0ec44038de880cf003c1d881048093003c1de83b1100e32a2007c80b01560ec41d5805f009202f403080670c960fc493a8219001e079c10f85b30c9649d42b388512f4617146ed8ded1bee181402d4067876202f4030804900be202c3eb80ab0f4a0eac1f982e306ea50fca28943701624c4407685b3023a04640f48de51bfe087cb888066817b012405583ab0e4602f4b4b8267019a087c31087d70f4a12040d640cdad2e192c3fd4049877a0ec44058ca52f22017c3eb80ab0f4a0eacbd181f900920fca055c0ab10161862055c1bd0456028e08e811280f3192400d407782020dd47f340718ce201da034c5c50c86006a02fce0700d2115c06f87ff0c7a115c034807118ba02aca3d807901c2115c3ff805f0c7a1ff437380690322028cb2080d6814751ecbe889bb08ae01a403a85b318d630f402d8c5280f326ecbe8947b00d202ac3fe87ff08ae18f402f807928d2028c39387d7019a31745f382af040a31ac6298c3d1ec65e0a066c62d0fc2317461087cd17ce31ac61e8c5304ba19cc25080cd10fe2ffc2cb84d081af03fc62e40798156115c3ff805f28f65f444dd87d729de250488c80d901ae01d4012802300f21adc3c785cd01d503fe3028c3081d706a40d680cf026102aea3d806908ae1ffc02f80df014601c44fc8be701561f9420c92e481573044635865d1841028e22b806900e226eca3d97d1014630443fe87ff0e4e18b431e80ab18422f9c06f8c5d18d630f462980cd27e22ffa066c3b50f320b7406640ab8ffe5f44055948d2bd902aebe8962b0ffe017c5ba82ce814701a4038947b1376555c15f80df0f9a0cf44fc8c2117ce31746358c3d04ba0d7425087e3287501c622b804280d31d1c3ff805f2fa20024336404380d23b2c70480eb0fae028c021874128de03fc62e8c1100e2314c2958c3d0f9a2ffc1dd87992f5630c40c38bd301563192021c04301ff202c0344043814601a47658e0901d6314c6358c5d187a010c7658e09187a03ac62e80a318a618bc5f38069030e0f1c6189389214621646084043894219cc5f387390c5e2f4c45380431266312cbe58764814750cc2e2822c80d3382406f80692866082411640699c12085406f8ecb043a03ac10384a104620024317806907da084c05181e324ea008433640718f4a0f0c23f8a3f2c0a10bc09a8411203e01c2051c739024a03fc49c8513103a059c4908187028901a67048ecb043a0854075820728f61ff43ff81e30dce1bdc37a8021280a06244ee821305d6028c03484e281031e0c0bf87c10e8a020412180f1035501860308dd9100e056a030cc170c9601848118dd480c3202c0ad403b802206641108dfb0762053c6dd806100aa00ec00082a52daa3a420a7c14f1af60b8c00887a5287e1e9c065834d0b661abc02a803b007e149475482a50ae238ca110c011029e35ec107c3c30019053e008819905ee002c02a82a48167075c05981ae829b068416f81c6805300940148220828317bc10740e580d6068c0a7814111fa0532008c01101c900e6008803880fb004403e411b8022046a069c01101a504ee008813a84eb004479b427380221412023c011008d028e00880a28153004405440a78022029a086c011021900ce0088032802f004400b41cf8022073a02cc01100b109460088250829700440a541438022050a07ec01101f90556008815484e30044b9040b5802202d2137c01129610996008965081f7004407d426380221442115c011045503be00880ee84c300444cd425f80225fba12dc0112ef1096600894da84af00447ce425380223c32127c0111df109060088f1a847f0044a4c423d80223d6a11dc0111d7d08e60088d92846f00446d942358022349a119c01119cd08c60088c548453004468e422580223772111c0111c9d08760088c3e842f00446af421580222fa2109c011182508460088dee841700446a442078022317a101c0111bf108060088e8e83ff004475641fd8022361a0f9c0111d1507c60088c4c83df004467741ed802237320f5c0111845078e0088c6c83bf004472f41dd802234320edc0111a6907660088e9a83af004475141d58022383a0e9c0111d8907460088e9e838f00446e441bb80223aea0dbc0111cc506ce0088d30835f004473341a78022390a0d2c0111d8d068e0088cde83430044705419d802239520ccc0111d69065e0088eb0832b0044760419380220f4a0c5c0111b1506260088c00830300446b84177802235e20b9c0111c2905c60088e3e82df00446834167802230ca0b1c0111c6105860088d9c82bf00446ab415b8022375a0a9c011196105460088c78829f0044662414d802232da0a2c01117a905060088cd6827f004466d41378022319a097c0111c6d04b60088e94825700447434121802239b208bc0111bcd04260088e48820f0a241374105802200e408440ed85da5b3a06fc01118dd02360d681b1022a0232035c01100d632744038c9a80d7037c00880ed191e326c1d89791192637d48118c950c5a01aa076ce09178501ae0088c9b007e3244612806a81d7061400f40e982f6007a06fc0111932202c64d40dd88ee) (q (ReplayFast.packedGroup 6 0x49846c291748123081406f81d10c6a1ebc03881c70366256409f80911db20682048c1d10c6a1ebc4ac813f0e6a074431a87af0fee25fc9ce95ef03fa260c1e681bb282601eeb4a817080e301c406f807b1c12069203fd47b032901ee0d983e903a201ec0cb86310f6e1cdc3fb898100e2037c0bc852b0f9e01fcafe916d03fa0b6404e407f83a21edc038807b032e18c406f81b300fe0fa439b87f7130622440bc87cf067a04fc16782570c12006406081ab1742071432481b70942534c0dd407f87d21cdc3fb8983011e0f1c1e1813f03fa57840dd407b8f9e01c41c080df03a21edc26d863f2d5a02bc0d98171078e27fc39b973d027e0b3c12b81b713060954803966c80e302640b8809103a2037c0d280c7067a06841f2814d0f6e02f40fe8071032e0e4c0b680c3036e1924968813300fe04ac2cc8601122e0d3c03d40c387ca439c39a897f222e4e7409580c3274e0f3409f407187ca169c068812b00e206da063c6310c6a065c06881b6817b0eb43db82f10365026619e8091034206941f287d3029a037c0e887b72d3a065c29583930c6205b404c898112fe4e74061813f2c5207f404ec8770375026622d81b280e35a0c4c080710375024606f8851036e06840e8864b0366509493a8194811b0bcc0a4408b84b61fda03bd3c71c0239ba037c7af046d00de1e68bfe803b007402f8024801700ec01b8e7f001602a200ec40d0812103c00e805f00ee20244038049019601bc056811280ef017c00e840d0812103c04580cb00de1874002800d015a183c023406f80a2487c9078113049a174c2e685d500de24ac07a81c300ee06a2045c05f003a1034207808b031e40d4008808d1016001402c82cf07ba483c6e58603039a03f2046c05f04ca0e8c0c7805f039a02a200ec01d02f2022e02f810507b2016200ec17901ce017c0bd816d0812103c01d8051007e01940208099000a040c90f837500ba1d9400e407d8f0612940bf4073845208dc0eb83df0f6200fc094820f001a0604bc482cd0446080411e90e7045e260409088a302fa17e40ec406584de0a0c1f081d48093069401ec3e103650096003815480430024063400d815a03c2003c00700a200043b1805d014600140108009018e183c1288406800f01241d5800d007e014400381130baa02b42e9828903261e9c1f9811100be414c03e80bd2ef6031c0b381eb028a084c00d825b0ea1001e02483ab001a00fc028800101961abc36486bf0d96017402a81130baa02b43dc859f0512024433480dd03260bdc03981a9019e0c740938f99007a00b401285451bea01940a0800680cb032c04e801b17f601942af403d807a17d41f9808a80e71ee43ac87570d920454253851d084e07940834049822604e4006803f00a2000406585cd0baa02b42e9828904c248ac207842126664c2c1fc824d20460244046400d80920034089404980e60174024806280e7044c3b1800d815a1754024805103f601f403985eb001e00348b180ab81c648aa03ec5cd007e00040a1807d001e02f203ec0c702ce08c410a820700fa1ebc46a4049807e00040558049019a031c0b382310f9e1ebc08985cd0baa02b42e981430512051410a871707c21cdc12a889d040e0564a14801b04ea126cb41895913060814b5984bd03c5033602483ab022602f601f8807186a000462b80510b6617340a18797005e149c4b988f70ad61552024c0ab075600040398df500aa115c2f58ecb000a0e541cb80bd022617540ab811d2d26012416880cd0f860f0c8b140cd80aa37d403987f3007e01443c987a50fce002c4ba82b3054a312414a8be2817b00fc00080cb000e3d5c058c4270cd902ae028876300ba02ac0398005014502ae3b1805d0d7e1abc1d5803f000237f40a1814b100e04dc0b3823103c63e7c492944b12460bd44af894d040e006c2298f0a8117022c08640a38b56487c21192c8801301cc034807301be002403a40838f6e230a039cdf5040e0154811803f03e204dc3168167024647c200dc21d0036201c620401b803608740398c3d001e015401f87fb2a7e30dc316831f187501ce405821c8037017c39e87f9187a082400d406ba046037c007902300d2314c93a8c6b0f6619cc77f8c3d17ce1ffc1ea806b0d5e257c4998043273a5e6c610943f114a2ffa035c06918a61d943e08c4b0f4a149c5ff885d0086308200dd0230035012602a880b006a020c01f807300d232f4661804910a238147048cb500d63294317819a8107201c4058035001e020c0398069197a330c657804910a21e5cbd58cb481075e8c0008cc11966331c017897311ee044c2d985bb08861dea039c80b01a5019e32185c1003500d601a8055179500d60338bcd100e2f5c01a800f0c061e5c16887e712da512cb718ecb179101b62f5804280cf019c403979117ad00d601a80491bea019e4058bd2809303a401ac80b19925e8c5e740338596244a007c035001e0eec1de83ab00661fcc021804902261734006800b1905012600780330146010a019c035001e0eec1de83ab0fca202c40387df0092019c019800b00aa35a2033c18704420034afe8e4102da3af412480fd05a659645028443122e07a447b96a313b50126646800d19b900d600783ab015d003e02a806d00ce012400780ab0f4a0ec43f28105100e005400081130076377c6f880350acd) (ReplayFast.packedGroup 6 0x24409487af0036058400382cd085a0a740b1816f02be054c318973d1306023caf0812e81230244000401b8036032c094401b867a1fcc003801b016a0034bc4401b800e0b340b1852b0fe605cc00d83ce8197202400040bdaf12001a02cc2ad010900b602c84e2805300b401440b78cd206d408940a58f4a01ea04dd2b30c7e001a042c09b000d018e02f806900da00f402d891a80a7064c57f4043816e06a2012c0b92c9e05a42e58025010a00f2012c5cb0b9e020a00dc0b500a100664048009147e026440583d5000e068c38582c700860faca1f87a705c60dd40ed8a8f0072097c357825500325a740688271017a144c0524019804a006401d801b00a60914be98f892cc6101c21085db2399014e02686690176070407b40438012001c02185ff147e026454783f503ee0f0c0bc801b00c6296c1bd80528087002440581a3058e2a3c1fa8019078634f490740258032028a004c2ad000f002440580068013002401240038086000a063c3150005002e005800280e701cc001400d801a000a003c007000500ce0198002802b005400140c3841e000a028c051000502f63a3811a816b1d1c09d40758e8e01d2056c13d0005027e0568002813b07d400140538e8e014a01fc03f00050006000800281375e8c0014085810a000a04cc74701f902463a380b4811b16440014089954a000a041c289000501fe3e3800280f70ce400140798496000a038d5d7000501b6ab2800280d7240c0014069897a000a033c0cb0005017e35f800280b71c7400140598e36000a024c6cb000501161658002807b1d8c0014037806e0c5401e800f100e000401f8d1f1a120b34002820f1a525e2467482271a1d010e1bf81132c5e0ea40b2808c807b00f40a8903107de076c1f581ef0f620f5401b80f903ba060c0288001046a156c114403d807a083c01b403d806e00f418a81da807b08cc1dc803d045200dc028803f02de0b3411a852b0c62427c40d8985008622a4056978880871ebc022808a807b000401bc04300b100d631080da803f18d4048401badea09ca008c00f01dd000e00d801f01fa00442e680790036000c08d401b8022000c00f8851006a391a008c00300363b2c0aa4003806e055401e8037003e312c0018c650f2a19c40338c530a56010c61087cd0b9a0124458804b182250fc008404b85be020a024c037000600f4632870d0ce2010c6108a3b17cd00de00f803d00aa003c07e80370086192c70292751bca36a432e8e80806f007c689401197fe57bc5f34003806e0124008801f0006312a024c155006f00442d38011003e00f440380e91d1100460088c5d003e0a9401ac5cd0319007e01e8807007a003c00f8037006a01161ea801c806f19243348005007900d601a801f006e00f4007804b003e00d401e800f008a00f401d8e65009231ec515404b9cca00f4b4e81471c8238343038713005e1ddc4b696d71a6500de166803d0022180c01b804b00b6383404480451d41016e403803c8097027c01e4037807a027c0bc803d002200dc40382cf007a003c29486030f2e1f34b1d8cdd0032400c96c90fd008a0f0c4b68ea12abe362201bc03d0a8e57f4403811e806b007c01e80431c0a2144325927501d200d43018d251d5637dc6db8e53284a01a4746403581d206342d9864b24ea2144702803d008a00d401b80891bee376c02d8566806f36846e1805b1b6d00d601e800f1b6237b468d865d1d31007e0258155003e31740218c21007a003c765801b17ce2054632401f8086308402f83d5007a003c3cb860f043e007c154863d053e00b40b6801b24ea314c4a38c6b08e6149c01a87b308b225949a282dd006d012e01e804b008606fa025c03d0c0631743038c312a9a314c3e68c2100962ffc40382dd18e2017cb42953f07aa05b43a09495097e31aa025c03d0c0631743038c312a9a1f643d2815500be087ca9f90950c7a07e41f9874100d60dd43d385d3021e1b32024c9932c72399201ec0df008a00f4024807b032d0126025804903a218c4036404b8092012c036cecb0349012e03f819700da0684024803d02da01c40e381d107b60e4c4c382d905ba4a7c0fe813f079a0dd4a1b89f52622026c0f4804b025606ec6a294df02e101fe01e807b82f6037a036c0df02f200f2024c03d02da07440db806d034a1ebc31a807b032e14ac024847a80f701ec0c2803c80db01ec038806d038d01ee0db803d02da07440d080df00f6065c31784a12ad6245c48e881b28ee261404881a500fe07f4af781b280ff01c40e383f103a211742cb807e81231ebc39a83db0fed01ee0bd803d80e2071c01e81a500be0fc406f403d8122074401e8631032e034406f403d81221944048803d03a21ebc03881c7032e14ac04c80df0c920fac0d981a12e7a25fca1a939d00f602742f085ff0cd1027624f85dd02e2566c31082cf04ae4bf203dc1d1071e55ac94f83ab093e01ec09f4099812200f406f8649086502460d981b70132068439a81d10c6a1ebc01e87f712fe4e74af781fd012202740f380df079a03ccb4a93a7032e05c488b812a813b01c40e3873503a218d43d787f712fe4e74af781fd05c6037c16783751f12101a04cc73503a218d43d7803d0fee260404880df0f9e01c40e383eb05d658bc1358269059e095c7f9948505260d8c1b581fd025615ec7f385270f3e))) (q (ReplayFast.packedGroup 6 0x1bc12780350301000e0048051000e0b34001800905ee044c2e6800a8007001c166801900221a9c00140118022001c1668013100e00240008200802700244038011000e004c00d84a1000200fc1088229000a009c09640138012004a00dc0090002088a008c009000e0b3400c802905ee1ebc00d83ab289e08ac02d806b003a14ac4038065276e004200ec00f0042080a00dc007059a00ac016801b0012001c16682f7007e044c2e680050b66027c15297890f3e149c00e815d12e625b447b897b0aaa5a0c1cc401d859a007426b8202805b002401587af0b06001c014852b0c6200fc08985cd000a027c016909f2f121f0c40d8793130a4f1c032808a8057160c00382cd0005006e01b803a8033002401480010226173400d809f003200340c2808d0bf50066004802b0002044c2e6802d0baa027c00c805105ee064c041808500824b9491a841d262900ae00480290226175400c802b00fe020c056402b8012044c04f82f70b9a0004015802d00a208ac055402985ee0154089800901360124033803f00a2000402e809f009a00343dc84a5014601140294027af16009a012c0090047001c009c8a90c92004a010c1cf075a05da00dc27d005a163200bc009007d00560198025002a005c04c82cd0041005e00d8015002e01cc03e806306de173400487a3003601f40448071141a01da00ac0550012021c040879b003600cc01283cd0f4a016c01480690a52008c0f381e1002a4f9a011c009003601f403982df0fa6023c03b80850bea008c038820d2cbe105495240298012006c01980250102023c03980970f4a021c03e803900520b9c03b80850bea008c038820d25624aac30a93a280530024043803300721e6c00d807d05be1f4c1e680970f4a19c424980750f6e149c462804b023251cc9f4802906fa01e4011809c806700cc043806d0ce2006c03e805700ea0154040879b0a4e5afc03983c3015e00340394033810e018c00d807d05b601b41b781cb00ed006e00d80550101006e00382cd0012006c00080748037160c0238033014e0024034803f003600140628086808f151c023406f8f6201ba054c5d704b214a4090409780120142047c23f012e01ca018c08f0061029e04780a68037023c00d4065811e0192005c08f0015027604780b28077023c01d4047811e011a04cc08f0151005e0478016812f023c07d4041811e010204ac08f2c95024e04797988123023ca664087811e08ea042c08f07e9020604781f280fb023c0f64077811e076a03ac08f03ad01ce04781d480e3023c0e9406d811e068a034c08f0331018e047818a80c3023c74b405f811e396a02cc08f1bd1013e0478e4a8087023c737403d811e345a01cc4390886582c002403780c2001a01ac05f0f4d00ce004809f017900c6152964b00ed00b6004809f00121efc01e809b0012023c01980670f7a1efc0468035005a00140b5800d0032020c00980510126197c01b82b706ea01041fa8030806f06a40d880b70372064c9f88041006100d63df824d01ea1ef414c4033801200fca98402b83f60032011c5f500d1004e04f8668801b001c001c009018e00240618179007e003412383eb211a09b4175826b0dde01b435b8fe70226027c0218002801b00240bc87db001a004c5d08113007e5b840118441008600f2009c009001a014406181790fb600cc33687450b9a00ac03e964f0026042c058809c805706a407a80a2802719a42e6803f000a1f6c03e964f0d3e00ac0cf968d002500ce004800d2f1200fc0618179004a00cca7080d50352008c0438112806705e40e181c5022618b41ea802500660eac004800d2f1200fc0028051018600dc12085cd00c6002c39b8931130625fc40b815d04a601cc13180e5113a0954b36819c80670024006803f018605e406481ab017e008c04b83a7010e0202012c009078e00cc042800d0186001c0bc94750356009404040338012044c13483c700660064027800105d60a7405c804d2c8e01c41b340198ba6044a004c007101602642a3805910120b3405488091016006404883cd00125a540ba8034803b0b340ce401980ea016404c85471016202416680190072024405440198132016416688091016151c054880b10120e04004805903460ebc16385d3003200745478095259e1efc148832125d202ec3a6898e816b20e40ff40a7847a06bc0eb862f0075026602a82ad0131018603080e68123580404840938c92001a048c0192df1015e77a800680371e943d180a88013002400d872d03b5006e0048005000e0b340cc801b02da07540ed825d0e1209bc02b8a3f114207ca02bc16d03aa097424f87090316005c16e80572b61006e004800703b60754002826f0036015e338823a80370b1412e82cd0332127c3e987092722015c44a888d116223e448c88df057257bc060818b147e07cc2cc862d039200641e680930475001600d8005034e023e02c8006800b001c047800f0036202c02882cd000238cc00297890252385cbc1881b12ee23c2047c80b010901861f080368037201c00380a7012204a416681630c62023c03087af003605840b7845b130225fca3c939d2bde057c1e6943710121e9429580b500f6086a053c153059a058c0b7808f00c20ebc04881290c621ebc00d816108b625640538981040a51e405ac2e306ea0d9c383943e811f) (q (ReplayFast.packedGroup 3 0x201c01d800b0086044c048800d013e01640039789012a013c018909f0ed2028401e400b8006201c00b8005012e0024007802f12e623dc3cb80930076044c2d9809f0aaa110c03097ab000e5e2402f40038016000c152400b8012044c04f800d002a005c00280970152002c08b812107b61ebc9db80bd0211000e0018009002a05dc10087a50f5e096401280a7033a044c2d9800d0406007c4c0947900f602d2005c009012e02a401180a70b32245c40d9479130a003400180150016082c1128211079e1ebcb41823907aa22da005c003001200541ed830b0016088c10b81df0f5e0292005c003001200541ed90e7003e) (ReplayFast.packedGroup 0 0x2a809b001200040048017000a025c0018713001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37711 : (runProg 6 (evenMask 217) (s37711,get4 s37711 0) p37711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h104 h112 h114 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u96 := (R u32 Z1606 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37711 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3261 u128 128),Z6474,(R u1 Z6 1)⟩,⟨(R Z915 u114 114),Z4176,(R Z7421 u80 80),(R Z915 u114 114)⟩,⟨(R u32 Z1609 32),(R Z4950 u15 15),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2353,(R Z5575 u114 114),Z2353,Z2353⟩⟩,⟨⟨(R u68 Z172 68),Z3527,(R Z6666 u104 104),(R u68 Z172 68)⟩,⟨Z1098,Z4337,Z7536,Z1098⟩,⟨(R u4 Z1833 4),Z5077,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,Z5779,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z396 1),Z3718,(R Z6902 u80 80),(R u1 Z396 1)⟩,⟨Z1299,Z4524,Z7685,Z1299⟩,⟨Z2020,(R Z5234 u87 87),Z2020,Z2020⟩,⟨(R u117 Z2752 117),Z6060,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3883,Z7126,(R u78 Z633 78)⟩,⟨Z1447,(R Z4677 u114 114),(R Z7838 u104 104),Z1447⟩,⟨Z2188,(R Z5407 u114 114),Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z6278,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,Z6518,(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R Z4214 u87 87),(R Z7441 u80 80),(R Z966 u87 87)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z4975 u15 15),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5671,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3574,Z6752,(R u65 Z219 65)⟩,⟨Z1124,Z4385,Z7584,Z1124⟩,⟨(R u53 Z1885 53),(R Z5109 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,Z5813,Z2635,Z2635⟩⟩,⟨⟨(R Z462 u14 14),Z3756,(R Z6965 u104 104),(R Z462 u14 14)⟩,⟨Z1325,Z4556,Z7710,Z1325⟩,⟨(R Z2055 u48 48),(R (R Z5286 u87 87) u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2788 117),Z6106,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4052 u15 15),(R (R Z7196 u80 80) u104 104),(R u78 Z696 78)⟩,⟨Z1495,Z4705,Z1495,Z1495⟩,⟨Z2222,Z5460,Z2222,Z2222⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6322 u80 80),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3412,Z6558,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4246 u87 87),(R (R Z7468 u80 80) u104 104),(R u68 Z1002 68)⟩,⟨Z1726,(R Z5011 u15 15),Z1726,Z1726⟩,⟨(R u112 Z2432 112),Z5704,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z281,Z3621,(R Z6800 u104 104),Z281⟩,⟨(R u32 Z1184 32),Z4472,Z7634,(R u32 Z1184 32)⟩,⟨Z1933,Z5156,Z1933,Z1933⟩,⟨Z2698,Z5864,Z2698,Z2698⟩⟩,⟨⟨Z535,Z3800,Z7005,Z535⟩,⟨Z1347,Z4588,Z7746,Z1347⟩,⟨(R u121 Z2126 121),Z5332,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6150,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z751,(R Z4105 u15 15),Z7253,Z751⟩,⟨Z1531,(R Z4905 u15 15),Z1531,Z1531⟩,⟨(R u112 Z2269 112),(R Z5498 u114 114),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z6366,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3473,Z6612,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),Z4297,Z7503,(R u53 Z1041 53)⟩,⟨Z1790,(R Z5035 u15 15),Z1790,Z1790⟩,⟨(R u112 Z2481 112),Z5746,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3679,(R Z6842 u104 104),(R u4 Z340 4)⟩,⟨Z1256,Z4498,Z7653,Z1256⟩,⟨(R Z1973 u104 104),(R Z5194 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2732 53),Z5996,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3840,(R Z7080 u80 80),(R u68 Z574 68)⟩,⟨Z1384,(R Z4625 u114 114),Z7779,Z1384⟩,⟨Z2164,Z5372,Z2164,Z2164⟩,⟨(R (R Z2909 u104 104) u128 128),Z6206,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4145,Z7370,(R u65 Z849 65)⟩,⟨(R u32 Z1562 32),(R (R Z4926 u15 15) u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2316,Z5543,Z2316,Z2316⟩,⟨(R u64 Z3172 64),(R Z6426 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u32 Z3273 32) 64),Z6482,(R u1 Z13 1)⟩,⟨Z926,Z4184,(R Z7426 u80 80),Z926⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z4956 u15 15),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u112 Z2375 112),Z5580,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3534,(R Z6716 u80 80),(R u1 Z176 1)⟩,⟨Z1102,Z4352,Z7559,Z1102⟩,⟨(R u4 Z1838 4),Z5084,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z5785,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3726,(R Z6932 u80 80),(R u65 Z421 65)⟩,⟨Z1308,Z4533,(R Z7691 u104 104),Z1308⟩,⟨(R Z2025 u104 104),(R Z5257 u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2756 53),Z6069,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z638,Z3889,Z7132,Z638⟩,⟨Z1468,(R Z4686 u114 114),Z1468,Z1468⟩,⟨Z2195,Z5414,Z2195,Z2195⟩,⟨(R u121 Z2941 121),(R Z6300 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z6526,(R u65 Z31 65)⟩,⟨Z970,(R Z4221 u87 87),(R (R Z7447 u80 80) u104 104),Z970⟩,⟨Z1680,(R Z4992 u15 15),Z1680,Z1680⟩,⟨(R u78 Z2393 78),Z5679,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3583,(R Z6779 u80 80),(R Z249 u14 14)⟩,⟨Z1128,(R Z4400 u114 114),Z7593,Z1128⟩,⟨(R u117 Z1905 117),Z5114,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u123 123),(R Z5827 u114 114),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z473 78),Z3778,Z6974,(R u78 Z473 78)⟩,⟨Z1329,Z4569,(R Z7721 u104 104),Z1329⟩,⟨(R u57 Z2089 57),(R Z5291 u87 87),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2807 53),Z6118,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4064 u15 15),Z7220,(R (R u78 Z700 78) u80 80)⟩,⟨Z1499,Z4714,Z1499,Z1499⟩,⟨Z2233,Z5469,Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R Z6330 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3418,Z6576,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4254,(R (R Z7477 u80 80) u104 104),(R u68 Z1010 68)⟩,⟨Z1760,(R Z5016 u15 15),Z1760,Z1760⟩,⟨(R u112 Z2436 112),Z5715,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z304,Z3633,Z6821,Z304⟩,⟨Z1221,Z4477,Z7639,Z1221⟩,⟨Z1939,Z5168,Z1939,Z1939⟩,⟨(R u124 Z2709 124),Z5927,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z543,Z3806,Z7013,Z543⟩,⟨Z1358,(R Z4600 u114 114),Z7752,Z1358⟩,⟨Z2140,Z5338,Z2140,Z2140⟩,⟨Z2865,Z6163,Z2865,Z2865⟩⟩,⟨⟨(R Z755 u80 80),(R Z4114 u15 15),(R Z7281 u104 104),(R Z755 u80 80)⟩,⟨Z1535,(R Z4910 u15 15),Z1535,Z1535⟩,⟨(R u124 Z2278 124),Z5504,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6386,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3483,(R Z6630 u104 104),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),Z4305,Z7508,(R u117 Z1058 117)⟩,⟨Z1808,(R (R Z5046 u15 15) u114 114),Z1808,Z1808⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z5753,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3689,(R Z6850 u104 104),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z4508,Z7658,(R u121 Z1271 121)⟩,⟨Z1977,(R Z5207 u87 87),Z1977,Z1977⟩,⟨(R u117 Z2738 117),(R Z6006 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3866,Z7088,(R u68 Z587 68)⟩,⟨(R Z1392 u123 123),Z4632,Z7791,(R Z1392 u123 123)⟩,⟨Z2173,Z5381,Z2173,Z2173⟩,⟨(R u57 Z2916 57),Z6214,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z864,Z4150,(R Z7398 u80 80),Z864⟩,⟨Z1571,(R (R Z4935 u15 15) u87 87),Z1571,Z1571⟩,⟨Z2321,Z5550,Z2321,Z2321⟩,⟨(R Z3205 u128 128),Z6450,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z6498,(R u1 Z18 1)⟩,⟨Z940,Z4188,(R Z7431 u80 80),Z940⟩,⟨(R u32 Z1617 32),(R Z4962 u15 15),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2380,Z5653,Z2380,Z2380⟩⟩,⟨⟨(R u1 Z186 1),Z3540,(R Z6725 u104 104),(R u1 Z186 1)⟩,⟨Z1107,Z4362,Z7569,Z1107⟩,⟨(R u68 Z1859 68),Z5090,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z5795,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3732,(R Z6938 u80 80),(R u65 Z428 65)⟩,⟨Z1312,Z4540,Z7697,Z1312⟩,⟨Z2029,(R Z5269 u87 87),Z2029,Z2029⟩,⟨(R u53 Z2760 53),(R Z6078 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z651,Z3910,Z7142,Z651⟩,⟨Z1472,(R Z4692 u114 114),Z1472,Z1472⟩,⟨Z2207,Z5427,Z2207,Z2207⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6308 u80 80),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6539,Z35⟩,⟨(R u4 Z980 4),(R (R Z4232 u87 87) u114 114),(R Z7453 u80 80),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),(R Z4998 u15 15),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z5685,Z2413,Z2413⟩⟩,⟨⟨(R Z254 u14 14),Z3594,(R Z6785 u80 80),(R Z254 u14 14)⟩,⟨Z1141,Z4408,Z7601,Z1141⟩,⟨(R u117 Z1913 117),Z5136,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,Z5833,Z2667,Z2667⟩⟩,⟨⟨Z490,Z3784,Z6984,Z490⟩,⟨Z1335,Z4574,Z7736,Z1335⟩,⟨(R u57 Z2102 57),(R Z5308 u87 87),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2818 53),Z6134,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4080 u15 15),(R Z7232 u104 104),(R (R u78 Z704 78) u80 80)⟩,⟨(R u32 Z1504 32),Z4718,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2240 u123 123),Z5477,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3012 57),(R Z6338 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3425,Z6584,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4280,Z7490,(R u68 Z1016 68)⟩,⟨(R Z1764 u114 114),(R Z5021 u15 15),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2441,(R Z5726 u114 114),Z2441,Z2441⟩⟩,⟨⟨(R Z328 u87 87),Z3645,Z6826,(R Z328 u87 87)⟩,⟨(R Z1231 u87 87),Z4482,Z7644,(R Z1231 u87 87)⟩,⟨Z1947,(R Z5179 u114 114),Z1947,Z1947⟩,⟨(R u53 Z2723 53),(R Z5970 u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3826,Z7048,(R u4 Z551 4)⟩,⟨Z1368,Z4608,Z7759,Z1368⟩,⟨Z2151,Z5355,Z2151,Z2151⟩,⟨Z2878,Z6186,Z2878,Z2878⟩⟩,⟨⟨Z811,(R Z4120 u15 15),(R Z7305 u80 80),Z811⟩,⟨(R u78 Z1546 78),(R (R Z4915 u15 15) u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2282 124),Z5524,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6406,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3493,Z6640,(R u68 Z164 68)⟩,⟨Z1076,Z4309,(R Z7516 u104 104),Z1076⟩,⟨Z1816,(R Z5053 u15 15),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5762 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3694,(R Z6857 u104 104),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z4512,Z7665,(R u121 Z1279 121)⟩,⟨Z1985,(R Z5221 u87 87),Z1985,Z1985⟩,⟨(R u117 Z2742 117),Z6022,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z619,Z3875,Z7107,Z619⟩,⟨(R u32 Z1406 32),Z4642,Z7801,(R u32 Z1406 32)⟩,⟨Z2178,Z5388,Z2178,Z2178⟩,⟨(R u57 Z2920 57),(R Z6236 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z882,Z4158,(R Z7403 u80 80),Z882⟩,⟨Z1598,(R Z4940 u15 15),Z1598,Z1598⟩,⟨Z2334,Z5558,Z2334,Z2334⟩,⟨Z3209,Z6456,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6506,(R u65 Z23 65)⟩,⟨Z947,(R Z4200 u87 87),(R Z7436 u80 80),Z947⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z4968 u15 15),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u112 Z2385 112),Z5663,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3566,Z6740,(R u65 Z212 65)⟩,⟨Z1116,Z4374,Z7576,Z1116⟩,⟨Z1871,Z5098,Z1871,Z1871⟩,⟨Z2621,Z5807,Z2621,Z2621⟩⟩,⟨⟨Z440,Z3738,Z6951,Z440⟩,⟨Z1316,Z4550,Z7703,Z1316⟩,⟨Z2042,(R Z5277 u87 87),Z2042,Z2042⟩,⟨(R u117 Z2781 117),Z6090,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3966,(R Z7161 u104 104),(R u78 Z686 78)⟩,⟨Z1476,Z4701,Z1476,Z1476⟩,⟨Z2216,Z5446,Z2216,Z2216⟩,⟨(R u57 Z2953 57),(R Z6316 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3384,(R Z6548 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4237 u87 87),(R Z7461 u80 80),(R u4 Z987 4)⟩,⟨Z1712,(R Z5003 u15 15),Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z5697 u114 114),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3614,Z6793,(R u78 Z268 78)⟩,⟨Z1153,Z4418,(R Z7619 u104 104),Z1153⟩,⟨Z1924,Z5147,Z1924,Z1924⟩,⟨Z2678,(R Z5856 u114 114),Z2678,Z2678⟩⟩,⟨⟨Z517,Z3792,(R Z6995 u104 104),Z517⟩,⟨Z1339,Z4584,(R Z7742 u104 104),Z1339⟩,⟨(R u121 Z2119 121),Z5325,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2822 53),Z6142,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z747,(R (R Z4097 u15 15) u114 114),Z7244,Z747⟩,⟨(R u32 Z1511 32),Z4730,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2265 u48 48) u60 60),Z5486,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u124 Z3092 124),Z6354,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3469,Z6602,(R u4 Z151 4)⟩,⟨(R u53 Z1032 53),(R Z4290 u114 114),(R Z7495 u104 104),(R u53 Z1032 53)⟩,⟨Z1782,(R (R Z5030 u15 15) u114 114),Z1782,Z1782⟩,⟨Z2445,(R Z5741 u114 114),Z2445,Z2445⟩⟩,⟨⟨(R Z333 u87 87),Z3672,Z6835,(R Z333 u87 87)⟩,⟨Z1235,Z4493,Z7648,Z1235⟩,⟨Z1968,Z5186,Z1968,Z1968⟩,⟨(R u53 Z2727 53),Z5978,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3833,(R Z7072 u80 80),(R u4 Z560 4)⟩,⟨Z1373,Z4616,Z7772,Z1373⟩,⟨Z2159,Z5362,Z2159,Z2159⟩,⟨Z2898,Z6198,Z2898,Z2898⟩⟩,⟨⟨Z833,Z4130,(R Z7337 u104 104),Z833⟩,⟨(R u32 Z1555 32),(R (R Z4921 u15 15) u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2296,Z5531,Z2296,Z2296⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6416,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3501,(R Z6656 u104 104),(R u68 Z168 68)⟩,⟨Z1090,Z4322,Z7523,Z1090⟩,⟨(R u4 Z1825 4),(R Z5071 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5767,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z387,Z3712,Z6876,Z387⟩,⟨Z1291,Z4517,(R Z7675 u104 104),Z1291⟩,⟨Z1998,(R Z5227 u87 87),Z1998,Z1998⟩,⟨(R u117 Z2747 117),(R Z6044 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3879,(R Z7112 u104 104),(R u78 Z628 78)⟩,⟨(R u124 Z1430 124),Z4648,Z7810,(R u124 Z1430 124)⟩,⟨Z2184,Z5395,Z2184,Z2184⟩,⟨(R u57 Z2928 57),Z6254,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z895,Z4170,(R Z7411 u80 80),Z895⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z4944 u15 15),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2345,Z5564,Z2345,Z2345⟩,⟨Z3257,Z6463,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3263 u123 123),Z6477,(R u1 Z7 1)⟩,⟨(R Z916 u114 114),Z4181,(R Z7423 u80 80),(R Z916 u114 114)⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z4951 u15 15),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2354,(R Z5576 u114 114),Z2354,Z2354⟩⟩,⟨⟨(R u68 Z173 68),Z3530,Z6680,(R u68 Z173 68)⟩,⟨Z1099,Z4340,Z7544,Z1099⟩,⟨(R u4 Z1834 4),Z5078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,Z5781,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z398 1),Z3719,Z6904,(R u1 Z398 1)⟩,⟨Z1300,(R Z4529 u114 114),Z7688,Z1300⟩,⟨Z2021,(R Z5248 u87 87),Z2021,Z2021⟩,⟨Z2753,Z6062,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z634 78),Z3884,Z7128,(R u78 Z634 78)⟩,⟨Z1450,(R Z4678 u114 114),(R Z7840 u104 104),Z1450⟩,⟨Z2189,Z5410,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z6286,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z6520,(R u65 Z28 65)⟩,⟨Z967,(R Z4216 u87 87),(R Z7442 u80 80),Z967⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z4977 u15 15),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5672,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨Z225,Z3575,Z6756,Z225⟩,⟨Z1125,Z4389,Z7586,Z1125⟩,⟨(R u53 Z1891 53),Z5110,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2637,Z5816,Z2637,Z2637⟩⟩,⟨⟨Z464,Z3763,Z6967,Z464⟩,⟨Z1326,Z4557,Z7716,Z1326⟩,⟨(R Z2056 u48 48),(R Z5287 u87 87),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2789 117),(R Z6110 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4054 u15 15) u87 87),(R Z7197 u80 80),(R u78 Z697 78)⟩,⟨Z1496,Z4706,Z1496,Z1496⟩,⟨Z2224,Z5462,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6324 u80 80),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3413,Z6562,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4248 u87 87),(R Z7472 u80 80),(R u68 Z1004 68)⟩,⟨Z1729,(R Z5012 u15 15),Z1729,Z1729⟩,⟨(R u112 Z2433 112),Z5707,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z297,Z3625,Z6804,Z297⟩,⟨Z1186,Z4473,Z7635,Z1186⟩,⟨Z1935,Z5161,Z1935,Z1935⟩,⟨Z2699,Z5865,Z2699,Z2699⟩⟩,⟨⟨Z538,Z3801,Z7006,Z538⟩,⟨Z1348,Z4589,(R Z7748 u104 104),Z1348⟩,⟨(R u121 Z2128 121),(R Z5334 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2844 117),Z6154,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4106 u15 15),Z7261,(R Z752 u80 80)⟩,⟨(R u78 Z1532 78),(R Z4906 u15 15),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u124 Z2271 124),Z5499,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z6368,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3475,Z6614,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),Z4298,Z7504,(R u53 Z1043 53)⟩,⟨Z1797,(R (R Z5042 u15 15) u114 114),Z1797,Z1797⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z5748,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3682,Z6845,(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),Z4500,(R Z7654 u104 104),(R u121 Z1265 121)⟩,⟨(R Z1974 u104 104),(R Z5200 u87 87),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2735 53),Z5998,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3841,Z7082,(R u68 Z580 68)⟩,⟨(R Z1389 u123 123),(R Z4626 u114 114),(R Z7783 u104 104),(R Z1389 u123 123)⟩,⟨Z2166,(R Z5376 u114 114),Z2166,Z2166⟩,⟨(R (R Z2910 u104 104) u128 128),Z6208,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4146,Z7374,(R u65 Z851 65)⟩,⟨Z1564,(R (R Z4927 u15 15) u87 87),Z1564,Z1564⟩,⟨Z2318,Z5546,Z2318,Z2318⟩,⟨(R u64 Z3173 64),(R Z6428 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u32 Z3279 32) 64),Z6486,(R u1 Z14 1)⟩,⟨Z930,Z4185,(R Z7427 u80 80),Z930⟩,⟨(R u32 Z1614 32),(R Z4958 u15 15),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2376 112),Z5582,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3536,Z6717,(R u1 Z180 1)⟩,⟨Z1103,Z4354,Z7562,Z1103⟩,⟨(R u68 Z1848 68),Z5086,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z5788,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3727,(R Z6934 u80 80),(R u65 Z422 65)⟩,⟨Z1309,Z4536,Z7693,Z1309⟩,⟨(R Z2026 u104 104),(R Z5264 u87 87),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2757 53),Z6070,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z639,Z3890,Z7133,Z639⟩,⟨Z1469,(R Z4688 u114 114),Z1469,Z1469⟩,⟨Z2196,Z5417,Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R Z6302 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z6534,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4222 u87 87),(R Z7449 u80 80),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R Z4993 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2394 78),(R Z5681 u114 114),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z250 u14 14),Z3589,(R Z6781 u80 80),(R Z250 u14 14)⟩,⟨Z1134,Z4402,Z7597,Z1134⟩,⟨(R u117 Z1907 117),Z5128,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2661 u123 123),Z5828,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z476,Z3780,(R Z6976 u104 104),Z476⟩,⟨Z1330,Z4570,Z7728,Z1330⟩,⟨(R u57 Z2095 57),(R (R Z5301 u87 87) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2809 53),Z6122,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4068 u15 15),Z7223,(R (R u78 Z701 78) u80 80)⟩,⟨Z1500,Z4715,Z1500,Z1500⟩,⟨(R Z2236 u123 123),Z5471,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2982 121),(R Z6332 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3420,(R Z6578 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4257,(R Z7484 u80 80),(R u68 Z1012 68)⟩,⟨(R Z1761 u114 114),(R Z5017 u15 15),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2437 112),Z5716,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z306 u15 15),Z3641,Z6822,(R Z306 u15 15)⟩,⟨Z1224,Z4478,Z7640,Z1224⟩,⟨Z1942,Z5170,Z1942,Z1942⟩,⟨(R u124 Z2710 124),Z5956,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z544,Z3808,(R Z7023 u104 104),Z544⟩,⟨Z1359,Z4604,(R Z7755 u104 104),Z1359⟩,⟨Z2145,Z5339,Z2145,Z2145⟩,⟨(R u64 Z2873 64),(R Z6174 u80 80),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4116 u15 15),Z7288,(R Z756 u80 80)⟩,⟨(R u78 Z1536 78),(R Z4911 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2279 112),Z5505,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z6390,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3488,(R Z6632 u104 104),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z4306,Z7510,(R u117 Z1067 117)⟩,⟨Z1813,(R Z5047 u15 15),Z1813,Z1813⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z5757,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3690,Z6852,(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),Z4509,Z7660,(R u121 Z1274 121)⟩,⟨Z1981,(R Z5208 u87 87),Z1981,Z1981⟩,⟨(R u117 Z2739 117),(R Z6008 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3868,(R Z7089 u104 104),(R u68 Z592 68)⟩,⟨(R Z1393 u123 123),Z4633,Z7794,(R Z1393 u123 123)⟩,⟨Z2175,Z5382,Z2175,Z2175⟩,⟨(R u57 Z2917 57),Z6218,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z873,Z4152,(R Z7399 u80 80),Z873⟩,⟨Z1591,(R (R Z4936 u15 15) u87 87),Z1591,Z1591⟩,⟨Z2323,Z5551,Z2323,Z2323⟩,⟨(R Z3206 u128 128),Z6452,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6500,(R u65 Z20 65)⟩,⟨Z941,(R Z4190 u87 87),(R Z7432 u80 80),Z941⟩,⟨(R u32 Z1618 32),(R Z4964 u15 15),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u78 Z2381 78),Z5655,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u65 Z202 65),Z3543,Z6728,(R u65 Z202 65)⟩,⟨Z1113,Z4364,Z7570,Z1113⟩,⟨(R u68 Z1860 68),Z5093,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,(R Z5803 u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z430 65),Z3733,(R (R Z6940 u80 80) u104 104),(R u65 Z430 65)⟩,⟨Z1313,Z4545,(R Z7699 u104 104),Z1313⟩,⟨Z2033,(R Z5273 u87 87),Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R Z6080 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3942,Z7148,(R u78 Z683 78)⟩,⟨Z1473,Z4693,Z1473,Z1473⟩,⟨Z2210,Z5429,Z2210,Z2210⟩,⟨Z2946,(R Z6310 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3376,Z6542,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4233 u87 87),(R (R Z7455 u80 80) u104 104),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5000 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,Z5686,Z2415,Z2415⟩⟩,⟨⟨(R u78 Z256 78),Z3595,(R (R Z6787 u80 80) u104 104),(R u78 Z256 78)⟩,⟨Z1146,Z4414,Z7602,Z1146⟩,⟨(R u117 Z1914 117),Z5137,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2669,Z5834,Z2669,Z2669⟩⟩,⟨⟨Z493,Z3786,(R Z6986 u104 104),Z493⟩,⟨Z1336,Z4576,Z7737,Z1336⟩,⟨(R u121 Z2112 121),(R Z5309 u87 87),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2819 53),Z6136,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z743,(R Z4084 u15 15),Z7234,Z743⟩,⟨Z1505,Z4719,Z1505,Z1505⟩,⟨Z2242,Z5479,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z6340 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3427,Z6585,(R u4 Z146 4)⟩,⟨Z1023,Z4281,Z7491,Z1023⟩,⟨Z1765,(R Z5025 u15 15),Z1765,Z1765⟩,⟨Z2442,Z5728,Z2442,Z2442⟩⟩,⟨⟨Z329,Z3647,Z6827,Z329⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z4489 u114 114),Z7645,(R (R Z1232 u87 87) u96 96)⟩,⟨Z1948,(R Z5181 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2724 53),(R Z5972 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3827,(R Z7068 u80 80),(R u4 Z554 4)⟩,⟨Z1369,Z4613,Z7764,Z1369⟩,⟨Z2154,(R Z5357 u114 114),Z2154,Z2154⟩,⟨(R u64 Z2879 64),Z6190,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4122 u87 87),Z7332,(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R Z4917 u15 15),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5527,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6410,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3495,Z6642,(R u68 Z165 68)⟩,⟨Z1082,Z4310,Z7518,Z1082⟩,⟨Z1817,(R Z5056 u15 15),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5763,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3696,Z6859,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z4513,(R Z7667 u104 104),(R u121 Z1280 121)⟩,⟨Z1986,(R Z5223 u87 87),Z1986,Z1986⟩,⟨(R u117 Z2743 117),Z6032,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3876,Z7108,(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1418 u60 60),Z4644,(R Z7803 u104 104),(R Z1418 u60 60)⟩,⟨Z2180,Z5389,Z2180,Z2180⟩,⟨(R u57 Z2921 57),Z6238,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z885,(R Z4165 u114 114),(R (R Z7405 u80 80) u104 104),Z885⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z4941 u15 15),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2336,(R Z5560 u114 114),Z2336,Z2336⟩,⟨Z3211,Z6457,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z6508,(R u65 Z24 65)⟩,⟨Z952,(R Z4206 u87 87),(R Z7437 u80 80),Z952⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z4969 u15 15),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u112 Z2386 112),Z5667,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3568,(R Z6742 u104 104),(R u65 Z213 65)⟩,⟨Z1117,Z4378,Z7578,Z1117⟩,⟨(R u53 Z1874 53),Z5100,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2622,Z5809,Z2622,Z2622⟩⟩,⟨⟨Z450,Z3739,(R Z6953 u104 104),Z450⟩,⟨Z1317,Z4552,Z7705,Z1317⟩,⟨Z2046,(R Z5281 u87 87),Z2046,Z2046⟩,⟨(R u117 Z2782 117),Z6092,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3967,Z7180,(R u78 Z687 78)⟩,⟨Z1479,Z4702,Z1479,Z1479⟩,⟨Z2217,Z5450,Z2217,Z2217⟩,⟨(R u57 Z2954 57),(R Z6318 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3385,Z6550,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4238 u87 87),(R (R Z7462 u80 80) u104 104),(R u4 Z989 4)⟩,⟨Z1718,(R Z5004 u15 15),Z1718,Z1718⟩,⟨(R u112 Z2429 112),Z5700,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3616,Z6796,(R u78 Z269 78)⟩,⟨Z1154,Z4419,(R Z7620 u104 104),Z1154⟩,⟨Z1925,Z5149,Z1925,Z1925⟩,⟨(R Z2691 u60 60),(R Z5858 u114 114),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z518 u15 15),Z3794,Z6998,(R Z518 u15 15)⟩,⟨Z1340,Z4585,Z7743,Z1340⟩,⟨(R u121 Z2121 121),Z5326,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2833 117),Z6144,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z748,(R (R Z4098 u15 15) u114 114),Z7246,Z748⟩,⟨(R u32 Z1513 32),Z4731,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2266 u60 60),Z5487,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3093 124),Z6358,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R Z6606 u104 104),(R u4 Z152 4)⟩,⟨(R u53 Z1033 53),Z4293,Z7499,(R u53 Z1033 53)⟩,⟨Z1787,(R Z5031 u15 15),Z1787,Z1787⟩,⟨Z2446,(R Z5742 u114 114),Z2446,Z2446⟩⟩,⟨⟨Z334,Z3674,Z6837,Z334⟩,⟨(R u57 Z1239 57),Z4494,Z7649,(R u57 Z1239 57)⟩,⟨Z1969,Z5188,Z1969,Z1969⟩,⟨(R u53 Z2728 53),Z5982,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3835,(R Z7074 u80 80),(R u4 Z561 4)⟩,⟨Z1375,Z4617,Z7773,Z1375⟩,⟨Z2160,Z5365,Z2160,Z2160⟩,⟨(R (R Z2906 u104 104) u128 128),Z6200,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4134,Z7339,(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),(R (R Z4922 u15 15) u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2299,Z5538,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6418,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3503,(R Z6657 u104 104),(R u68 Z169 68)⟩,⟨Z1093,Z4328,(R Z7525 u104 104),Z1093⟩,⟨(R u4 Z1827 4),(R Z5072 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5775 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3713,Z6887,(R u1 Z389 1)⟩,⟨Z1293,Z4520,(R Z7676 u104 104),Z1293⟩,⟨Z2001,(R (R Z5229 u87 87) u114 114),Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z6048,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3880,Z7114,(R u78 Z629 78)⟩,⟨(R u124 Z1435 124),(R Z4673 u114 114),Z7813,(R u124 Z1435 124)⟩,⟨Z2185,Z5396,Z2185,Z2185⟩,⟨(R u57 Z2929 57),Z6258,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z911,Z4172,(R Z7414 u80 80),Z911⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z4946 u15 15) u114 114),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2346,Z5565,Z2346,Z2346⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6469 u104 104),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3266 64),Z6478,(R u1 Z8 1)⟩,⟨Z917,Z4182,(R Z7424 u80 80),Z917⟩,⟨(R u32 Z1611 32),(R Z4952 u15 15),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2356,Z5577,Z2356,Z2356⟩⟩,⟨⟨(R u68 Z174 68),Z3531,Z6694,(R u68 Z174 68)⟩,⟨Z1100,(R Z4345 u114 114),(R Z7553 u104 104),Z1100⟩,⟨(R u4 Z1836 4),Z5080,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2579,Z5782,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z415 65),Z3721,Z6910,(R u65 Z415 65)⟩,⟨Z1302,(R Z4530 u114 114),Z7689,Z1302⟩,⟨Z2022,(R Z5250 u87 87),Z2022,Z2022⟩,⟨(R u53 Z2754 53),Z6064,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3885,Z7129,(R u78 Z635 78)⟩,⟨Z1461,(R Z4680 u114 114),Z1461,Z1461⟩,⟨Z2190,Z5411,Z2190,Z2190⟩,⟨(R u121 Z2939 121),(R Z6294 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z6522,(R u65 Z29 65)⟩,⟨(R Z968 u87 87),(R Z4218 u87 87),(R Z7445 u80 80),(R Z968 u87 87)⟩,⟨(R u32 Z1627 32),(R Z4978 u15 15),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2391,Z5676,Z2391,Z2391⟩⟩,⟨⟨Z228,Z3577,(R Z6758 u104 104),Z228⟩,⟨Z1126,Z4390,Z7588,Z1126⟩,⟨(R u117 Z1900 117),Z5111,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,(R Z5824 u114 114),Z2639,Z2639⟩⟩,⟨⟨(R Z466 u14 14),Z3775,Z6972,(R Z466 u14 14)⟩,⟨Z1327,(R Z4565 u114 114),(R Z7719 u104 104),Z1327⟩,⟨Z2083,(R Z5288 u87 87),Z2083,Z2083⟩,⟨(R Z2805 u114 114),(R Z6112 u80 80),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4056 u15 15) u87 87),(R Z7200 u80 80),(R u78 Z698 78)⟩,⟨Z1497,Z4708,Z1497,Z1497⟩,⟨Z2228,Z5463,Z2228,Z2228⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6326 u80 80) u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3415,Z6570,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4250 u87 87),(R (R Z7475 u80 80) u104 104),(R u68 Z1006 68)⟩,⟨Z1734,(R Z5013 u15 15),Z1734,Z1734⟩,⟨(R u112 Z2434 112),Z5709,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3627,(R Z6812 u104 104),(R Z302 u15 15)⟩,⟨(R u32 Z1191 32),Z4474,Z7636,(R u32 Z1191 32)⟩,⟨Z1937,Z5163,Z1937,Z1937⟩,⟨(R u124 Z2700 124),Z5868,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z540,Z3803,Z7009,Z540⟩,⟨Z1349,Z4592,Z7750,Z1349⟩,⟨Z2131,Z5335,Z2131,Z2131⟩,⟨(R u117 Z2846 117),Z6158,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4108 u15 15),Z7262,(R Z753 u80 80)⟩,⟨Z1533,(R Z4907 u15 15),Z1533,Z1533⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5501,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z6370,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3477,Z6618,(R u4 Z158 4)⟩,⟨Z1044,Z4299,Z7505,Z1044⟩,⟨Z1799,(R (R Z5043 u15 15) u114 114),Z1799,Z1799⟩,⟨(R u112 (R (R Z2502 u80 80) u104 104) 112),Z5749,(R u112 (R (R Z2502 u80 80) u104 104) 112),(R u112 (R (R Z2502 u80 80) u104 104) 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3683,Z6846,(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z4505,Z7656,(R u121 Z1268 121)⟩,⟨Z1975,(R (R Z5202 u87 87) u114 114),Z1975,Z1975⟩,⟨(R u53 Z2736 53),Z5999,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3854,Z7083,(R u68 Z581 68)⟩,⟨(R Z1390 u123 123),Z4629,(R Z7784 u104 104),(R Z1390 u123 123)⟩,⟨Z2167,Z5378,Z2167,Z2167⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6210 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4148,(R Z7384 u104 104),(R u65 Z854 65)⟩,⟨Z1566,(R (R Z4929 u15 15) u87 87),Z1566,Z1566⟩,⟨Z2319,Z5547,Z2319,Z2319⟩,⟨(R u64 Z3174 64),Z6430,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6494,(R u1 Z15 1)⟩,⟨Z935,Z4186,(R (R Z7428 u80 80) u104 104),Z935⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z4960 u15 15) u114 114),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u112 Z2377 112),Z5583,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3538,Z6723,(R u1 Z181 1)⟩,⟨Z1104,Z4356,Z7567,Z1104⟩,⟨(R u68 Z1853 68),Z5087,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2583,Z5792,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z424 65),Z3729,(R Z6935 u80 80),(R u65 Z424 65)⟩,⟨Z1310,Z4537,Z7694,Z1310⟩,⟨(R Z2027 u104 104),(R Z5266 u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2758 53),Z6072,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z640,Z3891,Z7135,Z640⟩,⟨Z1470,(R Z4689 u114 114),Z1470,Z1470⟩,⟨Z2198,Z5421,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z6304 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,Z6536,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4224 u87 87),(R Z7450 u80 80),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R Z4994 u15 15),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5682,Z2401,Z2401⟩⟩,⟨⟨Z251,Z3591,(R Z6782 u80 80),Z251⟩,⟨Z1135,Z4405,Z7598,Z1135⟩,⟨(R u117 Z1909 117),Z5130,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2665 u123 123),Z5830,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z478 78),Z3782,Z6978,(R u78 Z478 78)⟩,⟨Z1331,Z4572,Z7733,Z1331⟩,⟨(R u57 Z2097 57),(R (R Z5302 u87 87) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2810 53),Z6126,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4073 u15 15),Z7227,(R (R u78 Z702 78) u80 80)⟩,⟨(R u32 Z1501 32),Z4716,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2238 u123 123),Z5472,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3010 57),(R Z6334 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3422,(R Z6580 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4272,(R Z7486 u80 80),(R u68 Z1013 68)⟩,⟨(R Z1762 u114 114),(R Z5019 u15 15),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2439,Z5721,Z2439,Z2439⟩⟩,⟨⟨Z316,Z3642,(R Z6823 u104 104),Z316⟩,⟨(R (R Z1229 u87 87) u96 96),Z4480,Z7641,(R (R Z1229 u87 87) u96 96)⟩,⟨Z1943,Z5171,Z1943,Z1943⟩,⟨(R Z2715 u114 114),Z5958,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z546,Z3809,(R Z7038 u80 80),Z546⟩,⟨Z1363,Z4605,(R Z7756 u104 104),Z1363⟩,⟨Z2147,Z5352,Z2147,Z2147⟩,⟨(R u64 Z2876 64),(R Z6176 u80 80),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z757,(R Z4117 u15 15),(R Z7295 u80 80),Z757⟩,⟨(R u78 Z1543 78),(R Z4912 u15 15),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z5508,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6394,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3489,Z6634,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4307,Z7514,(R u117 Z1069 117)⟩,⟨Z1814,(R Z5049 u15 15),Z1814,Z1814⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z5759,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3691,Z6853,(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),Z4510,(R Z7661 u104 104),(R u121 Z1276 121)⟩,⟨Z1982,(R Z5210 u87 87),Z1982,Z1982⟩,⟨(R u117 Z2740 117),Z6010,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z599,Z3873,Z7093,Z599⟩,⟨Z1394,Z4634,(R Z7797 u104 104),Z1394⟩,⟨Z2176,(R Z5384 u114 114),Z2176,Z2176⟩,⟨(R u57 Z2918 57),Z6226,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z877,Z4154,(R Z7400 u80 80),Z877⟩,⟨Z1592,(R Z4937 u15 15),Z1592,Z1592⟩,⟨Z2325,Z5555,Z2325,Z2325⟩,⟨(R Z3207 u128 128),Z6453,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z6502,(R u65 Z21 65)⟩,⟨Z942,(R Z4194 u87 87),(R Z7434 u80 80),Z942⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z4965 u15 15),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u78 Z2383 78),Z5661,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z206 65),Z3557,Z6734,(R u65 Z206 65)⟩,⟨Z1114,Z4366,(R Z7572 u104 104),Z1114⟩,⟨(R u68 Z1864 68),Z5094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2618,(R Z5805 u114 114),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z431 65),Z3735,(R Z6944 u80 80),(R u65 Z431 65)⟩,⟨Z1314,Z4546,Z7701,Z1314⟩,⟨Z2034,(R Z5275 u87 87),Z2034,Z2034⟩,⟨(R u53 Z2762 53),Z6084,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3954,Z7150,(R u78 Z684 78)⟩,⟨Z1474,Z4694,Z1474,Z1474⟩,⟨Z2212,Z5430,Z2212,Z2212⟩,⟨(R u57 Z2951 57),(R Z6312 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3380,Z6544,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4234 u87 87),(R Z7457 u80 80),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R Z5001 u15 15),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,(R Z5694 u114 114),Z2418,Z2418⟩⟩,⟨⟨(R u78 Z262 78),Z3596,(R Z6789 u80 80),(R u78 Z262 78)⟩,⟨Z1147,Z4416,(R Z7612 u104 104),Z1147⟩,⟨(R u117 Z1917 117),Z5144,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2670,Z5837,Z2670,Z2670⟩⟩,⟨⟨(R Z514 u15 15),Z3787,Z6990,(R Z514 u15 15)⟩,⟨Z1337,Z4581,Z7738,Z1337⟩,⟨(R u121 Z2115 121),(R Z5312 u87 87),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2820 53),Z6138,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z744,(R Z4088 u15 15),Z7238,Z744⟩,⟨Z1507,Z4720,Z1507,Z1507⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z5482 u114 114),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u57 Z3014 57),(R Z6342 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3441,Z6590,(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),Z4284,Z7492,(R u53 Z1027 53)⟩,⟨Z1771,(R Z5027 u15 15),Z1771,Z1771⟩,⟨Z2443,Z5730,Z2443,Z2443⟩⟩,⟨⟨(R Z330 u87 87),Z3651,Z6831,(R Z330 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4490 u114 114),(R Z7646 u104 104),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1949,(R Z5182 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z5974,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3828,(R Z7070 u80 80),(R u4 Z555 4)⟩,⟨Z1370,Z4614,(R Z7770 u104 104),Z1370⟩,⟨Z2157,Z5359,Z2157,Z2157⟩,⟨Z2882,Z6194,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z817 1),(R Z4124 u87 87),Z7333,(R u1 Z817 1)⟩,⟨Z1553,(R Z4919 u15 15),Z1553,Z1553⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5528,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6412,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3498,Z6646,(R u68 Z166 68)⟩,⟨Z1087,Z4311,Z7520,Z1087⟩,⟨Z1818,(R Z5065 u87 87),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5764,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3707,(R Z6870 u104 104),(R u68 Z372 68)⟩,⟨Z1282,Z4514,Z7671,Z1282⟩,⟨Z1990,(R Z5224 u87 87),Z1990,Z1990⟩,⟨(R u117 Z2744 117),Z6036,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3877,Z7109,(R u78 Z626 78)⟩,⟨(R u124 Z1424 124),Z4645,(R Z7805 u104 104),(R u124 Z1424 124)⟩,⟨Z2182,(R Z5391 u114 114),Z2182,Z2182⟩,⟨(R u57 Z2926 57),Z6242,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z887,(R Z4166 u114 114),(R Z7407 u80 80),Z887⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z4942 u15 15),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2342,Z5561,Z2342,Z2342⟩,⟨(R u64 Z3221 64),Z6460,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z6510 u104 104),(R u65 Z25 65)⟩,⟨Z958,(R Z4208 u87 87),(R (R Z7438 u80 80) u104 104),Z958⟩,⟨(R u32 Z1623 32),(R Z4971 u15 15),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5668,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3569,Z6744,(R u65 Z214 65)⟩,⟨Z1120,Z4380,Z7579,Z1120⟩,⟨(R u53 Z1877 53),Z5101,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2623,Z5810,Z2623,Z2623⟩⟩,⟨⟨Z456,Z3741,Z6962,Z456⟩,⟨Z1320,Z4553,(R Z7706 u104 104),Z1320⟩,⟨(R Z2052 u48 48),(R Z5283 u87 87),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2783 117),Z6102,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3970,(R Z7190 u80 80),(R u78 Z688 78)⟩,⟨Z1485,Z4703,Z1485,Z1485⟩,⟨Z2219,Z5452,Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z6319 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3386,Z6552,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4240 u87 87),(R Z7464 u80 80),(R u4 Z990 4)⟩,⟨Z1720,(R Z5008 u15 15),Z1720,Z1720⟩,⟨(R u112 Z2430 112),Z5701,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3619,Z6798,(R u78 Z274 78)⟩,⟨Z1155,Z4420,Z7628,Z1155⟩,⟨Z1929,Z5153,Z1929,Z1929⟩,⟨(R Z2692 u60 60),(R Z5859 u114 114),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z526,Z3795,Z6999,Z526⟩,⟨Z1341,Z4586,Z7744,Z1341⟩,⟨(R u121 Z2123 121),Z5328,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2834 117),(R Z6146 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z749,(R (R Z4100 u15 15) u114 114),Z7248,Z749⟩,⟨(R u32 Z1515 32),Z4732,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5495 u114 114),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3094 124),Z6362,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R Z6608 u104 104),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4294,Z7501,(R u53 Z1038 53)⟩,⟨Z1788,(R Z5032 u15 15),Z1788,Z1788⟩,⟨Z2447,Z5743,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z335 4),Z3675,Z6839,(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z4496,Z7650,(R u57 Z1242 57)⟩,⟨(R Z1971 u104 104),Z5189,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2729 53),Z5988,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3837,(R (R Z7076 u80 80) u104 104),(R u4 Z563 4)⟩,⟨Z1378,Z4618,(R Z7776 u104 104),Z1378⟩,⟨Z2161,Z5369,Z2161,Z2161⟩,⟨(R Z2907 u128 128),Z6202,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4141,Z7341,(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),(R (R Z4923 u15 15) u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2304,Z5540,Z2304,Z2304⟩,⟨Z3158,Z6422,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3505,(R Z6658 u104 104),(R u68 Z170 68)⟩,⟨Z1095,Z4330,Z7531,Z1095⟩,⟨(R u4 Z1828 4),Z5074,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5777 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3715,Z6893,(R u1 Z392 1)⟩,⟨Z1294,Z4521,Z7682,Z1294⟩,⟨Z2003,(R Z5231 u87 87),Z2003,Z2003⟩,⟨(R u117 Z2749 117),Z6050,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3881,Z7116,(R u78 Z631 78)⟩,⟨(R u124 Z1436 124),(R Z4674 u114 114),(R Z7821 u104 104),(R u124 Z1436 124)⟩,⟨Z2186,(R Z5404 u114 114),Z2186,Z2186⟩,⟨(R u121 Z2931 121),Z6262,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z913 u114 114),Z4173,(R Z7415 u80 80),(R Z913 u114 114)⟩,⟨(R Z1605 u87 87),(R Z4947 u15 15),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2347,(R Z5572 u114 114),Z2347,Z2347⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6470 u104 104),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u32 Z3268 32) 64),Z6481,(R u1 Z12 1)⟩,⟨Z924,Z4183,(R Z7425 u80 80),Z924⟩,⟨(R u32 Z1612 32),(R Z4954 u15 15),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2365,Z5579,Z2365,Z2365⟩⟩,⟨⟨Z175,Z3533,Z6702,Z175⟩,⟨Z1101,(R Z4346 u114 114),(R Z7555 u104 104),Z1101⟩,⟨(R u4 Z1837 4),(R Z5082 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z5784,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z418 65),Z3725,(R Z6911 u104 104),(R u65 Z418 65)⟩,⟨Z1305,(R Z4532 u114 114),Z7690,Z1305⟩,⟨(R Z2024 u104 104),(R Z5256 u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2755 53),Z6068,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z637,Z3886,(R Z7131 u104 104),Z637⟩,⟨Z1464,(R Z4685 u114 114),Z1464,Z1464⟩,⟨Z2193,Z5413,Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R Z6298 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z6524,(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R Z4220 u87 87),(R Z7446 u80 80),(R Z969 u87 87)⟩,⟨(R u1 Z1663 1),(R Z4991 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2392 78),Z5678,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z244,Z3579,(R Z6773 u104 104),Z244⟩,⟨Z1127,(R Z4398 u114 114),Z7589,Z1127⟩,⟨(R u117 Z1903 117),Z5113,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,(R Z5826 u114 114),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z472 78),Z3776,Z6973,(R u78 Z472 78)⟩,⟨Z1328,(R Z4566 u114 114),(R Z7720 u104 104),Z1328⟩,⟨(R u57 Z2086 57),(R Z5290 u87 87),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2806,Z6114,Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4058 u15 15),Z7217,(R (R u78 Z699 78) u80 80)⟩,⟨Z1498,Z4713,Z1498,Z1498⟩,⟨Z2230,Z5465,Z2230,Z2230⟩,⟨(R u121 Z2978 121),(R (R Z6328 u80 80) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3417,Z6572,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4252 u87 87),(R (R Z7476 u80 80) u104 104),(R u68 Z1008 68)⟩,⟨Z1736,(R (R Z5015 u15 15) u114 114),Z1736,Z1736⟩,⟨(R u112 Z2435 112),Z5713,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z303 u15 15),Z3629,Z6819,(R Z303 u15 15)⟩,⟨(R u32 Z1197 32),Z4476,(R Z7637 u104 104),(R u32 Z1197 32)⟩,⟨Z1938,Z5164,Z1938,Z1938⟩,⟨(R u124 Z2701 124),Z5871,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z541,Z3805,(R Z7010 u104 104),Z541⟩,⟨Z1355,(R Z4597 u114 114),Z7751,Z1355⟩,⟨Z2136,Z5336,Z2136,Z2136⟩,⟨Z2859,Z6162,Z2859,Z2859⟩⟩,⟨⟨(R Z754 u80 80),(R Z4113 u15 15),(R Z7279 u104 104),(R Z754 u80 80)⟩,⟨(R u78 Z1534 78),(R Z4909 u15 15),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2275 112),Z5502,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z6378 u104 104),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3481,Z6622,(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),Z4300,(R Z7506 u104 104),(R u117 Z1056 117)⟩,⟨Z1803,(R (R Z5045 u15 15) u114 114),Z1803,Z1803⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z5752,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3684,Z6848,(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z4506,Z7657,(R u121 Z1270 121)⟩,⟨(R Z1976 u104 104),(R Z5206 u87 87),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2737 117),Z6002,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3861,Z7087,(R u68 Z586 68)⟩,⟨(R Z1391 u123 123),Z4630,Z7788,(R Z1391 u123 123)⟩,⟨Z2171,Z5380,Z2171,Z2171⟩,⟨(R u57 Z2914 57),(R Z6212 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z859,Z4149,(R Z7386 u104 104),Z859⟩,⟨Z1568,(R (R Z4933 u15 15) u87 87),Z1568,Z1568⟩,⟨Z2320,Z5549,Z2320,Z2320⟩,⟨Z3183,Z6442,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z6496,(R u1 Z16 1)⟩,⟨Z938,Z4187,(R Z7430 u80 80),Z938⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z4961 u15 15),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5586,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3539,Z6724,(R u1 Z182 1)⟩,⟨Z1105,Z4361,Z7568,Z1105⟩,⟨(R u68 Z1854 68),Z5088,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2584,Z5794,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z427 65),Z3730,(R Z6936 u80 80),(R u65 Z427 65)⟩,⟨Z1311,Z4538,Z7695,Z1311⟩,⟨(R Z2028 u104 104),(R Z5267 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2759 53),Z6074,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z641,Z3902,Z7137,Z641⟩,⟨Z1471,(R Z4690 u114 114),Z1471,Z1471⟩,⟨Z2206,Z5423,Z2206,Z2206⟩,⟨(R u121 Z2944 121),(R Z6306 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z6538,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z4230 u87 87) u114 114),(R Z7451 u80 80),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R (R Z4996 u15 15) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,Z5683,Z2412,Z2412⟩⟩,⟨⟨(R Z253 u14 14),Z3593,(R Z6783 u80 80),(R Z253 u14 14)⟩,⟨Z1137,Z4406,(R Z7599 u104 104),Z1137⟩,⟨(R u117 Z1911 117),Z5134,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,Z5831,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z485 78),Z3783,Z6980,(R u78 Z485 78)⟩,⟨Z1334,Z4573,(R Z7735 u104 104),Z1334⟩,⟨(R u57 Z2100 57),(R Z5305 u87 87),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2817 53),Z6130,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4076 u15 15),Z7228,(R u78 Z703 78)⟩,⟨(R u32 Z1502 32),Z4717,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2239 u123 123),Z5476,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3011 57),(R Z6336 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3424,Z6582,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4277,Z7489,(R u68 Z1015 68)⟩,⟨(R Z1763 u114 114),(R Z5020 u15 15),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2440,Z5723,Z2440,Z2440⟩⟩,⟨⟨Z322,Z3644,Z6825,Z322⟩,⟨(R (R Z1230 u87 87) u96 96),Z4481,Z7643,(R (R Z1230 u87 87) u96 96)⟩,⟨Z1945,(R Z5178 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z5966,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3823,Z7042,(R u4 Z548 4)⟩,⟨Z1364,Z4606,(R Z7757 u104 104),Z1364⟩,⟨Z2149,Z5353,Z2149,Z2149⟩,⟨(R u64 Z2877 64),Z6182,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4118 u15 15),(R (R Z7301 u80 80) u104 104),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1545 78),(R Z4913 u15 15),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2281 112),Z5522,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6402,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3491,Z6636,(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),Z4308,Z7515,(R Z1070 u87 87)⟩,⟨Z1815,(R Z5052 u15 15),Z1815,Z1815⟩,⟨Z2507,Z5760,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z353 4),Z3692,Z6856,(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),Z4511,Z7663,(R u121 Z1277 121)⟩,⟨Z1984,(R Z5220 u87 87),Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6014,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z618,Z3874,Z7095,Z618⟩,⟨(R u32 Z1395 32),Z4641,Z7800,(R u32 Z1395 32)⟩,⟨Z2177,Z5386,Z2177,Z2177⟩,⟨(R u57 Z2919 57),(R Z6234 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z879,Z4157,(R Z7401 u80 80),Z879⟩,⟨Z1595,(R Z4938 u15 15),Z1595,Z1595⟩,⟨Z2332,Z5557,Z2332,Z2332⟩,⟨(R Z3208 u128 128),Z6454,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z6504,(R u65 Z22 65)⟩,⟨Z945,(R Z4198 u87 87),(R Z7435 u80 80),Z945⟩,⟨(R u32 Z1620 32),(R Z4967 u15 15),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u78 Z2384 78),Z5662,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3563,Z6736,(R u65 Z207 65)⟩,⟨Z1115,Z4368,Z7574,Z1115⟩,⟨(R Z1865 u104 104),(R Z5096 u114 114),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2620,(R Z5806 u114 114),Z2620,Z2620⟩⟩,⟨⟨Z436,Z3737,Z6947,Z436⟩,⟨Z1315,Z4548,Z7702,Z1315⟩,⟨Z2040,(R Z5276 u87 87),Z2040,Z2040⟩,⟨(R u53 Z2763 53),Z6088,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3958,(R Z7159 u104 104),(R u78 Z685 78)⟩,⟨Z1475,Z4696,Z1475,Z1475⟩,⟨Z2215,Z5444,Z2215,Z2215⟩,⟨(R u57 Z2952 57),(R Z6314 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3382,(R Z6546 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4236 u87 87),(R Z7458 u80 80),(R u4 Z986 4)⟩,⟨Z1706,(R Z5002 u15 15),Z1706,Z1706⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5696 u114 114),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3613,(R Z6791 u80 80),(R u78 Z263 78)⟩,⟨Z1151,Z4417,Z7615,Z1151⟩,⟨Z1919,Z5146,Z1919,Z1919⟩,⟨Z2672,(R Z5855 u114 114),Z2672,Z2672⟩⟩,⟨⟨(R Z515 u15 15),Z3789,Z6992,(R Z515 u15 15)⟩,⟨Z1338,Z4582,Z7739,Z1338⟩,⟨(R u121 Z2117 121),Z5319,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2821 53),Z6139,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z745,(R Z4092 u15 15),(R Z7242 u104 104),Z745⟩,⟨Z1509,Z4729,Z1509,Z1509⟩,⟨(R Z2264 u48 48),Z5484,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3015 57),Z6350,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3446,Z6592,(R u4 Z150 4)⟩,⟨(R u53 Z1030 53),(R Z4289 u114 114),Z7493,(R u53 Z1030 53)⟩,⟨Z1777,(R Z5028 u15 15),Z1777,Z1777⟩,⟨Z2444,Z5731,Z2444,Z2444⟩⟩,⟨⟨(R Z332 u87 87),Z3671,(R Z6833 u104 104),(R Z332 u87 87)⟩,⟨(R Z1234 u96 96),(R Z4492 u114 114),Z7647,(R Z1234 u96 96)⟩,⟨Z1957,Z5185,Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z5975,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3830,(R Z7071 u80 80),(R u4 Z557 4)⟩,⟨Z1372,Z4615,Z7771,Z1372⟩,⟨Z2158,Z5361,Z2158,Z2158⟩,⟨Z2892,Z6196,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z819 1),Z4126,Z7334,(R u1 Z819 1)⟩,⟨(R u32 Z1554 32),(R Z4920 u15 15),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2295,Z5530,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6414,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3500,(R Z6654 u104 104),(R u68 Z167 68)⟩,⟨Z1088,Z4312,Z7522,Z1088⟩,⟨(R u4 Z1822 4),(R (R Z5067 u87 87) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5766,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z3710,(R Z6872 u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1288,Z4516,(R Z7674 u104 104),Z1288⟩,⟨Z1995,(R Z5225 u87 87),Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R Z6042 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3878,Z7110,(R u78 Z627 78)⟩,⟨(R u124 Z1429 124),Z4646,(R Z7806 u104 104),(R u124 Z1429 124)⟩,⟨Z2183,Z5393,Z2183,Z2183⟩,⟨(R u57 Z2927 57),Z6246,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z888,Z4169,(R Z7409 u80 80),Z888⟩,⟨(R Z1602 u96 96),(R Z4943 u15 15),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2344,Z5562,Z2344,Z2344⟩,⟨Z3237,Z6462,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R Z6512 u104 104),(R u65 Z26 65)⟩,⟨(R Z964 u87 87),(R Z4212 u87 87),(R Z7440 u80 80),(R Z964 u87 87)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z4974 u15 15),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u112 Z2388 112),Z5670,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3570,Z6746,(R u65 Z218 65)⟩,⟨Z1123,Z4382,Z7580,Z1123⟩,⟨(R u53 Z1879 53),Z5107,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z5812,Z2634,Z2634⟩⟩,⟨⟨(R Z461 u14 14),Z3750,Z6964,(R Z461 u14 14)⟩,⟨Z1322,Z4554,Z7708,Z1322⟩,⟨(R Z2054 u48 48),(R Z5284 u87 87),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2787 117),Z6104,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4050 u15 15),(R Z7191 u80 80),(R u78 Z695 78)⟩,⟨Z1487,Z4704,Z1487,Z1487⟩,⟨Z2220,Z5453,Z2220,Z2220⟩,⟨(R u57 Z2956 57),(R Z6320 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3390,Z6554,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4245 u87 87),(R Z7466 u80 80),(R u68 Z999 68)⟩,⟨Z1724,(R Z5010 u15 15),Z1724,Z1724⟩,⟨(R u112 Z2431 112),Z5703,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z277,Z3620,Z6799,Z277⟩,⟨Z1182,Z4470,Z7633,Z1182⟩,⟨Z1931,Z5155,Z1931,Z1931⟩,⟨(R u124 Z2697 124),(R Z5862 u114 114),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z531,Z3799,Z7002,Z531⟩,⟨Z1346,Z4587,Z7745,Z1346⟩,⟨(R u121 Z2125 121),Z5329,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2835 117),(R Z6148 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z750,(R Z4104 u15 15),(R Z7251 u104 104),Z750⟩,⟨Z1518,(R (R Z4904 u15 15) u87 87),Z1518,Z1518⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5497 u114 114),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3098 124),Z6364,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3472,Z6610,(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),Z4296,Z7502,(R u53 Z1039 53)⟩,⟨Z1789,(R Z5034 u15 15),Z1789,Z1789⟩,⟨Z2453,Z5745,Z2453,Z2453⟩⟩,⟨⟨(R u4 Z339 4),Z3677,Z6840,(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z4497,Z7652,(R u57 Z1248 57)⟩,⟨(R Z1972 u104 104),Z5192,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2731 53),Z5990,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3839,(R Z7077 u80 80),(R u4 Z564 4)⟩,⟨Z1379,Z4620,Z7778,Z1379⟩,⟨Z2162,Z5371,Z2162,Z2162⟩,⟨(R Z2908 u104 104),Z6204,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z845 65),Z4142,Z7367,(R u65 Z845 65)⟩,⟨(R u32 Z1560 32),(R (R Z4925 u15 15) u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2308,Z5541,Z2308,Z2308⟩,⟨(R u64 Z3171 64),Z6424,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3521,(R Z6662 u104 104),(R u68 Z171 68)⟩,⟨Z1097,Z4336,(R Z7533 u104 104),Z1097⟩,⟨(R u4 Z1831 4),Z5076,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2572,(R Z5778 u114 114),Z2572,Z2572⟩⟩,⟨⟨(R u1 Z395 1),Z3716,(R Z6895 u104 104),(R u1 Z395 1)⟩,⟨Z1296,Z4522,Z7683,Z1296⟩,⟨Z2016,(R Z5233 u87 87),Z2016,Z2016⟩,⟨(R u117 Z2751 117),Z6052,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3882,(R Z7122 u104 104),(R u78 Z632 78)⟩,⟨(R Z1441 u96 96),(R Z4676 u114 114),(R Z7835 u104 104),(R Z1441 u96 96)⟩,⟨Z2187,(R Z5406 u114 114),Z2187,Z2187⟩,⟨(R u121 Z2932 121),Z6274,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4174,(R (R Z7417 u80 80) u104 104),(R Z914 u114 114)⟩,⟨(R u32 Z1607 32),(R Z4948 u15 15),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2348,(R Z5573 u114 114),Z2348,Z2348⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z6471 u104 104),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37711 ok37711)
