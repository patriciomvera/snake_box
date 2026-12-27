import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 1153022669609173012) (lf 90117)) (node (lf 1368103) (lf 138547391594616) (lf 1368103) (lf 1368103)) (node (lf 1432213954964668462) (lf 1135033564162654310) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 7584145449) (lf 140749300326448) (lf 7584145449) (lf 7584145449))) (node (node (lf 1646725) (lf 3318163) (lf 7231916395095520575514) (lf 1646725)) (node (lf 97318390292621) (lf 8043618184630142189620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1022435872064864268) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1022439175163199568) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 1080958476085460999) (lf 999913472794427424) (lf 10134659219)) (node (lf 3691421747) (lf 12482887738) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 140752723279892) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 6936804511016068513804) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1106040) (lf 7674737344151785357360) (lf 12550627475)) (node (lf 135802505322647) (lf 16107044964) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905947) (lf 124808529051680) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 7674701296663068655630) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3309887) (lf 1153040261795479572) (lf 1597573)) (node (lf 8486322024707362447494) (lf 11543543852) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161584323) (lf 1135026961187274842) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3457387) (lf 882795691481792544) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 8486421107193269551156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625501773) (lf 747675610113163278) (lf 59929625501773) (lf 59929625501773)) (node (lf 141303419117745) (lf 7674485122781442850828) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 12080021511) (lf 846766896073637924) (lf 12147925139)) (node (lf 31339638464533) (lf 8043744288718243676218) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 882787996981035030) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466033208) (lf 1153043559793541132) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103364428988556) (lf 1135019265209892940) (lf 7674701319752812838968) (lf 103364428988556)) (node (lf 101717107974313) (lf 1035940071326990412) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364451415) (lf 1022420480512458788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 6936651393026784149524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3457357) (lf 6789140491931134230550) (lf 565253)) (node (lf 11879653541) (lf 100067235512366) (lf 11879653541) (lf 11879653541)) (node (lf 954875284611965060) (lf 138000521257008) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1859755) (lf 124807186972732) (lf 1859755) (lf 1859755))) (node (node (lf 13758734477) (lf 3408249) (lf 891809487940616224) (lf 13758734477)) (node (lf 105015240155279) (lf 1080962874669400116) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1022439170734014478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 12482723845) (lf 792724800056721446) (lf 14429642899)) (node (lf 134702591025317) (lf 139651667968076) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1022413882771505178) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224653501) (lf 1153003977508569102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122058542596238) (lf 14228185188) (lf 1153040264211398712) (lf 122058542596238)) (node (lf 105016045559987) (lf 1135019264605716556) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248805081) (lf 828753597545512998) (lf 17248805081) (lf 17248805081)) (node (lf 3293463) (lf 81370034733076) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3227993) (lf 7969822184643240591382) (lf 335879)) (node (lf 12550758563) (lf 1135002771931119662) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 16175177933) (lf 1022435875822960708) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 3473791) (lf 103360267517984) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 138550679928886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 1022418280415428628) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 140746883858444) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 14362386518) (lf 8191246172719034187814) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 16913170556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 90166597550112) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304358887615) (lf 747675609643401230) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8338730055520019054755) (lf 1144034161046044762) (lf 1153040264614051902) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 8053882958) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918533) (lf 828759095103651888) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309861) (lf 6789194534027151147028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 7674701299961603538964) (lf 155655)) (node (lf 88859811084653856798556166) (lf 810742496161595436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 981902374564741206) (lf 12819325103) (lf 12819325103)) (node (lf 8121000009) (lf 846777891659677752) (lf 8121000009) (lf 8121000009))) (node (node (lf 1384601) (lf 3457381) (lf 7010591495007622332442) (lf 1384601)) (node (lf 97318390243469) (lf 14228553780) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 140746884407308) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 1022439175700070488) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 810743599364210734) (lf 140752387293216) (lf 10403111059)) (node (lf 12550840499) (lf 12483067962) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 124804636344342) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 7674674273965792755724) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111123) (lf 17046683653) (lf 1153035865627951152) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 131956831289446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 15234465824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7674728318260832927758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3195205) (lf 747680004065984534) (lf 1597575)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 126451891093604) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 140749837197368) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3408241) (lf 140748494503968) (lf 13624369291)) (node (lf 26941189349391) (lf 1135006070466002996) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 828740403405979662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9445818464107209818288) (lf 666609712812425228) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136316053) (lf 98965106835508) (lf 1153025969217847332) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 1144016568390025274) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1022431474689376278) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 6789068429939049660430) (lf 1007675) (lf 1007675))) (node (node (lf 14966546583) (lf 119855693643854) (lf 1153025970560024632) (lf 14966546583)) (node (lf 101717040857240) (lf 116561923571788) (lf 101717040857240) (lf 101717040857240)) (node (lf 1576329145188302926) (lf 1022425978070679588) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3293455) (lf 6493947549655459119124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3490127) (lf 6936723451720333836310) (lf 1613957)) (node (lf 1400875) (lf 11677581358) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 124807724097604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 140750105829436) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 999895880608120864) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 8043618185729653817398) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784527) (lf 1022399588717477908) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 6789095450437302304780) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 116560715882554) (lf 7231952430489609371686) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 819278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 855768598240018458) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910140) (lf 828740400520101902) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 19327623192) (lf 14228185208) (lf 855787289467928636) (lf 19327623192)) (node (lf 105015911276715) (lf 1135019264605880396) (lf 105015911276715) (lf 105015911276715)) (node (lf 17181688024) (lf 1022421580158320678) (lf 17181688024) (lf 17181688024)) (node (lf 3244315) (lf 6493992585651732906004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3359067) (lf 7010609507207108591638) (lf 598033)) (node (lf 26941055131661) (lf 9298140893534214635566) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 1022439174357893188) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 936853181466918944) (lf 9731956877)) (node (lf 132503030849709) (lf 963870381587415094) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 1022424877485293588) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 7674584201973245181964) (lf 8121131109) (lf 8121131109))) (node (node (lf 972878684850667668) (lf 819207) (lf 7231952435987167510576) (lf 972878684850667668)) (node (lf 101717107957927) (lf 126458199326806) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764505) (lf 96763667415072) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099733975230) (lf 7674638246268285353998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274378863047984037892) (lf 131948912345095) (lf 8191291225207982391364) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 138546787582030) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 1022421580829409328) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 7305703368091958116372) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 1153029266679037972) (lf 286731)) (node (lf 127005875314855) (lf 837764093925867564) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833775) (lf 1035945570093285462) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282196221107966115880) (lf 1022421581366280248) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1138699) (lf 3178857) (lf 8191183115727181119514) (lf 1138699)) (node (lf 103915460010125) (lf 126455917625396) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 675618016075104270) (lf 14698504331) (lf 14698504331)) (node (lf 7583965233) (lf 17181925468) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161240211) (lf 11677319175) (lf 6936768495413189017636) (lf 14161240211)) (node (lf 12282388643) (lf 138550948364346) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1022408384944848918) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783959) (lf 7674692288364302270476) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 112159112151116) (lf 7010609525898806263864) (lf 10403094669)) (node (lf 1515577) (lf 16107110512) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 17181728800) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293449) (lf 1153030365788028942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342661) (lf 855766396733489174) (lf 1335443)) (node (lf 3825541157) (lf 1135001672419491884) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 9298240003512342544486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 891803990382395424) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 9371909858729212428340) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563))) (node (node (lf 10256632912558071889926) (lf 98964972961844) (lf 7674737337554715590692) (lf 10256632912558071889926)) (node (lf 103916265447603) (lf 14228750412) (lf 103916265447603) (lf 103916265447603)) (node (lf 65427317923927) (lf 1022439171270885398) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056379) (lf 675618011578810382) (lf 2056379) (lf 2056379))) (node (node (lf 12819030159) (lf 131950321729614) (lf 7969885253729721565240) (lf 12819030159)) (node (lf 1531963) (lf 8855401037858544992332) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1022435873675477028) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 747678904554356756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3260753) (lf 7231916392896497319958) (lf 319495)) (node (lf 3959775267) (lf 11677761582) (lf 3959775267) (lf 3959775267)) (node (lf 127008023044291) (lf 666609717308719116) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 936853182742134846) (lf 7584194605) (lf 7584194605))) (node (node (lf 783705509597364358) (lf 3441021) (lf 882806686598234144) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 12214452278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 124804502126612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 828739301008474124) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1080966174076698682) (lf 7010609516003201613862) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 16912449614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1022425977399590938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544902529086) (lf 936826793187606542) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 1035945570965700694) (lf 1153030368875036732) (lf 1335331)) (node (lf 9224227824150619963546) (lf 117655797940302) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 8191093040436098662420) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 7674737329858134196246) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 7896026217641687826484) (lf 33538124849165) (lf 33538124849165)) (node (lf 729161) (lf 1022420478901846028) (lf 729161) (lf 729161)) (node (lf 7584211023) (lf 972886377807675462) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 11543814188) (lf 936856480001851424) (lf 14026940557)) (node (lf 132503030833297) (lf 963870383869182006) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 1022431474555158548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 7674593209172499939340) (lf 7852564533) (lf 7852564533))) (node (node (lf 1270046982567772170) (lf 15435874311) (lf 7674692308155511570480) (lf 1270046982567772170)) (node (lf 135802505339063) (lf 139652339056726) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 103360737280032) (lf 14564368537) (lf 14564368537)) (node (lf 17249067249) (lf 7010591488410552565774) (lf 17249067249) (lf 17249067249))) (node (node (lf 99517145063587) (lf 9060679780) (lf 936857580318883910) (lf 99517145063587)) (node (lf 16980091053) (lf 117661972234326) (lf 16980091053) (lf 16980091053)) (node (lf 1108016365720846502) (lf 1022425978875985968) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375405) (lf 8191147083631627206676) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 7969930269934786052116) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 11543363628) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 1144031961552978006) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 1022425979412856888) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3309929) (lf 1153035864151556122) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 78071969611790) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 639588115048153100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243006692703223812) (lf 1035923580867362862) (lf 1153018272636338212) (lf 1243006692703223812)) (node (lf 6863008549520194945170) (lf 102261292908602) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704738771093) (lf 1022418280549646358) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 7674728317161321299980) (lf 16577650871) (lf 16577650871))) (node (node (lf 103364428988556) (lf 1035940073541779532) (lf 7969840217733447778360) (lf 103364428988556)) (node (lf 11511025036863824265240) (lf 17046683768) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 191321265094732) (lf 1022413883442593828) (lf 191321265094732) (lf 191321265094732)) (node (lf 3244301) (lf 675621310113693716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3260743) (lf 972859988789952534) (lf 1089541)) (node (lf 466985) (lf 8855473077860397006892) (lf 466985) (lf 466985)) (node (lf 7822338331541218279556) (lf 137998642208788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056431) (lf 1022431477239513148) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3506547) (lf 828759092217905184) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 1144013269855141940) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 972855591482097678) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 12282175639) (lf 12214902838) (lf 999889283538714660) (lf 12282175639)) (node (lf 99517816152213) (lf 126457528238156) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1022407285701640218) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 6789077437138304417806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 104463940632718) (lf 117661972357206) (lf 8191291218610912624696) (lf 104463940632718)) (node (lf 94905178124558541550665770) (lf 981896877006602316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 140748495020068) (lf 14967070935) (lf 14967070935)) (node (lf 3162391) (lf 882786895388737556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3473751) (lf 7010591492808599076886) (lf 1368199)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 693631315072991244) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389501005) (lf 891820485003231300) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3359103) (lf 101161244229664) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 12214632502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1022408384810631188) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 936825693675978764) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 1089614) (lf 855775194840023078) (lf 5972959257)) (node (lf 34638441930775) (lf 1736804) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 84669039869978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 6789140487533087719438) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013838499) (lf 1144031962022789206) (lf 140750105575484) (lf 12013838499)) (node (lf 33539064504365) (lf 119854821228622) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 1022435873809694758) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 7305658332095684329492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3342685) (lf 828746997589868570) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 7527109350565335220276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 891789698677653516) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 140750776721478) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 94566926106668) (lf 972886377069330464) (lf 1543675923)) (node (lf 1080961229026328720) (lf 1035927977907241014) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586579) (lf 124804502618132) (lf 6107586579) (lf 6107586579)) (node (lf 138554908508340) (lf 7674638245168773726220) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1269907) (lf 16107233392) (lf 1153025970023153712) (lf 1269907)) (node (lf 105015642841255) (lf 14630715482) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189259) (lf 124807723647008) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 8191183109130111352846) (lf 3195139) (lf 3195139))) (node (node (lf 774711505958748292) (lf 1080990361923141639) (lf 140751984623704) (lf 774711505958748292)) (node (lf 69823216705591) (lf 14228062308) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584145509) (lf 972874283179769904) (lf 7584145509) (lf 7584145509)) (node (lf 3457327) (lf 7674674278363839266836) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 7674692292762348781588) (lf 155653)) (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309487) (lf 131955623395440) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121098341) (lf 140752723509296) (lf 8121098341) (lf 8121098341))) (node (node (lf 1253521) (lf 3514795) (lf 7674638252865355120666) (lf 1253521)) (node (lf 95119232770189) (lf 9371783757939645825076) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 124803965747212) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 140752723771472) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 94566926450732) (lf 140751447654432) (lf 10403094675)) (node (lf 3959857203) (lf 14228602938) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 693636812631130134) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7010591487311040937996) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 16912449541) (lf 1153030368069730352) (lf 12550627467)) (node (lf 135801968320663) (lf 983140) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 118753900298272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 855762000700489742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3350935) (lf 1153043560330412052) (lf 1138823)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 1144034160576233562) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 101161714286648) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3506539) (lf 891802890870751264) (lf 11476787339)) (node (lf 1433647) (lf 918833288083767348) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 1022408384407977998) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153054011731837136) (lf 8190993956846249820172) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295408787) (lf 12080701492) (lf 1153024869706203172) (lf 14295408787)) (node (lf 33538661720085) (lf 9371909862027747311674) (lf 33538661720085) (lf 33538661720085)) (node (lf 9002984002601856041108) (lf 1022424877619511318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 666610812324053006) (lf 1024123) (lf 1024123))) (node (node (lf 12617678988) (lf 14228168782) (lf 7969849224932702535736) (lf 12617678988)) (node (lf 101717107974297) (lf 1080976068271784012) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 1022421580024102948) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3490125) (lf 6936714444521079078934) (lf 1155205)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 138001058127928) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 999902478013808700) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 936845484885409824) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1135006070466347060) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 140752723230734) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111830139851395718072385586) (lf 6789077436038792790028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 12483338298) (lf 1153018272770555942) (lf 14429905047)) (node (lf 134702591025301) (lf 1736782) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 828747000475746330) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606975724) (lf 6789095451536813932558) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581216882830) (lf 126458065379430) (lf 999900278654992440) (lf 999903581216882830)) (node (lf 105016045559979) (lf 1144026463994675276) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248805073) (lf 1022418281623388198) (lf 17248805073) (lf 17248805073)) (node (lf 3326231) (lf 999880487445200916) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3277145) (lf 828744800982728726) (lf 598023)) (node (lf 12550758539) (lf 8043744282121173909550) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 747674510601535500) (lf 5973286983) (lf 5973286983)) (node (lf 16175177901) (lf 107758784053316) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 3506559) (lf 140750105313312) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 139650191573046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226540187664) (lf 846758100450377748) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 6493992581253686394892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 14630821978) (lf 1153040263003439142) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 17047388286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900403601495359512) (lf 124805575901216) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358756543) (lf 1153012773601722382) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 126452763508836) (lf 7674737355146901635140) (lf 1351717)) (node (lf 12685107381) (lf 138546787418190) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 6936768486617095995412) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286727) (lf 3473719) (lf 855765299235373076) (lf 286727)) (node (lf 88859811120682653817520134) (lf 954862088592195628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 1035945568885309526) (lf 140200551866543) (lf 140200551866543)) (node (lf 8121098313) (lf 1022420481854636088) (lf 8121098313) (lf 8121098313))) (node (node (lf 1646745) (lf 3408231) (lf 7674674281662374150170) (lf 1646745)) (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 140752723214348) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 140751984681048) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 6789149506826970382372) (lf 12013723795)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 738672808904917014) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7969822179145682452492) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 17046741118) (lf 1153040263674527792) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 15436021862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 122052435230752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 8191237152325639897102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3227973) (lf 792716001010778134) (lf 1204363)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 1135033558256894052) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133264657432618) (lf 140752723574840) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 792724797103849504) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 116560312959028) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011731607728) (lf 6051198665889813790732) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295670933) (lf 116560312565767) (lf 7674728330355460833316) (lf 14295670933)) (node (lf 93091568007182266614972436) (lf 1135009369001230394) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721043) (lf 972859989528608790) (lf 52232775721043) (lf 52232775721043)) (node (lf 2072827) (lf 7674512145478718750734) (lf 2072827) (lf 2072827))) (node (node (lf 12819062927) (lf 8926298190) (lf 7674728341350577111096) (lf 12819062927)) (node (lf 833265998702641304) (lf 1035944476218802252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145188270158) (lf 936838889090973732) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326223) (lf 6789095454835348815892) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3178833) (lf 7305658333195195957270) (lf 1105927)) (node (lf 3154485291) (lf 14228504622) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 138001997652038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 140754334220348) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593105863934074886) (lf 3375485) (lf 140749299908640) (lf 9961593105863934074886)) (node (lf 131403384938639) (lf 837769594302578742) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 693635713119502356) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 7674674288259443916838) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 15435874382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 882790196004290586) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054703804) (lf 846754799298019342) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 19327623184) (lf 139652204896382) (lf 1153025970828460092) (lf 19327623184)) (node (lf 105015911276699) (lf 119860995244110) (lf 105015911276699) (lf 105015911276699)) (node (lf 17181688016) (lf 882796793074057254) (lf 17181688016) (lf 17181688016)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335897) (lf 3391835) (lf 7674692293861860409366) (lf 335897)) (node (lf 33538393350181) (lf 1135002771931463726) (lf 33538393350181) (lf 33538393350181)) (node (lf 598085) (lf 828739303894351884) (lf 598085) (lf 598085)) (node (lf 1135039063399170220) (lf 140750642503748) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 999903577189629984) (lf 11879456911)) (node (lf 132503030849705) (lf 1035944474742407222) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432081) (lf 891794096724164628) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 738667310877016076) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1106020) (lf 7674674293757002055728) (lf 1269787)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 124806381305888) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 792711605917188110) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274414891845003001860) (lf 131950455947364) (lf 1153035866970128452) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 139646433427534) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 882802290632196144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3326265) (lf 7674737328758622568468) (lf 548875)) (node (lf 100617059360931) (lf 954865387127128108) (lf 100617059360931) (lf 100617059360931)) (node (lf 17114325175) (lf 9371981935014948159574) (lf 17114325175) (lf 17114325175)) (node (lf 13282196226605658472488) (lf 882806688678707256) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1006739467) (lf 3211625) (lf 1153022670011826202) (lf 1006739467)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 981896882577490058) (lf 1022399588314824718) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510795824) (lf 140752723886174) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 11678048302) (lf 7231916400593078714404) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 139650460008506) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 792716004433461270) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 1153024868095590412) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 963882479369502796) (lf 7231970454783723536440) (lf 12684845205)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 747687704741068836) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326217) (lf 936826793993306126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3162439) (lf 882787994900365334) (lf 1597587)) (node (lf 335909) (lf 1135023665873649708) (lf 335909) (lf 335909)) (node (lf 11953940561512800755716) (lf 1135033558257041510) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941707) (lf 891816086956720188) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270128132100) (lf 3391859) (lf 936839987327189024) (lf 9887797121270128132100)) (node (lf 34637770743823) (lf 1035926877187637300) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323589) (lf 1022425976594284558) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 98964099989511) (lf 1153030367264423972) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 84669039378458) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 6051207674188580175886) (lf 2072701) (lf 2072701))) (node (node (lf 14966513807) (lf 8926462030) (lf 8191246182614638837816) (lf 14966513807)) (node (lf 34638710399003) (lf 981896875664425036) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 90166598008868) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 792714901499150356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342673) (lf 7674638250666331865110) (lf 581639)) (node (lf 11745468587) (lf 126455514972206) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 1022398488668962828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501029) (lf 1022431477373730878) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3473789) (lf 891813885987192864) (lf 1187857)) (node (lf 8781442908838841073806) (lf 14228570166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 738671709393289236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 855760899175350284) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 102263507845178) (lf 846767995585265702) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 17046683726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1022431474957811738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902398014) (lf 972855590743441422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2617548835) (lf 1035945571099918422) (lf 936852082760745020) (lf 2617548835)) (node (lf 9224218816401005428890) (lf 119853479051342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 936839988602601510) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 1153011674492731412) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3539291) (lf 1153040261929697302) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 8043600170231632674868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512069) (lf 1022421578413490188) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 11543085063) (lf 107758314094624) (lf 14027202705)) (node (lf 797232803100295312) (lf 9371909859828724056118) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 6789194529629104635916) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270064574753816586) (lf 15436144742) (lf 846773493143404592) (lf 1270064574753816586)) (node (lf 101717107859607) (lf 14630551642) (lf 101717107859607) (lf 101717107859607)) (node (lf 977398781112287384) (lf 124807186710560) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249050865) (lf 7305739393590442262542) (lf 17249050865) (lf 17249050865))) (node (node (lf 99517413499043) (lf 138547391594596) (lf 140750776664134) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 119860995326042) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1071983720075411622) (lf 936845486160740400) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440941) (lf 1153018271562596372) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 936830092528189460) (lf 1138821)) (node (lf 6715398561535624495238) (lf 14228488236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294659) (lf 1035947767908565082) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 936849884207251512) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3342697) (lf 747687700647411744) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 918833285265195060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 124804099473422) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347153) (lf 6493893502061884063756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 7674674287159932289060) (lf 10182836929063844724740)) (node (lf 1482805) (lf 102262635085882) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 846759199962005526) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050110474928310) (lf 1153029266142167052) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10335977612) (lf 1080976069681348684) (lf 846777891189915704) (lf 10335977612)) (node (lf 94300641405253634983526424) (lf 139654889193596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 191323345494092) (lf 828752498033885220) (lf 191323345494092) (lf 191323345494092)) (node (lf 3260685) (lf 6051207677487115059220) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3293511) (lf 82469546360854) (lf 106501)) (node (lf 11342766245) (lf 1135001672419835948) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 137999044861978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3539315) (lf 846773490995822624) (lf 13758472331)) (node (lf 97318524510351) (lf 8855473082258443518004) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1022435872199081998) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974899) (lf 1153002877862707212) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 100064484245558) (lf 140748494962724) (lf 14429659287)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 747682207182929946) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675216444) (lf 7305586271203111387150) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122056126677134) (lf 119860995596378) (lf 1153035866164822072) (lf 122056126677134)) (node (lf 94905178124558541550665754) (lf 1035940071327170636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 140752723410980) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 891794094777696276) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3490135) (lf 7231952421693516349462) (lf 1630343)) (node (lf 11745452195) (lf 139649654702126) (lf 11745452195) (lf 11745452195)) (node (lf 1035945575395639430) (lf 1022401787203895308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 3383707) (lf 999900278654697504) (lf 5435957263)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 792714904921833492) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056371) (lf 972854491231813644) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 1736837) (lf 1153025969352065062) (lf 5973155865)) (node (lf 31339772698647) (lf 15436775526) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 124804905271322) (lf 1777753) (lf 1777753)) (node (lf 141304358953183) (lf 7674584203072756809742) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476983971) (lf 119855693725786) (lf 1153043563014766652) (lf 11476983971)) (node (lf 68723570860085) (lf 1135026961187029070) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 124805710577702) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 7674593213570546450452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3162463) (lf 882790193923620890) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 837768491972378676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 140752723689542) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 116559776358444) (lf 140750776483872) (lf 1812111379)) (node (lf 1080961229026295952) (lf 9298239977124063477814) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430150867) (lf 999880487781253140) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 792710506405560332) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 983045) (lf 7674728336952530599984) (lf 1269899)) (node (lf 105015642841239) (lf 138553095848026) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 108858295500832) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 1153022669206519822) (lf 3227907) (lf 3227907))) (node (node (lf 810740302977712260) (lf 1080990363466727526) (lf 140752387293276) (lf 810740302977712260)) (node (lf 69823216705583) (lf 138552693194852) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121016421) (lf 96763667775536) (lf 8121016421) (lf 8121016421)) (node (lf 3244337) (lf 7969822183543728963604) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 846758099980615700) (lf 548869)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325111) (lf 138552693194872) (lf 12819325111) (lf 12819325111)) (node (lf 7584129097) (lf 140749300523056) (lf 7584129097) (lf 7584129097))) (node (node (lf 1384593) (lf 3375461) (lf 1153018271965249562) (lf 1384593)) (node (lf 103915460059277) (lf 112162266251316) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 999876089734742028) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 124809066020952) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 94566053412871) (lf 140751984590880) (lf 12013707411)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 7231952416195958210572) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 16912523388) (lf 936845485690978352) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 16912449636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 124809065988128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 1153025967741452302) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3547567) (lf 6789095455934860443670) (lf 1204359)) (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 9372081016405773746266) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 124806918537272) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3285391) (lf 936838887815544864) (lf 13624270987)) (node (lf 26941189349415) (lf 981883680853704756) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458639373) (lf 792711606386950158) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731837104) (lf 1152999579327774732) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147957909) (lf 918833288956182580) (lf 7674701308757696561188) (lf 12147957909)) (node (lf 64324987297813) (lf 981886981401952314) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 891795196235792406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 6051198666989325418510) (lf 1040507) (lf 1040507))) (node (node (lf 10403111055) (lf 117656670355534) (lf 855785090444673080) (lf 10403111055)) (node (lf 833265998702641304) (lf 112158239735884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 882795693562429476) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3440975) (lf 7674584207470803320854) (lf 1220741)) (node (lf 12416589993) (lf 7896044228741662457902) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 138001326563388) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 1022439173821022268) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3449251) (lf 972874282441244704) (lf 1171471)) (node (lf 96218744414351) (lf 102266795671606) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 140754333843470) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 12482723847) (lf 6936804525309719674918) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 14362001486) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022418280818081818) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 738668406630514702) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 158331889188880) (lf 131955623501936) (lf 140749837140024) (lf 158331889188880)) (node (lf 105016045559963) (lf 8855473095452583051340) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755921) (lf 846767996055027750) (lf 17248755921) (lf 17248755921)) (node (lf 3162395) (lf 140747420729364) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3293529) (lf 8191183113528157863958) (lf 204817)) (node (lf 6862972516324592599178) (lf 963865985822670894) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 598087) (lf 1022408384273760268) (lf 598087) (lf 598087)) (node (lf 16980484301) (lf 124807723843652) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 3539327) (lf 882809985133166624) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 918834384776822838) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 1022420479438716948) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 6789140486433576091660) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 14630469639) (lf 140748629180454) (lf 14563877013)) (node (lf 93696104730988573316399126) (lf 119861129461846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248486395928) (lf 91266109194272) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445881521099734106334) (lf 6789194530728616263694) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 126452897726564) (lf 8191246189211708604484) (lf 55528894341157)) (node (lf 139100906021045) (lf 1135033558256894030) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 846773493613166640) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 7010555462912068419604) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3227961) (lf 1153025968144105492) (lf 548871)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 17114325179) (lf 117655798054998) (lf 17114325179) (lf 17114325179)) (node (lf 8121098281) (lf 1130506872911527992) (lf 8121098281) (lf 8121098281))) (node (node (lf 1646761) (lf 3424615) (lf 7969822186842263846938) (lf 1646761)) (node (lf 130304812916909) (lf 119858847760436) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 666610816820346894) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 124809468690524) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 11677319173) (lf 1153012775078117412) (lf 14161207443)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 1022407285433204758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 8191183108030599725068) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 17046683655) (lf 140749300269104) (lf 14698111115)) (node (lf 9076653869361651826838) (lf 138553901154406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 124809468690464) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227913) (lf 1153029266276384782) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3260741) (lf 828744798566613014) (lf 1335435)) (node (lf 335911) (lf 116559775907884) (lf 335911) (lf 335911)) (node (lf 11953832472922519257092) (lf 1135039055815114852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 855787289937690684) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3457393) (lf 828753594659684384) (lf 1155085)) (node (lf 26941189316623) (lf 116560313122868) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 846754801915494414) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011597390000) (lf 6493920523659648335884) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822230218758660702340) (lf 98964972798004) (lf 882795693092667428) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 1144016568390189114) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 1022435872735952918) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 666610816350584846) (lf 2089211) (lf 2089211))) (node (node (lf 14966546575) (lf 126452763508814) (lf 1153029269094957112) (lf 14966546575)) (node (lf 101717040758936) (lf 116561923735628) (lf 101717040758936) (lf 101717040758936)) (node (lf 14967070935) (lf 1022431475628900388) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 7674539170375017906196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3211601) (lf 7674593214670058078230) (lf 122887)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768159698950) (lf 138003205611608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389533805) (lf 1022424880303865918) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 3391869) (lf 846777889042399264) (lf 11745239183)) (node (lf 131404458745999) (lf 9371783759039157452854) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 1022401787740766228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 738667307118886924) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 981886982274367546) (lf 828753597075750950) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 16107044942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1022424877887946778) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 882783596853854222) (lf 2089087) (lf 2089087))) (node (node (lf 158331889188880) (lf 981902375437156438) (lf 7674728343549600366652) (lf 158331889188880)) (node (lf 9224227824150620029098) (lf 117654455763022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181638864) (lf 1022424878693253158) (lf 17181638864) (lf 17181638864)) (node (lf 3178785) (lf 7674584206371291693076) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3440987) (lf 1153024868766679062) (lf 598041)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1022418279878557708) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 140752723673156) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 837764097616855084) (lf 140750239547424) (lf 14026940559)) (node (lf 132503030849681) (lf 963870382527004726) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948553) (lf 1022425976996937748) (lf 16174948553) (lf 16174948553)) (node (lf 8389566565) (lf 8191093036038052151308) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 15435874309) (lf 828759094633889840) (lf 50031738707987)) (node (lf 105015777091751) (lf 14362280022) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 101161713991712) (lf 14564384921) (lf 14564384921)) (node (lf 9408965512754617893054) (lf 1153018271159943182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 8926462052) (lf 140750642446404) (lf 88255274414894044026257412)) (node (lf 139100905971885) (lf 117661972070486) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805189808295) (lf 1022424879364341808) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7969885233938512265236) (lf 286739)) (node (lf 127005338427555) (lf 8855274919476792344620) (lf 127005338427555) (lf 127005338427555)) (node (lf 17114325167) (lf 1080981566367072342) (lf 17114325167) (lf 17114325167)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3228009) (lf 1153024869035114522) (lf 1812045835)) (node (lf 130304812884109) (lf 12080578612) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 693632414584619022) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 5460875833932270125068) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 116559910576174) (lf 7305703376888051138596) (lf 1220629)) (node (lf 12550824099) (lf 9298077849736501100602) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771141) (lf 1022413882503069718) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 7674701295563557027852) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 112159112331340) (lf 7305757431078695960632) (lf 12684845197)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1022408385884373028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 1153040261392826382) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3211591) (lf 891795194289324054) (lf 1597603)) (node (lf 3825606697) (lf 8486484153190006341676) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 1135039055815180400) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 1022425979681292348) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 91265639432224) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 1080962874132430900) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 936826794463068174) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7674512144379207122956) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 936838888621211684) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 119860458373196) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 124804904779802) (lf 48934106488855) (lf 48934106488855)) (node (lf 68726792364093) (lf 6124994650483552600078) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966841495) (lf 138547525812302) (lf 1153030368606601272) (lf 14966841495)) (node (lf 33539064422427) (lf 8486484170782192386124) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 124805576359972) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 828743699054985236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3408215) (lf 1153018271696814102) (lf 1171591)) (node (lf 11611234467) (lf 131953073193006) (lf 11611234467) (lf 11611234467)) (node (lf 1035937878814244998) (lf 675616916563476492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 972881979761164350) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3506557) (lf 936849882931986464) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 117659958689846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1022407285298987028) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 882782497342226444) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 1153024869840420902) (lf 5972893717)) (node (lf 1499191) (lf 14363033686) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 972862188551864346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 140747018076174) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 1153035866433257532) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 1035947767908483150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 1022431475763118118) (lf 811043) (lf 811043)) (node (lf 3293473) (lf 6494001592850987663380) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253511) (lf 3178845) (lf 140747555438614) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 9371765743541136310324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 882782499422896140) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 124807858061382) (lf 8523735143) (lf 8523735143))) (node (node (lf 936845489248256140) (lf 11543830572) (lf 140750642249760) (lf 936845489248256140)) (node (lf 1080961229026328744) (lf 1035927976699265078) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107619411) (lf 972858890016981012) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 7231916387398939181068) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064576834265106) (lf 16107217008) (lf 1153024870511509552) (lf 1270064576834265106)) (node (lf 135802102669479) (lf 126458467762266) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 124807320944672) (lf 1794139) (lf 1794139)) (node (lf 141304291885296) (lf 7674674275065304383502) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413531813) (lf 139646903238756) (lf 1153043563685855302) (lf 99517413531813)) (node (lf 1564735) (lf 126458065109092) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 1022431476434206768) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457325) (lf 7010591491709087449108) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8191291198819703324692) (lf 1204357)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 119854821310554) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3359083) (lf 792723697592205344) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 954875283268796468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 738668410858405902) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303419347121) (lf 6789041407241773760524) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243022085866012676) (lf 837768495663366196) (lf 828752497564123172) (lf 1243022085866012676)) (node (lf 33538930286629) (lf 1135009369000886330) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070630109380) (lf 1022420479572934678) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131065) (lf 1153035863212032012) (lf 8121131065) (lf 8121131065))) (node (node (lf 12617728148) (lf 112159112495180) (lf 8191201146618365050936) (lf 12617728148)) (node (lf 11511308765289750265880) (lf 981896874993238092) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 1022418281489170468) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 6493929535256949604372) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3342663) (lf 999881586956828694) (lf 172037)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 954873085387358340) (lf 16845135904) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059))) (node (node (lf 11611021453) (lf 3252619) (lf 855780690384781344) (lf 11611021453)) (node (lf 105015240155303) (lf 1035926878395613236) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 78071970103310) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 675616912067182604) (lf 811091) (lf 811091))) (node (node (lf 118209782161559) (lf 100064484425782) (lf 1153043561404153892) (lf 118209782161559)) (node (lf 103916265447573) (lf 13691191372) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1022408385213284378) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050138345532) (lf 7674521152677973508110) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122058542629014) (lf 14228168804) (lf 972878680756518968) (lf 122058542629014)) (node (lf 94905178115550791936065562) (lf 1080976068271964236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587351) (lf 792724800526483494) (lf 17114587351) (lf 17114587351)) (node (lf 3227927) (lf 936830091722489876) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3178841) (lf 7305739397988488773654) (lf 139271)) (node (lf 12550791339) (lf 981880382318821422) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 76972457984012) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3408255) (lf 140749836845088) (lf 2214731789)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 1022413882368851988) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 76971988221964) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 1736839) (lf 1153029267886997542) (lf 10268893333)) (node (lf 34638307581975) (lf 16107864176) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 140747823931418) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358953151) (lf 1153011674090078222) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013854883) (lf 1080983766262743130) (lf 1153030369009254462) (lf 12013854883)) (node (lf 68723570860077) (lf 126450683117646) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 1022439172344627238) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 747678908178284564) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253509) (lf 3244383) (lf 936833390257373210) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 954865387663999028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 1022435876628267088) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 94566926286892) (lf 972891874627551264) (lf 5570207763)) (node (lf 1080961228892078224) (lf 1135007169977974838) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698586323) (lf 1022439171136667668) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 8191147079233580695564) (lf 8523817079) (lf 8523817079))) (node (node (lf 1532059) (lf 1089656) (lf 882802290162434096) (lf 1532059)) (node (lf 100617327796375) (lf 139652607492186) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278171) (lf 124807857881120) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 846754801445732366) (lf 3260675) (lf 3260675))) (node (node (lf 810742502000967812) (lf 126452763656294) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216672815) (lf 1080990368634110054) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098343) (lf 124806381666352) (lf 8121098343) (lf 8121098343)) (node (lf 3260721) (lf 828743701471100948) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1153024868632461332) (lf 90119)) (node (lf 88858040197222780681601030) (lf 7527082324569524437036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 8855419057754612645974) (lf 140200551866551) (lf 140200551866551)) (node (lf 7584129065) (lf 140754334122032) (lf 7584129065) (lf 7584129065))) (node (node (lf 1646737) (lf 3424613) (lf 6936804518712649908250) (lf 1646737)) (node (lf 103915728511141) (lf 12080234548) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1022439170599796748) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 999917871176597592) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 1135001673023848492) (lf 17180622880) (lf 14161191059)) (node (lf 12282405043) (lf 119859250413626) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 82470016122902) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7305739392490930634764) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 16912449543) (lf 8191291214212866113584) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 17046683748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 6644531232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7305793436785970806798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3178821) (lf 738672804677025814) (lf 1335431)) (node (lf 2751782949) (lf 11543707692) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 1080990361923141732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 999900278990553144) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3375473) (lf 999889283538255904) (lf 11476885643)) (node (lf 34637904994347) (lf 1035926877187457076) (lf 34637904994347) (lf 34637904994347)) (node (lf 59929625468941) (lf 1022413881966198798) (lf 59929625468941) (lf 59929625468941)) (node (lf 1085498367919390896) (lf 5534689831825006821388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295441557) (lf 98964972617780) (lf 855774095328395300) (lf 14295441557)) (node (lf 93091568025198314593337380) (lf 9298140900131284402234) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070629994644) (lf 1022425977131155478) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007707) (lf 6493920524759159963662) (lf 1007707) (lf 1007707))) (node (node (lf 12819062935) (lf 117656804573262) (lf 8191210153817619808312) (lf 12819062935)) (node (lf 101717040857256) (lf 1144026463994495052) (lf 101717040857256) (lf 101717040857256)) (node (lf 1576312102422495310) (lf 1022424878559035428) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260687) (lf 1153003977911222292) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3457359) (lf 738672808435154966) (lf 1351813)) (node (lf 828759099802173604) (lf 112161863598126) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98530627489893313900199942) (lf 138001863434308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 140750105632828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 96763197653024) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 837769591484006454) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 675621314609987604) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 693631310576697356) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 102263507501114) (lf 7010591501604692099110) (lf 1253401)) (node (lf 134702322458773) (lf 14630469710) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 846761398985261082) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975676) (lf 792711602964267022) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 158331889188880) (lf 14228062215) (lf 1153043562746331192) (lf 158331889188880)) (node (lf 103916399583387) (lf 1035940072535146572) (lf 103916399583387) (lf 103916399583387)) (node (lf 14899937488) (lf 1022420480646676518) (lf 14899937488) (lf 14899937488)) (node (lf 3195163) (lf 6125057704176870785044) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3342681) (lf 1153022669743390742) (lf 335889)) (node (lf 1417261) (lf 981880384332185646) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 792710506875322380) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 999906876060319812) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 95666437472263) (lf 891817184522125344) (lf 5436219409)) (node (lf 97318524526761) (lf 918834387595395126) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 882786897469407252) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 7231862344203410636812) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 1089636) (lf 6936804530807277813808) (lf 14564139161)) (node (lf 105015777091763) (lf 14362116182) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 124805710135328) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106302) (lf 7231916388498450808846) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 131950321729636) (lf 1153030369411907652) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 1144046255204073550) (lf 12685107373) (lf 12685107373)) (node (lf 6912794663) (lf 1022420481317765168) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 7231916391796985692180) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7674728321559367811092) (lf 155659)) (node (lf 100617059377319) (lf 102266124582956) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 8855473100950141190230) (lf 12819292335) (lf 12819292335)) (node (lf 13282160192310947151912) (lf 855785090914435128) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 828747000005984282) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 12080414772) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1022398488803180558) (lf 14698504387) (lf 14698504387)) (node (lf 7584194609) (lf 17181728860) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013756563) (lf 11678031918) (lf 6789194542823244169252) (lf 12013756563)) (node (lf 12550856883) (lf 12483231802) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 747680008159674390) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 1153022669072302092) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 17046757502) (lf 1153043562209460272) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 139653412798566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 17180680224) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260681) (lf 891790797719519246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3293509) (lf 846759197344530454) (lf 1597579)) (node (lf 3288670245) (lf 94564711514156) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 138546787582052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 882808887701962812) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 882796790993436704) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 963869284357554228) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 882783598934523918) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 98962757812231) (lf 8191237164420267802660) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 13690847308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775721031) (lf 124804636835862) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 1153002877996924942) (lf 2056411) (lf 2056411))) (node (node (lf 14966841499) (lf 126452897726542) (lf 7674737348549831868472) (lf 14966841499)) (node (lf 101716906541208) (lf 8486466156383682871372) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114587355) (lf 972867686110003236) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 738671705165398036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3244369) (lf 6789194535126662774806) (lf 188423)) (node (lf 3959808043) (lf 119858445107246) (lf 3959808043) (lf 3959808043)) (node (lf 127008023060679) (lf 1022395190134030348) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 1022425979815510078) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 3416479) (lf 855785088431357984) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 112162400469046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 81370504495124) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056439) (lf 792710503452639244) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 102263507681338) (lf 1153022670817132582) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 983118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 891797395259047962) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529118) (lf 891790796242812942) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 158331889188880) (lf 117656670470230) (lf 1153029269363392572) (lf 158331889188880)) (node (lf 9224227824150620029082) (lf 1080981565829988430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 891803992328814630) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 738671708923527188) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3473755) (lf 7674701301061115166742) (lf 598057)) (node (lf 33538393350157) (lf 7527091336166825705524) (lf 33538393350157) (lf 33538393350157)) (node (lf 663625) (lf 846753702403866636) (lf 663625) (lf 663625)) (node (lf 8523751535) (lf 1022431477910601798) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 11543085061) (lf 891820483057057824) (lf 11879456909)) (node (lf 132503030833321) (lf 8486466144289054965814) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 936830092997951508) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 1153011673955860492) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 15436128358) (lf 1153022671488221232) (lf 50031738707979)) (node (lf 105015777091735) (lf 138552827412566) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 124806918242336) (lf 14564368585) (lf 14564368585)) (node (lf 17249067261) (lf 6936804512115580141582) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414894044227608580) (lf 8053882887) (lf 1153043563551637572) (lf 88255274414894044227608580)) (node (lf 16980091061) (lf 1035945576267300950) (lf 16980091061) (lf 16980091061)) (node (lf 1108016365720846534) (lf 891809489886953520) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326247) (lf 792714904452071444) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1153030366190682132) (lf 548883)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 1144019321196298414) (lf 9372026971011221946454) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 893027) (lf 891813887933464632) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 3260777) (lf 7674728324857902694426) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140427) (lf 1022401787338113038) (lf 51132727140427) (lf 51132727140427)) (node (lf 141303419363505) (lf 5534662810227242549260) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182836929063844724740) (lf 95666437914670) (lf 7674638258362913259556) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 963872580610670650) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 828744801452490774) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1153025967607234572) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684796045) (lf 112159246549068) (lf 7674692312553558081592) (lf 12684796045)) (node (lf 66524279136281) (lf 16912449656) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 792723701014855716) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195149) (lf 140747018567694) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 936831191234117654) (lf 7158066364012550996100)) (node (lf 401449) (lf 1080958476085919788) (lf 401449) (lf 401449)) (node (lf 117111747322053) (lf 137998105337868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958115) (lf 936852083230507068) (lf 1958115) (lf 1958115))) (node (node (lf 9731940491) (lf 3473779) (lf 140748628738080) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 98964100382772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1022431474152505358) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 837769595174993974) (lf 1153035864822644772) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 13691027532) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641470487) (lf 738675007928172570) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020088513050675347548) (lf 6493929531958414721038) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966841487) (lf 139646903238734) (lf 936849883737489464) (lf 14966841487)) (node (lf 34638576050203) (lf 8855419052257054507084) (lf 34638576050203) (lf 34638576050203)) (node (lf 2089183) (lf 1022439172210409508) (lf 2089183) (lf 2089183)) (node (lf 3326229) (lf 846758097832902676) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3424599) (lf 6936804516513626652694) (lf 1237127)) (node (lf 12550774955) (lf 11677925422) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 1022399588180606988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 1022435875420307518) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3539325) (lf 972878680487821344) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 119858981978166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 747678908648046612) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 891789696731185164) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 13691297868) (lf 7674701309857208188966) (lf 3825475609)) (node (lf 34638441930791) (lf 14631469146) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1022435873004388378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 6493992582353198022670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476967587) (lf 117656670634070) (lf 1153040264479834172) (lf 11476967587)) (node (lf 1548349) (lf 1080983764853276750) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 972868785621631014) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 6789149498030877360148) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3244381) (lf 792718200034033690) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 102266661453876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 1022439174492110918) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 918828890909671468) (lf 936857579513495584) (lf 1204243)) (node (lf 8855234388183685070992) (lf 1080963973644058678) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839151171) (lf 1022435872601735188) (lf 5839151171) (lf 5839151171)) (node (lf 16443416757) (lf 7305703363693911605260) (lf 16443416757) (lf 16443416757))) (node (node (lf 1270064576834265098) (lf 16107044871) (lf 855780692398161968) (lf 1270064576834265098)) (node (lf 135802102669463) (lf 131956025983066) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189267) (lf 107758783856672) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162371) (lf 828740402936217614) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 139647037456484) (lf 140751447752784) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 131955623329892) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 936845487771353136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 7305739396888977145876) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1153035863748902932) (lf 1335429)) (node (lf 8486322021408760414342) (lf 119858310889516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 1035947769116541018) (lf 13624713411) (lf 13624713411)) (node (lf 1007727) (lf 972878681226281016) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 3391851) (lf 828752495148040224) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 918833286741590068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 7305550241306580729868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243022086067363844) (lf 12080685108) (lf 7674692301558441803812) (lf 1243022086067363844)) (node (lf 33538930286613) (lf 116560715612218) (lf 33538930286613) (lf 33538930286613)) (node (lf 972894631594852500) (lf 1022421579084578838) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8120901689) (lf 140746884349964) (lf 8120901689) (lf 8120901689))) (node (node (lf 12617728140) (lf 112159246712908) (lf 1153024871048380472) (lf 12617728140)) (node (lf 11511308765289616048152) (lf 112156897558604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 846766896543399972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 6789077440436839301140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3375437) (lf 140747554947094) (lf 303109)) (node (lf 12416524455) (lf 7896017207143898185774) (lf 12416524455) (lf 12416524455)) (node (lf 954875284410613892) (lf 137999715950628) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859787) (lf 103360737542204) (lf 1859787) (lf 1859787))) (node (node (lf 13758505101) (lf 3375481) (lf 882802288551657504) (lf 13758505101)) (node (lf 97318524477583) (lf 9298194940028278063156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 124804099964942) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 6051207673089068548108) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 1135007170581987382) (lf 6789194543922755797030) (lf 12282159251)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 792718203456716826) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 675618015605342222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122058542629006) (lf 14227898375) (lf 8191327247407931654200) (lf 122058542629006)) (node (lf 94905178124557991190806554) (lf 112158239916108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967054545) (lf 1022413883576811558) (lf 14967054545) (lf 14967054545)) (node (lf 3277079) (lf 972858889278324756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3211609) (lf 7674674279463350894614) (lf 204807)) (node (lf 11745452171) (lf 1035923578652573742) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 124803965255692) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 972885278296047684) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 3441023) (lf 936852081955274784) (lf 3288473613)) (node (lf 62125695672337) (lf 12214796342) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 828743701940862996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 999876089398689804) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 14362001413) (lf 7674737338654227218470) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 1736824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 140752723329050) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358887647) (lf 7674593210272011567118) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013887651) (lf 119855693889626) (lf 1153035866567475262) (lf 12013887651)) (node (lf 68723570810925) (lf 131948912345166) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 140752723427366) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 1153012774004375572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3277151) (lf 140747823382554) (lf 1384581)) (node (lf 103915728511147) (lf 7896044232040197341236) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819716) (lf 972854491970469900) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449731119) (lf 124808529150032) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 114355383959584) (lf 1812127763)) (node (lf 1466419) (lf 112162668904506) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 140747421278228) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 1153018271025725452) (lf 8121147495) (lf 8121147495))) (node (node (lf 1794203) (lf 983047) (lf 1153029268558086192) (lf 1794203)) (node (lf 105015642742935) (lf 15435874404) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 114355853721632) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 1153024868229808142) (lf 3293443) (lf 3293443))) (node (node (lf 810742502202318980) (lf 1135039056419192944) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1432179320012849198) (lf 126458065256550) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7584145481) (lf 1022439173015715888) (lf 7584145481) (lf 7584145481)) (node (lf 3309873) (lf 8191183112428646236180) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p37720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c8a4535d8d0217c29adc5bd25cd4d6627e8524a6af0c3c1c3535587ce0a7a444c8af11114d4e9a784e2a6a3214445287d28f1b22f43c68070a69f214c0e388230fad4c86038932103cd4d3644388c511a14d2e0af808e857b0af410e53498a8215140e0534790ba1ee646387b89167233c45986c2a68b4d0c50783db14094d0e1ee83df14ed1e3e3c78070a683071c996d32d0f791ebe46487aea67f11a42b2533da64e1e2a99dc7d1039d1ea63ff88810f5149ae07c81328f2f49ac3cb533989de023a99bcb9b07f62962995d32b173520264628808a66b1bc4999c8c5116b22d43614861917a2182998c7cd0f43231c3d0532f838e2184996c8bd0fa14cae58883f915c14ca6426932791921e5a992c143071523ae1ee83db11d52f362d085a317994c8e03881e926431f6c3c5478f8f1e046445287b2a63f159493ac07124ea218a98ec2f1011d4c6e02a82d893ef05440e347dd917a1f724fac9f513ee023a98cc0ed011d4c5e0b3808ea62b196c510531385d2483634282d48a4f1cac906451f8a3e1b2c29352ff8e5e16442c7863b25fd4c46212841d0a394c3e0be921787ce485a986c317062a4aa2964c72907f24b22128c24d04a2079a941c72b2505215e4628856a61713f42c6530991062122983d1ef0bbe44f2982c66f0b421c1c95c530381e6023a40ec8251039223e457888e8b731ca41fc85b891b3236440a87518e4a1d4435d83b8a60348d446552ff8da61db297ec6310c5a104c8ff528d8ba24a3297dc7050cea1d3a97cc63f0dba164a97bc435006d4ab612283aea413122c27e8592a40f1cc490383d324120c5418b92aca5eb05c4979c7cd0f8b231c3e252f18fa64bbe93a8070a40f1cc4322826104c6481a976c7d1101b22f440652eb90ca20464408810a5b3159c96c52e98cde1d3a450c8a10c554b9e3418764a5cb1a1416852e38e221d92955c7310dc20c5418b92ab0b292336398858f0dc20f523c1c78311994b8626b8692a5bf0c3c94852998e4e121432c92988f0f1e1c4658738a5bb097432352db8e620974205868b0eda1b541ea52c582fa4b1296cc4fb0aa54b5e36686e10a414b56398825d08161a2c1e686d50ed94b3e33492cea5a7156c29052d184ae0f9c967c0c1053921a646d88688eab1c943aa52cd8de61d1a965c67b0ea94b263848752a58f1bcc29052878e620c3c94352c58e620c3c20283cea58713fc280803685f31cc4206876c85eb0be404282f48aaf1c640a1838e8aa3155c3698550a58319f4392870907fa1d4295fc7250e0a19d43a845e98ba217a295ec5670b8d4aee2eb85db04394ae644f874e913b1e1c44e862aa56f18ac46588db113921c6331925905320ba410e47858f0a21c295ac6590b2e4ace2d1872525621cdc465878710d2236491252b18b46121c33d87250d5e1acc3a792310b094abe467886aa55b1244955c48f006d4aa62468489006d4a9e3a79231a46221aa446c88d11bd4a962ec85db006d4a8e38385a50e9d21064578840a54323843a7529f8cca1d2294ec8cd119e22a294dd20f114d4a6646e878310d623643c388cb0b2e1cdc3598584a52f19bc94ac7250ea14a4e0ee830f04454a4638c814307114a3e93e88d8911b231444642b784960b7415b43a9875218aa946c4450bd14a2e07782faa51318ac43788af11414a1e20283cca50b030414f45b9860a0ee2281c5030e3216e40a185588e9f1c943a752838de61d0a41fc585095621a446d883ea503059c1d7527f90d249f646d88ca85731c943ab927d05711fe645787f8a4fb1fe445788e0a4f70404096527980b2086c344923ea4ef0e74038880f24eb22943c75273883a11521a9c047047607540fd434986921b341a9527186e20eb2937c15101f6045c0e4926d8f5e49ae46487ce82ef140c2c7417582ee003c0ba410781ba0712082c107020a1b8a934c3090799499e1838388a4071c5c901526588ea13c2931c237047242e2930c47108de43f292fc04502c6023a92ec1d503f1495e02d9256a4b7176421d5259847a08ec14c50ef88ca11ac87752578846114a92ac1db04c9494e237846b21e1494623984750975493e39882570c8d426e11682332135491e02c9246a49b08dc119909ca497016411f808ea49308d41cc4fb7832206547db5247843e00d422b52458d22440a921c28b05f949062eb872d0e1e1b8a3edc8c90fb548fe11d805903aa087a91ec2bd2477016411e82209067231c419523989ce023a91bc5b70b91210e421873f11961e1c40a88b10772189c36148438c2e186c36183b9116a231440c418d908618ac3c288a2831306240c68036a46b236c40a52338e4a0c1438483bf243e1d42918c78311b948be0a181c2a40b48142ca521b8b9e1bc432b921aa45b050c2a9522b86120d42914c7190dc5489e095819ca44b1c9433d84870e9e1ae42c252238dde196c1ef8738a4431c943a987550d5e185439c521f91ba205e4678816a43b0c0c1dc521b83ca178a90cc72510d221ac3c387831196237439b86150e9d485e12b83d0a42b1e84463884aa4271c9433e824b0ea2227e31588dd0753233c44f43a7875202241d352118dce196439c520f91b62362906c6f30e95482e3c288e2a413164c37083d2a40f164c902c5090a1600da901c5d70d1208642fb52018846116a8ffc7130ed947f6041808905f9) (ReplayFast.packedGroup 6 0x486690c85850c32188439b928f0e9d4f3e412884ea79b483c2c286210e9d4f2e8da853520cd4f269478738a78f1a242f753c583b207da9e1c0ed05a94efe1ed93bea783107422952f782560c2c97b8524a77f1ce498083baa77b110c2f753bb8d0e1c3c23b85eea7731a1c38785eea76f13ec28e53b59ef61c7c7ca53b382c60e929d8d2af0b094ebe216883100e14eb645988dca7571e1445148c18f0623029d4c25707a54e9e1f183d2a74b09141d253a38a76215c43653a1845a1e329b1c25d0799161e9b0858685cb1e2c3ff82e4a6c349fc39f535b8ef21e8a982c6330e854a1634592e2a4d7196439b52438dce48ce32c8597244a49fc39b522d8cca1d0a912c4f50b2e48762428584a40b121c2c24845908a236e42b853a9193092c45048c7883a115a462c03b26c1230e3929304907f1c9c41f48438e46210a438c05910e10ae633e82b8917b1cbc90248bb8b46489245cc3f9246522de38c922c91631cc49b148af8e524872456c04f24d52296396935a857b016415e4251807e094215bc673056d225e3349284912b03bc92141ed807e07b20f4c03f03d107ae01f81ea83cf00fc0f3442f808210ba216c041085910c60208430816700ec05940af807602ba058c03b016102d601d80b4826b013c09a4133809e04ca09bc04f026d04c60278130823700f408d40c7809a031a064c04d0191032e02680ca84130144104420b80a2082a103c051040d047e01e811e8867010421941ef807e07ba106c0510419047601e811c823300f408c444980a61122225c0530895111e0298446889b014c22647538e4a1d4a3c8c8db0f211df6452877c905b229441647eb914a1faa3efc8a50fbd1e6e452879a9107229444b47fd914a1ff23d3c8a50f4d214645288509073229441c477b917a1dea41bc8bd112920ae45e882a8fd322f43f447bd917a1ef23d8c8bd0f61209645e8836900b209440247f7904a1fda42dc88310b5228645788a0913722bc4564887918a230a401c8c5100521e646288869047208c43c4831904620c244cc8231135219e411886690a7208c429483d904620f2440c8811131208644088208fff22043ff47ed91021fb23f0c8810fc11de646487789053232441447c791921f1a3bbc8c70eed21ee463887a903f231c40f47e5918e1f92361c8bb0d85228e45c86c28f2722dc361479191621b0a315c8a30c5501c63c980708f171e4403847898f1601c23c0c78900e100663c080188efb1df400c477f8efe00623bdc77b00311de63bc8018a73f078c2f148cf91ca1d5a435c8dd119e21ac2c552cb8e4a4b2a1dcc72907710efe39483be87771ca41dd43bd8e520ef239bc7230e6d1cfe391873e8e7b1c8c39e52118e4648423abc7250ead161e39385868b171c9c2c545858e4e16122c4c7270b11178e2e785e2a71b016c9c653838bb24e0a3b3c72d0ecd4d762eb935ca5a319a496853758cc24dd290bc731242d4c3e398930ea627094c98952e78e5a4b9a971c72d25c54a4e02c9292a4f308ec93c52cd8e564b3293dc04524f549ce02d9272a53f1cac94f52a38cf64a8a0bbc72f02ed49a63989268a4bb08ec92e421b80b2086a10ec0590439087e02c821e84470164111445780b6115a22dc05b08b5115602d845488a7016c229445980b61162900c05b24011da639687688ed71cb43b547658e5a1d923b6c72d0ed947fe39691fe8443016411041f9808e07e22c8c72f0b21163e397858e87ab1cc41ea45958e5e16522c6c72f0b19164e3978592a6171cbc98547478e561d1a0f0c5db03c1109e2ec842681a3015406845f78bae17da0a2c0570289030e02180c2825b011409645f58bae17d22f9c5d70be517c62eb85f08bdf175c2f741f7808e07da0ffc04703fd07ee02381fa83fb011c0fe443b809210ea21cc049087110fe024843e887b012421e4441809211021e6c73107990f3e39883ce87a31cc41e843d38e620f4a911c72324451d2e395874a8e931cac3a447458e561d123a1c72b0e854e2e391938a984b1c8c61252098e5e48229c0c04727014d9e3319366a5f31cbc97c52bb80b24aea92dc04924b53bbe137826b1ddd1dde3bb8018a73b038c07390d4a7370294323411780e2045c3d7878aa7332e4c52c82dd14514e5e22b85d9084a1b8a9cac64104c6098437185078a0a141c01b53938c8218fc05592a4a72300cc0158492a71f00ac286520b8346067404d80c290931c9433d84d10eae482c424538d884611529c5c7270e522c9a9c4c65703ca09d29c3c30f080a155a612c7270e4a30929c2c5db0c8207ec14d522d8b6a48b28adcf85055a456a9c1c47708f6109a9c0c077004e07ea3c3c7230f0d4dfe9078884a6fb1bb49bdc24f26f30fec33e88d98e46236293bc15324ed4dde37686530e731c8c39c47f5915e1fd29bac043009213a4261537387220d2239dc7230e754876127921ca6e309fc323536f864242a293ec6810d49236639c927d11b1211e4578846a6db16843a74815808a010c0d147878f0e20528f3c4c112ad45768ae85e723cd4dae394824f07ee0ee29aac043008e4d529b4c045008e0c241f18350a6cf010c02382e904a60a6a9b2c63d0d5122d646284f311694cf699e8070a6c70aec16083d4a6c301c499e80b4a6ab095c9aa535f80f601fc17947678d061d9a8a4c63d0535442e02380492216)) (q (ReplayFast.packedGroup 6 0xd040a2815f2a8d0d0608680332aaa10f47c689c7137e1c7c2ef8f7b06823d72aaac0511ec60eacaa3555380a63e440b0954caaa30c842ef892e821b014c7c8810d2a9f05842a2954d88ee15ca2a6c1450066042c2f68456821b04347aa45498a921534371410d821a4cbe0298f91198633142a685490dc614a47ca80511ec6002402e805f265e1c7c7bd83ab06360cd4797954b839a1f3caa0c7af02354cbe02e805f00c64cbc2b1410d9f2a01447b180531f22017402f80612a8217b4086835506e63dec38f839d2a93203499d410d998633140288f63021a551e7bd95458e3e271aaa1c41d087904360af83ab028a0c3408686e2aa8301447b180531f22331466188c71f1a550491f8f5d0bbe26faaa0c38306fa1b8c212845aa93f022c0448457248e10941c1949eaa7f08fc10f553d80a63e4402e805f00c605142948545038a3e543e888610ac149ee0ae927aaa7707540fb55398de648b2a9bc23d0be954d618a8261079954ce334829eaa631a7c34c86468387015c02a81c2917b4aac45e448b8916164245ec18f117a0f52955c6e1255522f6322826104c622f2a97c4f50b1554b620391feaa571c2494a5529848607faa14c5d70e2a50a23e5c7a70f9550a627d9428a6c348942cb93608d5b4f243a746ab8d5a18b435555278cc213a43514589a4fe1622a92c3010e1a1e42a91c47508b14aae2ca849125554db6383936ca8571cc4a1545ad903a239494a41778b5a05daa90c24105e5547e186810506a1547694a862307711e4e4508792a8a3514494a551b8b5e1d92a8cc3010f21545e22292a30b4a2384a8ac8470999544e39687132a230c1c371550f849a0ee2a86c4851185542e0ea821aa7b31b84a7893d907a55426245848f0875541e9079294aa0b0c34090834caa070a8414e81f304b200daa80c4fd27f153fe37783db0e714a6e94d874ea73f10a49cf54fd88260512a7dc2b5040d53e606b81c4a9ef0c840f354f5828a042e086810b0dc553ce41e87aa8987537c3c044bd898618cc25e534f81ca4d3c27054f1862a09841e954ef823653b61cc94eb90221ed2a74c7e1105d539e2f38208a9cb00d421d54e381ca4ceaa70c00701610eae0af823f06e60eaaa6fc7b90261537601d80e10f01536e06e803b009e03e43c754d98c6a191425f54d7a65e1582a6ac33f02591f0e41e87c28fff1a1c3b642e38f161ffc17154d3885a5346418879ea8770224a1d54cf8262005410354cd89fa05fc2c754cb89164c2aa64c6c50da614823b5c68b082a1daaa63c62d0c7612faa40c57b2901531641887b6a98717e460854c188ca1e32a5fc08d05f552f638b8689043217c2a5dc66729731bd43a554b7895e12dc323438d846200fc027814d25dd0e161c686d5070952d60aa80f90a6a04d2a59c71f073552c628785150dc526ee0a480f9023252b406449a39346168c4dd54af80ae01540e0546981d251a2a56c7b10f49043e08786e2a95703e408c54a983b207eaa53c11b001e02baa4ec06d00d2004400a949ca94b0d5410554a38a8a4f02a50c37706d61b8aa4fc37d0dc51e763f0879ca93b02bca1e8118a93703ec08c487f8f4e21faa4cc54b08a5525e3dd87af0231525600780b0a92703e408c87ad0f7222b2a48c06d00de07aca44811ea91f07aca46c20b29171f943ec54898fc21ed2a43c35b03a6082aa41c0932905521699387a2a88f046ca238132a9070324a4187a28f9303fc0b981330f7a1f22a41d3270161520604a80af02e61f143ca547f8dbe1b441c547518e5251f4450881b11c21d42a3ec6b70d7e51ee94a9479a43e0ee2a3bc25727520f9c1848315053a0a7ca3ac24103f551ce37b812b069a0d44a38c24303f151be97780710f7e20f409a8017088d51b69a28a9728d728a41ec8b10a8d3026406153e38b424f8aa33ca2707ba2c3aa32c6152529518e3c888be8d771aec1dc546181fe04c2a2fc0d901ae430aa2ec0970191516e07280db1e8d3f2e01e8041007e3f2aa2cc16306a1515e73985e71bb151562838552a8a71b842a948c788e6231aa28c88711bd513e0e981e6a89b0a240fc544b888614f2914c731061e48a2a1cc30f2871512608d94478f5e1eeaa22c67d0ead510e4018328a8270974a09544184664bbaa1fc6e70e7550f63cd87b2a877020c17d5439880650de12e83d4a86b08641c754338cb21cf2a18c30106c150be12b83e7079950b60f1832ea8570c3c37154298dee1b8aa13c24907a5509631483bea8471aec3ab542187b622baa0fc67d0ea95076188821ca837094c14e541981ba02d2a0bc1e5064d5056345840b0ed9504e1f19268a8230f8c1e753f382564fcaa07c4870cfe134aa06c737251e1d4a312c6250b095016377865b2809502e04c8036a813196c39b54078dde49aa9b0c65926c150161ef873e879f0c241e748c98cfe2322a01c6ef0e7550063c888caa7ff0394978d2f103894eae27a93ab24494ff6322829ca7f713c42e353f98dee04ac29053f78876147a9fac4fb0a414fce37b834ca7e3030409581a2a7df0c241a653a987ce4ea29f6c7af0f11481e0c29206a7d7122c9e853e98cce4f9e1f8874aa7cb0e4439053e38dfa1b9c90c53e191ba1e0c39b53df8ca61bb439b53dd84ae49a29edc26127b3098c96153d783e60a629eac42108714f4e38786870ec94f4633480c1097d) (q (ReplayFast.packedGroup 6 0x57ee25180b0abf3128cafbc095016157d60a895daab93213c4268825264e5724af9c461088d57c60a59341026555b627e8592a92f0524a4b956cabdf035424f95ed8992520aaf5c0932bd3035406455e7812603544dd55e588ce574caee55e38f5e5772af0c16724950dee1bd83810dc5577e23b8452abbb1f3c0e755db81f2561aaecc49d08594a1e12b9286abaf14e4223437186e20d9c37155d58812551aae9d3271052572aae8c7130ed1573e27e858eab9b52840a255cb894a10b4ae4c0130161571e02994c0ab8b076418c55c38036008c04755c188c2131427054a7a64e529a924c153063e4924a75d4eb023d005e00b800f094a534c05855bf894a02c2adec04f25e156ee20f843a911722cc44585e8ab73213c42687b1264e525408d55b780a6106c9d7549d80de09b4a4e81e90fba1f7c3cc87b3015e003c08c4343825a0cd41a186e2ab6b014c020845f25e156ce0a8949aab63027404f8646ab5f00f40e787cf0fa21ebcad6c78d00120462975c56525d60e7aad5c4c9019156a607280db1e91569e15a80c6aa7708eca9d55a5898e0322ad1c2ad018d1e3e01e878eab43117c20d8447085a20d64148834ab3f104c20a821aa9771b9c39c43ed87da52ea161c2bb0586191aacec5350265566e07884af013e030a3cec0b30f3a513aab5c0fb0642046a13ec22b2ad509ce139861b04f9566602884650bce1e2c3f6820aab2f00fc0a7804f08e25102acac14b01fe4d04098559381f60d1e0aa83470231564601780d0ab1f089c0e981eaab1b0524a49400590724bbc0028446ab17038c978558981460aec0685587838e49b408c558588e64f02ac1c2bf043a00b40685581808211a4977557f812e031aabec0a1254955d63209574aaf7015403982d905f555e602b81091c1705ec9524da19b423674705832319c155de06b8cb6aaeb0a7ca61829caae71a446c053e78cce1b249f34bf58bfa2fd2553c5e7154d55c618f8153023555be0a4956d81f204c2ab5c357073152ce2fe8b7e97fb175c5fe94b2aad317e45e34bfd8c062ade2fd8bfc956b175c5598ab70bfa2ad2ab3c323289d33de0ac815119ed55961b9821eaac71ecc08c5561808e010c14f555f81ba557604a80aea987176ca3a4c158bae3054a618c0c95832b0455e4da19b42339418e8cd49b430c7c1908da0a8b30e9ca2c83acaab708cc1168d94aab311bc2358e5caaaf00fc119846f00a24c860e9932097e32fc43c4555581ba039463e54a78f5e529a5f8c7af023d2fb65f68bf0aaa70cfc2f6555180a201346515547813203424f7c69113dd36fe11b822d1b7d331623b8cc4aa8b1efc099553d9142206c1de4dfd810a020c1d74c11811602341d74c0f8d2237f2605c5d7181630443018c0ea967175c6018bab97f217e45ff4ba9975a2eac2fd8ba8a68f04cc9a38560a93f17e45c54ac18bf22b0255dc5fb15754cbe06a92eea4eb037404a8f95815e3e463cb81c68bdb176c2f64f8da46a20027aecd451a720c846664f418bbe35e2744c14b026520b641687be97df014c0278d2697db175c5f785fb17d934c636886dd0bae176422a8554998b175c2ec854108ad27be15682e2938f11e421d49bf85de1a92499c35b1a1124ae2c98b78868301141a0490580e220c421945ed848607ea2a6cd6f1ac60c84668444f9cee3a2429a8d308683040c04d92a485ab19bc37e929480bf013c02f8f4080c749d42b040618c5a18d416a405f80be01447b183ab1ef6330c66280531f2201842f6844f0216018c1a98f5d06823e542a6871f126627bc190831d03ca3cbc7bf89050a260f9c371837d03ba0c621a0c0511ec6017c1a98f5d198633140298f9100c217b4227810b00c604341be86e3296214441a0444f80a63e440288f6300c217b402f8063198a330c36683ab06a63dec7ae844f1f2a52c428c83419f1a5544797406180be018c0288f6300a63e4402b8cc5198601841c1837d06e63dec1a085450a923e541a9844f1eb90d067bd80511ec6014c7c888c71f1a24ac1a98f5d089e177c7ca892f0a320d02495c0531f22231c7bd80511ec633149cb84771f2a0d4c2a6cf8d137e3d72030c0511ec6014c7c88cc51986018410f803103ba15342a4949f028915360298f9100a23d8c030821f006204347ca923f1eba017c03183ab1ef6113e4df871f1f1a24cc28d834186423cba086c1610a8a0512030c0511ec648fc7ae80531f22023404480611f2a151422b8033028901860288f63047e3dec044805f0e3e24cc1908f2f020254f47aa405f80a63e44031805f0dee15149978f5480bf25fc02f815f02c24ed202fc05f00c61bdc0288f6300a63e446628cc30a9a0e0c1be86e309fe114a02fc10d00a63e4423b8f9508e6022c03186f7063601447b1800900be01847978523023613ec28087b5028a20441aa837329663dea086c12b00c701447b180531f22018c1b98f7b2a9e55147ca4063821a3cbc0298f91068215147ca80511ec6018c49583531eba0c841d58f7a80c714a4004805f00c60c6c08d83478f6e219c2b0410d889e014c7c883410a8a3e54086927b068e0d0c7ae8f7b2a863e344dfc71f0bbe27ba227c0531f220d042a28f950a5201447b1844f08e648fc7c68f5d0bbe003402f80630ac210c441688628683554c7ca8341011602344e3871f075a3dea1a0d5531f2a) (ReplayFast.packedGroup 6 0x5c162d8970382fe122ab80d46903354bfe0bf92feadef03049ee96f6ad430c2cb5056ff8d0e1c3c2f856fd88f610e2b7dc78d29c55be605c819ea7bb0fac09293dcadef19a431e94c72a6655840fa9238ad430954b5056f58c66191414f52ff8b5e4bfab79c04700860a5ab78c68b082247fab77c2010be15bb624c86929783193c3258bc0a8271024a0956eb8e2a4d72b74c08901060bcab73c0ef01855b9632e88a0adc7091417956e1883e124a9eec0c103454b861f093dc986b19c49704c31810a020c1d64c2d986a30b42fd8c30adbf180c61956dd896212e43235437881650da8ccc5c123315b6e3c88884adb318b4b6bc63b09755b5612283acac5758ac1e95363834603bc905440388064d8ab69c41f08715b462049268ad9f059409656cd80b6114401b56cb811a15cab64d54d0bdd5b0e0be85b72d865af2a1ac717286946c68df90610a7246c2b63c0f305f9308e0c78c198b62233646686450b212fae6118beb0b3e306260bc59f182d5b160be83d0ad8718f48ff56c181d60bf245ec17d2d79228e0c785b11179222e38685d1088a222c451835d10b7216c29e56bf82fa50e2b5ec30f080a0f52b5dc25d08120f529d8d36d09ea16849d888dca253198c3544f17a25209c478b53d784aa4f5ab5cc6890be149a612e9268a50b16cc94256b78182067ab5ac68505d25ace33186a4ad63096c10981e0ad5f188c94a56ad8b625aa2b55c66309d2030444b84bf03e64aa2b54c5090312163c2c8850b092200dab53c21703c11426284848f0b195a96023807f008a01f41d68348ad4751641a556a183e607824e1c5d713864a92b4fc17d06124ea29cfc4e90182536425e939f112d48e62759238ad3b198c12b8298ad371ba43768c04aa7b1ca4a9e56998d0a094c174866305a20d4c14c567b9196188cb3d569784a6198c32354758cd254cca3a829c8b0f12142cb8586ad2b0f7c12582dd24464e243fbc7f711ad4f269e49294a67313b499c5693a9fe4c04a10550f86060f64a874bf58c062fd2445c5d1111556be0a895aea5d7056c975569188f615ca95fc725257d4f8632693e0800b118c002568f82b2535aae4c0e12b9156de22f95b68f3b089c3ce5599845a56621a1c163068555ee03b957aab0f0544ac354ef82a653ba9cac73127294e5e02d9396907f121441f45ad8e1216b2a68c46729a151be0ad946eacab11c4b2a564781aa591aaf6c0dd2bd957c607f95f08b53025c2d4482d88c620b2b12c6fd2c49574e06e95d2ad1b052c0e354db8296536aa8bc67b2a2d51f630e947ca70b18bc9c2526f807a49baa95c66f2a5559462389650ac97054cb25564188f25902ab5c1532ad5583606d960cab4b036cad255ab81b656aaacec14f2b39559e1139566ad17052c93a558381d6560a4dfc663137d5a260a88118a9070354a4154e7845a539aa7bc23129ed59ce0779672ace30584b3854b987de52e2aeac0e92ba9513e113944eaaeb18bcaba54d582c65352a4cc47529315136120944ca8bf036ca2f545b81ce516a456c1491159229638888a4857b08f415e4895848a2252b43c77305ad542e11d950aab1303acac4405f809a017aaa1c4732a85551e07495468fff1c3c3ff56858cca149ab41c475271949e60ea9278a4e711cc939525d808e49722d6c3f90b5a16e295fc5d1113e4afa9f0d3e12a5558de1869636ad034aa4986818107a559fe27a87012665506e174941aacfb207446b873aacf748d41dc56798c2a186ca3d56778e2e17da98bc245262d59d621d802f018559ce120828905f907de12081f6ace3151c0a2566f9166201c1af566d88da039c3c0566b88fa15cab34c6650e95599e4418862a9a3038424f843329a202d2b32c5130a361b8aa37c71f073904d604680870512513401680c2800b014c29a946f000a000c3df8134acc70234045821b00620512b30c04f029e1e32b2fc08d010e0bcc34282fcacbb08b42ef965b83a607a29cdc0eb01a256249cd56598992032ab2bc0fb02aa0462b2ac23902b61e32b29c6630d4d59460ad871f0ac90036020882b0f1a0034216564f8002000c0b9564d8f2e041ab25c321023d59269939616ac8f1294a415645855a55fab21c62d0c7a0a623eac7e10fa9527603680692939590602480f1096a023cb1fc029087558f63fe87d2ac7703b4068561b81e2586ab1cc0a9014e191ab1bc30b006d493e9d4924f2c6b060c0c092a48953120c254529da53a1a4ab19c5d90bae1b74368854f2c6311d422a562f81ae4cea16bc65f25050b3e16b863d059d58b62029410ac5718d43a548e591ca1d529b1c30f26c558a62ec843cac4f1934a7f56258dce1ab245cc24f1171588e34085eea92f03e4a4b562188ce106c26295d6ac3f0524a5555c9ab821314ae4456390c6158ab0ed3272bed586e25a80c28223177c547410f8222043ab0cc4a32c2f024c06a80b085070a0c32355f3898a57cab0ac1d3040d584e020846725dd0076012801d02ca11f404756119f2202c2b07c477011d583604b95a4ac17052cade5609907a01c2b03c7d3038d5816235878cac0700ccb0142a190220e7a14bc2970c6a0a82b01c54508a552d63e1844a905b106ca5a882d086120d622588350861485690a84e2ac0311d422955ff82ce0eb243fc41d08e610e22d4c0db099215ec064887f0b5157f6070849f0161)))) (q (q (ReplayFast.packedGroup 6 0x4b249b9c6f70256173c47088df1112221c99984f327f214942ad842926e558f6b1e81c4a6e7178c39081e326e54d1e0a7934686cb0144027836482531bdc28e8521086e04a2c08c5210a4a15bc21d5425a84a162ac06c67b14b95cd632c9734ad5f173c32a980ca8cb10ec292540d8cb2165ca06926b28ca1604465920f246a5abac07c3dd25a56036394867d049e2282c05c6f50e8d0e5e1cb839525e1602635e8583300f1ca412686511141484e2429212b00b11ec29258038cc213a4b6bc47b2dae549abbdd7e70b465deabf5c05702764ce2bf0c17f0b621244ae797e0825304a4047547d885214922d6c3d70b5a4b4cbf5947d2fef5fdc54b547d87ae0fe4182870328fa2024401947b07261bac194832706c20d7c11697f50f6a587abfac1d32fe96006238878cafd70f5c96985ad2fd55ffe129868505d20b42bfec4fb0ace4fe2bfcc6210b155fde1f58a28afe713ec2b385510aa61b1438a92730a455fc62b385c8a5a71c0c37397c48b5b0fbc2d692d30dd65fca2d6d2d30dd60f5c12685ad0cf60fbc54352d387ae0fe4182870328fa221c40186c309e65fc437997f707264b4c19457f7aff25fdabfdc5b12b9d5fe6bfc83d7049a16b433d866f16995fe6b4397f0afef0fbcbf9c3f114095fc6bf897f2afeb1fb43f082090bf607a2bf9c3ef15114b4e390811525a55fc61eb870307f20c14361947d110e2024401839306521c841b080f908e214b41a357ef8e86197c5c057ed8b9e2d62bf5c24d0b5a19ec5a857e98b4a2d92bf3c67b0b461d5a982c58f0b221b2c98257e58cf616943ab57d98cfa5f62be2c30507f259e439c97c52f8d5f8e12982d2afc316c40bf97db0b9205940ce57dfafb6059c2e457dd8c6618ec35256b98e2a5ae2bedc5c92cd6172abecc67b14c15abeb5783beafaf040cb6757d58d0217cabe9c4e90b955f4693d81ba917319f445c57cf82f6033c0df57cd817605ec0cf448d8176123425f57cb82ba0512a18c39328615f2612b82f2af8f59e49e457c59196188c91a85b8af870c141df57bb804a5eeabe0c7cd0391541e1219642a8cb519430b861d2a0e1cdabdfc6870e1e5bbabdec803064d5eee03a812caddb091492f42778c9e0b74b768276a803173ca0093deaf73012402184c0a887510c46857a1af420b52bd7c3f9060a16342c9859d02d65ebc3a957b7849a16b29dec483277a13320e5c77d0395189646888cb266621a431241cb8fa607260e480650395222e33b888aaf6b057c0a253e18cde4f82bd9c24f2f3d5b1612e83e92d895ec6394824d2dcb120cb7257afa43e0efaa32c72311664ccc46e88d128c95466a8c88caaf5b19ec3a757ab8dfa4ba2918d23126d95ea6337936caf0f1c9c3a788df2f0e23727c6c303049a07941de8f8d06595e9e18186fd28f70fec33e824f28f55e96999886d0b095e8e06282d88e8b1bd41f78744af43237440b950eaf3f19fc241889cae63121cb9848db91b6237abcec67d2c495e6e331829aa8cb519439b5799a41e48d4a8e570f8ba25c3a2f4c6750bd14de61ee824d0cb64de2bcbc303049e0ef2b3ec3db2cf95e56181940129fd5e4e32588a0ab0708f4ac1564581b25912b85c3112e1512460bf8176891f191424784912ac200da9c6c55908ee4e32bc8c047008a0d42bc7c8d524d55e363c1926aa45f103c917578b888211e43515789831e5aeabc3d333255e1892361c7250d855e161f492c4aedf1ca440b976eaf0719f494a57818e2e4d72bbfc1850915541ea8388caa4cf103c933577d83ca195c2f1577ba4624812a3ec8192ef51b0ea3e86c326662074bbdc8df2a3951f6313947caef307040de977781420342b3ed67d115d4b7634292dcac5b05f4b1656978d0a5a5a282c5530aa2141422a5775aa8e06eabb9c23d05e552fe04394beaee30f1c323576fae8622cabb6c3eb05d2094c967524f87d60c2412b924f112e07ccb40576b882647fabb4c47908815d9e20985bd23fd5d960dc87630375512607c814928915d8eb6685ee946f28dc2fd8a38aec30fa420155198e065462bafc307024a0e8c1a644a988f611020c6c18d09515cfe388868b0b7a5cfabaec6730d255d6e206974aaeb31c442a75757881a4c3abaac68b2e7f10543b6571f8826050c2de81c0838716c42c786d30dc25cfc20781c32e3e0e1aba9c5d10cee121c45053258e324c92ba8c0ad033d201640288d6a72b1c649ca574f8f62213aba6c15f25595d2e0be9410ae9308dc9785747a46a5d0aba2c63f0dc5228e20288a2ae87189c35f83b88a6314c499957418bbe10bab9fc043008a066ab9ec46f25e14e9e18493a6ae7711bc3c65739831e5af21e8c40907a15cde2cf934eae6b120c45057338fd2082ab98c67f11415cbe3f587d2ae5b016402d85f6ae57081c3f587be8fab1f540f5572982d65c32255c48509554ca699484e0ae4f0f9c903572584b60782b91c0c926634cc40e35611812a0374b085449a89204c2aa5c0fb02a2552ab90c84f105610ba42dc70b0ba2121c2cf844510b618aa3bfc7ed0efd5ac618896b0ae3f084cb56571d881e50d2b8dc40f25215c6621480ad09795c5e1a2819aae2b0fac06094d9259d5c4eb2186a6ae2305fc2d8858eae1f19dc44e570d8b6a050c0de570b862600dab84c66529715c1e07280dd230a12d477d482181ca56523e0c8210f81) (q (ReplayFast.packedGroup 6 0x165c37387230e06388c8e185b527562dc22b6c0fd16262d4cc078a5b29522a64180983b06aa0e9c44b8b410b2e1b9c381859d0b3e2dc4c258a2b07ce60a498786d50dc20c5c1fa856d025e0d84bc688068adb05f40dd85532baa159c2b6812d0331612e2cb84830cb21c8ca0288d31c462322c07d4a915320c04c1d88971682165c37380fd1626603c1f38a2b2f7a2e1ac07c0fd16260f4612e817d07a152a644b8b4116a603f458983e329525b4418484830cb21c8c52d98291456603c46454a9912e2d042cb86e711a649aa4c7c6612d761b7c98692dc912f225c51586e701fa2c4c5b1984b131e2a64a3bc3e302fa489a4c7c30107be488c4688803064e07945c3489781fa2c4c4c7898b170e5424060866928ee06041f38257259e225c12096ab295260a2c25c39127de60eac22c12b0dee0d42bded40507be0794bde88d0b05305f49d453ef87c604ac37b93eeaf1f1e14bc7520589ea167c90257f588520454292576da67a557aa8cc59f26c14f76936811ea59b0fbc96640fd87da03f4c2586e714b654649ee8a2b0cb60f74c148738aa330fdc1f68a992d26194c5c353dd87da2e1cbfa80fd06aa17ec5c7868116c6262c4c783eb02561bdca8c976d2daa022c1f5812b0dee15c49ee81a30a42147c05c94e525855db61a4834d2a161b549ae55198cc61a94b2985c509d213b429094018a3e13fc21d53d781f21e3a07ec3ed01fa2dc49eb8a993096614c3948b87309a500207ec3ed170e546429483ed27ae2a64c25985330761b9c182870326ee2344401888706521c8407e8471068d54661f693d71532612cc298729170e500637385cf2a324dda9ebc3ed16c6612c37397f5060a1ca4381984516e25db49eb8a2b0cb61ce44659401309b13ccc2a5401b01e1e429ebc98f13161b9c33182e907d65ad4a0093d709e613d45be93f90b825aa2bb6c12b0dee263c4c5872907ae0f74515866304a60ba4bb6829d27ae02e4961940109ea616292dd25b309950064c5898f0cc60ba49eb8253053a02e4961976d16822e1c09586f72802165cc2cd3f930222df4b5a85c10a11615e24288a0b0ab13d4b888b7cb0a70f6c54c5845affa611296ec73125b95d062359740ad871014b61585181b65962a37c23928dd5f9638397e48bd31c142f44bc18c9a2f02b53c3112d4d130e02884c2a5ef1b3497b584f8b6a5fc2c26d5bb2d2d612e1f68b9b07da6134c2292830cbe612ac26c7732fe9612e5c3860307da2e52c24c6610d49611e1f886670a4d61161f68b62a5a71a14969584382a21e3ac20d77901d60702c1fc24d140560f62db876aa5c716cc971583b87262a62982c17f0b624c12c1cc603296521ce27494c72a4d21b627495270d561a14b74462790da21cc999881d0c4e0ef230bc61729fd60de59d98358c062cdac19c7732f5d60c63419526b05f1dbc3b88b92b05b16dc3ff580b87de602ac15c60316cd0636241818cb0534c049b558278c062dcac12c5fd16e922963b888a4b047291c16e8a16b0430e4c51e581f952660763018a8ea6d70c149b5580f8b9e2e1abfac3ed2f5f2e1ca84c6031729511e0bf81ba986b03e4a23485f849e0ee22d6c64f18690fb642f85ad302e0fe438183ed252a19ec16a8b4ca9732d0cb438b4ca6e718cc29352c988e2018a42fc85f0dce1ba45c2485f87da0fe438192950cf62d0c9b983f90e060fb494a867b25922d1c42f85a12ffa2d129b9c3ed259216741fc8703252a19eca658b492f5e217a969c2e92ca5217e1fc870307da4a5433d8b51150e0f6c96943eda6e61ba435886e507da217c47085ad0e5259a45108b37049a604c5a4540d8c0628829b9c85f281a0fb42d683f90e060c14a5c86490cbe603c46e88170e524dcc510824d2fea0efaa06c3ed10be237440b85ad07f250343019509302f197c3b98748aa132894a878a92a81b2884a878a8e87db217c1f6885f0cce16b4a0686e50e955036a84940d11be20241fc8703060a1ca45448b59301e0e4c2e785fb06be4ccc5ad820109ea5bac5aa550990be199c2d695090e922dcc3b9860316ed603e5ac860316b9542642f86670b5a1d2ca12c6cb2e21503642f86670b5a149a42fc5ad0e060c141d8885f25a6603ca06934514361ca4c0b8a20a81b509442f86e7060a1c0c1fc88e1111216b4a84940d16622d64329981b8c064e7c5ae550996ae1b9c182870311be1ca45ac85cf266613ccb88542590be1b9c46e881711be16b41fc8703060a1ca4a12940d2a1204acc0b8b37018206840b583bf0c4e5ff499984f516cd5426182870307f21b9ca0692d307b6238444485ad151e2a143298603273e2a4aa12c85f0b5a1c0c1828729284a1bdc095981716e613f4a80852508f65424c0cc17f0b25605e373865326e5509642f92d307b66054546485f90be2d8245cc41d0875217e45c885f303223742d683f9060a2dbc27a85a1284a5fd60b59226a84b205c95794249173217cc0c88df0e060c143948b6f152e13d4375981690bf2d84294981910be5ff454b485f91ba205c46f88871012200c1fc8703060a0e4c375950f06c20d7c3908471045a053c2b0886510ba217c3dc87af2c3e0cacbfa88b902da04cac0ccb7b302a2d82c0bd3330b9e2e12c0ac4fd2e21604e33d96e4af5f16b438183050e5213f4a80812b0dee149423d843b2b761424bd7859d0c36) (ReplayFast.packedGroup 6 0x563c6e658a382c6628ac83d8cb24f554fe2eb85db2a7d641622a8e5ab207396c2ef8da89bbf377c2f38e7ab20358d4b5d58e7894a2312b29c62f0c82558431b808f05e2594cc738298b1ff0914b634dbb9cda177c6dd58fd8ada2e62c6dc6410dbe636ac7dc46d09c963e62ed98beb1ef31dc2518e5cb1eb35ac1358d72b0a72e6cc298b12b1e703bc145819507e650e4b7158f198be35ac1368d62b1df02e414f58ed83620e1ac75c23d257563a66e185e71c31639e02386410c5e0a740fa80f1011d639625a843aa63b176c0238241263a07e2c71c5d70bb2151422b58e1a5760e1ac6fc517319d63765c385d7171e17ec5cc58dbac6a0f4ac6cc6d10dbe175c2ed8389057a51fa7a0cf411ac5635e01f823125e14be62ed85d925f163560719152b1a718bc3648742b1a30c0c1ed83269c0736ec701826d191534066dd8e2b0642340297cc18925f1633e23d9628b19b296c16e8a2ab197064c0918197272563260cb829ab18f06c49c958c582f64e4ac61cb870bf22e3ac60c5db050e62fe12081f8b17b2e1c3018b9890b713d442d5573aae635aabd7d7af173162ee6da85df1cc962e631f86dd0c5e1764364847908f612fc290843eaedb35e463b8d4d01ba0544bb658b7801e5a22abec1092af9448618f8321224162d6180835eb16718d431e86a4b16316cc3b456bd81ba27da0c5c26303165af2c57d00d1fe60ac479758ad890a121c59758ab8b6a154298cc47d263162a68548ee104da432a9c3ca4f05ba287a914c4fb0de648a296fc07d270e101496f823f2c5a0ebac53c40525be0c3c0a1962d02fa37f4b5d83d504c603440dc58a5a8861cfac51c33d07494f8e27a93e2b09b19ecc26572d8d0e1c3cb964805900a0cb2c50cae107ee2962b01c4772c06043278acef11e2a3c241b6823f04354d6e02b805b0ab125769ad80c892b7256c4ae808eb13f024cb9155cd82ca040493d85430a221464ae6589d89461324a41560f80b6583abdcc6450c6a5ee2bd1c6670e9549de10097a28b73237440b88df100623843fa88890cae093418183d90de207942dc8275064e4d0419685e308d608dc93b589b82ae4bc29efc1f327bd62661ee824d07f6625e33e88d8ad8b1024b6258958b2e49aabc9c3df0d595d1e1c381a707155d1623a8456a51b1c2c94645958e5e5d142ca5677842e59daa3cc5cf2f254ade394873911a6232cba398829087173c32992b726ed1e1e3c383bc8d7b1af435886b70d7e210a255c6590b2e12aa46cc8d9312a1ad4a3c5895a52a1abc46c552b87f254aac49c64d0e715476384951cb11b1954376987d8b2e1cfa18ac31504c20f52bfcd20f10d213d42d097f926d94a3633b928cb0ef13d499958758b461ab2be3c7070d59486627a85a10e0e4862b3dc09b006d59e6b3c97c72cf61ce2c0dc6f5008e01141a756ef82fa4e9a2b6c56d15c54f7e92e85f08ff34c0442f42b78ff25bbc15b52e78ee24b9a9e6c6030bf62e22990c1d3291a513a7bec05126411d9e585824f14a51bde3b887668deb4f34c3b8f7d0ca61c8cc46987d0b9e1bdc3728b0330ea2d5c24386f5149619fcc41824f11a6227444293df26ee165c1eb83dd1662606c50d46f58d8a623c37a58758dee1bd4362987530d962469809376b11f16dcbaa588daeb61bd2c45c3dd145545ce2e79172a837198ca0d57b38e525ecac44c1d704c9621e32284ba8deb1bd437b8b62b10b03ac15f9772aa6f04940d1542587f60ff45624bf78b462c0237ac6f50dee50945ab85a316851bd637286f730ee61f437a8f7d17ee621427486610ca61b34362895b12ba2c0cc43962507ae5b440be924f07a6067c31e8645017e17ec25d86a716b6550ca9b82f2b10b194c37e98850d5a621e33d8b42b10b25744ad83d707ba508c50d53cd8dee2d0a9a0c27b01be09d245bc8b716c9440688085c522114bb643493cc8deb1bd437b92ed16c104de0a59341026d4bb6a1286f716622d5c95a8b42a2e7195c464515382ae073c97683989efb1bdc37a8b608ea74a3c3aa46bba2e63df415691528c471d543a986230d75620e1279730b1031b14b554bad8b2e2eb2c3ac77130e961fe27485ccad571dc42db92e6a847030427496b729b205e4b5552cb8b464b2a40dc7250cf6120c450881b11c2508c1dc587d8dee2d7ac3dc66f0ea961e607984f0af8b1c24be258778dee2d62927c669249d5bdea8585f0a49f5bdc92745e980a601442f458758d06546a96ec66125b961ce33d85a30e9d6176243985cb0e316dcae8586f970a180c5cb4c03b04e2de25fbc6f730d92ade5fb8ab718052eae5fa8baab0db2d74c35cb590c062d7ac34c5fd0bf230ba9b9c47708ad4c2eae7930b03264dcac33c23705c96196a1e961eb0c7049c28f5861886e147ac2fc23925e1617633d93b0b0b719bc9d858598e0e4ba2ae8c4132ba148ce2cf9232b0ab1684919584d8dfa1d3aa67c56709f622da990c22726411ef63de87e9299d612e04980c6b0770cecc07c2872a755e3606e92f0aa1311ec024805501d64c5aa54c1d32b314eae1f383d0912f03bc17e48078cc213a4353456d81fa2c4c0be80fd162615b45cd83e9170e201c1e986cd0e96197ca8448078ada2e6c07e8b1307d22e1c31a87490c061dcc5ca456d81fa2c4c2b68b7d030a5fec5b1456d8ada52a454c830130760d541d388971682))) (q (ReplayFast.packedGroup 6 0x3ec0838e1502a651c418d811b0f6a204408a86df0d920d3c11c85d729de0d5491f8dcd04fa0d6c72681b11a4551c63df8d4d01f6041c70a815328e2046c3d787cf1af25db46f698f381c60712bb6c107022a64dc3df8d4d01f638540a9947102361ed440887b30fbe08e42eb94ef073e0d54c808e6d32121a8455dc603157558c604a80df015d51c63df8d4d020e385411c8153022a00f42eb85db0bb20c8418f8da71c6264dc0fd81fd052237b4046826718ee037caae94710f311efe6bc81071c2a054c08a87bf01c6037406b8ded18ee32c4c9b8043032a01540d6957d1b4239a4691937318691efe0838e1502a607140838e150fa218246d3963106361efab18c1071c2a0454c9b8ded046a054c01e85d70bb617640fd808d28e3571cc8247bf820e385408a86091b4e64dc6f682350fa21f3c3d78153007a046c00480f90f1a64ec69146098fa220343e787db0f5e054c01e82310642046c1cf8009002a1e3430481ea840f08dcae341079cda081c6f68d7901c605443df8107007a171411b990b25e10b9604980ae840f0b9410387af0bb651c463b8043013651340ca8da71c620c8c6bc8151023603dc07c92a500ae348aa38c107040e4c9cbb696311962024ca3880aeac6358c417282070f5e35e40a8811b01f206946915631ac625db606e8d78ac630c6c10393272c6202bc00792ad040e1ebc0a38118ac63041ca38c2672c610b966bc8d4d05ca31dc0838207264e557c13394711bda58c612280f305fa1a8473642e59a9a03ec3df82070f5e35e40a8811b063617b46d3963104660b923dfc051328254fc6e642e5820e353407d82070f5e35e40a8811b063617b46d383231c620b946f688950d420e9cc6998f285cb00f46bc81512b15041e08a803d0dba1b7c2ed85d91cba55643df8dcd00a265240838ded045235e40a8992f1c9a0b941568cb100aa652cbb680430132648401b576db2961efc6e681071bda08a40289559007a31dca38976cb297041c6f687bf1b9a00f40289949045235e40a88e5d2ab264bc72682e5055a06ac65842e59cba1a44aac82e4b25f08a402882ab0d220b92a53c4a3016951c62ed826704da51c46d341079af2041c65894a718ee024c10387bf1b9a65240289559264e00f40a8992f1b4e089c97854a7820e32c412287bf1b9a65240289559007a176ca2680ef1b4e089ca53828b032a0bcc6a682a3012e35e40a8878d0f4a031aa53c5db289a369c3df8dcd040e1f6c3d78e310646559c13394a70136353407d994b0235529e31f862f09765b9a083c20732921ebc02a94a71b4e35e40a881070086026495280f7326a38c4ca3c323023564d631f862f051664d2083c03d0f7e3734ca494a71b4e089caac80511af205443c687d1020e31daca2d8f71cc9529e02a8245040e4c9c2ed80470bda07e4a26831b04ce31dca53955d02923534abe8d228f7f556472e823f25761efc07380db1bda0afc65847bfb28a54fc1b98d23029265041aa803d25de1efcab75945847e4aec15185db328a1efc3d382371bda0afc658984b18ee51341198da6840f1eec1039945b28e54fa103c03d1b9a01441038d23029208b4b188789328a6526ca68e5cb28b081c69180f9328a1eec23e847532923982ca6c0e51af165161038d230f7603e436886df0dae175c36499451cc234c49cb9949ab3a396aca2c2071a461eec45693730b7e39a2b18c5d70bb211742329904840f58c41038decaca70354c255631ac6237341148dcd00a200f4ca5993b0f1158c60718d78840f057c10396d4841b175c2ec9630840f373402887e70f9e00f436886370c5e176c1aa994500ae0dbc0af99490eda6374736993b045a08342f38e5b329a081c0e98da7008e17b412181f906764f9c3ba9653267211dc72e86a71cc251340aa8c7701c21e22ca6ce4d1cda0a8c15a82ab196237b412280eb05f61a8472e8d7902a24b8607281c6841b39342eb820d04160aac1fd81d31bda2c2c6d394c325c263e2ca4d949329705446bc594986de39341aa87e7007a176c116993b3286652c0e98da7008e17b412181f906764b84718994d1962036406a9948b29b015c2eb85d92afa35341d98b0b0bce396c2a5c54b08b5652ea7d81b31961652663b944d1bd965161aa87bb32894dce29485d70bb214cc29c8e6126e6396aca3c37306aa6516ab78d22b28701441168788b28301440278dcd06e6348ac9fc2fb05e61dc41f38416b27b0044057593b88ba642c2329939b1c6396ac9bc6df0d9263041a694c2822f03e408b5935897651a2c99c7a1309564c60ab8106b25f63e413380aeabd3024c2eb85d92b5657a472e84cb2c62396ac96c0f71a9a03ec07f8ce91a460114c95c05727256326320862f319164a60ab963d81c658f41704ca781ae038c65358ef8c8218bcc775907808a641ac93c5fb0bf22e42c92cd1502023372c91c35d1a3164062eb85db047a087a98dd90100b24c6a499c9331add4c6e31b864108124c6cc80c6df3201040e02285db0bb202840818036b24306c4089591f81ae4cc4063591da66255fac8dc7cd0389646668885e71a4d24ce4998d669a3f347c1ad8e10b22f63345ca5915a7ce1b7c2ed85d907de5c24a39843eb2236444737590fb21e35f2c89c47108de39f2c88c5e71ba9643e2f38d66b21b06bc16c590b88d611c473059099b4e) (q (ReplayFast.packedGroup 6 0x2c666b782390bae49cc6be846500a6176423c843b092a0ed462f80b331be3344c9b81531ad6037c46240b38bb211e421d84952c520ed462f86dd0d92361429084991a6a0254059879910c2594251bd8df19a2176421d849518be012451b87b30f361f7c05a80b301be00446b594f72a1235ba51bccd100aa587c684957d0335184e24a8d8108de18fc2eb80e7046e139442787b1106e047408c961f028e054c684808f1ade638c11f8243321e358c613861303ca4f4451b4ac18bae2b0455a418980122c640c44b9d829230d2590c65707ba4df258cc5d724e635f426384cb1b0236342ec8479087612541da8c5f2c2e1e643d88b1919a2066cb0f81a91a112c661da8c5f01aa00ec23c96290092176cc6f812b1b0a118c58c8d092cc208940fd82331ac52c6609180c500ae631495241898012175c0c492731af929ee0bc8e0a945f2f8c51783dd163128c69398e6e831300240c48a3094c705249eb47c98af614e43e44a318bb2360423c83b50876317c24a948294230dcca9f418983123622504ce850a6a34ba4dac3dd0e7d125e51883db1421062622184610012125c0c449af94f62aa41ee8a088f9701242ed85d900f2023423d803703f2355c07b8d3902aa1e7e119878e89431b742ec86c9087e10ec23d8520831334d40c480db18be024c251932901610626024862f0d9206543a58189136a05e4b3d4189820634240c88cd101b6176c2ec84a103122d1c2cb961f2e9e1382250c5d700b2643c4d744978dba18fc0b58593012e031423080db009217643648497092a10fc21d807908f61484ad287ab10a6138c25085970c5e175c36498cb0e962f8c2fc8be48943175c5e985f917a9125e23080db09c2212c3d0960c889f175c93943b58bb20abe23c98e482eb3a3473a85391a5d041e22781070a5e14cc69341079ce614e4696410380ae0424b3d40099af20abc73481751a9a040c658800919d2035c0c981911c6231dc08380932bd20e6ea4280ae855f002467481751a9a06445314175855e1e7c157839b1cca040c6588e690af61f2c36e863f02d6164c04b800919d218bc2eb8e5d097656ac26485a90f462e745ea86750f8e06fc0cb84a1092e05d41fa8e31076a4afa3e5ce6518ee040c0b5992d1962025c5318e690af657a43e5817294c731dc0818cb1055e39942df8cc51cba63dc72d84c72905040e15781031cd21e7e2e08e6c8207298c72e994d0f3e348c9b98055001233a40818d4d2be235e23cfca631cba01540048ce9055e3994022810103664a947348091013231dcc7b80e101621e7c42995c11cb611dcc714a63855e0e6e2e28e6c855f39846bc81591b4e37b46a682af1a4603fc624813305c71ee4be042af801233a41718da7008a015c08092a5013232c46e68d7901ae37b46a68e6102b2071c3e687a128ba369c734963309960aba171cded1af20024674804518ee03747ca8d23020264ac6d3800919d237b40cf86c90dba14746bc8c7701ba3e54691927b067a385411c863f1a9a164c7328641274e0c6c0808e6102b2071c3e8880d008a015495281b31cd206c4067871f05c615ecb198e4d07362c841fb8a629f2b37b46a68da71af2398462495f09bdb39846bc8159001233a424c8193032232c47188c7701ae041c0498f949b9b170c7364da79cc235e40ac8e65001233a472e80e51b4e353424c8191196231dcc7b8f912c2d369e6bc8e5d01ca171c73081590bae17640e387cd0f4216d422d8e5b2c1a32c40d98d230a6a57c2624c5290a6a0aba57dc0dd2be12bde36886dd00ae016c2aa49ef80aa502a407c04d25dd1fae08092a48f7f1fac407449980aa040a171c5290a5e0abe72d81e78bae1764ba2410784ce09c41378da731f237b2004c009020e385408a8235046237b4c9b8da680131efc0838e1502a6002469180f9055e31dc171811b3292079a171c1071c2a176c18d8321063e369c718829103f90abe0048d2301f2013c3df8e5d020e38540a98115007a312431b862f0bb603840f3811b06360c8418f8da7326e0d4c0fe8ded1b9a51fcaac86a704ce4f9c1ad8691118a2bdc1718afb09320abc152884283cf013c0838e1502a600f43d9955925dd00263df8e5d020e38540a9803d00ae51c4a7787b3329a0024658804d0f124c9c0f38da7064255ac08d8d4d01ee27bcb3dc5db0bb2010cb3d41e78f7e3974ca6803d28e2041c70a8153001232c40268789264e53bc3d980570bb6176402381e70636046c07b80fb006e353404d89ef98ee6514b0b41e7820e0454c9b8ded009a38540a9803d0bb60d4c0fe8dcd04ce27ba004c7bf1cba6534a7787b328e2015c0838e1502a600f42ed976d1bda00246d380472afa353407d811b06360c7c1a981fd1c6237341338291328631dc9939630801353bc3d9976d1bda1efc72e994d28e2015c0838e1502a600f4190956b0236353400480152afa1e2402187db18ee09b40f3576d820e385408a99371b4e55ac0d28d4ca9df1efcca494eeac8b08f415f92baa9df00f43df8e5d28e2041c70a815325de01446e68009020e3854a7783531b4e0c8449054ef822a1b7c2eb86c906360d3ca778355247d51c622e846d08c264e473047bf820e38540a981150dbe175c36482390f7e353407d947106360d3c08d99370f5a37b43d0976d196253bc1aa923f2c8a3732bb6c7bf1a9a) (ReplayFast.packedGroup 6 0x26be31786c90e962a6c4d78aa9154a165c7204a39807e00ec63049e9809a02cc00485d7323a071c15187cd0fa61e84939882125de00fc6d6960d1b51208611292bb2ab51f2e0598a373226002431f86dd0c5e176c36484a10a4233dc25f93d1091a58a4aa18079011a07e441082a314720134c8e8a4513d21f2c66649e98dbe1b241a7862f001212842468049254a03dc31f93d1097e02cc51b9635032a1d2caee954113d129166d081951eb928e636f86c9069e1b742908cbb1956323c64f871f06422ab251bc0e52aed208631f800909424f4436e86c90a4258a40469543104202ca4f4cc8f19da339467884c7135d20862ed81f92576556c15c955119ee1b74364852132264ffc2eb8e7d1c3a644438f8bfe8bdb323c6768cf10a9f131c9a742b9807a00fc66a4107820e0ae4261c1b30b8d0ae602a8009009218bc250848d254a1b7c2ed89f9011a18fc9e881f931721b7408981951b4227a40044107801201544fc808d089e02cc31f862f0bb21264083843f097e4f440cb85ed24f60ae426181b70b8d130e36886dd0aaa2fb45af8a3709850ae636886df0bae176c15c41078932002402a89f9011a113c02480b30da21b7436f85d70bb617649fc8123006e153c08382b9843a087c1648388820f0ae431b862f0d4e1b4436f838b0dba15540838821182a302c2fd8aec820f1b4436e8555148a28e408342b98572041c4108a39836e28de2eb8a65146e28e41c98a9094cb370cc918e109473175c5c58a37a8ae646429a83591c9d208636886df07162b7c261c4c310421c7c70c85351a31208673e88211a590ae604c819f0da21b7c1c586dd0aaa02340438641146e0f542e38ad50b3a031415c80cf147129160c48c1518160e4cc744a39a97e2994522877101f90ae616d82a3297e1dc4c6e870907fa347c15c4a37858264fa2a7c0550bb2176c0048049024600dc4fc808d0116113c0d9854e946b28d4c938b36946b175c5e28bc70c062eea2a7c6d10dba1b7c2a7814503625f3cc7049f980921b7431785d90d9258a421d8521091a048c95249e98bae17b4480ca95151e17ec54845ed8dba1b7c2ed86c927f20d2cb14808d03f115362328d268987355c38f8d448313175c55a8abb158104a607f9346816736440c4800919360154261847901da15342f696ed31be36142eb92730a9a5914c8784792c5204a46b18d6f0e3e02cc61481e502562af22f6c4c308f258a436e86c90b8a14822a6c4792c520ed40948d630dba1b24c78854d146e14822a6c3b518be35ac06f86410c5e04a414d98f10bae49cc6be846500a6176423c843b092a36240768d630466012431f86dd31be12646c280b31a6a164c6b78163118a492c0a7990f1a1228d42bd81b31b19130e0948d63046600fc02a80490c6e190431785d70bb63604237854d31be36142618d6b2ae61a9c58c80e70bda59846848101254a0264c78829b1472240411f9564920318bc2ec990f08e6123421d45ed81ce0154024884f1b1217b427292a50946026462f45ed8bb2139424a8123087d130e2a698df1b0a360402a80490bae176c2ec96451ace130c0708c5f013200dc0808d090bda35bcc6c871f06b62be4939990e8bdb153402a85d90bb601246c084c301c2317c04c803702023424c6f8d852c8a03ac36886dd0bae091492f84731afa643c2aa853516d1130e0948d632c8a359c075854d31be361424c8d8108de08cc01f80550092176c2ec85ed18be026401b80f7020234240a784c306ba1e766ba86138582551a2f6cd6700a2637c6c28d8108de358c119803f0c264bbc43185ed2ca235ba2f6c46f1ac608cc6b38051007e184c3c587ed015a074c320824524be11cc6be990f2b32539c2f683550546628ca9982f28c2734d404a8d6731be36140ad814f1ade3424122925f08e6643c2f68495086e49ec18d833d0f3a09c46b945ed8bae36242518b388a9b36042378cd10a9a317c07085ed0c26054c0aa8d6f2a123612309c1291ac659146b38051046600fc02487890f5e184ca4d8d348c2759146b380550bb61764050957d006e342407b84c306ba06ac6ba45ed9b02153462f80e119a211bc0948d630466015402486370c8218bcab986a731e20a6c480819b2afa298c684454d99a2015402486370c5e176c2ec80e9013200dc07b854d02a605546b78d8508f6542421d8d6b2ae61a9c309454d80aa17642ed8049013200dc07b8cd11b0204a46b186dd0d9227a40738d6b2c8a359c0e9954705460b044fc854d02361eb43f294e70bda35f22a6c31b2e9a15324fccd751ac659146b380f719a21b7436f8d0902260d740ca94df1ae61eb4ca349e98252358c1198d8108de27a402a85d90bb6012404c803701ee1e3c66849e98dba1b24029804f1afa34242f6c4732a86638c290412980aa012431b863f0c5e175c2ed85d90252360423785ed1ade08e45e98cd1326e12840a98d6b2ae61a9c25f80e7013200dc07b878f13f2649c4f44b199ade1c7c58c4bd38bda35bc09485db31be12646c2871f16325134c60819e963318dc31795730d4e2e422f6c1290bb6090caa981f90c7e4f44250412980aa012436e85d908f203b4b14843b1632090c2f6808f02ce04a258cc5d724e635f423283b518be00ec2ed8d6f1632099cc7c81fd24ba35ac18d8d6701be09bc6b9834519a2054c08f87af3285))))) (q (q (q (ReplayFast.packedGroup 6 0x56cc95287b70226208c2cc857b03663a0215cc5ed032a00241da810731be128424a80b30a9e33c466682b9191e29943d587a110a61f340e3806d09c2113c2638cec94cb002408398df0bae58349398cec8573176ca268009020e637c2a78cd5076a33c42f68195057211ec05980490dba1b7c02a80992c8a54249528cd919c2044c028822702ae638c676892988c25bea2a7c009016601242a7805501324a9407b95868a9f17b40ca80ef0bb6513400483b5020e11ec05980490a9e4c5c5528929147234142ed944d0012041cc6f80ef009211ec98b85ed032a3d741da8d530dbe1b241a785d702c2638c047823d1a7a35442638aa6947303ecac3492981660544004810708f632ac64b8cb7193e324c11898e31966014c23087ea8a9f02cc0a8805700b62994afa8009020e637c25084950166349c64984610a9d17b607785db289a00241da810708f6637c05980490dbe1b241a885ed1472542498b8a3700ae016c5328aa51a4e324c6868d1d098e0c8c4944aa5abea02ca532c0b3146e57d46944a4588c24bba51dc46525dd184e3098e529473002408385ed016605442ed944d31be368408f8a2f8f5e28263e781c893f3578c08f45ed8012041cc6f85db289a0ae407783b508f602cc0248cf101ca17b402b816131c64c5c0478ced19c208940298461313517b60598009020e637c1da8cf101ca176ca268cd5199217b4c6c8da119c264041188cd906b6454a2f6c0b30296002408398df076a33c407784a1092a11ec0249509262e016c67684610bd927a62ed8dbf289a556a431d61d0f111fae07d878e8bd318dc32085d70bb608fc10e821f24960db407993c2892f175c30185fd13c910fe02b87ea820f02cc00480490da21b7436f86c9020e11e41da96290a42049c091843f00ae125c4f485e901a6038c06e808f189e31a4b22824531d917a60048049020e0ed436e86c908f258a42908127024610fc4f483550bb2176c02b8037012210ec24a80b30bae17a4035815914ca3204aa9837324e602c46d88dd928ae1e640e997328bd300240248107076a1b7436484792c5214840938123087e27a402b93f910c629ec2ec80090092015c23c843b092a1b7436496290a420ed405985d7272603b4939808f0bd208944fc835314724bc40298d512c2231ea4fcc6d10dbe0e1caa98a3914124bc24f4c0572af205149c981b32c65218e02b800908f258a409183b5009255e4c6344978012041c23c96290dba1b2429081230bb2176c024843f00ae00dc21d93f9018a641cbe6443f8012041c23c96290dba1b2429093f90bb210ec1da80490c82176c21f80c5092e07f49c098cb28e9125e05980d70bae002423c8d31118e17a424b8bef076a28e44318c8118ae31ec63085350466018a431c009076a28e405980d70bb211e421d84950126585c3cc87950f1a1e8441082a3018d10fe2eb8009020e11e469888c72c521b7436485210246049c9fc83b50166176c4318499032610fcaba81fc90c702cc00483b508f258a436e86c90a42175c69888c70bd227a40248863087e4e049c948638166037401d85d7001211e469888c717de012402a80ed011e089443149e9989e320462b8c7b093214d40948c5a935f038c06e8c6890c7125c97845e988ca11c4739449782b2052c696443f94722fbc65d8c9f189e324c659847102b208cc06e81fb8a6a018a083c0b30012644c55281fb0bd228dc0838cbb193e218c52241078166002455281fb0bd228ec08380490dba18bc2ed85d913d2051c0ac8cf702962ab473e8db11a5a040402b803725f227e42468473087e39cc9fc98cb098e38f4c6d8a2f135e079424b49e98166002455281fb0bd228dcc89804913d22ad4aad823300b229ec69c4ab580122a940fd8ab5009a4bc40594ab5807e0ae451c81911a7129160ac803f14892aa616c8373037128ee024863f0bb24f4421f843b094201e409198cb31de4a92504c05300a237423e5ca091ce917a62e385e90b6e63722f4c5e91552041c004805513f2175c3e58bfe8bd3171c2ce8aa9020e002402a89f925f6238446e888f0f0617a455d8a3b156a1f2c5fc4ab58012015455281fb00921b7436f862f0bb21b249bb83d731b64d149fc8351087e048424692a49477171c2ce810700124bec470888f0bd22aec4448aa500aa27e40458aad155201240fd863f0dba1b7c31785db0bb21b2455a8abd086e12fc2468037147604841a881950366044a51dca3b2d365df45614abd80122a94083805513f2022c55680490dba176421f84a128d24fe40918499033e4a94c51818b07e52aee5548009089e015455281fb322602cc024863f0dba17649e8843f09424fe409192a5013228e49c296452ab66444a2b80e502b24c7a55ac009154a01544fc808b155a2e12554c107001201544fc87cb15512ab6c8a83ae9553175c5ad85fb16b11f2e36e93f91821041e0048aa503f61f2c08385cc954b023403b89f883f718fc36e85db0bb207e40fd93d127f210fa3e5c0b3146e2994c8980090f9632ac64f8239007e4bc4431c053009632cc23989f88f971f2c0598a3714ca644c02689e9154a2aa46ab8d39047200fc97788632ca12aa6c8980b314ca28dc3e589e9154a01340c88a3930bd2a960268e1d1c4a35146ce8233032200fc3c48c6d264e5862532c15902ae3882522c23325e1) (ReplayFast.packedGroup 6 0x242ed8107289a36b451b96451baa01540218099254a03dc214993500ca034c3ec87df0f660af469482b91ca60b0406842bd9c72010c21f994719e10ae6032835d29bd00762ed8107289a035c00485d7003a327c2ef820d19660ae465d841100b2640415e8355089e284465583b50e3e2f8422281431819113e65d8cb30012324c4168c8f068206e2208c0d7003a0ae41068cb30012041c2ed944d193e177c0698ca30bce0ed412285db289a18dc32086df0d92330c350889531fe0beca2c93e705b210443ba43b59976175c655871f18510ae606b801d041a32cc00481070bb6513464f85df0086034c2eb847d0572324c02e8ca30bce279498b98d919560d6c57a42b988fa002406b801d041a32cc20d81070bb6513464f85df008601a406986d10bae015c0b09317011e32ac11e8ca30bce2f74103882f2e82125427885bf25ce20ec66098dd0b4a112a103c1d300d2019c3f687e11102082cac783930c21017602c9901262e636200ec01d00aa010c04c81792549007602a804301324a9408396450bb6513402e80d30da21b7c2eb801d01a20a8c16088b1041a081c0d9813f05725d546ca8da91b4663742f38b0b07f22b6a103c0f7001218fc36e85d71a0a34346888d273232074c20d94e71616164c10387e6857300242ef809901a60344083805500864a94b2286d10dba1b7c2eb86c9087e06cc0a085952eaa079cc6e82b919fa33642278cec8573026436880d301a25d54c6e86df0d921b742ca80090bbe015402192a501ee59142eb82b906460ed47228dc71c6a113e5e685e718350ed600485df00aa010c04c92a501ee019403480d30516030c24a83b510621edc08c43b58866002215cc06500ce046c3d687b30f8a1f7cac781eb1a7a37740088bcd02e5081e00480410bae074c2ef877902de306a00ec09901a60344083809900aa010c95286dd0dbe04bc08982c105c603dc083964500aa01940698e89026214a40f3801d06ba0d6c7278e112b3a09140b193191cad007607b8dc91ba20d64ace8dc31bb2091400e4189ae5604c2083c9af194e01540218099254a002421486dd0d92041c0918524820f038c4d78ca701ca37d40698107025e01540218099254a03dc31b86dd0c821b7c0c48dff035a06dc6a0811307aa37a406882d10c8218bc0cb81211bce0d4c1d98d99053229f458f81e5142506260e487cd0f723a24294853903ce37c2083c0550086026495299251a2a040c6a080b3945e56ca004c0b30572054401e81890012041cc6f84a1092a13841da89af089e15343e787d10a9e31a41038c7a8a9b02cc00484e1076a06244d7854c8bd357742a7d3270f5e62dc05844e18a9e06242f484e1047208dc6f145e98012175c23784651461138627082b92b5e02ca2a7c54f0bda1184029810702ce18bc0c484e10012637c250863f097e02cc15c8151092a11ec02480bf249627a43f58a630bd235040818d148bdb153c08381670c5e0624270800931be128431f84bf01660ae40a88495319e11ec02485d7017e492c6df85e90ace231c6f845e9807a11bc34884e5109e1ec4ad6454f820e059c31781890012637c250863f097e633c23d80490bae37d411b80bf24963754028854f08ca39bc2b388c68a9f02cc004810731be138431784a10c7e12fc15c81510fd6298c6a981031a5115364fb82b889c3062405980e501c637d215cc0090bae49cc004810731be128424a80b3031233740718ced057233c423084e109ca214c3eb81c889c30624004810731be1a4466e42b98012041cc6f83b518a602cc0c48cdd01c6128424a847b0092138467081670bd20ae466c80ed191e585c15699330f29138623281890012041cc6f8cdd046e0ed4629803b0166014c071989a857311940c48009020e637c66e8237076a314c059805301c6128424a804902ce0ae464780552632090c66a826d118a066c0a5957d19910ae6004810731be11ec0b38049249633642f38c530312337425084950c6e19042eb80c52c2e0ab4169879912321fa404794e70486074c66a41898012041cc6f84a108f6012431f862f057212fc0798189089e33b42708239045a3384af08cd889c302cc0c48009020e637c2708ce102ae0ae462980dd0076014c23292f089c302cc15c8009020e637c0c48c5301ba00ec23d862f094218fc25f80f3092a0124a849317191e015c025805b2c2e33246768799029653020c4c009020e18bcc6f84a10c7e0ae425f80b30dbe1b2427080dd01ae313ca849937069e31b4630832109d20622270c4e10f321ec40598151023e0c6ca61862f0012041cc6f84a10c7e0ae425f98cf0b8a15c49568d0089c3002415c85d70bda13849398c7a89c317b42a780b302a20024083847b31be128424a804909c202c40488007001e1e3cafa854d00ae638c95281091aa115362eb92730a9917b602980b302a200f43178009020e637c250863f057212fc079849508f60124232854f14c61e243c787af001e047c058831b18ae530c02b8c61262e592c636454f8c5e002408398df094218fc15c84bf01e611ec0248239046608b42a78c6d2bc231922a7c009020e637c25084950166585ca0c826731f2556cb228c9e889f113c00444e181ba56cca1e95f6857317b40ca8009076a041cc6f84a1092a02cc02486dd0dbe0ae40728a371cfe33c46a980550132)) (q (ReplayFast.packedGroup 6 0x11402484fb0ace148a47cc9910aaa1e744d489a111e24d9c4cd92b51356180c47c49a1932215543ce89a911e24d9c4ac86fd13a217b44cd8815139e180c4ea499b93e6180c4ff48158b4a2694372867b0cb21ab41eb8814932713f4c0c4991ad0e15544a9c967124b180c4ba48958b424d822aac9ed0bda275c3ce89a9008a010c02485cf0caa225450086f32d0e26dc2928b9113be13cc3378485118616849b688dd255e162c2aa816b1206068412683e912a522563ce86550bda275c24a89a90dda22549b38903124a61544ef49258bda275c3838045004213f4c0889b30dea19ec2d29793126122562f689d7112a1e744d4802101022e444d984530906135ca8b93c713f922e6242859727611e764d480450086011c02488b9133a1e744f648b9935222e447bc9950e9a01f403d8045008600e4010804900fe020428f84bd26ea17b426a85c50b7e279c4e784530f563c84880902323de47d40a880dd0c1a56da45cc9a9008a010c023804911721e7628f84bd0bda17142df94cb260e184e3a686130f3922e637489a90dfa276c2ad8567132222fc46586030e42266c1c893672d0e23dc4d09223117224924c8c9931352483c951899093b70114024851e926b1bd4379893491f326c49b388f893b319ec35649d193ba180c4ed49cd939a44b489c849f0b7e44d24e6c04700921294251912f0b7e44aa4e5c043008e01247758ee71dda12742df8ee8936f13f402280490de614924d7c5cf266926a63f0898b112a623a4d2c04500924d624d1c64d0e79161e32c85869267127cb0b49198b2a5a9245cc04500921bd4c0d88b18dc2149244ac0450092217636286d30a4920b6119846b29b51fc685285df21e11fae0ab8ffa8fc3020403e807f00f6256a3e1c09301aa0e6cc254641939e16844ed45038b9e22743f893888943128404780450b3a1f0c32081430a065fcc4d145038942023c01086410a0652f422a47c38942023c2ce96f113961f0c309981513c11f0e250808f0b3a5bc4a6789ca8a0b1c640a185530a0a1b84b8e47ab93ea16944d5479d939a16944d446138f3a1684309479d93b2168c4d246418942023ca5e8641139e27442fd89d68c831674b7884a1011e52f432085a5135626b42fd89b28c83011402189d90c2627840bf819a8c27167c4db45ed808a01242b3851e8aab0fc42aa45958dea0c1cbc8455584a6199cab0454d80b2015c37086d3071d138602c80550c8a18ec16c44a180aa015c2ce840f038112660769264887f03b4278441188e622e20c3c187062e5aea1c5c0ed08ea564422a42e18076013499742bda91255aa14cc2ad05c1079e06d9612824349ec28885190dc5041e11a98d480cb01948f484c723c9019626584c923c5017600e8d09020e007400484290c7e190436f862f0d9201740c881971a6a36243a58d7307a6079c0328d810976036c24e8c9b0822048c0908299162a0ecc3ce42999ae62a741ed8afe80cb0834083805d003a36246c881911a6a079c14c8c9b012e01946be87c90b86363214cc5db289a00242148f410dbe0644320819707a635cc31786c90e96175cb228411041a643c0908b0b15660f6c61541e7820e01740c8801d0dbe19040cb83d30c5e1b243a58d6b01b2039c64d8d810822083409181211ae6190431781e70532358cc7a8a0b14660f6c50941e78da21b7c2eb955306a60e2c499990f15d501760838043003a002421486dd0d9201740ca852503ce35ac06c8c9b00aa29ea0f3c01d1ae63344083800908521b7c2ed86c9289a358c1a8849880bb079c083801d001210a436e86df0bb6044c2088c9b01b603646c08d6b08fa51347a080d3020e010c02e801d19a2002421486dd0d9214944e09497262e24ca0f3c43f003a01946c28cd1193603e406d81191b021eb415e81e70f7256746be449986463d04555443f820e010c36e86df00aa104453d81128823010c2ed85d913dd0af636886dd08221552083c10701be0354070801d001210a431f862f0bae0af421f849903ce16fc6848c9b1ad635f46c48d8d2c8a14e4252990f09822eba24cc0e1003a360221fcd810da21b742df820d0ab10af608380e1003a1b4436e82bd0aaa08346c042bd820e007415e8d85087e3422227c63f0c5e130221fc0df01aa007403280690012326c6b58d7d2c8a106c29a990f089620cc42e8560882311d469843b584ce0a8c17942bd8bae176422d42b988ee1152083cc5f003b01a400480dd01ae041c00e9555189e5914632820d18f6106c2f382b918ae0af462d80ff076a112c3e18e88876b083463d85390a6a321c2df8c80857b00241068c7b083612640d68c53190e14e4a5a88ac8573037400e81072aaa035c627964518ca083463d85e7057a0154abe82b8857b00242eb8047057a278a15cc01d01ba041c06b8c4f2c8a3194aaa820d18f6179c32086df0bae316c15c8c7107a62c2c1d981b118e50af62ef8c608573007406e810701ae313cb228c652aaa083463d85e70012175cc608c610bbe2dfa00ec10701ca034c00484290bb6010ca26801d146e64d46d680550132591471c8dd505720ed46a982bd087e33c4191926e876b176ca268dad001210a431f862f068233c4ab382670976030a15ec0e5003a34a417180e5003a041c51b80550086026495280f72c8a3754032813106ba184a15cc0e5003a) (q (ReplayFast.packedGroup 6 0x13c424d801b0942034403e804500fe1cdc1598f2b196a0aa4190926b1eea234c46597352f660bec1d289511ed2101c1538f808567133c32082d713fe196448f86ef0e4601ec040849509e21eac1fa82b105661f84bcf88cb29fe62544a88c2313b91f8632084a100f601fc17d8df28f57190416b89ff0cb2126c48f96932eae254239bc64105ae27fc32c891f0dde1c8c33f807b01021254278849b003612840688043008e01246d5912b1eb63ba4252926b11a6232cb9a97b3056625442069124899f1d44152c4d70c9e01ec0408641092a13c448f8045008e012439186ef054a1ce439b84cf094a44ac191900e899f011402180471d6a0c8c77442a9808601247c484a51d410a9626b864f0cfe120c03d80810c821254278849b00361284068891f003e01fc46988cb108e226c34982a9099e32d4221979f27720a9410e8f5e8553135c32784a1008a007c023807f05620aa4156979f1ba639446778dab04360db41908e1a8def0fdcb4946e592ea190648f8039131601fc03e83af0ea225f432086f7128519064b386410dca25ba320c4a1121e007c03f85e5043a1eac49c83930c811bde250890f0dee1c4c49c83f70fc11bde4b386530942243c37b96928fc31284487942107b662444b346f787ea1bda3d5c713080e4d5a3a8c2d713091b9638786830942007c010807f01024d742f7821b2ece114a320c205221515568ba8eff04e24462281c6f1282d126e01c898a80cb01947c48f8b098a3e1a16bc03905ae1dbc4c542d792ce01f403d807f0102126c16b895a893724944be43e58cae140a01cc97d0072254a1dfc4a322f500e601c898509360efc03e80450086011c03f83e507ae09ac13789191d56247c1d7831f1dc90f963b983bf12ce195c32f872b09360b6c4aa824b04ce19f425080430036007c0238e030aaa247c48c83e504ca250c1fd87510902191c4be86810bf625ba2aac967077e011c0f291230aaa0fa44a1455592aa184c37e897c89370efc24d83d71232155413384a100fa0114023807f26be259c1d781e5221e0c7c7e4455589360f5c2aa449b8072126c4c24613860651ea24dc61312aa0efc125867d0e4a197c13384a10086011c024935f123e259c32b81e50a063b8c88984810936479a309c64107de24621dfc0390c26261432f83bf139623c21dfc955049e0fec3098919008a010c48f897d06061bf4bc188dd102e0efc0b581a08c2700e430989848c8300e44c2461387e223c22f6c3db04e91656b4a8966807300e43f043e18dfa4f2213ac3fb135500e6022804300720084023804901020f842ca899b134a147c3098275097a13542e285bf2202114c89e8f21204647bc0a891f504660374adb427587c209d44ce8603132916562ca86f50dca0f8413a8043008e17b4320989307ae1eac4ce89312f72488ca9989028f57180c47b464184ea232c90787ab0c061904bd547ab84ea19bc4eb936d13bd165613a85ed102a232c2ca920f0f55205634686f50dca2364c4943e184ea1a3440a83e10dca1bd4c49989512c623661eb84a100f60114021807f03420bec0c296f326892056465920f0bda16543d5c9d7254626ca2cac8cb241e09d43a6807d00f601fc04097ab0c061eaa1f0c2750cde266c4d2896084eb09d44e283e10bda27521f0c4a104ea246c33e89c512961c1c45c89dd102a26c213ac95507c223c41f08595136e09d44a5865911b224b41ef92231196483c47386fd13d9239e960893d0cfa1d3403e807b00fe020435692df0f55236646c83df123d2366125867d12961c949bb884311a6120c44488d90936486c49348d9a6ee234c3fa894b0496196413d81e5123d09d64a5865904ea239c47688d9129d239e475937a91b3173c33e86590e4a092c4a3937911a6247444487f511420f7c0f2921b093609ea13ac94b0cb2128401c88e7121223a448b890b07be488c0f2824d0606234c46888890fea200c90d827526826344196842b02a6619a2cac4a1121e0f844a5893f0cb219f42ca88fd129e092c1ee88d88b2b0f844a5893f11f623c437685cf0dea19649bc891507ae165449b89a50e120ff4909894c922b1bb49bc824b0cfa1bd43928843090a26944a648fb8942245447d89bd164225221f0c045008e268437a89ad07c248aa4d6c9a1135a250c4a586590942259c9be890e935b0f5c48c49a1929619644d6895513425a4c48f49cbaac2095c4a149a19342250a4dbc6ed0dde24b24d6c94b094226b41fd890e935b198c25089ad26aa242a4d6c67d07fa250c12b8939314e5ce44b0c9611172258a4a5c94b12e926ae127989691b30fec46c49a987ba23624d0c66326a926461fd942092ab1284487494ba6ea255a49fc6f526d124ee18089ae926b132ca4148f9809e298a3d5c7ab139d1e76337864d0d59155648c891e89431f844d4807d00f60114024807f01021e742aa899111f226ac49d893513e607944d0895507da24fc250894b1396147a4a5c045008e01244e6851e927723e43ce865d13561b9437a85551342251c465920f0bda24ea4a3d2230e720f7448e493b9352099c392893b0cf6120c951894b139e09344758842927726a403e807b00fe02044a383ed12761284a5e92fb135926864d08963008a010c0c2819a934317b44d049ab933626944b189a1932226a42aa879d12c2168492189849337) (ReplayFast.packedGroup 6 0xc1453c4be381d6023a5e9cbd31d6a03947544bd381c203747de48e782ae239a0ecc1d903f92c7e12697c284df09bc58f4bc78472055caa4839e975f09c42ef8a20964342143489098963f447c1368f10833306940cc4b19808200fc01d8ee6959b0ac43e1435f8e120d7a564c033006a0c62540ca8106022b22541cacd06022a0a58ac4852d5d2be637783db2f892bd61c883a307421c84047855b30c12bb61fd890695d70c2c0fc4ac38b6a17222ddc5bb29992b06371851d0852002255ed51510dd2aee1c987030e412ad618189ae956760142904aad96ae165c598426b84d60c745024aa784da557a210c42108791f863f0933a954b12d421c4a9d8076037c977461b87b6186a53ec4d714911876310861d2f4929eea128a4107f2290a532d5fd093e534a531c0ff02e51ef659d82dd148d0626183834a802308a43de87a5018e003c0088188948b03fc2998132946f0354998965294670feca224a3184820d2a509c3ef1525162624298950b2e16221cdd5eb01260e6a508d5b10185282e108978094031c9cc2b49ff890a4ec24fed1330bce44324fac67526d927ce07884f093df11e427843a584860e923fbc7f704f5041608296ce911b0ff444649e78ca64ddc9a689e693db16bca6549e7807e010437685e293c700d40eb96dd0875278657f83db1509277e158892493bb0d6ca2449db81be08a499e963093af559c19187df0f66046a422c70b088a19dc2cf848709ea2114266401b803629ea4eac01b2631274600d957c939f006c98d49cd80364be24e5c01b2c1d271600d94229387006c927498f8036263a4dec01b2fd526de00d9762936b006cb8549b380364e524d8c01b2e4d228e00d88a2935b006cb6649ab80364d8a4d2c01b2471268600d96a8933b006c4e1499b80365ab24cac01b2671262e00d9680930b006cb1b497d80364c5a4bac01b240d25be00d950292cf006c9ed496380364f624b0c01b2555256e00d94548a0f006c283495980364bda4abc01b2415255600d930c92a7006c954495180364b0a4a7c01b2549253600d924a806f006c01b408f8036023a0fdc14f03f50efe4a683bf230a127c8be43bf894a0efa4a6cefb1df2127477a488d840a2232137c26f04d63ba24a5c26d1279124e789826d224502a6054849292931b74a3e8008911b4a3444697e4928f173c378830111651d4e3a99892843b1a2c343821c9287006c23e930290b719dc42d48d980a623623f0c35d0fc10a6606c82988a9f03742a7493f81ba5a32421c723108524f601f8f7c92731c9cc4149378dde5ef23d3c0530f4d079e02681e69263196c4da45f18c7617c2496c227264124261ec89088237052408d404588ee0112493c2272c29249606b957e923f1c44c58491d8dea5d7a48dc6f52a09246637a951286971bd41a543518dea0d421a6c6f506991be637a86f8922f1b1c36486cb0d8a14641a146298cc21a9a13bc62904ed18963938624922b0374ae5490f8e465cd2485c725302524263788f8c920f1bbcb3e448f8c66123a481c7272e61070e0bf81c291ff038cb834005829e001247ec0412b6d23ee02c957a91ef1bd4a8f48f1883a5802476c771306123ae99895aa91d30d14c0748e7846a562a08dc0f9023500e624f800d0f3202c40038013007123660728a4490c7052407c8539088e551230dc783102e0c0ca7f861b077120e627a853d281e211c42c481586ae29023f0c2ab04521ef21a7c6f5069d1f060ac81ce8f5714e4af847a788ca01f23a8c47b29451cde01d88628dcb035c51c464181ae6472223c7a71072032400984468b2b03e4ace44cf8836117c2184335847e058c19a83a48943145c0b29690893704c43e083fe880f1c5c38c86d30d8a231c22c84770a390ea61c2941d07110c9637e8705183d0bee06e95f685ef00f401d8ea885af19c442384d727790ace404870307265efc1af42a988f2147a153c2b1055a4562152cf6b1ec20aac7c1429f8c7a1a9a040c3010726140a03fc14b02ae3ce203ec03f288101ee0a7813280cb3d2485682ad2171012600d80572695011e06d84c7019501162a2810d0066115a021c01b02561bd41a695050dc24bda01cc041093e119c9d7401f8c5a18f414f401b803e006c250890f128600e4c0d82ff060e010c1fb8938807325f44b389250072262c03f807d075a1c4cb554043803624641eb801f12861284487824f0ea2259cc4883b880434c04908401f927e006e16b89850036255c00f88f10942243c48f85950dc9007e250807b00fe190417d8043008e19a4bdc829a803725644aa80490c82006c26b8974803701ec32084a100fe008417b8081092a13c400d80d1123e010c02282dd0e6e09b400f8ea0808b1974125807b0c82128403f802105ee19fc2418081092a13c448f82d7008a011c6fb8feb222e37cc192832307525b9445488d30d261ce44ff40498042190416b88ff054a241a00fc4a1008a010c00f80471d6a3ba477c832105620ab478a40218936247c32082d7099e27fc37782a705520fd415980210b6616bc4ea923313b9008603d80810c821254278849b003612840688043004201243ff845500ca127c75184c51d3d0ace1fa849b0942007c010807f0102132426382b50b6e1ffc10e845522c10aa626787aa854f190416b84cf13fe196448f86ef0e4619fc03d8081092a)))) (q (q (ReplayFast.packedGroup 6 0xb7c76d8ebd1dae14d450e49e7807a08dc6688ced023e1ecc47790f9206a565c851471d8e3a038c06f8ea88e3b339411b849509aa1c7467489e7202e3aec7d39021007607ea4f3c4d50d1a170c4f387749a135d54068471d85ee1c747cc8fbb03f7013c0fd49e7846e1a34baa81c7273233f43e88d0913ce001c3c64d098f9e1f4c99380b119b23aacacb8ea69a0b057c5e3433189ce13acbfe800b0ffa0cc419d812b0dea065405d84b50a3e14940b385bf0a02253468081bb00aa0344b9289509a0301241d0814499fb288416e8a5099ef024c6474cf1930a00dc0ea835099df01349784ced82aa052481c4ce9829605647d24ce588e2119480a4ce1ad4202e44a84a3bab86586a3fec00b147627e40b3812b034603c423e819d2ffa2f1c3fe823702ce03c423e894d0636334487190b7207e587c3d987df19c223e406c82df1eaa559c4ea824321513386305860517051ff6005812b033a068c07889f908fa059cbfe8bc71476253411b8fdf1f8a038c7d3814b31e61f843e887d3201a1ff4670895704ce0a640d58f2e99c3125425a901108d600325e3c0490742337251dc5c513f304ac0d193f90a3e13fc157496582a24f74b5e48ef80a628ea005c8ef02561a440058ff9063643549ce8ccc91df002c095831b0d1a27e454e88ef21ba333480048ef80161a344fc8a9d025623bc1f7831b0b8a54044b24a9d81c6037c7684965846e2a74670896502a2055486b49658076047c3d987af0f361f3c0e790d721b211c49778007130e2f1c4b24ce1807608dc7fe8ffb1f6a30d423898f325e21f3c003898712ca4c9c5e3c59701612a767578ed11e1611c4ad749f991de04ac18d819512364374800909301c6552a48dc12b178d23be09588ef0345219ec1c839e8d1f3af476a82a188d623e20f7c60503dd002e34781530636047c3db882310ce1ecc3cd87ad0f8a002c11b869102561a34bfe965113f243f492290ff0ae21704880891b07de32d43ba819b1db2037c150850f24a643c454e80072b7d0a8606f86f51292054c18d82370d22246466e82a092371a4409593f31236067486f8ce1060e051492480d9206e0d647a881ab21d132d61f5819520fa03ec2bd8599092a51a465a8f5099c3054c11b869106364fcc48d8307028a0a86150903693f31a3c0a9831b023e1edc43396512ffa002c11b869102561a344fc819b19c23b6c06f8153023e1ed440887b3073e0a84305903905c206947a94ce1846e15c42e28ee101be054c65d82a106aa40fc66ec109028927e618d811f0f6e208c3d687c5046e04ac47783eb032a27e45e39107220a41fc2df850f01f6440487a857b08d6166424a946900be3d5406c878e978f03c42e2851f096a27ba4fcc12b0dea4fe429285c50b7e586c884910720fe02442bd80fb02e523be09586f527e60d240ce86e101364fe4292961b0ae207d4b2047f7ae12611cb3a468f80161a44095831b0d1e1c761348fbe8d1f08dc238871f25d509a67de85c51f89008666290f6801727e49f783eb07de0f5c0ab80e3046e1a3c095831b178e63cc301871d0c161f3c3e887d32b5e1f6c010819b015a09a403e800b03d509a63fb878d128a261c13488f28fef25044c188ef04d31ce412687f68043055cc7987cf264e1f4c0718bc70c161c7c11b915307ae1a440b5819519b22a7466e8007128a261c13480b1060a008266ccebb1d6a171475b49f981c608dc09593f3069227e40278cd88543047c47c87b50c160a8266cc3070daa055c18d8bc7198a17f430592f112da17bc93c85f493f3055c071831b13f2336266ec03b02ae038c11b8bc731e6182c3e792f1264e001c0574cd98d22246c9f986e1060e04acbfe93f90ae205147d385c51f4533560ab954904f933460718ccd82a227e2664d7fd0289331602d812b03460674370812b0dea026c292841d1309330e07f948099831c4c18383869977054ca76811e996f2ac43cc4cb5812e05ca1c0c3812ce10ce637a83390dc532ce14496e6996308dc11c822d227d32ae8a7822922dd329e11682392159328e1b797b494cb024c5324c9fa96e030a267d4c5099d326e0ab98d6992f05844e54ab184725cea0fbc31b06423d6c14481f694ff08f410d4a3f94fe2ac41fd8a3e93670c3c4d9435f872608141af4011855a0042431c4cb10c5324e0a581491f65323ec3280ae990f054c3c7426b9ff2400c7e6826b1fd5316e2658c5a990332046438f1f093a3c6a643c49f094647b2640d1eb1e3a12948fb45559eda131c8c144938aaa3bbc2494c7b886a00da010c021077931de213803698e713d49d1920498e34e344ad49a9849a26a2636d235241e0c141fc951c98cb069c206971707e5317e32d989893ab01544ea4c5b81aa218a43bc241050e0bf20f6c11b0f661e6c3ef81ef03da019cc9e48758b3221dc43a882b0f8a10b4009817298af1184aeb4c538d9a1b8428e4c4f8a2e42bc85a841b2bb1312611c803d02a6571a61ac15502b2056c7da4c27898e5834a798448983f0afc9cd4c1581ba584417d806d2651303607284a3127e1f343e787b9264e52547444c0b81f23a22291c4532b0a13fc2914bff8e465e525fcd127234a0c84805421f83ba087a22bd3971592115a5f6cf5121660ab48614be582a6055c7cc4a7586060c1453a4aef829628da53cc7090e0a1c1c5774a6f94de) (q (ReplayFast.packedGroup 6 0x23427d851f0dea0c6c2db817b0b8e25440f8834f178e561427884950a4611cc40847b58256147c3da85b70132586c2e347b5a7f21b8404581950256022427d86f512921d7e2db81bb004206fa0e8c241048a0d3a045c12b03a24fca002c08b000a04ac28f800306361a342e485cd1236066cb6381ad1739022e002800302560c6c346808b23fa432c7f989651dfd022e095851f00061a34045819523fa10de2e6961b013229f2045c14727f21b84001812b06361a344fc93f306a2057cb3990cb1fe6462461887b129c50016095851f0d1a10dc1f7877501161d7c0cd800500aa06b42e380ed08f2023a002c12b0006147c346843707de1dd404587b50ebe00123dec6e7161d0016095819b27f213ec37086d92992147c37a831b0b6e05ec2e38479126a07043b08413075a0d3c3de923f272e32c40028a3b10ce33b408f90c51e8e3b3c3d9847105c128ee7f88f2709963fa2002c0051e8e3b3c7d995e720550016002886782a2047c9368866800b3f547f68fe11d5a3e747f4835b01ba001249ac47909fe015c4d2843a8ebf1d7c48dc47914751ed609594c9311e0bd22cac11f0f4e1eca045c68d086e0fbc3ba812b0a3e022c041814723fa246c3da815f0b2a16dc4f785c68b2b04ac346877527f213ec37a80030636148e24a819b2992623c2db817b0a460344408811f0f5a1ebc3dc87cf0b2a219e0e3881581ba035c74d4595a18a40ac2ca90c090233fc47568f27126a3fa23dac12b0d1a10dc48d819b23fa051c1f7877527f213ec370800306360d3c0b494c90a3e497465895850bea623c6329747034a205408f87b50f5e20443e78867039242e240acfd51fc23f9465a881492371a341f7877512361d7e2db85c6886f4fe4370812b0a3e068c3af802719ee021c21b8956804f009ca394cf789fe023c05f843a8ebf04ac0ce81a301364fe4370835113f2147c045875f0b8d33ceac2918299a32e740d6819a998b29ecc7e4cb59faa0ad47934bed80aa2e767b690cb1fe6035c6664a7d9eda432c7f986e5210928ee0788a3a94a316dc2e5491385ba295a47ac1ef28d11fde48982dd11e91f867fc8f091eea33dc82f47bd8da65cb49ef895088e70544676436d82a653ac1cf433181b23d42167c2cf142e135c50c42cf8d1a0b7453e87bc83df0c3437080bb12b1042e02d8473011d002e015814480070cc4001812b063649143488cd1203d000e09580030336000c3fb83310256002c08586911f7a40dcb0f87ad0f6e1f14411812b1f7a17049139101196a43fa085c0e30016000c3fb833102561bd418d97fd0ade17043488cd11f463eb480e87ab1a21002e00187f70016059c198812b0dea0c6c3468949033a0fbc1f583e306761dd4bfe856f0b821cb401087ff037e03a404c94690092253438e83a1006203dc280810b008a14943ac96dd04ca0a8c0f786911f7a429485990f7023a074c3d687e529cd07beae7831b01c633343488c031f5a406c2bd901c80431cb4a7e875d0215000e3fb833100160b6c0958003004207bc0d1833b0d2208dc76c8fbd206e429406f836d11f107be16d800b06621fdc001802102560c6c0d1833b19a208dc34880e31d6a3e8c7e6803b009e052c136893f0f9e1f443ed81ef0f190086bfe856f02ce04240d280f51a01000e00583310fee000c34881952ffa170488082cf206e04ac7de831b173a512429c835500420744aff42cf86621a4400582db034e04240d28d0d17da0b3c199ca570c0629420e8c24306a1000e3fb800b06620c6c34881d119a206540958fa30296013c0958cf3046e038c37a894902ce5ff42b785c131e640743e687d10fa61e843dc87e12012331412183332bfe0d5493894b10262403c0019604998b04ac1a88fcd198a34563d390128fc3052c07187e11fb625340748f2b0562032c2658d1193ce404a0e8c0e301360cc4005812b1a0a08dc34886f5129207243e687e50ace069c8048cf30212015c0b38cdd034a34341aa94a11e563f6c4a881d129f5341618d8ccc8fef0cc4095868d2ffa53242e385cd27f2147c27f85010d22341468887f69a0b04ac2e685c71a0a0672686c15f1a19344618d8195013606a467895850bea34546688d109a2b3f6c80c8fa3202614d42f38b689a2340dc87b926121fa03e429a83468fef34140d1475f8db21bd4095894900ea020c4a887f70eea1d7c4f14cf180b233c2682c3ef1a0934361b981449a0b16dc3ba4c31823e046c0aa9072959b09b405a494b809a3cea3fec0d901be3a6238ec15f1a010db6302949c8663002c3fe833b09aa04ac37a831b0d1a5ff41988acd0e3a156c23e85c50b7e279c2788c3101a603b4078836d19a208dc686436d92960db40e0471d86621c72566c3312ffa002c3fe833b05b604ac37a831b0d1a1c7423e85c50b7e279c2788c3101a603b4078837306de0b3c6828ccd21da3b84c548acd1ea9341616d8f2f315e405c81184cb14911c7609593f909cf147c27f89c686635ff400587fd0676135409586f5063613ac27383310336341438e855b0b8a059c4a689e71296334468880df1dc1344684d8d0da1f640fc672c46511f1252e4a58fc493cf561422984250a49252e07190171f4e3f4c66c8fdf08ca052c4a5471d80165ff427584e702560cc40cd8d050dea1ff419d83eb07de0f5c18d94c90a461c744f380e301be) (ReplayFast.packedGroup 6 0x4ac0d180bd01820674c2380030dea1a343ba83ef011e00a4c0886e127e657fc209854c87df099c18d822503ea009c1a48811047e2f1c3da8f9d1fd63f547e48c932aad0b4e37a835106921b840b381ef8a4a2accb1f808e80fb11bc11c88f8808b08e401c4027848209141a44005800604ac37a831b0d1a0014013808d044a01140d1819b07de07bc05081a505a601f40d697fd0b8a1c744f3875f1f3a3ab47f48c9300760374ae387d1127d1d7e0a8811f0f5a1ee44b28ec11dfa3bdc29c8c0a8e3b000c865407d8d1a009c095804503460fbc0f7819b01420b4c00281a5044a0234001866b0e3a01f47f9471d8cd65ff4095819b034a1bd418d85c10ebd19ae33580dd01ca3be2335cecf01c2430a169c0770dea04ac4a482f503a21b6c370830d12b22614292841f0cd60b0a0f7c12b008a066c013800500060c6c0f788150e3a1714169471d82120224095871c902b04ac022819b03de06a40d183ef004e0224042808d0d1a5ff42e58cdd178e1dd4183871319da5d1a38ec1d1060e33220f7c12b008a0014001831b03de171438e82d28f6b333481590ab213a23e40e9860529211c76013804503de04ac0cd808500ee023434681d10dc20c34278817b12b109a640a8f4701aa3b3a0f7c12b008a068c013800304d207bc6328ff283df0474112831b03de01f603e8bec83df04741228cb4823b047438e81ee84d301140138225011a0014001812b0dea0c6cbfe85c104d20914408875f99b21e7a134c0050b8204ac02280030d1a1d7c5e98a5f04d20a8c17a475f804e0894001831b0ebe204466c475f825601140d183ef0d1a00143ba85c1126a0bd238ec0e101b63a620f7ced901aa3d4208ec0dd01ca035c7504045804e02240428077011a04ac37a81ef01321ed43af80452c36149428084fb12a234040f8834e808b1d7c095802703de1ed40e8946919a20654002800306361a340228b211fe603ec08e87b1219646240a894e2808b04ac0e88cd1032a482424a83ef0112021404686f512920c6cbfe85c10eea00843ff8cf7047e0e8438e804501ee140429288ff1fde3fac7d48ff11faa3fa42bd85e7098a2f5247fc495023a1edc4118a7d199a039447f90830b32461a67bc6f5011200840e8831b069e08ec660814501ee33dc7f58fb31fc23f547f280e519a933de08e87b70f5e208c3e781c914fb431c83b90c90b3315ec2cc475f8256009c0f787b528d20264668819500ee1bd43af81f1069e08fc0f0825b2a8d1d6e3ba875d0eb606f23afc9510a4a044c63d41ef804e33440ca81ef0256000c3468a7d07de022437a812b12925ff43af4ced84760d3a66ccccd17d907be013808d0dea021403b812b03a207bc37096750a49277666680e501ae3d7c7ba89dd1e79334604280770256022c0f78956996f23bc8c04beda18640ac23788f890cf013401e8ebd207640b4b0c8153196d148eb0c846f009e053411c933c804f04ac01381a307de066c00280032ffa15bc2b8852300aa06944ea808f01a603ac4338ff3219601f618d8151023e1ecc0a891891dfe4154237804f29b601f411c9119067645ba433c56f0ae2015404780eb01a62754bfe812b0336069437a831b0b821e7c68290c71d9e430c864902b0946324cadc95c113ce43023cfcfef1fd63ab47d98ff11f3a303429c89e71fd1148e2b8856f0636148c3cf80f5011e2fb42e088671e8e431c76790c3313a4322433ca5f0636219a52fcfef1fd63ab47d98f271fe2128caf6479f8ae20c6c34682f505fa034c52f85cb0352319465a833b00be333481f91032152052407c846f0f3d32d602f8ccd207e440c86e814901f208e4237878e98cb1a3417a82a31e5e3f1475d8aef1f4d297e151868d0b821dd4b7895ff19ba09a46668a5f007a3d247a88f3102a6013c08d823908de4fb252fca5f1862046c3d687a12ca6596476f4c319d7a40ecc4e903c94bf3b6481b9653295a046a134c55b14be09a47548f231f8262747e14a5f9476071c3e687cf0fa21e849938a5f000e00046188f2915623caa618c093019633642648eb894bf031c74a8f2b2bf63cb251dc15702963e7a49ac4150381148e18d868d0b8a5b1c169cff310ce432a013c68d0006001429180270ae215bc48d889702560c6c5ce40278ae215bc48d97fd0dea04ac4a4802707de06543af40278b8215c41d683070ade246c44b86f5025625240ce80270136023c05f82d30eea2464b78841309fe140428787ff19e224d40e042d3860e04ac1a885c5102217041aa856f2ffa1bd44a4831b0e56149c316863528e6497416989e313ce59dc49a89f9199a512481549f99fde3fac7ce8ff11fce3fa451d849d0a72568249ac6f502565ff42b789e7033a171440885c1034e24d46828f47218642f486490c12156132415a85e714bd24d67f78feb1fce28ec24e8b2e8a4700142b7857112365ff434688970dea04ac4a480030a460fbc0ca8a7d0ebf1d7c3ba491b80aa03a404748f59f523fbc7f58f270b523fc2408d45f28b63da23dac05511e9148e095834915d64fca21bce971e7a57ec79f400582564fe4370800503a2022c28f80030636148c2e48cd1032a10da291d3f90dc2001404583ef010a04aca64868d0eea1ed40cd85230142623c06845238d1a000c00293f90dc2022c1f787750f6a04ac0cd93f90dc20744044808500ee))) (q (ReplayFast.packedGroup 6 0x22b6b0f80f90f5a561c3dc80e5115a460429c9186871b51a40e08003085200243b78ac914761cb4346875d17ca1b8c0ce89ab12ae0f2c04280d3278a623c0e387cf0f5e0e3408f8f9d1f424d149cc438d9476255c069808500064f140e387cf0f5e1f4cc4789ab2c3e09ac00193c51a5a11bc167838d1f91047e65a811e9477054451d4523864232ea21dc5170a1e11ec28a85230ace15c42e285c108760b6c21480090e5a000c67283a7075e0dc48ff82431a4e590a672c5170a1e11ec28a85230ace15c42e285c1087602f41698ce50ffe231c6938a9b01ce4e7481b8fbd21d2437c1ac92489a4f06540de4ce588f6145c28785150a46159c2e285c10876539421480090e5a000c3b0875d0dc633840ce83cb021e5dac18c4ce18852002414a82852b76191a21dc76f08520024001843b15930e9c6fe871328560fcc4ab443ba8d20cc416d926308761ffc4638a9a887710a4004872d00061d843ae86e317ca06741e5843b2ed62b225f2c76f07e62c86396875d07821b8a54dc69121ee40dc6728fbc93cf1d64a58433181ce0cc2291c47b0a2e000c29182250ae217141d782d3017a03bc4f34a7d817a023a4f3c06713ce54ec92645238a2a11ec287851700061a3453e85710b8a1dbc2918fb32056430c47c846108224302291c0ef2ce6148c66c92ad12ae099c4eb80ef12ae099c0ce809b19b207bc173846f01a2219c816893d91f23ed2433c8671f3232d45f28b2090cf053447c8faf10ce24f47d84a7d8b8a145423d850f0a2e000c2b885c10ede2a6c7d990c720562044861961f28d2137c3db882314fa166c0ca90bb2eae278254dc0d300061a34b398523255a33640ce89570136099c0f782e701a2275c06d84df09b62a6c67095a893af275c81b4aa381b6137c6708aa293af3ef486f90a513ae42ca680c42d0832106c2299034801b00346938d0080270104027814d11fa4ebc006841900261e6405884531dad35163488f189a831a448074d0180821e343cc84a52b7e004c9d74bd38542013c0038ec120a62f4c82842a188de0a8239bc157077e1cdc020800d275e1e640098d0101623be2680c0411a011cde77a873721011ed676790bf2056494c3da90c29a4f1e64a70402989aa11bc01488f91d8223e401c905083db08e47f590531df207b488b4d239a4e348a5f6c4d501c22fb269ec1d903fa176c3714111a1e204448524d39a356417c235823711f134d63488fb29a6313543488bec9a5b347c69186911a4f0394afa904e9a471a447f04d1f8d2242e21b6d2631f7a0db48524271a0be465c8d5911b1e1246dc027814b04e211ac11980dd31cd347682f91ab22363c248db908b009e052c235823301ba129439b482da0be3fe48d5911b105a3c223c7c1570f1d34660ab8f191d963bc4b2e80ff06b6537c3ec4d11863a17e654885f9151d2afe18e9345152d241601f85df08d624123c7d0451f9a3ba4895804f01f2037423582390f1d0db6190836c8bbb1cb4add843b0bba191c01a823d0439177639695bb0876191c56487610709148e2918c6484a3494c47c903683db0c84b0f81ed0f66192c2ee85f90fbe2afc58582510f0d3346029805120951a3e028804d1e69009e26a9253004e259434788f919a13416237803f2c15044618e81109a03055c9ff4cd1807240ca664cecd2142038401c4ca79daa57e483d4bc789aa494c81d8ca719a110ce5e38ced08652e760278b9c978f135492990d91da2332484f90d109461e642ef8bc699db135425e814d20763af481390330946177c59b44339632135408e925300e21e34418879919ee33b421980391d9933de76e803921e510ce2198ced9daa58647a644338bbe12742194ce19e8a0c747a54cd980b208f40474cd1a04e40a481981d30bbe12740f594e9086532d665a90410646415a291c9490e5a065414582f528d20fcc34582bb286e5b7445842f78f363f0417b8f231f323aa42918fb490cf3edc7da831d1f5d1e6e06d80e51e45153e237854f0472576c11990408a9f00f447c854f0642418c79c8ec32c32013499e454f91f200f475f8f33208e128c026854f0f1101f626a811d10ce587c3d9879b00fa332686c8ed12c323d22433c4d5023a219c7984cb5863e0c848214ca7a04e40b418e902e9927036cad480e5063e3d2a169c22505a6329a632c28b05ea225c1f9868b047a097420582d897e3414424f905297c706a48424bd3893e57f401c87990c0e2f1e4158432964323e45908b9d809a3cc2590c03d17e11fae61a87ea93cf3ecc855822d17d9261622c842692cb054c0a88149205923fe79b8f651eae3d9c40ac46b071901167f5917b22d6011482947b5829a00e23afc1670e3b08fc1d646018c1a181c3008c288a9b177ca6843ef80aa2f8a014cfeb1d5a3f840148fe685a7016404742a188d645ea022c239054100a60ab823908d600e2013cfbd24a63ed47cc8ea91f720534022400586ba525a001c00507d604ac34681a3018202f4013800308fa13c2013c0b901820fac09593f90a3e13fc2808cf1087601e46704003825600141f5819d0346611c34680030ae215bc48d81f50116009cb2186d5005206b42e54029833a1dd42e081ab0ed9000e00283eb0256068c05e80c100060c6c01483ef05a60a245ce43ef825600141f580030636009c5ce40298ade15c4bfe800507d6) (q (ReplayFast.packedGroup 6 0x55c82d8ec320ca418c8128017290103d6396840b05ea0f9c0cf957517d9003603e85170b8a494c09185110a3201dc00183190c0203d40d5811d04a243fc76c90d5206e43c40a684a5001909465ce843281eb000c03e85190a2215bc091831900ee171428b84bd0ede15c42b395cf033e0fcc13380f5220241f487f8ed921e21fc42bd84a5176503d63009253163203d4bb280eb19b20944676801300a2013c8144251a1a2427c2a68ed0802733dc3c493271052329c24e80391a02004c76840f589be038476a8ebd1dba3b7c3478ec680fb1d743b785c500ee000c0d1819b078a0fcc133825101ea01f20f6c5672b0903d6305819b0ade15c42b381ed008a00a41128cb100b2023c0d580f4808b28ec022882d0f1e073c3e787d30f5e592c7d188151a8100a651d8691005107b60cd816b078a0f5c4a4872d0006143c28a94b1021e0bfc18c88c70356153c3058a3b0fc207b40ef81c68a9f28ec2a7869114bd153e305854f1999182e071866a80fb066c00181ab00f90db633580e701be3b62169caa324c60f243488ed921aa40dc06f836d0c1623e203ec56f0ae2159c07a82d3023a25243968aa300fa2a6c2878515118e043c18c42518ede000c03b81a303360f141f98c3112921d842b785c50ace1cb40d5828d04fe047432382510f1a1d6492b93b8886f013c0268007086d1d660d583c507e6099c9008a3b023a18043ac841324791e3651d81ab27824ee420981c7247a1f441c686058c020bde2ff878c84a3181403ec11d05ee01f486a823904a1009e08e860105ee009c1284605823a4f049dc86010c0a0bdc2ff88f885ef0bdc7de43f794ae0fdc5874c31807a00fc01d8eaa9853437c8788ed9175e42925f6c3cb0dc51ed6931866b0f6a42e218cd6ff248207760ee837906312b26004829718d2379c5d78d9883bf1f4c11b869103be1f3c3d787d1007a587cae390709547498c1e490c317da3b3a302d03718623cc22ffc6050c1617fc61449498d9225224f1c60113c62f1a4fcc9f9234241bc1ad915693f327e482f8357209927e61ac835d2295278e1ac835d215927761ac959491631b3445849d7ab8a55cc37148678c6a621a3cdc14b02ae417a1d4c713075116a604b972280ef170403b4111a1aa044486f4077800601dc1d3811f04d7104c0e041d98c06527a08fc71312bd01de0ec807713ae064442e85670b8a15bc4af868d032a064406080030b5224d417a81db1476071c3e787af13ba047c3cd953b10cd047e08f826a93bb1a443cd45a98d1a0644060893505ea16a24ebc68d2eca1dbc3ad487581ca013c0a596132c0d01de0ec807710ea064442e895f81d20264684493d8d2245a247fd1cd1a2244aa43ac0770d1a51a4c23875a90231a44815480f8d22431a3adc0e9013203443ad988e8d1f03fc2bd887480ef15bc0ec80770ace15c42e297650d1e06440ca880f1476076c0e387cf0f5e204405e886700b2023c112823b1f96047c6a086911e5611ac67748679476071c3e787af0fa25bfc65884590876219c47f8d4120260104ae348ff999a587c69c831f20d5219e0e387d32c2612e401e8d409023064451d81db038e1f3c3d7819500062044a9d811f04d624d41674811832a06444ab80851476076c0e387cf0f5e000cb7f8cb108b210ec0ff8a3b1f96047c25c826a901f076c001879a823f587c08f479b9476071c3e982a1008a348c3cd83531f9623fc11c880e8f3728ecb7f8cb108b210ec4fc803d09711a3e0ec80770b8a5d940c885a9866202a605483c8871b013c34743678d22425a0fbd0771e8e431c2d490c88153498c698825080ef070434685c503b20d9c1338281051e159c2b8838d2eca03bc66c868d2dfe116421d8191147659cc7e587610e5a05fc20a928b00ee089400d8647015200d425c875901ae07dc4ee8f2a8eb33f2c21d84b9038e1f3c3e895c70fb6478c8af965d226112e6072973c8877013c6684397899646ba1c6c0ef0d1a000c0ec83670ae2336414582670b8a59cc16997650322275cb7f9253178e0e3426f879b2b52324c55185fd15410e360c8886712790d9e3ae975505e907662e081d883bf34547e641db81c620420ecc38d086a02ec05f851508f6143c00181d902ce076c21480090e5a1d741b386e283b30e3421a84b9096202ec06084290012145423d850f0e5a000c346857103be070402a8397123606f40bc81d9006d07de07280d71e5607dc7ba43c99a6a3ef20edc3a7075e2534389838f00ee26d20ecc1db048e07644f389e283b710a4004872d03ba076ca5887592db90e5e16182f483bf02ec060842900121cb43b0875d2dba1b8c1e481df082a0992198c33110210e3656485c112be145c287847b0a2a10ec2e2838d017202f41338571085200243968003072e32d465d8a3b03921f3c97f94af2ef21ebcb70808f05461a2c12982250c8e58f4149811f1f390e5e56485670b82257c28b850f08f6145421d85c5071a02f413385710006052c65a8cbb072e52bcbbc808f05460894b1e4cbb874e0ebca8391fe996b07bc173977897cb039406b8f7495931704693895f8a2e143c23d8515087617142e0838d0852002439680030ec21d743718ac9033a043ca7288ad8796104c18c436786ce0e9a1cbc411009e22b47f88fe11fd23fac29c846101ca257c09b839716d92b2623d872d19c1) (ReplayFast.packedGroup 6 0xdc4a8842680fb170403e418388d611948f1407f82a2055c7fc407d801a0584022807f0ace0034022816129fa0034084800300fa0114206876f0336067414883f281eb1ffc0b0805719ba1c4c8ff8387136a18ec3709383130901fe091856729f901f603e80450ec200340b0874d00061a342b385c50ade1dbca7e803101ee048c0848fcb033606740c180f52dfe06c4acf822503b201fc0ed958711ea3cac6a08ff9009a11ac473407f8792494c03f90d50fe20cc44978c8683b31d34348945b11ea561c0fb41838362319207ad4fd0062015c0c18415081a088c07a418380ae0dfca9680f5848e29f41f9402981ea00a48018321223d04760cd828b033904464af81be80ff01fc7de40f580520c7c18e8fcc80fb003403e8044815361a4b6f8c2a80ff435419090a480fb10a4004851502c2159c01040778dde624a014d11b1ff20c8c8cb400d8006003401481670073090c1d740298b82011400680770e5a000c3ae807d0a3214440918d3d0072067caba80290dc500e6001872d001a1d7403e85190a2201dc01c81230b8a34f413384bd0ede2f041a983f503260a1c1f384130e5a275cae286e3001255646df804106ce047421b8e1c80530f2c014407d8072003403b85c50ede068c03e800303360f141f98353050e009c0548cb12dfe28ec0d581c7071a0bdc3e8407d807a010401d8eb0807300e4022c7ff002500e603b85170336068c21480090a2a143c006872d00061d7459094b1021e00a620995c4804f182c1b6400d8b82003200fc0531295005e4b28f99029a3ed2009c1d929662e0a006c00d0026000c1d38dfd2de25de2009c003001a104c1d3400d801a004c0be81bc802701dc2e2801f097a2c64009800d0ffe1dbc0018017052e01fc01c860b0c02009c138831911fe09bc0e78a2111e6285c3e9842b25dd009e58c860b0d220a8200bc01f002600343b785c500ee000c1f98267002e182c0138045032606f2013c0770b8a004c00687ff003e1dbc00183f304ce005c3058027032622c442e802907121db41128cb10d160882013c00d0379005e169836d0f6a064c3488016803f004c00687ff0ade17142b380770a2e14544638c3105a628ec30581cf003e1f4401380530c09009e34882d30c1628ec0e7879f1a46182488a401f8fa618040ef8cb6802700343ff856f0ace01dc3468013037a009c0c0818300fa0bd41f38257285e1164a9a801f2dea23ec3708c76804f15c42b7800d004e07041f782e73081009e00180770ace17142b7876f001a004c0138b190ffe0fcc01c80f504e20704c428459087615341f98f11157e3ba207ac68d0ffe1dbc00183f300722c640e096c1310a089422c843b097100e60a581571d86410482d8baf20ad009e346800d004e05f401c407da5aa50540c9885c8073485c96d82f4804f004c00687ff0b8a180403b856f0ae2159c0018027037a064c01c811100fa094201cc68d0ffe494c25e82f52de230a4346827f05ea0a8c300825119da621422c803901e909fe86890cd213e2ebc76840f58c022f1c0278b1919921e243c5807110521fb441e80f513c6249c62790b081eb439c875962121c900e626f84db0072278c5724027802600343ff876f0ade17142b880770006068c0cd802707e601f605080eb07de0b9c068401380ee145c0cd817d001a15bc03b85170346066c21480090d1a1dbc2e2872d00060fcc146827f0026531c21a848d0eda23ec36a8179006e078460f81c08073439c87590311da614e4ae440138852002439695bb0bba279c323400d8ede15bc2e2856700ee1d7403e85190a22145c006801301ea00e218cd171222e2afc8b540f583260a5c0b581230e5a03d420583cb03061b8c4a787f7159103d61b3812307ea000c18c860101e90d9e22b879a81eb0a5c30584bd17822c64001836704e223fc150826f086603d42158a2085430a845e992f086cf12f45e0800306ce0de415084dd01e90de614b860b097a2f0458c800308660efc50b43678bfe182c58c811500064bc449089691212251201cc76f0246000c01c819e81eb58f457f8a852d262cfa01cc0391a3a1e6c11c840d097a2f0458c83f507e60c6413385ff023900e6305875d0e5a115c07a840b16420f042eb80092ab2303c4109397007212745f7890518c103d622b84bd17822c643ae83f50e5a0fcc18c826731921b8c07a8437044a32c41bc821e81eb0a8423384d909ba03d460a836688af052c0ab8691209d10de305811d127a00e43488ef2823b182c08e8433ac7a4bc44a289212d26261a08ec60b17a61cda07acd451de9004e00680770b8a01f428b8013032601fe14b87b50d2230a2009c5c5001a55cc03e85170a2214642b7856700ee000c0cf8b210b8a0db43b783f304ce005c1b692530025005e880907d21fe3b6466190368027498c58c8d1f102233b40278012801b01dc2e2807d0a2e2c6409185110a321d743b7856f0ae2159c001868d01ea0c6400680170356047403f879b039e1f3c3e89327086e181203fcb1900fe1804219407f8296055c03f905b1d8657bc8324433882612e491e838c802f2c643ae872d0006067c1f98267002e34743cd976501d633642098457087610cc2a6c0dd038e18143e844339d8a34647744017802e08941f79764802f03943ae872d2eca03ac66c841308ae11bc21d84b90296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1a55ac14f15692afe11c95c6956b056c816466982ae052c83044c18d9e1b6c1c4438dac9a506212cc6d30a390956334838d259e130412c825518f52ab637a9510954b03c413f4aa3829a40e20f8c1f10695233e32d88ce953719bc918858a9507173c39483032db6486a53ec729156929d650d83dd160529ce34a8a728b53035c2d44a738d36298e0788a1094bf19ec37686ac948b05f40cf486b890e21acbf348c3951a0f7c50f464b8b9e192c46149d78d2a275a51dcb9115ba0e4c5494319b1fa2c1c56b83ed16f1044e089831506320f524fcc009094a127463e49e791be200c470888903ca279690d97f50659278e0b392ac8eb311ac3ac49d78d36191a4e8c0f1193d1f86330848d0fc1270e32d824d0f0d26ee4dd90c701be3b724ddc0e301ba3bea21bc47b086d26de235800893172c3407e8adc930f2b441c98a86930b1c6493348e5903a23924b4d1f30bce4592176c2eb05da023a4b2c2ef05e2023a4afc3f915b925663928705275a4bea4a9d4c70d4d253e958873b119621a490788ba92972c341fd8a54927b0c141818a72926b487c519492f86061c141fd8a33243e217a467c6531441206e33d865d049a543c40d881d0d6e233a490cddf13c9244e9b790dc92130474b804905a2b60aac1588f6291ff118461348fd812e22b247dd32d181523d679882ad205123ce5f88ec091d720cc22548c78f9a1f3c3dc9327292a04ca458c0ff1d11044608884bc915b039447547538cde1d4a3cfc1510f3d218e1f589c290b71c9c42d40e181c2529a210c50f08411fae0a887ea905b037c56648218e4e5d4a40aca75150520460ac8a44853308a414c480f844e521a39bc0a30e6d1ff60a88ce88fef11e455247f1844e596a0eac23b03a9188602a89d084ef188413b47e18dc225623dac6ef31491e7e06e989e8f371c544db478f8c8a262a3c6cfd104da3ae23b6c3f128d11dae9ea887f0ab11d868bc905506b245ba008d0cb1eaa0364008475d812e298a3adc46510c51d662328f86822311ec08884a88e6f0b1492a4605881e01821b6c36d0c091a3e5f5868f0b4616845e8468f97b21694604468ba8d2067a335c157029641921c0c1bf070206ea18ed0051ffa0c747e74665a5361a4a305c64b0ca22882302d569177d17fe0c885fe8c03574402245ff8ed65dd221fc47d087d136e26d91f08bf306440dd42a78dde0a9a010c0210b6e4f4c00945dd898a315a153c64d253a624a134c2a704d1153e0a8814b1f4d137e0a881572001136e2658f9288af132c4dd443788fa12f2198c0d701ba3a92002d17920aa450c0028ff28023432c7aa8331207e004485b4331a1ba40fc1ad90b6822312f43328111097d0a9e07187fc85430a840ce42a5a286179c8c142a1833603041f9426f8dde4d82135caad16c1087e9798172821f551c0cd4029854e0a9408791768043003404184dd00ea00840b280288043003426e8075010600840b080298662023a010c021001a020c34684dd05fa1dbc2e285c108ae09ac05080d109be06ac0be976b2eaa1ffc26d86d5043e06541a681ff0bf209bc014421f83460fcc10f82d129b22fd4150426b801a13742e0893504d610dc00944578ede1704346819b0eb606ea07ac14d01e909fe04d80c284df0fcc348826f04fd087e91f821f069d1096317863f097507de0fb834c86f3254c63d81d88633098c01b41f795d60d22087c2b52281008600683790041011608097ca8043003402280210826136a010c319001a115c022875d0ec21dbc010872d0df2004c2eb93b9021e577c01a8423084a07dc45686e28a9b1c0437f8b68808b170402244d982c2070222bc021033907de1a683490dbe07da18cc00d06320de60b2857306634eec00943198042068a07ac35b0021008601085d7002500860108195001a171407a84bd08f612f41988111891210f207ac0f50d1a003422b8111311d007e027801e81eb13641f5800d09ba00842e0817902f615340b094fd19ba0de41d7831903aa03d22a6c00d09ba020c2e084df0a99060e25c818325e1137604684dc8a9b1704bb580130e1e623c21b407580f201d42b9451986160d3a26cc00d0951008626c802102231c3c0094021801a1dbc37c85c1022200844af97648223170408844df8d161d84bbc4083810e020c2b944d98ede003437c84d889bb02242b944d9801a13642e0875d07d6066c93d81bc89b3003439684d889b7059cb6595fe89b30fac082819a88af52fca1d8572884311ec210443b82c2337221bd3bb27725bfc2298035043507560ea821c851b0a349b84433847208dc119910e8797203c87f43c982ae23f2153c2a705490a3e27e850929965192140c281051e191a1d4d76b02890e3631993fc86f35dac66e436d8c0617f45dd40179476005a1b3c47708b100860b08020866319a425f4319aed64bf48a442f7849a54f2173ca27141a03f450742a1870a0a844fc8ade85a7244c51342a1969e135c59e429387be285a141d34507b228a213fd11122ce0c847f1427194da0f7c506426fa68a51aa128d05723220d748a241f785260a0a0efd6f108260ea20edcb7f16ce2d244228b7280fb132cb23400d800601f400683ab02c21cb42b3856f0b820e9c1d7836b0e260dbc8ff96ff048618f431b845903c252c409091ff0c76015c09f81d902f6066c08f81be83b3) (ReplayFast.packedGroup 6 0x176415c8621001210a4212801b0c6e18bc2eb836d1b0235f424e8a350d4617046c684c517422e7c2fd8ba486db18840048429084a006c31b863f0dba18bc2ec86c9003a27ec2e5858d1752159cc0885710ade0db434687710d4e4c7417698dd31d60ea424e89cc875300242149559084a175c1d48bab1b590ea6004847f109e20ac532436d803a002431b836d13f212741a08e811cde354c3d58d2902460ea43ba436d8c7e1b742c68009085210942eb89f11d020db45d88ba30b3e2eda4f8c5d713e12ece2bd8c1a9757177cc888bba9753002421484250c4227ec6a84a65b1ba18fc36e858d001210a45328e7732062f345d94a658c7e1b742c680090836349cba08db70d1e13142fd8d2c93f71884004801b0b82358c31b862f0d46002421484250bae3a0c4f8c36d0012175c24e8bbd324e2f124e6c38f1d01188600d85d70bb2362400e81030b960ae474680091cfe119c31b862f1cea106c26286210d1a1a9c2718d2d1096179c3d08ddb31d6591415180cb197d188673f84c50bae18845d5856700421dd2310c00908362e4469685fb17bd040e2e08e8e803718fc36e86d70dbe27344f8801b0206170c2748d4c8a97175c5d4447f893a1392081c01b0dae1b7c6a0401b939a27c43b898dd0c7e1b7400d85c30b1a3a34b19838e803736247428159001227c421486370c5e175c2ec84251cfe171c08186a7003611fc2a58d2e88ff007400485d70bb2116c29495f11ab60644641849f118e071a00dc01b1aad040e2e38d891d0a0564004801d13e2010421486370c5e39d4081862102ba35141aa86a708fe0bb498e98eb1b6a52a46ed4621803a34bc3e595f10036356a081c0091cea106c73f8429084a3a1423489f10c6e18bc67c86a713f6355c3108103197e29946414d5799f236246ad89090dca32fa4fdce85001211a469787cb01f20d1a4f8c5d7158127362e689cd13d613a436b86df1aad27ae36b86df156d125e24b89ea8bb701642ed944d1241125e24b8bfd13e127ae2eb89eb324e27ea6b3c0f308fa25f255bc5d71756175c55b4d63893a3a0a490c0090852175c6dd89209aaf09ac74741fd8bb60a441a281fc9aa318fc36e8d4d8b1a09aa6a2c5b50089350600484290c7e18bc25d89cd04d534f619d829a9a730a24a90497392d626042fd897293a7179c4e94519b11214641324d3182ae34c269ac9510a4132aeb1d81b8978f2f1c6554d31829a056c81c4d2d88c211249e784e295470a54ad884b08cd32ad43348aa321ad115692884548e431bf4a2887209a4f119cb9084e49a4708b44774d15ad8e0234c3c4bc19a2a63f24c3c98715091fee25a887e86b32e5c54b839315c109461ac825120d20d6c8a8433186622f04770422984520ab414c82090fd21fea482c90522f2450c15a8f6c9a3f18d49b24d1da4fa088a07ad07522ca47148c680f51f2d0d66128835906ae4122258c4b12dc1342668493f492ab536425f895507a9346601e803b1d5d345637e870915bd34469a884e48ffb1cc4bb844738ffa11ca14ac285052a191a4adc2d3172115462a8805b12b5342636286cb0aa5340606d84c928b930d65a18b3116c62d5c95a8b6097a32904c108a568fd72f4465344db8fd6136a5e8c5310b4663f23f5c4c509923e3a239c47317a2053c7cc46918d2213920a9c7eb186a054a67bc08501a12ad60ac8ab499db1c646764cef96022d3c07e8ad082a7435c0a981571f7d33b60a194532521301e6038a2a99d32c3c1c98ac4930f2cf41c98ace8a63261c5a744fd89fa1482295c52b0a61279e12687292e1d239637889e690bf0fec472885e99cb4bec9518b4a98fb0d9c63e4c7798ee2e6a670ce2728c52aee3758aba99a31c9433e824b257133269c38b76953713d454d4cc389ea2d5265dca8916be0e4c5694cb5996a291a603ca0d07fa280a5ebd7ab19762de216ec2dd14952f3e5eb85a30b422f3a5ebcbd70b4a301a65dd7a92f562db21c7c38f0b4616845a24cb78c0633f21c7d7e9168d0e261c783891822253265acb4107fa2b3a500c0a9305d19e62e886791401329e5468ad707262de2578c70715e12abe37386ef155d324e386893a98fb4c4422d4c7794b20ff45704c698cb62322632c4e90cc212fa269c677088a211c44784d324ee4a32630c659142d2bc63848af086670ccc52a4c5785ba2932627c3f915a130c632f87730e8525662e88958985b02a46164c29838233740df4af18dfa2bc2607d203181e50d2613c3f915ad273e2fd8b0a931f4a3ca1f45f78dfa5e0a10ac689042a17da159c301056513de2e984f72665189e313858a89c3273c20492dd09c2263a60fc487251248122c3c6ef0b0d30561d395292d61303e097944a98131bbc90c46278e52189a36fc6d10dbd2ffe9bb93150e712fc63778bfe97df0974be449358d0a0ba489448af87f624d44574bed878a105a07ac0d901e92fae319863b0d452f4e14f920c97a31ff42398fbe978f08ac11a914297830cc406a8f5483bb4a4c0ee4bbfa8024b1a560c01317024f345c846df8d921b7c36e8ac0975f2dbc58283db151529d653a8b60973b11e49ea4b6988f25b4a590c6330c761a9a58cc51f08f24fda3a4c65f0e91254e330895295d70c1c1a64ae5ad2e29ca14fc635053d2b36077828114212b26117963c95032144c7d493d927a2a023c3c6ef0606)) (q (ReplayFast.packedGroup 6 0x1c1c44e865f0ee61d143a48a85166e0f5c1f48aff115e17ec52394bd1671236e2d28b2e913b2cecc1a8b3c90332cf4c1b8b3d159e1d3407e8aff100b0fa4c0b480189f6152a3b1ce550ec63a1a361c30b11d50a3e377922307be510a141d6270606201213bc65b0e7107dec0a8b7680272004b43801317221bf4379856716d64fa451282830ede17042b7855b051e2e045bb86e904ee2a4c509812b2e12489c4ab816b010a5fe40fb88bf27c909de27a8b9117021ba432b85cf0dfa09dc586898b06060f64361894b0c1752f456042778b420fa4b428b3b090a33441e88a5480271bcc9f48013281a289a009c56f0506170414786f327d2182c00188010e4a159c0098a9516da25fc5c1897b16f21c1c2e781e52f5213d42d088e111be16e43fa889b19262c3c56f83e92ec25a1452b8b3d04ee3342009c56f05061704147800310021c942b3855b0dfa004c44e83a71032180c5478b6716e61bac1c98abb060213d42d08ce0913b180cbc28b088027200400182830ede5a1c07e88190c062a3cbd08013297a0fec19948198c062b62400c2830ede5a1cbd7428f8de64c2c14747f38e0e4db42d084f511b50a0e37987430c66264c141442b8ce22272141c6f30e8e0fa4a9c93e92d0e159c141842b0de32c243018b0e8857159cb4386f327d254e43a383e9050600843a18649259a1ca42158b99144e2a5459e8b6d16f22e0c337824d0606121438384f50b9e1bc2215c5672d0e1bcc9f495390e8e0fa414192cd303a159cb4386f327d254e43a383e90506008407e83d708562e1c56c86fd0c260ccc2fe94bd16fd10ae2b396870de64fa4a9c874707d2180c141c7430c921d1c1eb8b9114262cec58697ef144a2ddc5b5897706061bac39485cf049a079427a8701050629f43c8842b0fe62064400938926820ef4193832d046a05b4643437186e20e9a378c6f10f2526e624383408d8f1b1c36c8520936f053ca4949a9837606f420a80d08a6714d429991b2934f2c1c1ee8a1e933f196c630499db1162c4a4ccd5df23a1265e366838680471114011498587b62a324a4c6f52d452486b7498bf2daa0d2a47bc8f7140924666138b0691ef2a1c51e9173151d23ae0f9834a90370f6440d485f87f6293a41cc7032861195632a865d14411ff694b978314a90286050963a80bb111402e47cb89f65d623c3cbef0bf100260048aa28edb00243fe429580120a523b2c00915990dee004837a8e970024572433980120ce2140c00905011b8e0048a628dbf00244eb46dd80122ab236bc00914e51b4600489d0851b002414646c9801253d2352c009193d1a460048a10820b0024082464780125282090c009024118fe00495cc8c6f0024914462f801258e2312c0092d2d188600496648c3f00249cd461d801256c2161c00905850dc60048370868700241a145f9801254c22a4c0090a91176e00488f68bb3002448c45d7801252c22c6c009296d158e00486468a97002437144db8836112a258c6250e7d12b631a863d0d450ff652783fd15ad127e4418562892f057c4a64455966e4ad45a4444f972e2b8407e8b10884b1bbc3768a9e87931bbca8c43a999e25a821cdd4bd16150db662b8a1c86d329fc68e435f88de1a421a0c5a115350cd61ed8786857319f442f42838de22a0a03ac30100e9083606a839a83fb050c4c240258762009204fc09f096107ee1b48334830712b45b441758b2e4a6497486af090a1ae4bc7858482074d6c63840798076276a039c0732f0d01d61fe835e80e7187c30e405d8b3e20e202ac2353251012e1f589c4804b0c6c14140238b3e31ca00ec65b1351006e47587808013002421486d10dba006c02c805b0096008c2e285bf26b601d44a48025092a113c6c889e9003a554c49040258036012c01185bf004a17140048183094a322c025801b00461714317863700e6016c03c84f10bb61a92012c6dd0da24d6c02d805900ae175c6ed8e7502ea274a011c6d70dbe0094011899d139217ec4e0404b8036015402b800908521b4431b86dd0c5e1764364842500961a8c02e81030b824d6c03a9811030617e44fc41838bae267c4cc85fb132d01760048429084a016c4db805700ba016402086d715ee1b7c4dc87cb030627e424e89e91cfa39bc0fd8d2883071b5c36f854a8097006c0048429084a07f402b805d00b601640258041020628d44fc849d13d23604694814b0305040e00d805500b6015c36886dd02063a340ba84db26b6269a0fec6d70dbe125a00dc6c90036634c61881fd0b8a27aa0fec01b0d9230c4317874b001210a436e85d9084a08340fe8a3513f22adc0cb981083fb634c2e08009085210943648c310c5e1d2c36e85d91cfe3a3451a849f19061db465f84c9057262ec5fe81fd30210ae62eb8bdd17c217f45ef420d80361b2461889ea8037006c15c85c51b220db431b801b057217142df847d0c5e0d0427786a5041a0ea42b38571263a336431b86d10eca637431f86dd0b1a002421485d71d26377c6dd8bcd18350ea615c801b06da0d0427485bf1aa10d0631f862f0bae17641d48455075213ac0048429089e12542e285bf0c7e1b742c6847d0bae2adc4a4857106822694112801d2aa625347498ddf1abe36ec5d943a98b8a11f40048a35094a27cc645401d803a002473d83c91c550db600d82b90b8a3a3a15cc01b0bae) (q (ReplayFast.packedGroup 6 0x6a48c781a51eda53e43e6887b0f42035c29493490286460c26580cb284a16aa00ad0cb058a462c0f385bf231e00542d48f6d231a15ec0b580570ace05dc5e54015a31a0b148c581e70b7e463c2bd816b002a015c2b3817716ad015e0029055058a462c0f385bf231e46342bd816100ae0b8c0a2803100562684b1d983d05990b8e162918b03ce16fcae8918d058a462c0f385bf231e15ec0b5800520aa0584bed95cf059b0e3c5be4015a31a0b148c581e70b7e463c2bd816b2196001482a8f6d037e025ca7c84cb0f9a460c3e287e50a8a0d9cb0181730bca0d541bf836f002a450c5e3820a83cf432c162918b231a001482a91890b96039497085430f9e1f4c4148851059a06cc7b685552bbe561420c917f093a079c233842f0c0e1392166d0cb23124b843e687a101ca172c002905528ba248a162d0cb000a41542ad85c9139a071c3e8880d058a3fcc6a28355035206d40d9908522f23db432082b522860dcca37916e858b156c0029055219617244e6958701f62f8a08dc15111f9001686582cd023616fc002918b22fe16d4ac289e923063fcc29a89b68237046c2e6400580820b34865814b009e46342df918b08d200147b680d72bea071cb4792f11fe61f3c3e88535044a274c43091831dfe4cfc02d847501e2064492f908522de0e54aca4005859a16fc8c590cb025e381c0d680ed210a24040948eff0a5214d404c9547230606dca9184750d12495c171819d000a0a5416286a485c745e415180ff029604bc0cb917507a20ecc24d8b030ec20d74093894d22850b36865814b009e463c2e485cb059a0b8c7b683a522fe010429d8ff302ca06444ea8eff044a037423592f08a77052c51794aa874b274429d8517074a3fcc2a087ac8a77274429d81c911f63fca2a0c7b9181514ee1718f6d029605940c889d51dfe089401d80dd127e1f4caa188ef23050e9628b961f1fe50b8e0a5918d01ae53e43e687cf0f424c9c1718eff0126585caf595bf092a132c8bf91832b0a159c43f42e381ae0644afa8ff28237432c0a5918d2312172c97087cd0f9e1ee499387af05c642140d68f6d2c323bfc0c881951fe645d407c811b2ade55c418d832306aa45bc88c816707490b8e865918d2312172c2ce80e502d65654171857f0afa150407295f12b2a1c3429480ff02964b843e788290f9a1f143d0855b1c0a3804b0680970c8251748c1853b02e219fc12784772b0a114c42c8855060a45fc20c88a11166127423385e1085d15067b683550b9604bc0db91790ec20d740b3871d22850b8e865814b059a462497087cd0f8a421407295950fa6172c027812f0eba593c7b6854125de08941aa81b72bfe1d82166d08501fe432c8c685bf231e15ec1668eff127e025410f42cd8b7e04bc70382e3037a06ecaa382c7059a1632171d0cb210a46342df918f05c603c40a58763018600bc04895df0f92460a3b1d0cb210a11f44f982e30b7e4214865812f037a16fc8c7866324fa0d9c8c187ab0ec65aca171c52905c622c24f4c9e91dfe064484295852306118c29a812893d30374ac2918313cf118c4ebc5352d1d24068c6815901ba071c3e789d322fe1ebc3e687b90076595c04a8ff31202415407f95f12b3a14a467949019202275c4edc5292d1d275e0808159038e1f343d087d1036a45e40d9805f1eda569c8a18d0d2caa45ba4e9c4692ba52746294853911e2460a3c7d6710f1d1506236846108ce462c8c1917f0a8256124e6c0d7124706cc7b6490188d2118c8bf918311ef1074a4c478f8a7e152a3b1c0d71eda0b34aa3456997e6165c5fd4533892a584209ec13d0e3215a42a94397872e3de48dc84c723650e5e1cb8f73098a3dd21cbc4c9072d12ee29991b0862f12ec1f3878e83030c5c0c093a8897703041f3825728e90e365448901139a2a5c1c68a3d0ec6194c547438db02a2a3425d84fb15160e3454c85a10e0e1b8454394bd090e61cc53688dd255e54bc0b596bb14ee03f454a4763897613ec545838d1532605454689cd152e248c151867d26da22e447088dd150a22243c18a8f0dda4ddc1eb97cd12a21d8c9cf93450f1f05f4a784763952612ec27d8a8b071a2a64c0a8a8d150e121c1a0816b139a2a5c3918a8f11ee4ddc1eb96b6897712ec54c85b70f1e1dc454a8a930bfa2a443ff8a8709762a642db878f0ee22a4c00685c7071a2a2cbac84752e7e28f43888553139a2a5c3268a950dce605454683f5081a069c53b92b707ae51b40cf96b713e50e362db878f0ee22a4c00689cd152e193454a86e7302a2a3439184f50e022a1c33884870b3e48cc2fe8a8515221ffc1fa840d0826105453b8a6d147a0c1412792b70f264d0ca3687631b1603042af838d19091e3e2db9815151a4f4c91b97f10b962a442ad8a8b09aa211454344bb952a605454686fd097661cc54344bbb03a2a4c4e68a970dce6054546892311c223744448783312a2a1433084e9091a2a3c9bb865307ae4e7c9a2817d29e206743c7812318f612ea4e6ca9515125a1cc0f49c9802627163b792368d531a144ca82ed0d5127062cf8b52932703bc69c497789465842498c0ff012e05c2098c0ff06ba04c2475c04d01ba00ec97848db8562647a44ec4c90f3d20663918c688cef19dc2e884870e52196c12682f713ce1e4c465857d12611d26bd18a208e8b2ccc40c88db167a) (ReplayFast.packedGroup 6 0x38ec122804908ba38dc11380e503320b7c67141999c6e03940298245009211744b385d30ba200f40cc8c6f098632b426384491a5a20cc3468781046659cc6cf4199822a38dc056839d033232b21cec4c70f3d01be71b896701d603bc6b88cad18de0e7471d846d00de23aa1cec09312ce174c2e888ad1c8606a42a18d4711fe0e66ac28e3280df01bc0778c6f01d632b46b880d302be38dc113839919c6227472193a5063606a4aa58d468733089c16fc9db0089089e4098dc5045a089c671803d147a38bc1ce88131b8a01441cc8e3b06aa259c2ea85d104161fb416f82430c4237943f78e3708da148c3c547ef88f203cc0244621873a0b7c12183550baa17444098dc504161f943e6822719c600f451e8e2f00a20e6471d89672cda38dc23c80491ae203c4b5e8c6e85bf0e6471d847106aa17542e888131b8a082c3f387db0b9e367c3f8839d06d6089c1a887ef11321fb4671803d00a2259c3c5860f05be5d346f24227947a38bc1ce837706d6204c6e28355188a17542e885cf0202188493d94d50636367c113948e947b204c6e2822d14790c862ea85cf064207aa531c899146928f61aa85d50ba2204c6e2820b0fce20a41cc8e3b0ba6173c218c469086122064408a358ba2173c38f823908e21842409c373073b38241cc8e3b06aa259c2e885cf0e3e08e423886111132204c1ce4a098ba6173c218452381ca35c21ccc3990a4637141b98a088a4708b41ccc3550baa17442918dc504161f943e68d71073232b44b394f887330e64517c1a50339284e2a28e3300a6259c25c84652c11284607280e31c6e379411ec23d1285148e1b98e0907322bac671835506a6148c6cf44b98ba6174429485451c661194225439989720e646b844b98972282611c8e0887330d544b38c450baa174c2e885cf073249ec28b8e2f1412371410587e70fca20a43e6843100d20712504c37d070604821ccc4b91c120d544b3831b073220343e881c8897305844b38c4506d60dcc1bb814302423714250833f025601447178d9f2cd601041138e37097235c24b3cc450baa17440358d7102a205640ab814b19c638ec7048d1b14120d541b5837306ee04846e2948d12cd28266b8814b1a360544671810102ae38240ac8e3b00da051c62285d30ba2173c0228057021a14a428b8e33106a38ba4b3c5d50b9e0c6c19f81eb1b3d21560018b3088a319bc3388b52831f063c42a42198d120864901899505b2114406789668f2f1e5c97046a78cc615c42b785c512ca1a9a270c17d09c1281617482532f3527ee27486aa93f350e4c7e442b8e4e121c21549f1a7520c3cc7e477d8efa558a4f5c3e72d3913f600984fc93d327a432f8527100927a61f4880510b21bccb1586d50a4e18b4b4286f30026147420885ef15812016c35880516b9274e34682f5000a0b7616e8a1a93a31bac3748aaa939b1bbc3738a9500062e424dbc4f50b422562460c02f005602e4460420d899608324dac3f505650fc61f8984716bd0fc61f88603308e2d621f8d84716ba0fc4c0b49b3874207d40c449b18e321b724d2cad3160603f45af49a18e8a2d024cdc68109da1a8a4cac1432e392606151820890c7218c18b497d880a4c3a4bcc16112851aa6ac584b90d25016602c86a892eb01646b3497380b234d24aac05912a925be02c96ec84ab016412a42ed80b20bb23f0c0590fc1044e02c811292cb01644b241d980b207621bcc05906f125ae02c8af4928701644a1404380b2010a025c0590095218e02c886292cf01644da496380b226ca4b0c0591361228e02c88a292a301644d2492380b22682480c059133523f602c899491f701644be48ef80b225d2460c05912dd22c602c896690b301644b1485580b22582283c0590a0d1fe602c89508f93016492f403780b200da047c059011d1d8e6988ab521ad199633786648ec317d40cd405980b225e44b58603130119e68ef84c723b9016e125867880b3016c02c97d512e51d76ac7948b124d13f6379930b09f91c760cf97d703451c3617a991700090ee6182936b307e0ee22fac0f10185179623897488bc35a4c1c645af92b616ae17a80048b1b000c581457fa9fe230455d455595162b541c98b6c891f05fc2d785910b1e18ec369951a842b51b41eb85b12e2205fcbfd84910a12067c0ce86d30a16164405c80bd2f7649ec09696cf091e12040de81bb1352058c2e383f5018a551cb0084d503860854c7e8a7919de21242d28bae8a8315c4c31453b97062a3c1c98ad8899f0fa4b15449b8ff21ce21fec48506810ece1a2953a80af04040a2967100ad09663628258874b133c08c436f867e54ea1aec05127410d6e9938a0885c70d6c16242cd82ae0712162c14b28c10a960ac847125e105de0ac980082e715ec0b9401587fa2df2002c015000a462c0ac90ca800b005400290551c0e432c0ab815122de3fcc0808177002a432c0ab916f000a41540a88ff30202245c0a38e07028a34341bb86470a225f6cb35954f0bea0a940d991890aaa2d2a0bbc5670a8e015e29f8342802b001482a82c5231605848658015210a06a48c781a51eda035ca7c87cd0f9e1e843d781a702fe45e402b8cdd2ba205dc0f3c38f16fa167c5b84177819657ac06482b51dfe003c8a18191032a0dcc7f991752ae245ba02bc00520aa005484281a722f2432c0be82c52316)))) (q (q (ReplayFast.packedGroup 6 0x346c71b82071c7611ec6b880e5026600f401d8ce318de059428b81911a8e08d611a95f0826738dc6b880e5026238bc0008d1b12ce174c0998e43054a338c07c81c70f9a20cc3dc85dd05563a22152ce371ae20af463781311c5e081c71d847b0002346c0b285171c7e08d46064133854a06b409942bd9c6e35c409981311c5e0a940c88ce30002346c07c896725c21f343dc8e89058255ba152c133195a0af467180011a3603e46b88cad1c6e04c4717896725c21f3441987b91d1214a41cc846105490af66b88e3712ce06446378e3f0f2e5862099ce370002346c6a380ff057a32b404b8132857b35c40008d1b1a8e38dc07281311c5e0af404a8c6f2be25654160c529073238dc6b8896701ca04c471782071c7611ec0008d1b009e24a4112823712363794aa3816705820afc12842bd8002346c07f804f0baa174c3bc87cf1ae2000468d8e3701ca5a3211ac5290ae5081e1038d708267036c0988e2f0002346c02789670baa174c3bc82350f76131c09982ab821238ca11ac5d50ba6257209dc1311c5e000409d8d1a840f38dc072846d026238bc00082071a35089e2e985d10a6a112a103d68f027714a429a8398826304ec71d85cf0ba604c4218413b8262174c2e7846b085e01bc71b849d1c7d04c62358d71104e1ee40008d1b026238ec1138ce302ca04ec07180e51422081c6f28e371b8a351c4ba82e31c1104ee1138ce3008220c40988e3b0002346c027896700e2089409d8de5046a08bc7048d9f067e4a0209dc0011a36013c4b38831008201c411281311c76089c67181651ae2209c3dc88331052250c71b813b195a03ac4e58e332c42650c1198e431b8a367c0d682bf2a16351c1aa82c4827704c471d822719c605944158799104e20cc02082a51c6604ec077893318dd0a962e985d1098e1122113c8310f6e000468d8967295504c66b888310f6e000468d813119c603e4b44420781ba064463741318082209c4188d710262351c6b888290f9e000468d8191127e31ba098c7b90002346c02789670baa174c07f88110eee390c0488097012a32b463780e901a206dc71681311b8a0afc6f280e3046e01c209dc831105e000468d804f12ce17442e784771396089403880e71bca336447d82411b8a38241038d9e808f025407f8776800304ec6a381a5195a000471780471c7611a46b88967141220a43e794f88277000471780471c7611a46b8813b19c62824a6295b28277000471780471c7611a411385d30ba2173c0228529027620d4719413b844e01146b8813b01c603946f28e3708ea127a09dc227008a14a40008e2f008e38ec23482bc808f05841138047008a338c0a280f7000238bc09d89670b9e0e92023c0011c5e174429485430a8a390c719845f09b6209443e80471a8e0a942d3857b1c7d0a9671984c51c6e01be2e28e46808f0004717845f0ba2136c4128d7112ce0694b178cac800301bc6f280011c6e039c4b38047034a069c0d48d71195a38b472182b126626142023c06f1bca000471b80e712ce351c0238e43036606d46b88cad1c5a4cc44ef41098a525612023c001008e16742e3404780de37940008e3701ce089c62281611ae2011c6a382a519c60404022851724f60434b38853f00ae0ce47198e091b3e014c2308c9a808f000471b806f1bca089c2e981a90212069c21d81a51c8604347168529195a38cc15895f329e6011a152c03d1ae211ec0b0806f1bca000471b80e712ce0a940038097012a32b4637891b044a4bc423087511c650a9607d8d71007a000471b822712ce17542e992e10f9a1ddc029813bac0638ca000cd7100de379407180011c7605841138967188a17542e7813b19c6040402285172ce214fc02b927b1c120c6c19c8235038e1f546cf413b827638cc0378de501c6000471d8967038e1f3c3d787cd1066058411385d30ba2561cad980f71a8e05140d481a50a52390c65684cb089904ee0008e3b0a8a23c2000c47900020a9409d401b8ba61744231801a854b00f401d8ce318de0574078808e827711c40378de5046e00046b880e308f20aac719841d2c0204ec04780ed195a013415242ab80a6038c11389670ba6174497787810fa620cc2258529008a27dc671400180de37946b8822501c6259c23880011b8a08fc70481cd946a042e41b933a8003038c4b385d50ba2000465681b11c5a0aac10480c7ae5e0732000c0510baa174415682090fca1fa43c087a50002031a037cd7100de089c085804519c6259c1908495096a31bc06e85e8864301bc0798e470d4227ba118c23106425224b25410b80de130c7048479021612e471d410b81e605844bc8cd9044a09046e2810b1b3d130e12287ee897314a425c847112ce158225cc88110c9127e29480f312ce05744b7808f19b2382411282411b8a367c0858e3b073b1c7c238849f1469066651a96672ca101be0cc806f0a5235c471b8e3b08da039471d82bd9ae2259ca6b406f857a32b40268227008a338c01e8d711c6e066471d80e500de38244b3965526750af626181999ae201bc7048e3708f60584072822712ce17542e9823908de06646cf8241011e0fbc0778cad18de013401d94dd0126284c3bb80f70289066611c8227007e284c21d80451a8e338c15e8320821700fc2e885cf0972284c103883a80df057c122806f0092042c23d8e331ae2) (q (ReplayFast.packedGroup 6 0x1c2024cc510092336c0358cce80f7013c29a801a80d7125403593270f9e037c03d82cd19bd01ee24a823700ce334c121893f198e057c4a8406b81be00eca0c82fb105a585c05882671996334c6468007001e01ac66f833b2a5101ae0ab88e7039e1f343dc846519d61074b0081a50a523a246634049807e060c07c8c51199e0374259849502b23e44024406982120e72024cc392c2e02c46468091058658ea01fcc51007600fc0348ceb00f633d4098813b0092336c2618ccf08e6331c06e804f2b0a14a49644049826233d421a803b01be012467d9585293214a4663804f029e4b22024c13b02624b5c2ce8147092a11e461c958524e650a41d58cd702aa3234076806b0091055624a85d50ba20ab410496490fcd04ee09d8cf4828f3424ac2413b8332337a098c1310472337a098c237046608b466d80d999a660ec66b407b80d207b4675406b8486019c6694069807e314401d8053199e0374035806919be055c232823900e2226451a80f880d3037424a806880d712543e6879505f6585c6658c8d127e0694663406988ca014c23c88330fca01ac66d82370baa17440338cd3067601a41a980ed19ae3234156820880d725d42618cf5044e331a034c33b048654a40478267028e2312033c5d50b9e09b40f487dd0f3220b201fcc5108f200fc66d98790d4233fa01fc03b08f2037c01f806700d601a4675406b846e13c423280530ba2173c346860f113201c40a388fd0486337c0ab8cce80cf00fc11b80df007603b46678c8d009a024c0348ceb08ca019c47387990f4a337c057833b04ce54ecad18cd680d31074ac285671631019e41280ed191a333c15295c70996056467d85bf19e900fe11b80df0baa173c669826d03d21f743cc806701da00fa033c5d50b9e334c0f487e3113217442088ceb08ca183c34689ee807f0b9464640098002019c034806b01e212d40cb8c3908f20024316863300f500260cb84b5001203c423c9674801306546658c390012323404b804d0baa174c2e7826705160a4466d8cd301b208bc01f8cf503d2145428787d90eee03dc07f8cc702c2159c2df813b0289002607884b5013251a406889ef302a1a1400441198c7a0a1434840d981b2013407884b508f217542e78cd3045e04640f482672ce90466669803f096a1f6c4e3841d19d6118c66781590f1101a60358197199e01a407cccf500df171467f406b832e339a034c1590baa173c3fb87fb005e586c133828b0522065c66d8cd319d6038c01f822f00a6118c9914067800201a4294806b00ce01bc72f82bd01f206546a580fb02321edc4118131195e51a424a85990b7e399a098c0fb007a17542e982c080cf14a401e85d50ba617440aa80f9032a352c07d81190f5a1ebc3f287cf026208c46e580510efa024404b8caf2c7635dc15187c100ce0822118c2311cb211d40aa80fb02321ecc4418c470a5200f407885d50ba611c451a8e13047e01249238d210bd6013c6bb877d0556024404b8deb0d4a562465742ab846e038c47c423181f6055401e85d50ba6014c29a852f0efa34847338097036632ba098c155032a352c07d81190f5a1f943dc83550556372c0988e13046249746d242ab8baa1744116820a82630d541b9956f1a4103e62ea85d10b9e099c14582911bd63694117823103d2384c3ec87df0fca1eccb0f81191a4203dc0af8d0d028a01b6a528dca80d700040348529096a06540358155026201b40c187f7173a00bc2c9961b07e209aa036c55b096a11e408a86c700da0264a3489f32c76605404f862480db0554078819508f217542e782ab2c36099c145829100da08c407c800f02321ecc3ef81e9045e34fc04b8ca481f30abc01e85d50ba60b143be80f701f203ec6998c951a0634fc65188db1a910aae25a82aa858b00f42ea85d3055e350c07d877c855f0144027804d192232a424b8ca080d703c425a84792cea0004034806f096a065429483f100d6060c5ce859304d501ae25a84792b760004148828b032a55b4157841d00d630f461d8c3f1882312c07180fb0466014c232984280d712d407884d50002173c14a89ef0d02076a034c00100d201ac6bb81950166352a160c04d012e1df215ec1511aed01ae25a806b055700bc4e3413b86f606fa036cd37193a1b946b0406b81e212d40ca8479007a586c133828b052201ac1558d331a6e34fc6aa82310276038c6a187db02ce253469d8411328611946a7406b84ce17542e985d10b9e01ac03681511ac207a43ec84111066112c6bd42ab81f6099c08c87b30f5e1f7c3e7813b1b2e63cc6b0413b8baa173c11981e880df17542e78e63032a361c6ac815100dd01a6000815500d2398c098c5d50b9e06546ac8d8700df03ecad987b30fbe01bcb0d826705160a446fd8db3045e07a2037c03d0baa174c04880990efa013465e4069800201bc6bb81951a9603ecac980692b0d01be23c84b5088212d423c855b022a01bc4f980f1000212d40ca956d0d8e11e42e885cf2d0e01ec3408bbb1856165c60d407b852a59d2037c4b508f2107c9fb40018002346c0988ce301f201bc71d813b00f61eec0008d1b0262338c3d7961e854b174c2e88465089104ce3e6968c826304cc037c06f026104ce71d813b026631bc6b880dd040f11c4b4741338276000468d81911a8e35c4af88069025104c60988e2f0002) (ReplayFast.packedGroup 6 0x1e0008009003600fc0038c670066011c6358c5d01c6031a023cc670326316419e8c3718ba038c0238c5524f6146c2898062808f57c429485352b0a31e2019c00900d231fa003c0010012006c01f80490066001c0238e1f0b8a38a2023c33d24f6146c2898517189a018a003c007067a49ec289851b08e2011c6208d690c8e037416f4047867a49ec289851b008e056461e80638c8e0e9a023c23701be11c493d85130a3600ec0238c3d0c8e0114294806300a601446bd8d6503f61522023c23701be11c401d83ab31e61f4443095c706ba15846e7852911e1001e2ad847902ba37846b68471046e0364003808f01da32a417087d3008d001e6b680df046e156c06c8471007611e42e885cf010a042c307868d008e1f3c3e8932702ee571c00382af1c2e02c424a8498808f35b42ad80d931e500ce019803b00ce064c02380df012a341c6818471046e056493a92f104ce09b40288d0b06de343a04ac0df0076013c0a780950bca34ca04ac14f009e037c01d85d50ba6025407f877901a9011e6b48d3f1a2603743e080470f99035623882370f11019e01d8de11a2e2ad46b680df046e11c4ade403381aa064c0198de11a2e35b46a1814b008e1f3406f81c68067171428b8165067a5b3c01996fd092a25441128243000a019c6dc40d59bf234ac6c180df0296064c6aa8071808e646a024c0010012006c01f804900e20002069cb570b2e3002038c19900e101ee38892d880e301c40c980d30a2e01ea069c0dd1a563554048c047026501ee0c980dd0b8a0b346ae815701ba00ec3e687d1008e2afc0af4071872200ec0c98d3324c635a46c18d07012a011c06f8517009e05343ca87810162119424a887f1af5012602480710122360a038c07b02ba00ec23c815b032634cc6b48a3501be224c07c9327009a557464c826d01da358411d808e809301ec0c9804900e2055c06e81cf0f9e1f449938837146a355455392751b5e099c1d9407182ae037401d8df901f2014c1ce81091bdd012606e815d020211e428b927b06361bd41a28337087a08e42108049083a023c06980711bdd034e0ab85d50b9e041c0e783550f9e59c43ed854b03d630fa03dc07b1b7a037c6b28157032634ec0638dd70a2e49ec1a2927504da364a063c157039901ee1c88cb10076014403d834524f6064c28b80c71ad2037c06a40c780a200ec2ea85d101ba055c07c80d3036239541ab80c681a7055c0288391007604c407c80951bf232e4156991e80f701440ae8391007611e4123808f01a603b4024807b01ab360c0ad80f880f7014401d815701f217542e88df91b5e32e413682288093145c2759768803700fc00d81651286090423e80f319b2012403d803b01aa05546bd8d6d1aee35946b081930ea234cc68380950305055603d801b02ca250c120822508fa03cc66c80490ba203740aa8e131cb236946e581e91a42203c3f287cd127d07a60ab85d50ba204040868355018f031c105418380a217542e985d1101e03fc3bf4155832617140aa8d5d0b8a060c4788e788307055c28b852915f6057c3a88e7882bf3494299887e82ab385c6a188f10ea214a457d8d1681ab00fc03d801b02ca250c23e804901aa384c6218d6d0a2e108406e81930b7e350c71387ab1a2e49ec37a83370a96151c2b940d580e202462e28d8e80e31194029803b044a174c2e880dd02ae01c441e844b0a521714735851709b901ee00d80698b8a322200dc049003601ec6358c7f18ea31e40ad806880f70354048815d01e6055435088770326060c0af871f1c2635b46a1847901b2336403d8dc0830708e41198d9a82bf11c42e885cf0c2220dc3e881991ada03743e041558b9239ac47b8e78828f1c7c71440d5812205740798e5f1c3e11e411c8cd91bae360c06c81931aaa3a2c03dc0dd0d4201ea048c03b012239c470b8d251af611c455a804f01ba01aa048c03b012235dc6838d831ada1d8c20e804f146a03e444880d5008e3264699960124e6028415f96b88277384c690804f01f1024606e80d9038e02443e687d1008e20dc6958a351a2d04c66a18d5501f311c4035409181b2071c3e888370326350c51a8d54808f013c01d85d50ba6011a03dc5d50ba2071c93a87cd04ce1f944c082f48037012407985d50ba61744232806f08f2024400d8c6b18fe08e451a889110661f9422582270a5231540ae804519b20d541058c6280370364232805301e600ec06e80f900d6006c11682331b8223a46cd401b80a6119403585d5003601ec2948d1702ba011466c83552b32370207cc0dd08ca014c0798e1f1d161a8443b8c9b1b5d03660ab81591c3d02460488c5d007603646c1815b1ad903666c1846500a635b4035c23900d5024662e80d51b0611942e985d11ada326451a88911066112c113852f1a0e06cc6c5406f88ca014c63a8e131cbe00ec11c815b146a226403880dd1aed012607985d503260cf44b78975048a4ecc23c84751cbe0d5463a8d4b1cb200ec6bb80dd02b25654acc8d2106e6372a01fcce718a211e401d803f009221fc21c8ceb0066024466f806f19b625d42618cf5199e331c23980dd00f608b411980d880df00ec06f8ccf046e014c2ea806f19ea056403d801b198e14a40af8d0d028a335c1aa9598812321fc675806f19ea056c2318053007608e451a889900e20374667406b94c6))) (q (ReplayFast.packedGroup 6 0x1674004906d0296475c2e684d5008206b484a95f12c2214a429a84a523a256148e74041801241b4871814b1c9200047bf8aef0126071c3e687cf0f424c9c0649617015e120c33f84a7049618ac98489e7099900fe871803b00360024836814b23b200fc8ea85cd0a2e159c8e7849d0082106420d89988083119c21688292bb900fe871803b001241b402095f1007d010600785bf23ae03c4004906d0a5214d48e8958508ea473c0208469007e438c01d800920da052c02787c125e256543e8822510c21f242b28395233d006e004906d21c6052c027804923ae006c84a803b2be256540e385290a6a1f3c3e887d323a24c9c414886123b21734ac28475239e11a499f89152b020e547898225233e03c43e4401ba1c600ec02491d7001e0024836814b23b217340d68f7f038e1f3c99381911e26585c24a84a5239e11e443f843923a2006c4eb4049809a473c23d90e300760594004906d009208d484a404da1c600ec004906d009a14a4af8909500930644024404d801e16fc8ea91d9093a119c871803b001241b40a581c710ea1f3c3e9882910a2013423f91d10836181c2174049801e16fc8ea91d921c600ec789819f001241b40a581c70f9e4c9cb0c81ad1efd00fe0c89094801f1724007852923b60024836853923a20124871814b0076071c3e78165009e00fc97882251396013428b91cf23b2172cae980f11e2501360b2954c809301048e788f10b9500fe235846f239e23c48ea400f801241b4871814b0076071c3e793270f9a1ee42e495f11d124254007819123b23c4cadf88c7239e145c24a84a88013002401f40338076438a004c04921c60024022843b200e02cc84a400982c20124871804d0ae600ec004838306ee45548cf822b02ae072402990070a2e473cada840723a1002687180490076002401991db00a2071c02990070c025f8402ac38f16a5014e3e787af0f9a1e8400490e32b0e56cc0079095019206947bf405180920584026857321c6392c0ab8151233e401c1b5812b024101360b0804921c600cc725845d08f611dc23e91cf23a24754020805301ca0134978815702a2467c803836b06ee048409597da809b08e4116919f06e6455201dc0e500764752024c0490066172a024c0330b92438c01d856723b215148e88529028601240b090e31c96055c0a8919f00ae401a024c00921c600cc8ed81c70f9a1f4c43d85a70af642540d28f7f08ca111a004c03323b60024024803f0a8a47442658a2f1efd01268718009200e054401991db0092069c0d291cb1efe035c26484cb23aa474423a845929f21f343d085c90876561c00781a32b4e03c48aa8211192d01260ce8009801200fc01991db0ace1804c0a81e6807f00cc2e4403b9c96038c06e80d722ea3c4c7bf803b2a8e12bc25b82c2801300cc2e4927b02ba00cc8ed8e4b2a9e474426284cb23aa3dfc0d881a513aa067caa380090742015a019c5b521c6392c02a91d1006606a40da9095239601440d98f7f007e054480380450c7e0ddc36e85112a9d00fe32082b522aa0dccb014033836601548e8804923ae00fc871919f02ae16d4026805f006601141aa81c70fa22034a374049a1c6467c0ab805523a216d40268049038e1f440d9805f0b7e2ac48ea405580c6467c0288055200e438c0a8804d038e31243e8406380a206a484a8055200e438c0a8803d02c216d402681c70f9a1f4c3d085bf23aa583446c8d23046e3dfc112915522ea0fbc15f83732cc501560d4909502c216d47258101036a01140d991cb06aa3dfc02a8d0d0c7e12848aa831b067e473c15a91230bbe1d7202ac09721c6467c0ab85a9323e236c26382b522ea475411e915480a316d4871804d23ae056402881b5008a06a40d991cb06aa42540e38f7f0fa2190440682b522aa0dcca37919e80a3475c8718159009a401c0d49095038e1f3c3d796568067401c01e90e323ae056401992f0809b035c0d98f7e809311dc0b0803d0082401c8e785170ae500fe236801b2932475201dc09901d20344a34803b000a03a4725803f239e5ad411b8499087e47448eb90e301c60564ada403f88f2496c4f7403ba8d2099c04c80e91966448caa382a305d20afc4f7849922aa473c8e881d32cba522ca734009a396438c84a926906360a8c8cf81571c9600ec891804922aa00240e289dd007e1f3483680050f422b24492826709263dfc04c8737059606cc36885ca80930d5c13e87bf124d00ee18d8e4b007645d401f80e501ba035c8ea8f131efe0a24b3982bb2b3617e201fc2a302ae071466a87cd22aa1e8415f89251efd00ee18d82a301c6015466a826724ba4552019c239233d006e231846923a210748e7400981ae038c7bf82bf22e9001e0008009007e006c0038c751bd6037c0198e5f1aee00ec0c9833d1a9601240488d208093311c080927b122e144432380478ace011201dcdeb1aee384c0238d210076064c6a5403b8202055c11b80df007617542e899310f9a1f3c3e887e5264e571c553955d1cb23694133810d068a54ec03640479bd635dc709815701be064c0388d4a806735dc2388c7502b200cc7098193067a058c6a58dfd075e30444a682431b963694028826d00f100ce0ac84710ab631d406f803b072228d4035806f0276224c028804d1cb205749938dcb195e11d4076808f034a08ec6a58aa71b49) (q (ReplayFast.packedGroup 6 0x5bdc49185db16ae121c08f879b19865fb43c9411f82f65be2036c5b70c9a2c0c569838d0dee292c20a85fd0ffe2d6a035c30b2d4207cc1a5823f129100ee3b7802700d62b840e28b11060a1ca40068703305e16dc5a88671302a2dec243800306b20e341d386eb00762dbc50084f50b3e60b471383f52f7e59ba01dc38d16221ca4570973f00762964c50812f049e20e44059479170901ae3b8806b03ee1dc4035811f167600340b181c5161a01b45a686e724665ff45b5411f8ee201ac0068163038a2c34036811f060a2d3438186e70e4627b45bb8b810b9e048c51281410e720f5c9f8414191a6234449c933314aa13d4b9f8b6a82472d3424383dd049a19dc4218b890cfe60b420a8a5480db16dc1c6806d02460f6c18286e729fe1bdc2bf88d114aa156c401975506520454a64406b82c600343738027038a19340cc8003071a0e4c180806b07b6589c37b88d110060ca42fe81152992623c52989b5305901ae1c68393074e066432685b70dce1c8c4a08945160219c42dd85c7160e13540358b0509ea167c71391bf21b654942ae855f114e1834354406b8b762c1c5808671071a193437387112e7e00ec521812f028217f4585982d0d0e0fd441c82b3101622ac46882b70d26624cc4a8a0f05b60f5c03589e08333159c01041638ee2009c56e80030ee2009c56e864d038a2b1400685fd15b660b41fa84150bc22902091c64d023f194c5c04087800629da006c5b716be07143b7802715be1dc40068b3d17222e5c3268b0f010e295c1fb9693039d021e5a7973f2eaa2db43699711139a48cc5bc400d969e1dbc5cb8723038a2c3c0138adf060a2d7c3b889ed16f200341fa83f70ffe5cfc5c58b6d0b3e13d44e6888a801b1dc40138adf0ede2e5c0e28b0f16be2e44326808702d6000c00685e10b8e0a8452b84eb0246049c20a973f2f9e05144d44087961e0c145cb8b910c9a000c4e693bf0719017620a8a4a807306740cd81970332147a013c5b72ed619b431d8713311e104c3b8982d038a4bfc01c816b004e2e445bb982f17122d3452a8b0d0dce1744243808716d601742cf923309aa54bc59d93d110de233c49c4087a99e2d72013c0390ede0714013405d890e11142cf8abd2a5d009e0bd816b08264bfc389988f305a16dc0e68027018a0704b8f812f30d219342fe8b79169e2db452b8b0f049e216a013c5b72ed618ec389988f25fa104cc16835500ba14a4b8f8143299e047c05080d1308212fc0138087010a1dac13581df079617f46fe8163026e2cf416988f280bb1c4cc4784130b6e00842e380a10bfa0704097805c839b07345ad81cf80060e320e6cb0b171a1d9c32683348073104c97f85b72ed618f4389988f25fa1dbcc1681c5037e06f4b8680c5023e04bc09f819f03360f5c08a81cd07e600e416d829b03c6073c1c6805d0dd617f45858283171901765c58b79169e2db452b870b00b9073e3b88b9116ee2e245a68b6b14aa153402e40398ee21dbc209982d0b6e5dac97e81bf023e07140cf8713311e4bfcb8681bd027e066c0e683f3039e49ec1eb8139271619b41c68039255a0e1c17f81d317222e0437585cf305e4ddc4688b6b0e0261dc5bb41d38ede00342e384d5054e61ba01cc76f038a16dc20981bf023e067cbb58713311e4bfcb8681bd027e066c0e683f3027218f497e829b007216dcbb5863d0ede071420981bf023e067c3b88713311e4bfcb8681bd027e066c0e683f325fa0a6c0f1982d07ae0e340e781150cda18ec1c382ff03a613540ea82a7185907565c886eb065a200c4688b8126ee30b20e9c5c7097e008425083bf1675073e31e81d52b060a6a0e6c5d902560cf42868cc1005e00d467b821c838b5b0c0be840d305a16dc0df81bd25b6551cbad819b24f601142b387cb07164af2037c06f23624194297905c83530b745ae4199813e0a520c1c9e30b8d05de14596e282c718f43168d3d0539057e080878f0089057612698090779056e12683030b9e1bac37e872505ee1e4c45085812541055e404836282ab0c2c0f8414fa44628820a6c3d5032a0f3209eca5b149219ec94a86fd14ad013e0a4804e81d3048409e8d1f061203a209ec309023205f41e98bef01de067a01bc263006d04ee5018a0d145628644468a2282671914131826103b104c611f823b06950486184873109d25bbc0be9829033e18d431e86e282330914518411781e65482085c3a10746023a027c04f007a045a031c063132a480c12d825f062626b2084d539177d041e890911d0646466a081cfef1fba0ab479640f9886a1492078c59716ad03a60be83d281bf0d241a883072bfd036633096d681ab0ab449287a9053103261568aee818f19e47c240b392ca5aca058c70709ea4bb4465873d0c2a18649d84099b09a2d1a04ac3f328da0022048cb0d12be2e5203dd7690d5501e647a902a80e30db45b5406f825e12ea036c355147501ae060825480d30c343f040678c6a0462031c40f0431017e1f588c080af039c1af405389f604f2028c507020501363938c1e809346a438f91e080831b144cb403fa38a1c7c8fc403b8b6601ea019c6fd07f6263cbc1401b95ae2b442d18ae2801f1b3c36c8552801300cc871800920da003cafa9006801f006c007800920da438c0a5803b23b200fc78980410a2e16fc8e795e523a901068ec90e30076) (ReplayFast.packedGroup 6 0x15a042c057310230c203dc05700322942039d1c52376128c787406180ae271402b868d00320fc4010928505ea001467e860312b5015e039986d00ae12541f8807300c2006432f807b190217342e580ab0b6a137202bc0610032173400c80610b96021402b85b50e89015e00c80610b960fc403981df245a4a7c08886c5032e02fc1c685b509ba07fc9408091112e001421980ed002e039c48998f301c61f4c42880572376182489b40e7a03e3f147e98fa701ce3412076c4dd02c2023c23d96d92d922b02048c3f100e6006403085cb0b6a024435540c5a38e424c2bd91c481571cac32f86ab2dce03bc30e868505e5024626e808305fa600c436857280e7018400c8072810b018400c8b6300e7004c2e64061839e0fc403086f316c601843798b03010a01cc5a48603169d0216a5c807380c21bcc50d81df071a19ec0b1848700c21bcc1ec8073010a056c5af408580c21bcc5ac40738cae194432e8b3709d22e02030c061003230c491681df02c615d44028b0300e62d72030c019245a004c03084e70a41018600980190e8e30c491684d503be058c2ba83e9024e17242ce8061018a03b44f793b704b2314c0db81b3071263f45e08cef315a19ec42484d10122211c4708bd680c300643a18667186248b468a8019002617242ce8ac300c20fd400c874707d20f5c3a18667186248b40ef89a1071a021400280ab0c0a07343018140815732dc2d74085972a2c34512881b2971018600c87430cce077c618922d0e8e064c00985c90c6a02140ff81970c6602ac39581b900c23514199890506fa0e0c2a587f92d4e2b02046cf0f238a12948d64085811a0214278416380324c145be81cf0032602c1c681e9160e07a418c8b7307e2287c5bc81eb0bf6058a0f5c6fd07b20c0ca3d8a4e83d3006498241df8032602a03dd78b0882597c03d41d985ea332400241d58d7221a42c541d38e0e169433241cb83ca486cb8c827282df0e6c521416d8b4628620b1d4bd16e9057615c8a5680db0934181950f077a0fd4b94401983a60034c5e8019100a058c31b81d300da60ac5b6406d83a6077c6018163003201b40b581d30682121c5a781d302c60064036816b07fa2014379860307d259a459b406d900a1bcc18784ce8033074c378800d02c6074c0ec81df003201cc1f898bd00da2de459e8a2717061214126864b299e2db2036c1d9071a00340e981d900da1d04c5e864902c6077c00c80730de60574301874882bb09341ec860300022cdc5b9950d299e2d9a036c3f1001a058c0e981d903be006403986f300261dcc29383d700da2e6454c8b4114562df437583030c9e0934a678b710e0213d40b685c702ba13541fa840f2ede645c52d88a92eb905b6242864f001a26344c487290b3a170c313845116a605b40b7879309ae174c2ea81cb1afd0576a678b7109ea2e643808b41090a28ac12683d70e52171c0ae81d5037e51a40cd811503d2480cc6141e98c9e0bd4c8b8a5b0ce61e4c6338007094a37ea0eac4f507ae05ac4e0862682bb171ca6793112c0101b63b9852707ae0fc40ef81d903a6058c00694cf134205745bc806d16da12143258b8282bb609c1c686fd0c261bac3278303299e19bc24285fd02ba52f45bf815b14450576242864f0cde1ca417a8a4d12222434501936d09ea16841fe824d11be05b40b7879309ee17543bd87d10392362c6b485c3059e35fa039cb5716622d8c5af8a890c9e121433783f114360f640ad8b588033074c37881d330d607540b194cf03b20e340e983f103be19bc00c897b12fe2de45b68a2726da16e45c1401983b20e341818163299e5a141eb83f103be1bf4375861303d2006450f8a1d136e288a00cc1d9071a5a141eb86fd0c261bac1818163299e12540ef81d30e660e3cbd588e111be237440b81e9304a09341de866f0e5205740b6816f12b24ccc039897112da174c2ea859b104600620f4c77302c652f419941df8922077c00697051341077e2d881630ee6248c18884fd092a0fc40ec849102fe16440f481df0c8a07fc0f041e9811a021426e93fa83bf248c10b8ac0821f06f40df927b021d07660e98773000661b20eac00d30662e620e9c77303aa2e042e797091676074c0068b9517221bf40b1860b161a0fc4512824d0e4a29544a587fd0cfa2384b728b4c83ab1dcc0068b9517221bf40ea8b7703b261cc5a641d982c61dcc0068b9503a62c345c886fd07e2289454983d9060651ec52a81d516ee103c12688df11ba205c1de816b2e1a2dac27a8a7d170107563b9800d172a074c5868b910dfa0fc45128a9307b20c0ca3d8a5502c6070c60a890083a75e140b1c163039f0fa40be89e8839b63f45878adf172219bcbdb81d282c70034c7e877302c62c3c56f8b8317220fe4a9585cf0cde238446e8817039a073c0e9c3f1144d073e2799807163e12042c1816b1255073600698fd02c62c3c3b98b9115be54ac46f8b83060a1c945e089af152a000c4d24163801a1dcc0a086031315050658480fd15b1008e3858022824700343ba40718496093c507406d87e2289c125824d14ae5b14587406b80e2001201dc19d033e49ecbba402786061bac999400d804e07143b8876f0e5a003401d8b6116ba2b4c58187230dce193438183050b6e2d0c338806d0bfa2d6cc1686870e1e0fd420a8a4b049e126c1eb8a7500d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5de077817680cf190c03340f381e61e1a0a7c7830e46251c0a7406b80d62d3205ac72324465494465406b96ba048c035984f016a16dc10b8b950582218c5124217816a16dc5ca831f042e4ad459d40b58246613c18f8217016a0b648fd8597167502d60358123144a613c05a82d9863e167c5b540b5818212548848f2101ba0d6c05a42c1863e085c95a867b0b46121c18988dd0f060b0450a833305b10c4e33d831f26da2daa160cb3b16d60c7c10b936d11ba4abca97816b2d6e0f5c9bb8b8080d70b04035800d172901ae160806b14aa60f45ca42c180d60c7c2d1867b1722085c32d82672c4a0f5c199833714aa5b44586406b85822dac1608339063e15d40358313042e196c243870719a2173c5c04339972a01ae1518267063e00342db93d300d648dc2e5855b09aa21145c442c196ba159c160433787be0e3219ac00d246d0c7e5bb981516b90c4e5e78c1717cd0be62da80af881e02ba137c5b104dd0bae27485cd300623ea165c2990ead09be0bf81be84bb12142438ba6847f1bf43838b6c83fb519c0f441578b7e58ec0df41278416067a057c30703fa050c38c8557024e08fc1d181c10ab2154c06689ca8103024cb2983b5015d01eebe8819a80c30c7c20482c300f60f449d5941302fa5aec17f86cd07ae0a14113821903f60824139828303d607a45e098730dd6018203dc15701020c7c1e893ab282613840be96bb0dc20bfc36683d700f62dcc37688cf15ae2d1c38489d880f7233c22a807b071a0f5c12e8b2f1432165c298893684bb1c2452f407b8dda0f5c5068acf14da623403d8ad282af020418f93ab282613840be96bb05fe09bc0ab825d0b461d345978a190b2e1fac49b425d8b462d220abc31f16e605f4204826f01020c7c1e893ab28265aec37082ff0d9a0f5c12e82cb05d64b9410087090e9a0e3c50f85290fd6055a175c17d08121674175838f06262d5c4de92bc85971bbc506937716ae01ee03d88d084df504c18f8a8d0102504c2d18a8681030204342817d2d761b542ce82f931f902061e8941309c20c7c19a88cb01020b2c1eb8b7d26ee2ae41378bc281034eac1e888cf01020f5ca5d8b98866b21a4270831f066a0b2c5be922516810cd6c7e8081a7560f44a09817d2d76233c36a82ff07ae5d542de8b6d155e155439c88d1100602045068a710a062b62040ca8b143a02045b3431f82fa102460c41038d76040c18f8f77229a0ab48b642a7854e08a2199c3dd14490cb638b85ee82b305640e38a810fa50c8eb8297008643168cc26431d87ba270a189c5b503790c465118a9107be08c2186c75525322cc216cd3771441070e0bf85b10b2218ec32297110a162404c0a97030386084cb58840f25ca0b64a6a890886170f8c0044305801a0bf62d997f083df04ac2b881a327f202e4172405f8cc604ac37a89652e2a017c17281a3017a07bc0fa971285f72c9459685a316350bdec4a8b5685cb04ac27f850107521fe2171c6e715290b86017938e85bf2934a1c8ad48163168405842dd8c3623741ed862326024882169c02b03160512166c2cd152a07a414782db25a22cf437783e7250e4c3cbab8adf07ea63f49f082cf8b2e23bc5bc42cdad3e0a3e346828e8597102c161c1df05850b161ee86768587003448f85b70ed261c42e485cb0586136461442c3814258ec0de802b2ce106a604a800303510a3e09185ae81d30f8c0744271a4765f720abc30124460a3c468958d02ad01ae091806a84b31a04b75935d0be6561412c41a184e2095205dc2890b55010e330812b27e6010c36d806901761a5431781a08583048c56142bd975a2d5a15dc6970d3a1d9215bc923005a1644245819b2b365b9c59040d3805a00c41d440138026034a159c01330a508560098214855f004c2b442ab80260d62154c01318690a9e0099336854b004c63b42a180262eba14ec01328d909ae009826a8537004c15040a9802602a2012c01300490a6600997d88517004cbfb428980264e62142c0131849048e00981228507004c5c2427d8026260a139c013145109960098b3e84ab004c5704247802629a2122c01314b1090e0098b1c847b004c617423b80262f2211cc01317d108de0098b2a846b004c610423380262c9a118c013171908be0098c32845b004c57e422b802629aa114c0131621089e0098b50843b004c530421980262e6a10bc013172508460098bda8417004c1f9420980262a5a0ffc013180907ee0098b6083ef004c37c41f192ca0bb413241ed802623bc10a41eb80262dea0f4c013172d077e006983c839f0c0c39188df11ba4ccc3c18616820f041c18e404d89ea19fc2cf804d0d621afc25841cd801a123a0d6c0132655064e0098a7481b3004c4ce8b9a812b004c04a40598d0a612417584e90cc2173406c857100b1063e009844e82c706b4c86415b8d0a549a0a0c01316dd04ee09d8a1c824f103c2ab82130a0e05ec067922e80d70bd4035405b8cba016a088c2331eb104260b086c881db063cbc44037862a00dc1ea40e792322df2071c687001a4b8a01cc6c70071024634080b2810b242c5a3407b83ca21e440189e480c3173c46f88b511c9015e42f8b0680331c64400401380c2021400c80130c5a4a0c5ae40138032015c042806100f64b8c0488b5d00260aa4084409180ae01ec04889c501570594b3540919392) (ReplayFast.packedGroup 6 0x68c105836709ba088406184410101030e143826b01e9020600b83fb01ae020408880c281af436c8168ed11e92434c7da90ef18b5030e68c801f01021d64bc68e9c8103035c0e387cd0f9e1e8499380811d5e3b0c783875b1e19027e2db800d038a0eac16185cb067a0ed438783350daa0e940ef8413039a0d64396954704aa030c12b8195069a077404f827110ba2a24081899304d6041a081c26b0206017212bc381033a4e4414a40c384fe030c015838084ab172c19c833d2fbe57fc42e837b2ce908f617e83a7053a466a0eec1dd05120fec1f4423b87b60e32116caff060629ba093d469024d029617497e281470294b1d80a3080d07760ee820b135507761468281034506061058956823b066c08e96e6828f3ed4ac6902c815333bc5ab98fd129e063a02ac1e700a90296052963a80ff435403f94f880eb5a7cbab807505c608b411e86fd047602a44b0872507ce0c5c0c0806112fa4c3c0be82bd05fa0e9cc1483f510b219f42fb87210d9a0bfc36a88df0ab6200c28e92d7022a10441ec81dd04aa424c0a391c5236a453c99985e70afa2dd212ac0a912fa60a417f82fd02fa258418b83e70e620e340cf832b013e078c15d843880eb095c45e822d047a1bf411d80a907ce0c5c17e825504121bac030817d057a0a9414c982910b25e0c39086cd0daa237c2ad851d101201d420883d904610af603082e4847b07a44b0822d062e2cf45bc92b5169d08ee5af81fb045a2744054896107ce08ec11e82f71196483c15e85f705c908f64e882f711a621041e680ad075213542558b5684770c5c598422d84ae2e6445e856c815305f40e289f101520b8c18b822d057a0f9c4be8b3d059e4f8456f422d857a10541f380a905c6180c16a88dd0f0662544778b728153095c45e843f12c20e3418b844f046a08ec11680a90b4608e2054c70912c208d433781c5050a1d3c47088df113608f4054893b09ea2db438a823905ae16b434482cc889f0bf421f86fd071a1bac33781c512c20a1498793ab05ca0fd409183a730525e0c390814705fe23742ad88b3158617240a081b50a5a419a21fc1c5043110563018317166d0af61fa930e83ff0af40ff43e98416068a048c353087e0242144c3e9063e0fec55241d39822141200ec01d0353048c00189d2803b0074204858c803b00741d881a903a60a24207818e83a700740d48219082a093400e872907ea19bc0e981eb044e121c96588e128f20a0a0e9c65109225c141328141044e135c0e94415803a09ca1bac17f0b625c1434581ba803b06a400e835180062d8a00ec3f5000619bc00e8a1a8353105409181c505ea06a4002434387d60c1c01a80310d8607ccb508351308a0dd42868342889b048c2194193853a04ac0c9431396fa2c1c57c8ad685fb0aac011844d194d008e65d82ab001a0bf4011898700420e92155d8fd0556113c6538313130e4ad42984313b1fa113c6538cbb05560b8c22a855506262bc42d0853b0ca61ab433d853088ab613c2da8123067e4af2227d815197511362dd8cba83db1964c3e41c387ae07b2035c1c300d50186030806a80b3016403542eb85d601aa15dc2bb00d50ade15b806a84e309c4035425984b201aa0d4c68d0351112e5e9806a8087010c03540e981d201aa02fc05f00d502ee34680ba82b7056c035444989c201aa048c09100d507c60f8806a83b31a340ec4121824201aa059c0b300d5111e256806a887f266c035443993d601aa219c6a700d510c64fd806a885f2814035442d8d1a1c32079c0f300d5108649a806a883f3194035436986d201aa20ecbeb00d5106e3a5806a88332c84035440d92a601aa14fc29f00d5102e906806a880f1b7c03543fd8dae01aa1fdd6b300d50bb6176806a80d301a403543f992ca01aa1fbc68d087d0fce505806a87e362cc03543e9b09201aa1ecd62300d50f4eb5a806a879b506c035404b809601aa1e5c80700d50efec3f806a876b5aac03543b38c5201aa1d7c86d00d50eae452806a87534b4c03543a591da01aa1d1c87300d50e864de806a873b5bac035439baffe01aa1ccd80300d50e56be9806a87274e7c03543918c4a01aa1c5d52700d50e2647e806a87075a64035437d8bf201aa1bdc9bf00d50a26346828886ef4d740354373a62601aa1b7c87100d5048e346812286db1a7c035436b8d3601aa1b1c69900d50d7e34a806a86b71a1403543598d0601aa1abc68100d50d4e331806a8697198403542f58d1a0bd2178c2f100d50ba6174806a86931a84035433f89d201aa19ec4ef00d50bbe177806a867313b403543338d4601aa18fc6ab00d50c4e2aa838d06660aac3778313062e261cc2a975731f90c4e15583df144e0e4c0d04023838a0ccc01188a5063e1552011c33305860fd4155859700461af432c806b0626268cb9f88d30a6224e45e84023801a0aac2cb85b70a620cd49e9855b1616008c2aa830519d22a22199c2ab071a0f6c674431f855614c4a8c82e38dde0b8a189c06b0043008419a42e585ca51dc52542e5838a0b941fa813d11ba1e0c122838d2446280c4b0831704350b96122974b261e280c19b865b184607141c68a5b14ae293c52486ef0dfa19ecc3a421b94b6293c52492b5148d00a610d802885b3168c43541cf8dde073a160c00d16a5085e1f582e483df0fac0f740f989fe03e2030d6bf00c1)) (q (ReplayFast.packedGroup 6 0x6645984005809a001446e878300ea01341328b3128ee0b8c0494005809a01f420283f5000a018417285f725822b9a03ec04d02fa0014030874d00fa027c65a859d314e2334057407d815601f4026800500c25e0c172407d809a1c24383807d159d02ae132804d02fa504446e8783084a013490b9411012709940498277142d027e132804d02fa485ca088093000a0184172867d0e9a32d4542899f314e1bbcbe38b32800b00ec132866f000a02ac1fa8b3530f60c3446e80030f06027a055c04d000a05f413280ab0c9a19bc90b94110126589435687090e0e2cccc538ae6800b01342ce817d0e6201d409185c9000a10240c394132d7606fc0de86cd0daa51a41fb96bf130e0e9c084810d1e1e46ec29495c92369001617a8004815721542124005b046001204fc2650c9a013403a809300b901f6c538b32809b01f40268b33299e2cc2026cb3100760134383809f00fa2bfc1328b35148e168451988dd102e26441c68c5f142e0fac0f789b30712017a026c09f15fe09943268b31000608ec026409f813e167400680ab015f2ccc2d08b34815701f4207809f0b3a5f3c0a180af00c6533cb8681c1019a02ac028820b04fe1c740e98cec80a31c641cd8213041e1544028928109820e42055c07d013e018c05585a3165d02ae04f859d001a2ee42fe8bb4813f027c01d8b34813f2cbc03e840f013e018c9018b332b0a13d43839203088619ec95187f31662237c2ad885718a6303a04fc48700fa103c04f82f916661c1c27a92a31662237c46e812b10ae4abca97816b244e066c1f59469037204bc29e84451671027e243867b00fa103c57f826505c608ec59894cf16661c1c27a92a30f3a1ab447081cf06b6196c55084d304a6281a03ecacf15fe0fb459e405f87d61bd4095805f023e085c55940218042004203cc29d02fa4b1403e819d00f20fd40df80819a8a06e203cc29d258a01e403e808105ca027c14e81c305fa0e9c0be838d31fa2f040d083010cfa4a5446f8809316a0d941b08201040a080c0978311037616d42e085c30cd202ac19b8259143502ae443830117820a140f4827d03d605043758abb09ea4ccc2388e1b27fe35b204fc29d258a01e403e817d05fa0e9c17290931ef6437404b82fd053a0ec41c698fd178206840e483010cfa4a543e688df0f8a20240b880ff06c102060e1828505fa0e9c14e82e502fa0a3c17a8123085a02ec0ec90931c521bf47bd90dd000a0b8c19b838d0342035415893e1060215f4b37407d853a01f40404093950a0a4c1324081aa8e291203ec3d1053901e60e2829c80e30d2c25f4035806a034a035c23f2f5901761718738809f2c4c52d9693153100ee2d8800c8063074418f400d892200340188923005a00ecb1d9446807700c4491802d001a171cc0a817f009e06ea018c92304b600c4284800d0e5e60540e6817f2e2216440de81bb0d961b84369840f059217c40f0845b00765354035812d020a0172035d6a1068a0dd202ec125055601bc5aa403b82fe066c0ce82910645003600680ed302a00ecc0a81df134a048c035403b8b9617240b0966a801b0034c0a8901005a171c01d826f009f020c068404d84ea291a01dd7110da61cbc00685c70d960424451890102fe164431d86450c661b84b81981503620dfc0f0803b009a067c0418690809b082c00e8345056d00ee0f9803b052201ea006c00d02c26054b35400d92021724016963b04de069c2c886450b1e1b8424595cf120200c4651800d005a01341bf813903c2013c93d834502aa1b0c00e8388809f066c0ce82910be9013620b8045124600b44b081852efe1d82010c02101c62fd4010830516bd007e360893d0b1208b200bc2e30e7500461d583b50e1e00340e282c3066a0d9c36a86c5074a16dc0ef841306b21cb42e583390022057c250816501560e24095822505fa0e9c2ff801707f20db4105829d047a187c8ce8f6f2326465403e8f00802f005c00f8ec31de63c14783814b153a56d200fd067236a03740a595b52359005e86d902d21b2434c8688ed10a72129459940118b6e00341d582c30b960ce419e83b50e1e0cd41b386d30d8a104c396809f0336068c0d381ab00220dc4aff875f11f60cec18d822504d2005c00f90a72146409c7d7875b1e89007e134801f009e01740268093219240ac22b90c080bb3d3c79881490b29013e75e8ed708ca013a026c26d01261f0c6478078803f3f0c7548f231f763ecc136820c802f333400b854f038e1f4c026801f0f4e3fa200fc1c70f9e1f6ca27801f04da3a52026c7a71fb1007e0e387cf0fb61f343d082ad289e28dc065878d09963aca00bceab1f8e3f247cd80c91e490046161800d038a0eac04f819b03560ed4387833506ce069c00f81a307ae05ec2db85cb09aa156c36a83a503be104c1fa81cd06b21cb400b808106360d3c1f5851903c6542c08b8269009a15c442e838908525b8411285630c92004468c805d199a4bc42328ff680bb436c81690d30a72051a008c0170022071c0ed91530fa220341cf86e90bc6221491a83b9139d013604f81c507560b0c0d1808107d60ed41eb86fb074a0734135805d03f62d0c5aa8b57166201c432c804c810300340e283ab0586027c0cd81ab034e068c2db85cb06720cf419a83b50e1e0e940ef8413039a0d6410582fd01020ce42b880b28103) (q (ReplayFast.packedGroup 6 0x1ad437383bd103a235c0ec408baffa08fc0958149143a289c57593e32ff21b9c2cb88bf000a02fc4b540438132489c0b5817d0256068c056803503aa010c0ef8a0e8087006cbfe823f244e05f401a81790256068c04d816b0dea2c140fe93e309ea5fe43738597117e001419f804300d203e405f8b01308a022ca398cf112d60b640eb8a7b2bfe0d6c0b185c683bf196c04c922702d605f409581a3015a00d40ea97fd03be232c3de873883bf5fe458241d58206037c06c86e701ea053e13b88d30fea196c126831d04f60bfc0f198448133053c08183eb01be0f5c1f1809903aa196c373827711a603d4126812f018a52f40918821058105b658b80fd15d1053e04c83eb07ae053c513816d143219ec4679624829f02641f183d7029e1b9c13b88cb241e0c84580814f01320f5c37382771196483c19080fd15a20f5c04c814f0dce09dc465920f064207540ed81dd85f229220edd20f14922d141c794bd19c9053e0ea83e307ae295c58781d91196483c6368adf05f22d3c0a7806a83b34ddc5c141d587c60fac0ea8103161e317c51341d587ae02641f581d501be1b9c13b88d30496196c06b85cf120603220eac3e307d60f5c0ea8a0f119e09d20eac3e307ae196c62f8bf72f3902661f58a1f03320f5c5bc86e704ee232c9078099071e5ff45ab41d385f2293a04cc099033102ee5bc84f50b4202ea0e8c67b0cea2f5209cc01b01d1029600d833f06960ccc1d780c1298d017e1a9825324b20292001c05f03de04ac1f5800306720e241fc81f50116590c96b843306f5047e0aa859702f5017e0f7800300bd00d60f783eb025600d400186f500be047c2e2897280af04e458280ef0542184c526405580ae0662008c01100a902a600880a8809f004402741cd8022086a0e2c011062506b600882a68353004412e41a180220bea0ccc01116f9036600880d88277004409d418f802206b2073c01101cd04f6008813c830f00440f34185802226920bfc011056505ee008818e82ef00441544175802233ba0b8c01117d9059e0088bc082cb00446034015802200520afc011054905560088318829f0044347414980220b9a0a3c011198904e60088a3e826b004440a412f802263f207ec01101f904b60088284824700445c7411780221c6a088c011164504360088c12820b004420b410380222e6207ac011162503be0088b7081db004457940e38022086206fc011145503760088b2881af00445c340d580222d8a069c3d100ea01e2066c3f11179032e563984d159503260088b52818b004452d40a586b60292061c01b00c1004600d80108177165ca19927f243902ce03a822880fb07ac03e898500ea2c1a057c29d04164672043c19b0a2e12f4043408381de02ea009c01b02ce02bc26e80832cd655342b98447063e11ec4f182eb075a1bd4002803b190204d40598013017702ecb71401386aa0c6c223826706a60244199863906860dbc0618013055e45742ef89fc818744ec8b28969125902ee1ad83d3081e51a455440b3863e065c0bb8909023a0d6c17083330c62103c32381b8815f006c0b384dd010659ac2b9831f08f6278c1758005190209fc05c8cb3032a064406f4093934e07aa043cc81000901f646181ea80ef128c0024023ab0a1502010c2e5148500761c786ac803700ec6018021003a006c589809300420074581401b804601f43378021003a021c00d864d00ee2c1438386ad16060f5c001829d2d6e2c040b589b880ef008400e801b08aa2c0a011c02117ee007600e8077024602bc2ce817d314e008c1d380c4815f0074c5380770246007401183a70b6a471a03bc075282606a200ec1c5003601f43918451003a2d4c2438863145601dc54c83df015e296cc66824b07ca2e1a057c1c5003a01f42ba805516a6006c4318a2b00ee2a645b884f5090e488c46588690b1605ac4fc4077838a0d4400ec01b00ee000c5aa8b43090e218c1a0816b003a504203bc0af071a01f40e2845126da23743c188e109ea1c1c00d83170e46488c03b8a1907ae121c1a0816b029e28845069479061e509a057c01b062e01f40e2857500aa11445a28a1d1516121c377922307be02cc469879d02d61adc384881905bd021e03e86ef010e2c0a010c02100fa02bc05d823b00062d0a05dc0bb015e01f4c5e97c531262b44465920f2f522d14a678b42815f01f4c5e84510c9a121c2d180af016602ecc4987530f3a232c1db86b7085502ee03e86ed0dde0e340018b58816702cc35986af254e162a059d8930f3a075446540af80fa08ec001986a8127066419a401b804200ec154807d015e006c01d80050166287c2cb848530b6024c50e40b3800601f4057803b000a024c1c692231196483c059805502e902be002803b16fa2d8c00d80bb015e2dc205dc07d1456000c54c83df0dde030a00dc03b000a01f403a801b16fa2d8c589800304762a6437780bb16e2030ea8c8b528177006c5b180afa99e63f200dc075007601f405d801b151a2c1c189807d0c9a17b452794bd015d006e03e866f000a4ad445c8b4500fa00ec03a80bb000a0aa495a817516022a1ca678af9003502ee01d8003055102ce5b2805530b102be5ba85fd16f102ae2ce85a1001a07aa04fd873044d024e091984e80fb07a43018282809b120c242821080430cd40cc8020800b00145a083350022) (ReplayFast.packedGroup 6 0x3a00fc01b00160c6c14f9589003e05f40df401fab12003c0a381c104b6171c0df801b02c2029c21d856b03e1003e17e83a7234e46847b884c902e9002e00d833f06360bf41d3800b001e2a9403a801f0b860f4c08281472351007e00d800b067e0c6c1d3800f154a0d4c0c88195003e02840d581a507a60e6c12985c524b200a200fc01b06360e9c17e800b001e065419f8aa500ea00340c88039034e0dcc0a391a92322007c01a4039803601d40e0810507a6017c2e2802982d20e22007c01b00160cfc002831b05fa0e9c00785c3007600a2007c01b001a002c19f800506360bf41d3800f005347140be811e801f006c19f8005001a00d41a4800b063605f400f800f023e26ea00fc01b067e001432c807d02fe047c9598174801f006c00680350dde002c0b5831b067e05f400f80050cb21714096833d05fa0e9c39c88d110060ca4193811503c6068c0c0842f02e2051c86791a72346383c29582068017006c19f800506360bf4005803b0052067c0cd83d7022a003c01a86ef0cb21ce4468880306520cbc18081e315b207945068075085e0412007c01b0052066c007833f000a0c6c17e83a7007201140dd85bf0662023484990dd20ce4704af89585279500e62da984f00f500a600d800f00160cf419f831b05fa0e9c01480390b6a2b0cc2781bb2c0649ec2a383d900ca04141e9818080cb006c19e833f033a019c3988075057a0184acd85f506fa00b411180651ef6424c8e391b509be132c2d44039805200e404f800f06360bf41d38009032e3dec84990dd0dca400201cc01b001e002c19e833f06360bf41d3810505460f4c105829d0302421c8668f6f008a00be320814b20ad00a600d800f0076002c19f8005067a0c6c17e83a7006a0d7c2e185c5037600bc0828029054601140a98181007203c486c908f0c823dda017c01b067e1cc403a83fc8053006c00785c303760e841b5835f067e0c6c17e83a70052082c14e8e0d0dc500a600d800b020a003c19f8005007600d42e2835f00be0f5c0cb803901e202a2007c01b0076002c1fa833f036e06c401495d528d2551c16383d30592171401798ab001e0e74b418406805f006c2e2803506720cfc18d82fd074e00bc037845908a60ddc21186cf083500be00d833f000a1964377831b16da030c0b6867b256a01f41f04029805e066c00581b1036e0c6c17e83a70052172484990dd20ce3c3c250852915f500a600d819b022a067c1eb803b00160cfc002831b05fa00a2017c01b033604540cf83d7001600ec19f800506360bf41d3808d005300d401786ef0cb21ce4082812711a210bc401942c8017006c014800d067e001418d82fd037e002c01a86ef0cb200bc093808907ae1ce446888cb1006483c045819b022a0ca41808303127a04d456385a30195022e00d833f000a00a4006800b006a1964377831b037e00bc093808907ae1ce4469884109aa02b425581c48113006c0cf83832a8d00be00d873100c2028a005c01b037e06f419f831b0b92058400583d300c2049a014c01b067e001419e831b0b8616fc0178d45033a066c03381b300762b0c04581812b3617d439882bd00c20c540a6837d05a64b5c044826b0051022e00d819b033a0c6c1d383d300ea0a440a3811f17f100be00d85c306360bf41d381b9005e099c1e98075028e551c8448f0320b25a2c867402f80360c6c1d381b90b7e170c561803b0b3a0cfc0029469033e0f5c10582bd00c258ec017802b2c0200dc36a83d9025e04ec33e865d03e60124b12808a83e7006c19f800503d22d3c5bc83c916d9002e0de810f02ae159c0054071803602fc03841ef8bee2c920f3d7e502b1078627a858483bf006c0a086eb06424ad447088dd000a22243c1922316ce2874329937707ae0e4a031c01b06362c040ba83030476184cb3c8a4907ea018c2da8143299e5f3cb86805102d60c7450d41db8036040c3928b6d03d22d3c24886ef0cf62de424392b50b4600140ed8075144e196c1ef92230d5a234c35b88c90892295a0edc1e9161e2be456f94cf16bd07360e6824483b3006c0be8061080a062c65541d780360efa0eac20b232105e6069829c82c7165c0cc415997b217dc52e414f842a07aa088c01b04be033c20540ed84762c1a074cc4f1601030e08880fd01d9027e00d83d701d2034a045c01b031e01840af4079803603940ac404b87ae01e201ac1fb000607ac096803500ea09cc11380e303d21bf4243987311c2030c1229173050500d6104817b006a533c0a0403584520c0c07181e90dfa13d401a89af050500d607181e90dfa237c04f4003825a00d4071804b2ffa022c0018273028202aca3b8229049a0a0c2e786570133089c33d8487113e01aa045c03503d5012e01a81fa80875dec113403580862d5c025962d008602640959227034600d40b580ad134e287c045814f160d022e02186ed0dce3072025c043009651dc0aa404b96ae010e02180d50036010c0458a1b009605da045c01b00860264133808b02420c24b1696ef057a01840be83cf29e218f41fa81672f0623743c18b5f0dce502413589210765022e0218b5f0dce1bf40458b0307ba317c13b88cb241e61cc0ed81748117010c5818b5f0dfa1b9c1ee8c5f04ee232c907987303ba05d2021c0990256489c0d1816b02fa02b401a81d50086022c1ee824d029e)))) (q (q (ReplayFast.packedGroup 6 0x533c0fd40078076002c18d8707000e0f5c962801f09ea00dc0d68042806f00ec18d800b07ae4b14604801f81da053a003c03b0636001c00f8055006e011612382332f4e08d201bc0171196483c0f3401f816261741134007803614a400a803b025a002c18d897d061e22f40c5840502fa0af4124863d0c8a111c1f8867d0716135419e833903b217d4b7482f3255a3364002813f07e60e1ca9180370da6066c2138655022a10a4003818d13fe2d1a00ac03b063600d400f804b002e232c9078045002a02c4023d2a3168d0056022803b006a0c6c00f804b002e232c907800b002a629c11f8b6530e62d1200ac045002a00ec01a831b003e012c02a894f0051011600f803b006a066400a831b0096005c465923510d22344005804500760664081831b009600d4377812d041603d401e8001060659fa00ac03b006a0c6c00f801501be196c027831b003e012c01d8035002e00540cc88cb10d2002c022d8a7008a03ba00ac047004200ec01a831b003e012c00b88cb241e002cbc1823f314e00ec01a831b003e012c00b88cb241e011c0108015283d011e01d80350636007c02580171196483c483813c805f00ec50f950f005d007e01d831b00ea007c0cc8a4f160e2de403e97a6805f00ec0f78020803f01d401d80350636007c017817f002e232c4349235007a011690280c8807b0fd418d817f0016031407a80ef2e525e5a017c01b003e0fd403a803b006a1bbc005831b243200e42da8143005e0cfc9e89841083100e611f8056805f00ec00594cf02ed007e03a801f007600d437792190016076c01485a303be0b74015d4cf160500a60ed86fd0dde018c5a2401f807600d4062890701e9005601d80210bee0682007c33f06da0d8c371400b801e007c014802b001605f4522954701020672005c01b0056007c0148075001e002c18d82fd074e00e400a80050696123401780bf032a065c18a82bd01a2011401e8f751ff21b9484540459e920ac415a90b92ee642b201ec01b000a0d2c03c803d1e523fec15a85c106d23f5a01ec0e500f2561cafa85b501ee03ec812814502c2423200ac02b003e00a4611803902be1bbc03a81650cb600541eb800f0b3a002c18d82fd074e165c0f69361236e232c2378869243a1b0427c87b5068e46f42e091c4807300ac0148075003e003c005831b05fa0e9c8d291a1007212542518f0328d206540cb8f7121123fd437290ce8073006c8d0846f000a00bc05f8195032e42247fa90cf007a054407284e5109e1ec41ae9657228e468cbb985c1063d00be00d834b02fa2552015c01b00c200a600d801f001e002c18d82fd074e00a41ad83a9053a082c8c8919b232e063c01d90cd01ce165c002807923320e2a014c01f06360bf41d3814700520a740ea402980360c6c17e83a7003e002c0a391a108de469413390cf01ca00a424a80c109ca3c0c426932701c100a618d83a705fa051c00f91a5000a00ec08f401f8036002c00f83a900ea041200fc3f5001e002c18d82fd074e007c082804b02fa06d42da81b70052006c24a8731076200ac2e0838b014a0e6400483572db215cc1e081170bad00ae334802b21aa422c82f8f7517ca071c07f809725e900ae00d86692b5211bc272884b10a61f143eb92e11e9241e4498902c8053006c15e803b001e1674005831b05fa0e9c00280290b8200d4377804726c2165c2c391b720c646f42378128805300140be800b06360bf41d39093001201cc8338f7b237643740cb80ff01b6561c800401f8636007c14e83d701a5007e00781b700360c6c1d382fd001e06bc151801f057a00a200fd0871ede06d401790cc801f003c00f81ab0036003c1fa800b06360bf41d380390b8e00ac02f810500520ea414e804480bf006c00685cb006a1bbc096831b00ea0af4030804b008a065c023805f2372470c84890db1e1a19ac4bb405f80be423c764908b20f240942cb846f02965cdc606405f8dde16042bd91b71c46436439d906301ca232caf895252b29011e0cc8a1f0cfa196c1f08b78808b00342e580350dde421c8669057233a466c000919701ca57c4aca857b0a6e02d450f4039803e003c0ce819b2baa00a600d800b063604141d4820a803f002c18d82fd074e00a40dd85c70056007c8488f7921b61b947ff401f8036007c7a1908b20f23eac06d84c902a211bc9a9401f803600e40228ff901b6132400f8d00808b025c07d8045236e01fc2bd821e808b03ec04b8d0102361e8c86c87c702e500e67ba8f491e5256a451c402b808e49ea014c01b001e002c18d82fd074e05f408282a307520a7410580af1ede465c26480db30a2007e2379214801f006c005831b0052007c22581bf02fa051c007401f803600a400f800d00160c6c01c81bd0b8e00ac39883d500c21b3436a810f0ace042201cc029001a05f4015c01b00160c6c17e83a70056551c0a3840d234a468403b8f028057006c005831b05fa0e9c1ad83a90796082c14e8005023e466a014c01b001a002c18d82fd074e00a4075802b2eee06940be85cb07520afc105829d015e00d48cd9191219a465c128905701ce039423781370296165cb9b402b80360c6c005802901d606f42e38161005603441d4806105da049c2b58045053500ae2e381bd02c200ac0678145257a043a014c1bf05fa0e9c0be81c10b8e580c1cb812f01d2) (q (ReplayFast.packedGroup 6 0x1d4005831b00420c0c00e86ef0b2e196407885ed00ba232c00c94bd064a07445a386ad299e061a00cc01914ce1bf4bcc401d8036007c006800100ea00d41e9801d0056011200ec01b0002007c006803507a6001c005801d004e07fc1ab8091065a014c011402b8036000400f800d006a0f4c03a85a3009d008600f800d000201d40108035046e08cc00e85a304850086003800100ea001400f800d0b2e2c1a00fc01b000e000403a859d003e170c1d480210056001401d80350032165c32c81992f3a0b74521402b8036000400f85c307524fac9e88035090200ac01780c50192093c33f884301ad00be000802b00ea03d2015c01b003e170c00093eb006a00841d4859d00ea00ac521979d0ca62c22015c01b00421bf400f80010b864fac01a83a90b3a01d418d830305ba0ae402a8a490b6a0c8401c84f5039d008600d8001003e170c1d4859d00ea040c587830302b9007e0008029003e0082014c0c1002d00860718007000a165c01d8198803f006c00083d30b3a001c0108017003e006c00083d30b3a001c014800a8043006c00083d30b3a001c00580c1004200a6013835701220cb4014803b03fd00a62088540804f0014003800100ea009c2cb802b0052295a015c03b164900a645787051715009e0008075046e08ac497822e8043006c00080c107a61674003801f803a00142cb86592f3a589401d980c803b006c37e800107a601d40d682cb11be237440b8229000e000403a81ad0dfa1c9418188af2e86009c1dd857d0076091a00cc1ad0b2e015200bc01b07450056a63838a80030c6c000809500760052007c01b00161cc400740158036005c005873100020054007c01f0036003a00ac01b00020024010801d0636005c00a96e9255a002c1878731005600bc19e836306da0df407997730eda0fcc1c280410336040400c8c7d026600a40f9402f8036007c005402b80361cc41e183c506fa021c2e640298036107c00588bd00360c6cb7492ad088e098cac483c7067a0474bb98517276a012415e82b522c61c7c8a740218016191445e401d8036002c000801d003f111c45e401d8036001c19f826a802f006c005800101990056000801b0636018404a40018076001c18d80350002082c00a8597000a005c00d834b067e1234005830f314e22f4202817d04c2219ca6c88b12b0a10d40cb8379027e044a00bc001006a0c6c105801500161bbc0fb88cf17fe035446988cb0fea483c45e801b000e165c002833f00160924a6c829f12c602b416d823f04f261cc516401580361bbc0058199143e196cc5382bd047e19f400e400180164b1400080350016007c00a80df141e289c50d86fd119e533c5f884f514390056003803500021bbc096865b2446232c91a80170206005407a8303063a543c2be803d0e022fc200ac01b000e165c002835b07960b6c00d922311a6222419f87f50396196c377801501b9005e00d92231196483c46880070b2e001419f80010dde002c18d802105460d6c1e582db002e05bc38292fb13ea61cc2ce857726660bfc0c1971b162d008691188cb246a483c46980070dde002c010830313220c74036857b00d62922010c65b000e008433e824b1142240c2bc979d1635007e01a8199143e488c465920f246a007c02a802e803f488c46981990002007c0028b07049a021200fc01b06b60f2c16d8b07002f488c46987f50cb61bbc00ac303063a09340b5975104f1001e00d800700c20c6c00a82e9002e0d2404a40178036001c18d8061002a0ba414e820b21c207243e9885123a611bc07284e3012a006c00382a30016103c18d8061002a0ba414e820b23920d5487081c90f9a207c200867b07fe005c0028001007600d4a0192b511a65ec450f40178036125419f90e123a60724072846f1a21005600d800706b6005c00280610016103ca5e803b025a0054015801f0dde501c46988cb111e00a45838b75168e074418185d10e0a243cbd887910492287c27982d107a60ea410085c5251a22da014c01f006e4ad400d800700c200a201bc6ef006e225200fc03b03d6089c902801e8057006c00a800706b6005c002800b081e52f401d886f0f0a2354a03803503d60134113823107e2007c2d184d2802f006c1e540158036001c005840f022201841ad803b0636038c0cc817f002a1bbc1e58785000a23540f640158036038c377803b0332001c030800b081e52f418d810301ea03240918303240a1bfc16280ef01be16d40a18050800f001c00a800b299e035200ac00701de006c003831b002e05fc07186ef0076066400a802b072a0046002936100760042015c01b000e0c6c00b817f01c61bbc01d8199002a16749b08005067e0efc052838b063e0e642b994c72db24ab41fc89930a2e082c0834017803600ec003819901c60054005897d314e22f40c5840502fa0af406f863d088e0fc4a02838b067a58ec5f788d3119600140d481bf07e6016c434859d03c20432003c01b002a002c18d8007002e25f4c5388bd031610140be844707e22db40ab96e9255a00fa00bc0070076010c5b2801b002a00ec003802b008601143778055063616d400b839511960014907865902b219ec1f081da8087001c021801e809f087412197a70471010e0218b0115da2922021c007129e00ae005831b07ae4b1400f823b00560a8200fc00b0282) (ReplayFast.packedGroup 5 0x4a005c01b000e00041eb8009060e000c00f800b2dce0464016809b013a07e404181888017006c00f831f0036001c00083d70016026c9138003007609ac04e93a7016e002448e8307003e0ce41c4810b02624c940fe84dd007d002e00d801f000617d418f4009803e001c09c803b02aa02b4097816702f6000c002811f0012002c00f80070272005a004c01b000600142428659003e000427a93e30b42078441f81fd161e1e1426a88e3084228cc52b4003803e00040038003027205ec00480c1002200ec4d3400980360cfc00f80148007006c00f83a30036001c00083d7123a0c1c19f801f017e000c0478119063d000e00d8399077d000600380030036002401d8001067e001c09c817b001e0062004c01f0012007c0068001000e0fac1f18021007606645838a1f18be293a010c01b02b5007e00380038076000a00ec10b15d5003600080070aea0034008800f0002006c003857500060cfc00cc5cb077e16d41cc80a50ae500462ba8185003604bc0038003067e1bd402c97fd025601a407c817514f604140eb80312bbe15c42b7843107de031a007c01b060e000c19f812b03ae00c42b8856f011e1074038400d800e15d4001830a8003001c01d80030616003c0068005000200ec00881992422232c90780468023000400786e7001a14a4008400f801a0014000803b0176040a006c007001a2db4bfe8b5e801b000401d8005001a2c1c07a92b516010036000800d000a001c01d800f2ffa03c400c81990066074a00cc0072ffa035400086e7000a196401d80072ffa03c439f88cb241e21a4006803311760772007c005000200ec0778b65256a2d12006c0070076000c09c800d001e005e56a8b0501fa2db2007c0070076000c09c8155000a047c09780b10001003601d8007000604e4005d7fd0309000600380012ffa07ea000c001000a00ec0f580e3000e000c0968141015600241f1828b0452002c32e824d0131002e2e78282800f0e34000c31b001600041eb8007053a100c00b40078036001c000831b0386003c01a807d0b2e001439a86ef001a0f5c03a817f161e2c24580839326fe0c8200bc0010636012a007c01b00020c6c0e18007003201f42cb8005067e00a400b831f001e0a7200cc00106360f5c0bc80010636070c059800d803600041ed83b1006a009400683d30359003600d800107b600d407183b10636053c01281e907a600a437e81cd000a089cbf388e1162a0a0a000c01b0002007c006833f27a2030424484bd0032171c21b843c8033006c000800d067e4f4431d8029003e11342e3400d803e003400380050032058c0714019800a007c00680070002))) (q (ReplayFast.packedGroup 3 0x15cc01d8c8104d64f5474889b102720612005c0090006001400f80110015003e00d800d003e001c177800f024a0e242e6801b001a0bbc1788007001e049404783890012000c002801f002311ec640400f80020f5c00481a2801b006c004800107ae001c007800d052e07d4a9b8388801b00ec00d800107ae001c007812101b2000c002800d002205ec95a81748023006c00083d7000e003c0908339067a064c00e400f8036007c18f400d81260002005c01f0b99002600d801f00020f5c0038009123a002c4d98389063e006c003800107ae002448e800b017a26cc047838901720c1c001801f19661734c2281890ad6) (q (ReplayFast.packedGroup 1 0xf5c0038005067204844d5812507120bb408c8241060e05240a381051e2d001600f85cd000e00041eb8003001a003c00589ab024a04ac0048005003e) (ReplayFast.packedGroup 0 0xd800f001a0024001801f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37720 : (runProg 6 (evenMask 217) (s37720,get4 s37720 0) p37720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h42 h52 h64 h78 h79 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7127 u64 64),(R u1 Z4 1)⟩,⟨Z917,(R Z4722 u124 124),Z917,Z917⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5781 u42 42),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u52 Z2673 52),(R Z6489 u64 64),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z167 68),Z3756,Z7335,(R u68 Z167 68)⟩,⟨Z1105,Z5332,Z1105,Z1105⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u117 Z2833 117),Z6662,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4175,(R Z7476 u80 80),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z6166 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3002 57),Z6829,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4460 u32 32) u96 96) u124 124),Z7667,(R u78 Z631 78)⟩,⟨Z1386,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1386,Z1386⟩,⟨Z2308,(R Z6326 u80 80),Z2308,Z2308⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,(R Z7166 u64 64),(R u65 Z23 65)⟩,⟨Z968,(R (R (R Z5121 u32 32) u96 96) u114 114),Z968,Z968⟩,⟨(R u65 Z1694 65),(R Z5835 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R Z7403 u80 80),(R u65 Z212 65)⟩,⟨Z1128,Z5358,Z1128,Z1128⟩,⟨Z1938,Z6049,Z1938,Z1938⟩,⟨Z2905,Z6725,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4263 u32 32) u96 96),(R Z7527 u110 110),(R u78 Z472 78)⟩,⟨Z1302,Z5551,Z1302,Z1302⟩,⟨(R Z2185 u110 110),Z6201,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3075 u64 64),(R Z6882 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4506,Z7699,(R (R u78 Z703 78) u110 110)⟩,⟨Z1422,(R Z5658 u103 103),Z1422,Z1422⟩,⟨Z2413,Z6362,Z2413,Z2413⟩,⟨Z3382,Z7043,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,Z7204,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u114 114),Z5906,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2748 117),(R Z6554 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3859,(R Z7427 u80 80),(R u78 Z274 78)⟩,⟨Z1163,(R Z5412 u124 124),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z6090,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2928 57),Z6752,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4369 u32 32) u96 96),(R Z7574 u110 110),(R u79 Z532 79)⟩,⟨Z1329,(R (R Z5597 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2220,Z6246,Z2220,Z2220⟩,⟨Z3199,(R Z6916 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4568 u42 42) u114 114),(R Z7726 u64 64),(R (R u79 Z756 79) u80 80)⟩,⟨Z1474,(R Z5696 u114 114),Z1474,Z1474⟩,⟨(R u112 Z2486 112),Z6405,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3428,(R (R Z7078 u80 80) u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,Z7243,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z5266 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2782 117),Z6610,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R (R Z7449 u80 80) u110 110),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5441 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u48 48),Z6126,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),(R (R Z6792 u64 64) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4434 u32 32) u96 96),Z7615,(R u68 Z581 68)⟩,⟨Z1364,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1364,Z1364⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6293 u80 80),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3246,(R Z6967 u110 110),Z3246,Z3246⟩⟩,⟨⟨Z859,Z4646,(R Z7790 u64 64),Z859⟩,⟨Z1531,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1531,Z1531⟩,⟨Z2577,Z6449,Z2577,Z2577⟩,⟨Z3495,Z7107,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7139,(R u1 Z9 1)⟩,⟨Z940,(R Z5077 u103 103),Z940,Z940⟩,⟨(R u79 Z1593 79),(R Z5793 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u52 Z2680 52),Z6493,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z171 68),Z3780,Z7344,(R u68 Z171 68)⟩,⟨Z1114,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z6025 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),Z6678,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4190,(R (R Z7487 u64 64) u80 80),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z6174 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z6833,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4465 u32 32) u96 96),(R Z7677 u64 64),(R u79 Z638 79)⟩,⟨Z1390,(R (R Z5643 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2320,(R (R Z6334 u80 80) u110 110),Z2320,Z2320⟩,⟨Z3351,Z7010,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7189 u80 80),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z5125 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R (R Z5854 u114 114) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z6529 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R (R Z7410 u64 64) u80 80),(R u65 Z219 65)⟩,⟨Z1132,(R Z5371 u103 103),Z1132,Z1132⟩,⟨Z1945,Z6057,Z1945,Z1945⟩,⟨Z2909,(R Z6733 u80 80),Z2909,Z2909⟩⟩,⟨⟨Z482,(R Z4272 u103 103),(R Z7538 u64 64),Z482⟩,⟨Z1311,(R Z5576 u114 114),Z1311,Z1311⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6890,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4522 u103 103),(R Z7704 u64 64),(R u79 Z744 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5666 u42 42) u114 114),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6374,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,Z7217,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1023,Z1023⟩,⟨Z1788,Z5923,Z1788,Z1788⟩,⟨Z2753,(R Z6567 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),Z3868,(R Z7431 u80 80),(R Z303 u15 15)⟩,⟨Z1172,Z5423,Z1172,Z1172⟩,⟨Z1986,Z6102,Z1986,Z1986⟩,⟨(R u121 Z2932 121),Z6768,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u42 42),Z7580,(R u4 Z548 4)⟩,⟨Z1335,(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),Z1335,Z1335⟩,⟨Z2230,Z6257,Z2230,Z2230⟩,⟨(R Z3208 u110 110),(R Z6935 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4580 u42 42) u124 124),(R Z7737 u110 110),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1484,(R Z5705 u124 124),Z1484,Z1484⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z6414,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨Z3445,Z7083,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,Z7248,(R u4 Z154 4)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2789 117),Z6618,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R Z7455 u80 80),(R u68 Z361 68)⟩,⟨Z1212,(R Z5455 u103 103),Z1212,Z1212⟩,⟨(R u112 Z2070 112),Z6138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4447 u32 32) u96 96) u114 114),Z7635,(R Z595 u80 80)⟩,⟨Z1369,(R (R Z5620 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2272,(R Z6301 u80 80),Z2272,Z2272⟩,⟨Z3260,Z6976,Z3260,Z3260⟩⟩,⟨⟨Z887,(R Z4679 u114 114),Z7805,Z887⟩,⟨(R u78 Z1536 78),(R (R Z5750 u103 103) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,Z6458,Z2639,Z2639⟩,⟨Z3501,Z7111,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,(R Z7151 u64 64),(R u1 Z13 1)⟩,⟨Z952,(R Z5104 u103 103),Z952,Z952⟩,⟨Z1597,(R Z5808 u124 124),Z1597,Z1597⟩,⟨(R u52 Z2690 52),Z6498,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z175,Z3793,Z7350,Z175⟩,⟨Z1119,(R (R Z5347 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6033,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2878 52),(R (R Z6700 u64 64) u110 110),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4203 u32 32) u96 96),Z7502,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6182,Z2166,Z2166⟩,⟨(R u121 Z3037 121),Z6842,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4470 u103 103),Z7688,(R u78 Z683 78)⟩,⟨Z1394,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R (R Z6346 u64 64) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3357,(R Z7021 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7193 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5146 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1736 u42 42),Z5864,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3833,(R Z7416 u80 80),(R Z250 u14 14)⟩,⟨Z1137,Z5389,Z1137,Z1137⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u57 Z2916 57),Z6740,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4302 u124 124),Z7546,(R Z514 u15 15)⟩,⟨Z1315,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1315,Z1315⟩,⟨Z2195,Z6222,Z2195,Z2195⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6902 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u103 103),Z7713,(R u79 Z748 79)⟩,⟨Z1447,Z5676,Z1447,Z1447⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6382,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3415,(R Z7069 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,Z7230,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1805,Z5957,Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z6577,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3876,(R Z7436 u80 80),(R Z330 u103 103)⟩,⟨Z1177,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1177,Z1177⟩,⟨Z2001,(R Z6110 u80 80),Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R Z6782 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4406,Z7588,(R u4 Z557 4)⟩,⟨Z1339,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1339,Z1339⟩,⟨Z2237,Z6266,Z2237,Z2237⟩,⟨(R Z3233 u64 64),(R Z6940 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z811,Z4602,(R Z7753 u64 64),Z811⟩,⟨Z1497,(R (R Z5722 u103 103) u124 124),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,Z7092,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,Z7272,(R u4 Z158 4)⟩,⟨Z1093,Z5318,Z1093,Z1093⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5990,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2809 53),Z6633,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),(R Z7462 u80 80),(R u68 Z373 68)⟩,⟨Z1224,(R Z5478 u124 124),Z1224,Z1224⟩,⟨(R Z2079 u103 103),Z6146,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2955 57),Z6812,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4451 u32 32) u96 96),Z7646,(R (R Z620 u14 14) u15 15)⟩,⟨Z1374,(R (R Z5624 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u112 Z2281 112),(R Z6309 u80 80),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 Z3298 112),Z6983,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z892,(R (R Z4684 u114 114) u124 124),(R Z7819 u110 110),Z892⟩,⟨(R u78 Z1546 78),(R (R Z5758 u42 42) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2661 u116 116),Z6466,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3527,Z7115,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7158,(R u1 Z18 1)⟩,⟨Z961,(R (R (R Z5116 u32 32) u96 96) u103 103),Z961,Z961⟩,⟨Z1659,(R Z5815 u124 124),Z1659,Z1659⟩,⟨(R u53 Z2724 53),Z6506,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R Z7387 u64 64),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5351 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1928,(R Z6041 u80 80),Z1928,Z1928⟩,⟨Z2895,(R Z6716 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4236,(R Z7511 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨Z1282,(R (R Z5536 u103 103) u114 114),Z1282,Z1282⟩,⟨Z2178,Z6190,Z2178,Z2178⟩,⟨(R u121 Z3041 121),Z6857,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4496,Z7692,(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1415 u32 32),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6354,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3375,(R Z7038 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7197 u80 80),Z35⟩,⟨(R u52 (R u4 Z990 4) 52),Z5183,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1760,Z5882,Z1760,Z1760⟩,⟨(R u117 Z2743 117),Z6546,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3840,(R Z7423 u80 80),(R u78 Z262 78)⟩,⟨Z1154,(R Z5407 u114 114),Z1154,Z1154⟩,⟨Z1969,Z6081,Z1969,Z1969⟩,⟨(R u57 Z2921 57),Z6745,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4318 u32 32) u96 96),(R Z7561 u110 110),(R u79 Z525 79)⟩,⟨Z1322,(R (R Z5593 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨(R Z3180 u64 64),Z6906,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4556 u42 42),Z7720,(R (R u79 Z752 79) u80 80)⟩,⟨Z1469,(R Z5684 u124 124),Z1469,Z1469⟩,⟨(R u79 Z2440 79),(R Z6397 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3422,(R Z7074 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,Z7239,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1816 u103 103),Z5965,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2761 53),Z6601,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R (R Z7440 u80 80) u110 110),(R u4 Z340 4)⟩,⟨Z1181,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1181,Z1181⟩,⟨Z2036,Z6118,Z2036,Z2036⟩,⟨(R u121 Z2940 121),(R Z6787 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7601 u110 110),(R u4 Z564 4)⟩,⟨Z1347,(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),Z1347,Z1347⟩,⟨Z2241,(R Z6277 u110 110),Z2241,Z2241⟩,⟨Z3242,Z6948,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z845 65),Z4618,(R (R Z7765 u64 64) u110 110),(R u65 Z845 65)⟩,⟨Z1505,(R (R Z5729 u103 103) u124 124),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6430,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,Z7100,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3749,(R Z7296 u80 80),(R u68 Z163 68)⟩,⟨Z1100,Z5328,Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z6001,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z6649 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4146 u103 103),(R Z7469 u80 80),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R Z5500 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2102 57),(R Z6154 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2998 u114 114) u124 124),Z6823,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4456 u32 32) u96 96),(R Z7659 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1378,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1378,Z1378⟩,⟨Z2297,(R Z6318 u80 80),Z2297,Z2297⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩,⟨⟨(R Z913 u114 114),Z4695,(R (R Z7845 u64 64) u110 110),(R Z913 u114 114)⟩,⟨Z1566,(R (R (R Z5776 u42 42) u114 114) u124 124),Z1566,Z1566⟩,⟨(R u52 Z2667 52),Z6473,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3540,Z7122,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7131,(R u1 Z5 1)⟩,⟨Z922,(R (R Z5060 u32 32) u96 96),Z922,Z922⟩,⟨Z1590,(R (R Z5783 u42 42) u124 124),Z1590,Z1590⟩,⟨(R u52 Z2677 52),(R Z6490 u64 64),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z168 68),Z3763,Z7337,(R u68 Z168 68)⟩,⟨Z1108,Z5339,Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R Z6014 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R Z6670 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4178 u124 124),(R (R Z7478 u64 64) u80 80),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6169,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),Z6830,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4461 u32 32) u96 96),(R Z7672 u64 64),(R u78 Z633 78)⟩,⟨Z1387,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1387,Z1387⟩,⟨Z2313,(R Z6329 u80 80),Z2313,Z2313⟩,⟨Z3331,(R Z7005 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7171 u64 64),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5122 u32 32) u96 96),Z969,Z969⟩,⟨(R u65 Z1698 65),(R Z5836 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z6517 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R Z7404 u80 80),(R u65 Z213 65)⟩,⟨Z1129,(R Z5360 u124 124),Z1129,Z1129⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨(R Z2906 u116 116),Z6728,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4264 u32 32) u96 96),(R Z7530 u64 64),(R u78 Z473 78)⟩,⟨Z1305,Z5558,Z1305,Z1305⟩,⟨Z2186,Z6202,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6886 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z4514 u42 42) u103 103),Z7700,(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1423,(R Z5659 u103 103),Z1423,Z1423⟩,⟨Z2415,Z6366,Z2415,Z2415⟩,⟨Z3384,Z7047,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,Z7205,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z5910,Z1765,Z1765⟩,⟨(R u117 Z2750 117),Z6557,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,Z3860,(R Z7428 u80 80),Z277⟩,⟨Z1165,(R Z5415 u124 124),Z1165,Z1165⟩,⟨(R Z1976 u110 110),(R Z6098 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2929 57),Z6753,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4370 u32 32) u96 96),(R Z7577 u64 64),(R u79 Z538 79)⟩,⟨Z1330,(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),Z1330,Z1330⟩,⟨Z2222,Z6249,Z2222,Z2222⟩,⟨(R Z3205 u110 110),Z6921,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4572 u42 42),(R Z7727 u110 110),(R u79 Z757 79)⟩,⟨Z1475,(R Z5697 u114 114),Z1475,Z1475⟩,⟨(R u112 Z2488 112),Z6406,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3430,(R Z7079 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R Z7244 u110 110),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),Z5277,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),Z5977,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2783 117),(R Z6613 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R (R Z7452 u64 64) u80 80),(R u4 Z351 4)⟩,⟨Z1205,(R (R Z5442 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2055 u48 48),Z6129,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2945 121),Z6794,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4438 u32 32) u96 96),(R Z7626 u64 64),(R u68 Z586 68)⟩,⟨Z1365,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1365,Z1365⟩,⟨(R Z2267 u48 48),(R Z6294 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3247,(R Z6970 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z864,(R Z4674 u114 114),Z7797,Z864⟩,⟨(R u78 Z1532 78),(R (R Z5741 u103 103) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R Z7141 u110 110),(R u1 Z10 1)⟩,⟨Z941,(R Z5078 u42 42),Z941,Z941⟩,⟨Z1594,(R Z5802 u114 114),Z1594,Z1594⟩,⟨(R u52 Z2683 52),Z6494,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z172 68),Z3786,Z7347,(R u68 Z172 68)⟩,⟨Z1116,(R (R Z5343 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R Z6026 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z6685 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,Z7490,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6177,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z6834,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4466 u32 32) u96 96),(R Z7681 u64 64),(R u79 Z639 79)⟩,⟨Z1391,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1391,Z1391⟩,⟨Z2321,(R Z6337 u80 80),Z2321,Z2321⟩,⟨Z3352,Z7013,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7190 u80 80),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5126 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,(R Z5855 u114 114),Z1724,Z1724⟩,⟨(R u53 Z2736 53),(R Z6530 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3828,(R Z7411 u80 80),Z225⟩,⟨Z1134,(R (R Z5376 u42 42) u114 114),Z1134,Z1134⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨(R Z2910 u116 116),Z6734,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4275 u42 42),Z7540,(R u78 Z485 78)⟩,⟨Z1312,(R Z5584 u124 124),Z1312,Z1312⟩,⟨Z2190,Z6213,Z2190,Z2190⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6895,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4530 u103 103) u114 114),Z7706,(R u79 Z745 79)⟩,⟨(R Z1444 u124 124),(R Z5667 u42 42),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6377,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3390,Z7057,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7220,Z88⟩,⟨(R u53 Z1027 53),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5926,Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z6568 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3873,(R (R Z7433 u64 64) u80 80),(R Z306 u15 15)⟩,⟨Z1174,(R Z5428 u124 124),Z1174,Z1174⟩,⟨Z1995,Z6105,Z1995,Z1995⟩,⟨(R u121 Z2933 121),Z6773,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,Z7582,(R u4 Z551 4)⟩,⟨Z1336,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1336,Z1336⟩,⟨Z2233,Z6261,Z2233,Z2233⟩,⟨(R Z3209 u110 110),(R Z6936 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4586 u42 42),(R Z7740 u64 64),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1485,(R (R Z5709 u42 42) u103 103),Z1485,Z1485⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z6417,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3735,Z7251,(R u4 Z155 4)⟩,⟨Z1087,(R Z5310 u124 124),Z1087,Z1087⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5985,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R Z2805 u114 114),(R Z6625 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R Z7458 u80 80),(R u68 Z366 68)⟩,⟨Z1215,(R Z5468 u42 42),Z1215,Z1215⟩,⟨(R u112 Z2071 112),Z6141,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2950 57),(R Z6802 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R (R (R Z4448 u32 32) u96 96) u114 114),Z7637,Z599⟩,⟨Z1370,(R (R Z5621 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u112 Z2273 112),(R Z6302 u80 80),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,(R Z6978 u110 110),Z3261,Z3261⟩⟩,⟨⟨Z888,(R Z4680 u114 114),(R Z7807 u64 64),Z888⟩,⟨(R u78 Z1543 78),(R (R Z5751 u103 103) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2658,Z6461,Z2658,Z2658⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3587,Z7152,(R u1 Z14 1)⟩,⟨Z954,(R Z5105 u42 42),Z954,Z954⟩,⟨(R u79 Z1598 79),Z5810,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u52 Z2691 52),Z6501,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3794,(R Z7352 u64 64),(R u1 Z176 1)⟩,⟨Z1121,(R (R Z5348 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z1919 u103 103),Z6034,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2883 u64 64),(R Z6706 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4204 u32 32) u96 96),Z7504,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6185,Z2171,Z2171⟩,⟨(R u121 Z3038 121),(R Z6847 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4478,Z7689,(R u78 Z684 78)⟩,⟨Z1398,(R (R Z5648 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2346 u110 110),Z6349,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3359,(R Z7023 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7194 u80 80),(R u65 Z32 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5155 u42 42),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1738 u42 42),(R Z5866 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2740 117),Z6541,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3835,(R Z7417 u80 80),(R Z253 u14 14)⟩,⟨Z1143,(R Z5403 u114 114),Z1143,Z1143⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨(R u57 Z2917 57),Z6741,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4303 u124 124),(R Z7551 u64 64),(R Z515 u15 15)⟩,⟨Z1316,(R (R Z5589 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2196,(R Z6233 u80 80),Z2196,Z2196⟩,⟨Z3158,Z6903,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4542 u103 103) u124 124),Z7715,(R u79 Z749 79)⟩,⟨Z1450,(R Z5681 u114 114),Z1450,Z1450⟩,⟨(R u112 Z2433 112),(R Z6385 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R Z7070 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,Z7232,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1813 u103 103),Z5958,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2758 53),Z6578,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3877,(R Z7437 u80 80),Z334⟩,⟨Z1178,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1178,Z1178⟩,⟨Z2003,Z6113,Z2003,Z2003⟩,⟨(R u121 Z2937 121),(R Z6784 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4410 u124 124),(R Z7593 u110 110),(R u4 Z560 4)⟩,⟨Z1340,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1340,Z1340⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨(R Z3234 u64 64),(R Z6941 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4604,(R Z7755 u110 110),(R u1 Z814 1)⟩,⟨Z1498,(R (R Z5726 u103 103) u114 114),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6425,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,(R Z7094 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R Z7286 u64 64),(R u68 Z160 68)⟩,⟨Z1097,Z5319,Z1097,Z1097⟩,⟨(R u68 Z1848 68),Z5994,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4139 u32 32) u96 96),(R (R Z7464 u80 80) u110 110),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),Z5480,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u121 Z2978 121),Z6818,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4452 u32 32) u96 96),(R Z7648 u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨Z1375,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1375,Z1375⟩,⟨(R Z2292 u124 124),(R Z6310 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u112 Z3304 112),Z6985,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z895,(R Z4686 u114 114),(R (R Z7829 u64 64) u110 110),Z895⟩,⟨(R Z1548 u96 96),(R (R Z5762 u42 42) u114 114),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2662 u116 116),Z6469,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3530,(R Z7117 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7159 u110 110),(R u65 Z20 65)⟩,⟨Z964,(R (R (R Z5117 u32 32) u42 42) u96 96),Z964,Z964⟩,⟨(R u1 Z1663 1),(R Z5823 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z6509,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3800,(R Z7398 u80 80),(R u65 Z206 65)⟩,⟨Z1125,(R Z5352 u103 103),Z1125,Z1125⟩,⟨Z1931,(R Z6042 u80 80),Z1931,Z1931⟩,⟨Z2899,Z6719,Z2899,Z2899⟩⟩,⟨⟨(R Z464 u42 42),Z4238,Z7516,(R Z464 u42 42)⟩,⟨Z1288,(R (R Z5539 u103 103) u124 124),Z1288,Z1288⟩,⟨Z2182,Z6193,Z2182,Z2182⟩,⟨(R Z3050 u124 124),(R Z6862 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4498,(R Z7693 u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1418,(R (R Z5652 u32 32) u96 96),Z1418,Z1418⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6357,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3376,Z7039,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R (R Z7198 u80 80) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5190 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1761 u114 114),Z5890,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3841,(R Z7424 u80 80),(R u78 Z263 78)⟩,⟨Z1158,Z5408,Z1158,Z1158⟩,⟨(R Z1971 u110 110),Z6082,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2922 57),(R Z6747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4326 u103 103),(R (R Z7563 u64 64) u110 110),(R u79 Z526 79)⟩,⟨Z1325,(R (R Z5594 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2210,Z6241,Z2210,Z2210⟩,⟨(R Z3181 u64 64),Z6910,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4558 u42 42),(R Z7722 u64 64),(R (R u79 Z753 79) u80 80)⟩,⟨Z1470,(R Z5693 u114 114),Z1470,Z1470⟩,⟨(R u79 Z2443 79),(R Z6398 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3424,(R Z7075 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,Z7240,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R Z7441 u80 80),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z5438 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2040,Z6121,Z2040,Z2040⟩,⟨(R u121 Z2941 121),(R Z6788 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4430 u32 32) u42 42) u96 96),(R Z7604 u64 64),(R u4 Z566 4)⟩,⟨Z1349,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1349,Z1349⟩,⟨Z2242,(R Z6278 u110 110),Z2242,Z2242⟩,⟨Z3243,Z6953,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z849 65),(R Z4626 u114 114),(R Z7767 u64 64),(R u65 Z849 65)⟩,⟨Z1507,(R Z5730 u103 103),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6434 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3750,(R Z7299 u80 80),(R u68 Z164 68)⟩,⟨Z1101,(R Z5329 u103 103),Z1101,Z1101⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6650 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u42 42),(R (R Z7473 u64 64) u80 80),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),Z5504,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2112 121),Z6157,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2999,(R Z6825 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R (R Z4457 u32 32) u96 96) u124 124),Z7661,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1379,(R (R Z5630 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2299,(R Z6321 u80 80),Z2299,Z2299⟩,⟨Z3321,(R Z6991 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z914 u114 114),Z4696,(R (R Z7850 u64 64) u110 110),(R Z914 u114 114)⟩,⟨Z1568,(R (R Z5777 u42 42) u114 114),Z1568,Z1568⟩,⟨(R u52 Z2668 52),(R Z6477 u110 110),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3547,Z7123,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R Z7133 u110 110),(R u1 Z7 1)⟩,⟨Z935,(R (R Z5075 u32 32) u96 96),Z935,Z935⟩,⟨(R u79 Z1591 79),(R (R Z5786 u42 42) u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u52 Z2678 52),(R Z6491 u64 64),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z169 68),Z3775,(R Z7342 u64 64),(R u68 Z169 68)⟩,⟨Z1110,(R (R Z5340 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z6017,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),(R Z6674 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4179 u124 124),(R (R Z7482 u64 64) u80 80),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z6831,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4462 u32 32) u96 96),(R Z7674 u110 110),(R u78 Z635 78)⟩,⟨Z1388,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1388,Z1388⟩,⟨Z2316,(R Z6330 u80 80),Z2316,Z2316⟩,⟨Z3337,(R Z7008 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7177,(R u65 Z25 65)⟩,⟨Z970,(R (R Z5123 u32 32) u96 96),Z970,Z970⟩,⟨(R u65 Z1700 65),Z5837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),(R Z6518 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R Z7405 u80 80),(R u65 Z214 65)⟩,⟨Z1130,(R Z5365 u103 103),Z1130,Z1130⟩,⟨Z1942,Z6053,Z1942,Z1942⟩,⟨(R Z2907 u116 116),(R Z6730 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u78 Z478 78),Z4266,Z7533,(R u78 Z478 78)⟩,⟨Z1308,(R Z5563 u124 124),Z1308,Z1308⟩,⟨(R Z2187 u110 110),Z6205,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6887,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4518 u103 103),(R Z7701 u110 110),(R u79 Z742 79)⟩,⟨(R Z1441 u96 96),(R (R Z5660 u103 103) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2418,Z6369,Z2418,Z2418⟩,⟨Z3385,Z7048,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,Z7209,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5226,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z5914,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z6558,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3861,(R Z7429 u80 80),Z281⟩,⟨Z1167,(R (R Z5418 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1982,(R Z6100 u64 64),Z1982,Z1982⟩,⟨(R u121 Z2930 121),Z6758,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,(R (R Z4371 u32 32) u96 96),Z7578,Z543⟩,⟨Z1331,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1331,Z1331⟩,⟨Z2224,Z6250,Z2224,Z2224⟩,⟨Z3206,(R Z6932 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4574 u42 42),(R (R Z7729 u64 64) u110 110),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1476,Z5698,Z1476,Z1476⟩,⟨(R u112 Z2497 112),Z6409,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3441,(R (R Z7081 u64 64) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,Z7245,(R u4 Z152 4)⟩,⟨Z1070,(R Z5282 u124 124),Z1070,Z1070⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5978,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2787 117),(R Z6614 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R Z7453 u80 80),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),(R Z5443 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2056 u48 48),Z6130,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4439 u32 32) u96 96),(R (R Z7629 u64 64) u110 110),(R u68 Z587 68)⟩,⟨Z1367,(R (R Z5617 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6297 u80 80),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3258,Z6971,Z3258,Z3258⟩⟩,⟨⟨Z882,(R Z4676 u114 114),Z7800,Z882⟩,⟨Z1533,(R Z5745 u103 103),Z1533,Z1533⟩,⟨Z2613,Z6453,Z2613,Z2613⟩,⟨Z3498,Z7109,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R Z7144 u64 64),(R u1 Z11 1)⟩,⟨Z942,(R (R Z5089 u32 32) u96 96),Z942,Z942⟩,⟨(R u79 Z1595 79),(R (R Z5804 u114 114) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u52 Z2684 52),Z6496,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3787,Z7348,(R u68 Z173 68)⟩,⟨Z1117,(R (R Z5344 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u117 Z1907 117),Z6029,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,(R Z6690 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4201 u32 32) u96 96),(R Z7500 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z6178,Z2131,Z2131⟩,⟨(R u57 Z3015 57),Z6836,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4467 u32 32) u96 96),(R (R Z7684 u64 64) u110 110),(R u79 Z640 79)⟩,⟨Z1392,(R (R Z5645 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2342 u110 110),(R Z6338 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3353,(R Z7015 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7191 u80 80),(R u65 Z29 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5138 u42 42) u103 103),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1734 u42 42),(R Z5858 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),Z6533,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3829,(R Z7412 u80 80),Z228⟩,⟨Z1135,(R (R Z5379 u42 42) u124 124),Z1135,Z1135⟩,⟨Z1951,Z6061,Z1951,Z1951⟩,⟨(R Z2911 u116 116),Z6736,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z490,(R Z4290 u114 114),(R Z7542 u110 110),Z490⟩,⟨Z1313,(R Z5585 u124 124),Z1313,Z1313⟩,⟨Z2193,Z6214,Z2193,Z2193⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6897 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4534 u103 103),(R Z7711 u64 64),(R u79 Z746 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5669 u42 42) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2428 112),Z6378,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,Z7062,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,Z7221,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1791,Z5934,Z1791,Z1791⟩,⟨(R u53 Z2755 53),Z6570,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3874,(R Z7434 u80 80),(R u79 Z315 79)⟩,⟨Z1175,Z5430,Z1175,Z1175⟩,⟨Z1998,Z6106,Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R Z6779 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4390,(R Z7584 u110 110),(R u4 Z554 4)⟩,⟨Z1337,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1337,Z1337⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨Z3211,(R Z6938 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4590,Z7742,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1495,(R (R Z5719 u103 103) u114 114),Z1495,Z1495⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),Z6418,(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R Z7256 u64 64),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z5314 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1836 4),Z5986,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z6626 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z4134,(R (R Z7460 u64 64) u80 80),(R u68 Z367 68)⟩,⟨Z1218,(R Z5475 u114 114),Z1218,Z1218⟩,⟨(R u112 Z2073 112),Z6142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2951 57),Z6803,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R (R Z4449 u32 32) u96 96),(R Z7639 u110 110),Z618⟩,⟨Z1372,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1372,Z1372⟩,⟨(R u112 Z2275 112),(R Z6305 u80 80),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3263,(R Z6981 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z889,(R (R Z4682 u114 114) u124 124),(R (R Z7814 u64 64) u110 110),Z889⟩,⟨Z1544,(R (R Z5755 u42 42) u114 114),Z1544,Z1544⟩,⟨Z2659,Z6462,Z2659,Z2659⟩,⟨Z3505,Z7113,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7153,(R u1 Z15 1)⟩,⟨Z956,Z5111,Z956,Z956⟩,⟨(R u79 Z1599 79),(R Z5811 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3795,(R Z7361 u64 64),(R u1 Z180 1)⟩,⟨Z1122,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1122,Z1122⟩,⟨Z1924,Z6037,Z1924,Z1924⟩,⟨Z2893,Z6713,Z2893,Z2893⟩⟩,⟨⟨Z440,(R Z4214 u42 42),Z7505,Z440⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2176,Z6186,Z2176,Z2176⟩,⟨(R u121 Z3039 121),Z6850,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4490 u114 114),Z7690,(R u78 Z686 78)⟩,⟨Z1403,(R (R Z5649 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2347,Z6350,Z2347,Z2347⟩,⟨Z3372,(R Z7030 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7195 u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z5167,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,(R Z5869 u124 124),Z1743,Z1743⟩,⟨(R u117 Z2741 117),Z6542,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R (R Z7419 u80 80) u110 110),(R Z254 u14 14)⟩,⟨Z1146,(R Z5404 u114 114),Z1146,Z1146⟩,⟨Z1963,Z6077,Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z6742,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,Z4306,(R Z7553 u110 110),Z517⟩,⟨Z1317,(R (R Z5590 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2198,(R Z6234 u80 80),Z2198,Z2198⟩,⟨Z3178,Z6904,Z3178,Z3178⟩⟩,⟨⟨(R u79 Z750 79),(R Z4548 u103 103),(R Z7717 u64 64),(R u79 Z750 79)⟩,⟨Z1455,Z5682,Z1455,Z1455⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z6386 u110 110),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3418,(R Z7071 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R Z7237 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1814 u103 103),Z5961,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2759 53),Z6581,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R Z7438 u80 80),(R u4 Z335 4)⟩,⟨Z1179,(R (R Z5434 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z6785 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R Z7596 u64 64),(R u4 Z561 4)⟩,⟨Z1341,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1341,Z1341⟩,⟨Z2239,Z6273,Z2239,Z2239⟩,⟨(R Z3235 u64 64),(R (R Z6945 u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R Z7758 u64 64),(R u65 Z840 65)⟩,⟨Z1499,(R Z5727 u103 103),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6426,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3473,Z7095,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3742,(R (R Z7289 u64 64) u110 110),(R u68 Z161 68)⟩,⟨Z1098,Z5326,Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5997,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z6638 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4140 u32 32) u96 96),(R (R Z7467 u64 64) u80 80),(R Z384 u80 80)⟩,⟨(R Z1230 u96 96),(R Z5494 u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2095 57),Z6149,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),Z6821,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4454 u32 32) u96 96),(R Z7651 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1376,(R (R Z5627 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2295,(R Z6314 u80 80),Z2295,Z2295⟩,⟨(R (R Z3312 u96 96) u124 124),Z6986,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z901,(R Z4690 u114 114),(R Z7831 u64 64),Z901⟩,⟨Z1553,(R (R Z5774 u42 42) u114 114),Z1553,Z1553⟩,⟨(R Z2663 u116 116),Z6470,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3531,Z7119,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7160,(R u65 Z21 65)⟩,⟨Z966,(R (R Z5118 u32 32) u96 96),Z966,Z966⟩,⟨(R u65 Z1689 65),(R (R Z5825 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R Z7399 u80 80),(R u65 Z207 65)⟩,⟨Z1126,(R Z5353 u42 42),Z1126,Z1126⟩,⟨Z1935,Z6045,Z1935,Z1935⟩,⟨Z2900,Z6720,Z2900,Z2900⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4258,(R Z7518 u110 110),(R (R Z465 u14 14) u42 42)⟩,⟨Z1299,(R Z5540 u103 103),Z1299,Z1299⟩,⟨(R Z2183 u110 110),Z6194,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u52 Z3067 52),(R Z6873 u64 64),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4502 u124 124),Z7694,(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1419 u32 32),(R Z5655 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R Z7199 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u114 114),(R Z5894 u80 80),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3854,(R Z7425 u80 80),(R u78 Z268 78)⟩,⟨Z1160,(R Z5409 u124 124),Z1160,Z1160⟩,⟨(R Z1972 u110 110),(R Z6085 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2926 57),(R Z6749 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z529,(R Z4346 u114 114),(R Z7565 u64 64),Z529⟩,⟨Z1326,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1326,Z1326⟩,⟨Z2215,Z6242,Z2215,Z2215⟩,⟨(R Z3182 u64 64),Z6911,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4566 u42 42) u114 114),(R Z7723 u110 110),(R (R u79 Z754 79) u80 80)⟩,⟨Z1472,(R Z5694 u114 114),Z1472,Z1472⟩,⟨(R u79 Z2446 79),Z6401,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3425,(R Z7076 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,Z7241,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),(R Z5260 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,(R Z5969 u80 80),Z1818,Z1818⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R (R Z7443 u64 64) u80 80),(R u4 Z345 4)⟩,⟨Z1186,(R (R Z5439 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2042,Z6122,Z2042,Z2042⟩,⟨(R u121 Z2942 121),(R (R Z6789 u80 80) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4432 u32 32) u42 42) u96 96),(R Z7611 u64 64),(R u68 Z574 68)⟩,⟨Z1358,(R (R (R Z5613 u32 32) u42 42) u96 96),Z1358,Z1358⟩,⟨Z2250,(R Z6289 u64 64),Z2250,Z2250⟩,⟨Z3244,(R Z6958 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z851 65),Z4634,(R Z7781 u64 64),(R u65 Z851 65)⟩,⟨Z1509,(R (R Z5738 u103 103) u114 114),Z1509,Z1509⟩,⟨(R u52 Z2575 52),Z6438,(R u52 Z2575 52),(R u52 Z2575 52)⟩,⟨Z3491,(R Z7103 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3753,(R Z7301 u80 80),(R u68 Z165 68)⟩,⟨Z1102,(R Z5330 u42 42),Z1102,Z1102⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z6654,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4166 u114 114),(R Z7474 u80 80),(R u1 Z396 1)⟩,⟨(R Z1234 u96 96),(R Z5506 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2115 121),Z6158,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3000 57),Z6826,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z7663 u110 110),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1381,(R (R Z5631 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2302,(R Z6322 u80 80),Z2302,Z2302⟩,⟨Z3323,(R Z6997 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R Z915 u114 114),(R Z4698 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1571,(R Z5779 u42 42),Z1571,Z1571⟩,⟨(R u52 Z2671 52),(R Z6478 u110 110),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3548,(R Z7124 u110 110),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7136 u64 64),(R u1 Z8 1)⟩,⟨Z938,Z5076,Z938,Z938⟩,⟨Z1592,Z5792,Z1592,Z1592⟩,⟨(R u52 Z2679 52),(R Z6492 u64 64),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z170 68),Z3778,Z7343,(R u68 Z170 68)⟩,⟨Z1113,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1113,Z1113⟩,⟨(R u53 Z1885 53),Z6018,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z6677,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4182,(R (R (R Z7485 u64 64) u80 80) u110 110),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R Z6173 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z6832,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4463 u32 32) u96 96),Z7675,(R u79 Z637 79)⟩,⟨Z1389,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1389,Z1389⟩,⟨Z2319,(R (R Z6333 u80 80) u110 110),Z2319,Z2319⟩,⟨Z3341,Z7009,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7188 u80 80),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R Z5853 u114 114),Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6521,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R Z7408 u80 80),(R u65 Z218 65)⟩,⟨Z1131,(R Z5368 u103 103),Z1131,Z1131⟩,⟨Z1944,Z6054,Z1944,Z1944⟩,⟨(R Z2908 u116 116),Z6731,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4270 u103 103),(R Z7535 u110 110),(R u78 Z479 78)⟩,⟨Z1310,Z5564,Z1310,Z1310⟩,⟨(R Z2188 u110 110),Z6206,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6889,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4520 u103 103),Z7702,(R u79 Z743 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5662 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6370,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3386,(R Z7052 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7211 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1018 u116 116),(R (R Z5235 u32 32) u96 96),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1787,Z5922,Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z6565 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3866,(R (R Z7430 u80 80) u110 110),(R Z302 u15 15)⟩,⟨Z1169,(R Z5420 u103 103),Z1169,Z1169⟩,⟨Z1984,Z6101,Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R Z6764 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R Z4378 u103 103),Z7579,Z546⟩,⟨Z1334,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1334,Z1334⟩,⟨Z2225,Z6253,Z2225,Z2225⟩,⟨(R Z3207 u110 110),(R Z6934 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4579 u42 42) u124 124),(R Z7731 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1481,(R Z5699 u124 124),Z1481,Z1481⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6410,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3443,Z7082,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R Z7247 u64 64),(R u4 Z153 4)⟩,⟨Z1076,(R Z5289 u124 124),Z1076,Z1076⟩,⟨(R u4 Z1831 4),Z5981,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2788 117),Z6617,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3907,(R Z7454 u80 80),(R u4 Z353 4)⟩,⟨Z1209,(R Z5451 u124 124),Z1209,Z1209⟩,⟨(R u112 Z2067 112),Z6137,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4446 u32 32) u96 96) u114 114),Z7633,(R u68 Z592 68)⟩,⟨Z1368,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1368,Z1368⟩,⟨(R u112 Z2269 112),(R Z6298 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3259,Z6974,Z3259,Z3259⟩⟩,⟨⟨Z885,(R Z4678 u114 114),(R Z7802 u64 64),Z885⟩,⟨(R u78 Z1534 78),(R Z5749 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u52 Z2623 52),Z6454,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3500,Z7110,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7146,(R u1 Z12 1)⟩,⟨Z948,(R (R Z5102 u32 32) u96 96),Z948,Z948⟩,⟨(R u79 Z1596 79),Z5807,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u52 Z2689 52),Z6497,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R Z7349 u110 110),(R u68 Z174 68)⟩,⟨Z1118,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6030,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2872 52),(R (R Z6698 u64 64) u110 110),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4202 u32 32) u96 96),Z7501,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6181,Z2164,Z2164⟩,⟨(R u121 Z3036 121),(R Z6838 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4468 u32 32) u96 96),(R Z7686 u64 64),(R u79 Z641 79)⟩,⟨Z1393,(R (R Z5646 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2344 u110 110),(R (R Z6345 u64 64) u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3355,(R Z7018 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7192 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z5142 u103 103) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R (R Z5860 u114 114) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2738 117),Z6537,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z7415 u80 80),(R Z249 u14 14)⟩,⟨Z1136,(R Z5387 u124 124),Z1136,Z1136⟩,⟨Z1954,Z6069,Z1954,Z1954⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4291 u114 114),Z7543,Z493⟩,⟨Z1314,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1314,Z1314⟩,⟨Z2194,(R Z6218 u110 110),Z2194,Z2194⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4536 u103 103),Z7712,(R u79 Z747 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5675,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2430 112),Z6381,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3413,(R Z7068 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,Z7227,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u53 Z2756 53),Z6574,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3875,(R Z7435 u80 80),(R u79 Z321 79)⟩,⟨Z1176,(R (R Z5431 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2000,(R Z6109 u80 80),Z2000,Z2000⟩,⟨(R u121 Z2935 121),(R Z6781 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4398 u114 114),(R Z7587 u64 64),(R u4 Z555 4)⟩,⟨Z1338,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1338,Z1338⟩,⟨Z2236,Z6265,Z2236,Z2236⟩,⟨(R Z3232 u64 64),(R Z6939 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4598 u114 114),(R Z7747 u64 64),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1496,(R Z5721 u103 103),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6421,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,(R Z7091 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,Z7259,(R u4 Z157 4)⟩,⟨Z1090,Z5315,Z1090,Z1090⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5989,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2808 53),Z6630,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R Z7461 u80 80),(R u68 Z372 68)⟩,⟨Z1221,Z5476,Z1221,Z1221⟩,⟨(R u112 Z2076 112),Z6145,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2953 57),(R Z6805 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R (R Z4450 u32 32) u96 96),(R Z7642 u64 64),Z619⟩,⟨Z1373,(R (R Z5623 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u112 Z2279 112),(R Z6306 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 Z3293 112),Z6982,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z890,(R (R Z4683 u114 114) u124 124),(R Z7816 u64 64),Z890⟩,⟨(R u78 Z1545 78),(R Z5756 u42 42),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2660 u116 116),Z6465,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3506,(R Z7114 u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7157 u64 64),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5115 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1601 u96 96),Z5813,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2722 53),Z6505,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3797,Z7371,(R u1 Z186 1)⟩,⟨Z1123,(R (R Z5350 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1926,Z6038,Z1926,Z1926⟩,⟨Z2894,Z6714,Z2894,Z2894⟩⟩,⟨⟨(R Z461 u14 14),(R Z4230 u114 114),Z7506,(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5533 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6189,Z2177,Z2177⟩,⟨(R u121 Z3040 121),(R Z6855 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4492 u114 114),Z7691,(R u78 Z695 78)⟩,⟨Z1404,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1404,Z1404⟩,⟨Z2356,Z6353,Z2356,Z2356⟩,⟨Z3373,(R (R Z7033 u64 64) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7196 u80 80),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z5179 u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1749,Z5874,Z1749,Z1749⟩,⟨(R u117 Z2742 117),Z6545,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3839,(R (R Z7422 u64 64) u80 80),(R u78 Z256 78)⟩,⟨Z1151,(R (R Z5405 u114 114) u124 124),Z1151,Z1151⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨(R u57 Z2920 57),Z6743,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4314,(R Z7556 u64 64),(R Z518 u15 15)⟩,⟨Z1320,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1320,Z1320⟩,⟨Z2202,Z6237,Z2202,Z2202⟩,⟨(R Z3179 u64 64),Z6905,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4550 u103 103),(R Z7719 u110 110),(R u79 Z751 79)⟩,⟨Z1461,Z5683,Z1461,Z1461⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6390,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3420,(R Z7072 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,Z7238,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨(R u53 Z2760 53),Z6582,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R Z7439 u80 80),(R u4 Z339 4)⟩,⟨Z1180,(R (R Z5435 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2033,Z6117,Z2033,Z2033⟩,⟨(R u121 Z2939 121),(R Z6786 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4422 u32 32) u96 96),Z7599,(R u4 Z563 4)⟩,⟨Z1346,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1346,Z1346⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨Z3237,Z6947,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z843 65),(R Z4610 u124 124),(R Z7762 u64 64),(R u65 Z843 65)⟩,⟨Z1500,(R Z5728 u103 103),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6429,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,Z7096,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3745,(R Z7295 u80 80),(R u68 Z162 68)⟩,⟨Z1099,(R (R Z5327 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),Z6642,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,Z4142,(R Z7468 u80 80),Z387⟩,⟨Z1231,(R Z5495 u114 114),Z1231,Z1231⟩,⟨(R u57 Z2097 57),Z6150,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2982 121),Z6822,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4455 u32 32) u96 96),(R Z7656 u110 110),(R (R Z623 u14 14) u15 15)⟩,⟨Z1377,(R (R Z5628 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2296,(R Z6317 u80 80),Z2296,Z2296⟩,⟨Z3317,(R Z6988 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z911,(R Z4692 u114 114),(R (R Z7839 u64 64) u110 110),Z911⟩,⟨Z1564,(R (R Z5775 u42 42) u114 114),Z1564,Z1564⟩,⟨Z2665,Z6471,Z2665,Z2665⟩,⟨Z3534,Z7121,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R Z7162 u64 64),(R u65 Z22 65)⟩,⟨Z967,(R (R Z5119 u32 32) u96 96),Z967,Z967⟩,⟨(R u65 Z1692 65),(R Z5829 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2727 53),Z6513,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R Z7400 u80 80),(R u65 Z208 65)⟩,⟨Z1127,(R Z5357 u114 114),Z1127,Z1127⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2901,Z6724,Z2901,Z2901⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4262 u32 32) u96 96),Z7525,(R (R Z466 u14 14) u42 42)⟩,⟨Z1300,(R (R Z5545 u42 42) u114 114),Z1300,Z1300⟩,⟨(R Z2184 u110 110),Z6198,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u52 Z3072 52),(R (R Z6880 u64 64) u110 110),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4504 u124 124),(R Z7696 u64 64),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1420 u32 32),(R (R Z5657 u103 103) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,Z6361,Z2412,Z2412⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R (R Z7201 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z5199,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u114 114),Z5898,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2747 117),(R Z6553 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3858,(R Z7426 u80 80),(R u78 Z269 78)⟩,⟨Z1161,Z5410,Z1161,Z1161⟩,⟨(R Z1974 u110 110),(R Z6086 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2927 57),Z6750,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4362,Z7567,(R u79 Z531 79)⟩,⟨Z1328,(R (R Z5596 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2219,Z6245,Z2219,Z2219⟩,⟨Z3183,(R Z6913 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4567 u42 42) u114 114),Z7724,(R (R u79 Z755 79) u80 80)⟩,⟨Z1473,(R (R Z5695 u114 114) u124 124),Z1473,Z1473⟩,⟨(R u112 Z2485 112),Z6402,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3427,(R Z7077 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,Z7242,(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z5263 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),(R Z5970 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2781 117),Z6609,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R Z7447 u80 80),(R u4 Z346 4)⟩,⟨Z1198,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1198,Z1198⟩,⟨Z2046,Z6125,Z2046,Z2046⟩,⟨(R u121 Z2943 121),(R Z6790 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4433 u32 32) u96 96),Z7612,(R u68 Z580 68)⟩,⟨Z1363,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2252,(R Z6290 u64 64),Z2252,Z2252⟩,⟨Z3245,Z6965,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z854 65),(R Z4638 u124 124),(R Z7786 u64 64),(R u65 Z854 65)⟩,⟨Z1518,(R (R Z5739 u103 103) u114 114),Z1518,Z1518⟩,⟨(R u52 Z2576 52),(R Z6446 u64 64),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3493,(R Z7106 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3754,(R (R Z7306 u64 64) u80 80),(R u68 Z166 68)⟩,⟨Z1104,Z5331,Z1104,Z1104⟩,⟨(R Z1865 u116 116),Z6009,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2822 53),(R Z6658 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4174,(R (R Z7475 u80 80) u110 110),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5509 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z6165 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3001 57),(R Z6828 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7666 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1384,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1384,Z1384⟩,⟨Z2304,(R Z6325 u80 80),Z2304,Z2304⟩,⟨Z3325,(R Z7000 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z916 u114 114),Z4714,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5780 u42 42) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u52 Z2672 52),Z6482,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3550,Z7125,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37720 ok37720)
