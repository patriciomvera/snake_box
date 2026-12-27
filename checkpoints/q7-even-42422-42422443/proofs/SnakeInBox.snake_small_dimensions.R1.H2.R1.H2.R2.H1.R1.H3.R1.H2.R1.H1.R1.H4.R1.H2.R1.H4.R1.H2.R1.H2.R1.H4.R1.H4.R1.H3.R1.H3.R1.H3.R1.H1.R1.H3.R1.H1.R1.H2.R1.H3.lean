import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s25734 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 954875280114745420) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 139651802185806) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 7010438369321756573716) (lf 13758980291) (lf 13758980291)) (lf 132507124957360)) (node (node (lf 11476770955) (lf 981897974504865820) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 9298239990318203011150) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564384919) (lf 7969714098252183502870) (lf 14564384919) (lf 14564384919)) (lf 3383707)) (node (node (lf 810731505810817156) (lf 1117019159478976542) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282290327) (lf 7231799293808627335180) (lf 12282290327) (lf 12282290327)) (node (lf 17114521807) (lf 7010555469509138186272) (lf 17114521807) (lf 17114521807)) (lf 3473723)) (node (node (lf 1946329101) (lf 112162400469046) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866551) (lf 7231790287708884205582) (lf 140200551866551) (lf 140200551866551)) (node (lf 9150666052579047833768) (lf 7969849227131725791292) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3416479))) (node (node (node (lf 1335435) (lf 1144037459715145824) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 123159932829786) (lf 12416589993) (lf 12416589993)) (node (lf 129756131049668) (lf 7010483405318030360596) (lf 129756131049668) (lf 129756131049668)) (lf 2039991)) (node (node (lf 918828891447050372) (lf 1080989262411497500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 9298194960918998990938) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441764505) (lf 8560136009401529499670) (lf 119311441764505) (lf 119311441764505)) (lf 3195157)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (node (lf 1116994424628641944) (lf 7010483400919983849484) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510223393) (lf 7969849211738563002400) (lf 6510223393) (lf 6510223393)) (lf 3440975)) (node (node (lf 1318945) (lf 9298122883533751631926) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 6125012664882062114830) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584194661) (lf 136348502523932))) (node (node (node (lf 319495) (lf 126450682544156) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 131956831289446) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 7231952420594004721684) (lf 62127843434573) (lf 62127843434573)) (lf 136904835801273)) (node (node (lf 1140973581) (lf 12482723870) (lf 1140973581) (lf 1140973581)) (node (lf 1080961228892078224) (lf 846773495223779376) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12765696388194831515674) (lf 7305631313796454940698) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277089)) (node (node (lf 12416393365) (lf 8855274920576303972398) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 7969786150348663422988) (lf 1548349) (lf 1548349)) (node (lf 127558718357668) (lf 8560081975002093977638) (lf 127558718357668) (lf 127558718357668)) (lf 3342681)) (node (node (lf 11208532131) (lf 7600977394952135344186) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 7969714093854136991758) (lf 47834057990211) (lf 47834057990211)) (lf 9298240007367613317292) (lf 1008905281503756340))) (node (node (node (lf 1187973) (lf 14362001436) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 9150566957436944203852) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497259716) (lf 6493947550754970746902) (lf 14497259716) (lf 14497259716)) (lf 2089199)) (node (node (lf 792721505079378060) (lf 1117004865827602462) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103366241058964) (lf 6124985642184786214924) (lf 103366241058964) (lf 103366241058964)) (node (lf 8389402701) (lf 855768596964950042) (lf 8389402701) (lf 8389402701)) (lf 3522863)) (node (node (lf 119859250946186) (lf 113261777895476) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150198964) (lf 7305793435686459179020) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642343) (lf 882802289357127728) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 8412526040113757855876) (lf 117661435084876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 828740402130911246) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 14630838362)))) (node (node (node (node (lf 286731) (lf 1035940073541779532) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 131955623329876) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 6493947549655459119124) (lf 14698537163) (lf 14698537163)) (lf 811091)) (node (node (lf 13624270987) (lf 981901273039798300) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 9298140914424935563348) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777753) (lf 6789194535126662774806) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 1237015) (lf 1144046255204073502) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 6125012663782550487052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139653010866382) (lf 7010591498306157215776) (lf 139653010866382) (lf 139653010866382)) (lf 3547567)) (node (node (lf 18144022454287) (lf 123157516910646) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044470) (lf 5903633721598635327502) (lf 139650796044470) (lf 139650796044470)) (node (lf 811083) (lf 972880879511273532) (lf 811083) (lf 811083)) (lf 3473791))) (node (node (node (lf 1597603) (lf 1144046255204073477) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 139652607492186) (lf 3154485291) (lf 3154485291)) (node (lf 129756131000460) (lf 8560009907512451268628) (lf 129756131000460) (lf 129756131000460)) (lf 1892567)) (node (node (lf 43433863667727) (lf 1117024657037197340) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526761) (lf 9298240000213807661152) (lf 97318524526761) (lf 97318524526761)) (node (lf 136903762026697) (lf 7969849206241004863510) (lf 136903762026697) (lf 136903762026697)) (lf 3162391)) (node (node (lf 5972893719) (lf 8855355984270085161004) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 7969714092754625363980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 972865486348484640) (lf 843875) (lf 843875)) (lf 3211601)) (node (node (lf 10625473221738958618640) (lf 9298167919530025418806) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747289283) (lf 7010456380421731205134) (lf 117111747289283) (lf 117111747289283)) (lf 8389500973) (lf 138547525812254))) (node (node (node (lf 1368199) (lf 783720896249823260) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 136355548954736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 7231970434992514236436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007707)) (node (node (lf 2214731789) (lf 13825064990) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 6124958620587021942796) (lf 1482805) (lf 1482805)) (node (lf 6510305357) (lf 7010510430214329516058) (lf 6510305357) (lf 6510305357)) (lf 3162407)) (node (node (lf 14564139161) (lf 119858445107246) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 7231952416195958210572) (lf 33539064438813) (lf 33539064438813)) (node (lf 13208364209916567371846) (lf 7010609516003201613862) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3473755)) (node (node (lf 1351717) (lf 9371864826031473524794) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 7010501416418004992014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211023) (lf 918834388602028086))) (node (node (node (lf 1253521) (lf 15435874332) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 8486529206778466173004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118761551593620) (lf 7231817313704694988822) (lf 118761551593620) (lf 118761551593620)) (lf 8523849841)) (node (node (lf 1812127763) (lf 1117005965339246622) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 7010429357724455305228) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704884253) (lf 1044919782925271066) (lf 5704884253) (lf 5704884253)) (lf 3473717)) (node (node (lf 33537319477275) (lf 123157382692916) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564735) (lf 7969885229540465754124) (lf 1564735) (lf 1564735)) (node (lf 132506789404901) (lf 7969840217733447778360) (lf 132506789404901) (lf 132506789404901)) (lf 3441003)) (node (node (lf 88858040197222780681601030) (lf 131955086458956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 846754800640425998) (lf 7047094345) (lf 7047094345)) (lf 1974385) (lf 15301910628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117005966346223694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 119861129461846) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 693635711844433940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8389599349)) (node (node (lf 42334217805837) (lf 1080981565829988380) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 9298140915524447191126) (lf 105015105872015) (lf 105015105872015)) (node (lf 103972048137830297584173128) (lf 6936804516513626652694) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3244301)) (node (node (lf 84023517546404981246148614) (lf 98967589650476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 7010456379322219577356) (lf 101717107974297) (lf 101717107974297)) (node (lf 794713) (lf 7010609512704666730528) (lf 794713) (lf 794713)) (lf 3260741)) (node (node (lf 34636831121423) (lf 138550679928886) (lf 34636831121423) (lf 34636831121423)) (node (lf 1597507) (lf 6936651389728249266190) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 1044939574134571070) (lf 1958125) (lf 1958125)) (lf 94566925828124))) (node (node (node (lf 303109) (lf 95660598870044) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 136354475212896) (lf 3959775243) (lf 3959775243)) (node (lf 12322920480632667160590) (lf 6789194534027151147028) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2039929)) (node (node (lf 81605370723245044590043142) (lf 11677319198) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132503030849681) (lf 9298276031209849946212) (lf 132503030849681) (lf 132503030849681)) (node (lf 9150593986187843240136) (lf 1044917583902015510) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3293463)) (node (node (lf 3825475609) (lf 100067235512366) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 7231862344203410636812) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280612) (lf 6936768495413189017636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 10625756950164750401552) (lf 116560715481146) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125908377215173) (lf 8559982882616152113166) (lf 125908377215173) (lf 125908377215173)) (lf 16175177933) (lf 981879285827190828))) (node (node (node (lf 335897) (lf 954862082686615580) (lf 335897) (lf 335897)) (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 7231979442191768993812) (lf 6107603027) (lf 6107603027)) (lf 8389500989)) (node (node (lf 5436088337) (lf 15033171998) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 7010402336126691033100) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389353557) (lf 8560081968405024210970) (lf 8389353557) (lf 8389353557)) (lf 3326247)) (node (node (lf 50031738724379) (lf 136351119769646) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810925) (lf 8560117989505461846028) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 7969822198936891752496) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 99517413499043) (lf 9298086856935755857978) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 6789194530728616263694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735119) (lf 12483338298))) (node (node (node (lf 1646745) (lf 17046683676) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 8043735292514105196622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1540279456911474758) (lf 8559982887014198624278) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 8523751521)) (node (node (lf 1220629) (lf 1080983764853276702) (lf 1220629) (lf 1220629)) (node (lf 11437260579666835947542) (lf 7969660049559096819724) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 15101288663) (lf 7010501426313609642016) (lf 15101288663) (lf 15101288663)) (lf 3473719)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (node (lf 34638576082975) (lf 5534689832924518449166) (lf 34638576082975) (lf 34638576082975)) (node (lf 136905372803301) (lf 7969849224932702535736) (lf 136905372803301) (lf 136905372803301)) (lf 3482023)) (node (node (lf 100617059360931) (lf 116562057658446) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 7969849201842958352398) (lf 15638012103) (lf 15638012103)) (lf 62129454063665) (lf 16107233392)))) (node (node (node (node (lf 1138823) (lf 1035947770123173978) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 131955757547606) (lf 15637749927) (lf 15637749927)) (node (lf 5436448781) (lf 6125039689778361270292) (lf 5436448781) (lf 5436448781)) (lf 7852433461)) (node (node (lf 112711552868493) (lf 1135026961187029020) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 9372026971011221946454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048137830297584074776) (lf 8560117995003019984918) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244303)) (node (node (lf 963853893275631750) (lf 116559775957036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 833265998702641304) (lf 6125039685380314759180) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794657) (lf 8560136014899087638560) (lf 794657) (lf 794657)) (lf 3260743)) (node (node (lf 34636696838159) (lf 8043708257722201391158) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624729795) (lf 675618014800035854) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 1044953867785797712) (lf 1958059) (lf 1958059)) (lf 112159112134684))) (node (node (node (lf 1351813) (lf 112155286552604) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 131956697071716) (lf 11745452195) (lf 11745452195)) (node (lf 13893165199) (lf 7969786154746709934100) (lf 13893165199) (lf 13893165199)) (lf 66527500640313)) (node (node (lf 7600842263877932630150) (lf 837769590141796382) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026328744) (lf 9372081028500401651824) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9150593986187843141784) (lf 6789122479731647971354) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3522847)) (node (node (lf 10805780631) (lf 8043600166933097791534) (lf 10805780631) (lf 10805780631)) (node (lf 104466222637226) (lf 6936768482219049484300) (lf 104466222637226) (lf 104466222637226)) (node (lf 128108474179749) (lf 8560118002699601379364) (lf 128108474179749) (lf 128108474179749)) (lf 3211609)) (node (node (lf 15033704592) (lf 131953878499386) (lf 15033704592) (lf 15033704592)) (node (lf 8412670170696942895236) (lf 7010483402019495477262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 1116988374160179246))) (node (node (node (lf 1187975) (lf 12482723868) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 8043735291414593568844) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973385237) (lf 972858889278717972) (lf 5973385237) (lf 5973385237)) (lf 2072764)) (node (node (lf 11879456911) (lf 16912449566) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 5534689831825006821388) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389353501) (lf 7305757414586021543962) (lf 8389353501) (lf 8389353501)) (lf 3359023)) (node (node (lf 120409073868939) (lf 9372026949020989390894) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100906021045) (lf 8560136003903971360780) (lf 139100906021045) (lf 139100906021045)) (node (lf 1071984270166769830) (lf 7305757426680649449520) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 8855446063959214129210) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 792711605111881742) (lf 4899528773) (lf 4899528773)) (lf 17114734831) (lf 14228168788))) (node (node (node (lf 1812045835) (lf 1080976068271767580) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 8486484171881704013902) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777879) (lf 7010483406417541988374) (lf 1777879) (lf 1777879)) (lf 8121098337)) (node (node (lf 83418980840614172431630340) (lf 1135030259721961502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639143) (lf 6493929530858903093260) (lf 12416639143) (lf 12416639143)) (node (lf 17114603735) (lf 7010510433512864399392) (lf 17114603735) (lf 17114603735)) (lf 3326265)) (node (node (lf 33537319477269) (lf 7600896327959819272246) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 6493920524759159963662) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052579048063176) (lf 8560181064089500958776) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3252619)) (node (node (lf 8486322024707362447494) (lf 126457662455886) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302231115) (lf 5903633724897170210836) (lf 5302231115) (lf 5302231115)) (lf 132507124990184) (lf 16912539772))))) (node (node (node (node (node (lf 90119) (lf 954875280248963148) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 119860995244116) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 675621313334919188) (lf 14698520779) (lf 14698520779)) (lf 132506990739632)) (node (node (lf 13624254603) (lf 1035941170838618140) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9298276019115222040654) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761479) (lf 8560009908611962896406) (lf 1761479) (lf 1761479)) (lf 3178761)) (node (node (lf 954846693886673028) (lf 1135033558256893982) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855785096552431766) (lf 675616915288408076) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123159933796558) (lf 792721500716531744) (lf 123159933796558) (lf 123159933796558)) (lf 3506491)) (node (node (lf 4093878293) (lf 113261912113206) (lf 4093878293) (lf 4093878293)) (node (lf 140200551866543) (lf 7305577264003856629774) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150666052578913616040) (lf 8560145037491505184828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3383707))) (node (node (node (lf 1597579) (lf 1117018060839911524) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 131956025983066) (lf 15637815465) (lf 15637815465)) (node (lf 112713499443340) (lf 7305631310497920057364) (lf 112713499443340) (lf 112713499443340)) (lf 2089191)) (node (node (lf 918828891648401540) (lf 1117018059967332380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 9298276025712291807322) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622493385) (lf 7231979443291280621590) (lf 123709622493385) (lf 123709622493385)) (lf 3277077)) (node (node (lf 1677910037) (lf 136350985551916) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 7231844329804901122060) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272225) (lf 8560145022098342395936) (lf 15101272225) (lf 15101272225)) (lf 3457359)) (node (node (lf 18144022470681) (lf 8486484158687564480566) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926681079912863791333380) (lf 6493947546356924235790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389533805) (lf 1105950))) (node (node (node (lf 581639) (lf 136347495153692) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 828743700665794580) (lf 62128917192783) (lf 62128917192783)) (lf 136904768684216)) (node (node (lf 2214731791) (lf 1080966172666970142) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 5460875833932270125068) (lf 3691421747) (lf 3691421747)) (node (lf 14698504347) (lf 720660608143589402) (lf 14698504347) (lf 14698504347)) (lf 3326241)) (node (node (lf 14563877013) (lf 112161863598126) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 8560081960708442816524) (lf 33539064504365) (lf 33539064504365)) (node (lf 129757741613220) (lf 7010591501604692099110) (lf 129757741613220) (lf 129757741613220)) (lf 3359067)) (node (node (lf 11476967587) (lf 8265060181606887161914) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8560009904213916385294) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 1026919680013271092))) (node (node (node (lf 1253509) (lf 14630469660) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 9298140910026889052236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497259668) (lf 6789095455934860443670) (lf 14497259668) (lf 14497259668)) (lf 2089151)) (node (node (lf 1204243) (lf 1135019264605519902) (lf 1204243) (lf 1204243)) (node (lf 846777897163456660) (lf 6493920523659648335884) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6510190621) (lf 8560145018799807512602) (lf 6510190621) (lf 6510190621)) (lf 3211569)) (node (node (lf 981886983751221386) (lf 116560312827956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 7969876222341210996748) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642341) (lf 7010609525898806263864) (lf 66528037642341) (lf 66528037642341)) (lf 3506535)) (node (node (lf 30239724216359) (lf 119860458373196) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 8560117990604973473806) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 15033171973)))) (node (node (node (node (lf 548875) (lf 1117004866700378188) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 136353669906516) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 6789095454835348815892) (lf 13893197963) (lf 13893197963)) (lf 811059)) (node (node (lf 11476885643) (lf 1008922871206674460) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 8855446078252865290324) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348821) (lf 6936768487716607623190) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 47832447049751) (lf 1135043453861691422) (lf 47832447049751) (lf 47832447049751)) (node (lf 94300641405253634983526424) (lf 6493947545257412608012) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139652608213198) (lf 7305739403486046912544) (lf 139652608213198) (lf 139652608213198)) (lf 3178821)) (node (node (lf 34636831121435) (lf 126456051843126) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796044462) (lf 6124994650483552600078) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 1044938474622943292) (lf 811051) (lf 811051)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1135043454599921784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 125359358771296) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 6493992585651732906004) (lf 1695823) (lf 1695823)) (lf 1892535)) (node (node (lf 81604190059559036492267526) (lf 1135043453861691420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526737) (lf 9372026976508780085344) (lf 97318524526737) (lf 97318524526737)) (node (lf 136903762026649) (lf 8560145016600784257046) (lf 136903762026649) (lf 136903762026649)) (lf 3211543)) (node (node (lf 2214797333) (lf 8265105209906579554348) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 8560009903114404757516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1044923081460154400) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 87046200935750735069642768) (lf 9298276005921082507318) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 7231817309306648477710) (lf 125907840311491) (lf 125907840311491)) (lf 7315497005) (lf 11543814188))) (node (node (node (lf 1630343) (lf 11543085084) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 138554572243056) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 7305757411287486660628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1007675)) (node (node (lf 3288473613) (lf 14227767326) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 6493893502061884063756) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389402715) (lf 6936768489915630878746) (lf 8389402715) (lf 8389402715)) (lf 3227943)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 7305739392490930634764) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208364209916567371814) (lf 855775194034716710) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3490139)) (node (node (lf 55528894341157) (lf 8265069188806141919290) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 7305649321597894688782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735143) (lf 1008906381149601846))) (node (node (node (lf 1384593) (lf 16107044892) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 9150611993433217990732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 7305604289999667413014) (lf 1761367) (lf 1761367)) (lf 8523849825)) (node (node (lf 10134659219) (lf 1135020364117164062) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7231790286609372577804) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389304349) (lf 6493992592248802672672) (lf 8389304349) (lf 8389304349)) (lf 3522869)) (node (node (lf 2214830107) (lf 131953475846196) (lf 2214830107) (lf 2214830107)) (node (lf 34638576148527) (lf 972854491232206860) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835916005) (lf 8560136028093227171896) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 136353133035596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 8560136005003482988558) (lf 7047159881) (lf 7047159881)) (lf 7584210993) (lf 15301927012)))) (node (node (node (node (lf 1138821) (lf 1026937272199315540) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 123159664394326) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 7969687075554907602964) (lf 1679437) (lf 1679437)) (lf 8121131109)) (node (node (lf 81000833945388945089052676) (lf 1008926169741606940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 8412724221582542372950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103971162662587912732344344) (lf 7010591492808599076886) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 84023517546408279848181766) (lf 8264961094718503436332) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614297269) (lf 693631313797922828) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288929) (lf 7305757417884556427296) (lf 6510288929) (lf 6510288929)) (lf 3342661)) (node (node (lf 17044242358287) (lf 139650191573046) (lf 17044242358287) (lf 17044242358287)) (node (lf 4765294659) (lf 7010438366023221690382) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 8560262132181328658494) (lf 1941707) (lf 1941707)) (lf 98964972404764))) (node (node (node (lf 565253) (lf 100059182252060) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 138553498501216) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 6936768486617095995412) (lf 13893198023) (lf 13893198023)) (lf 8121032793)) (node (node (lf 113811198713999) (lf 1080959575597105182) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833321) (lf 9298240003512342544486) (lf 132503030833321) (lf 132503030833321)) (node (lf 8265118743802991411352) (lf 8560262110191096102934) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3326231)) (node (node (lf 5972959257) (lf 7527091332868290822190) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 738667310071709708) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 7231916400593078714404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473751)) (node (node (lf 10805772432) (lf 119859250413626) (lf 10805772432) (lf 10805772432)) (node (lf 125908377247941) (lf 6493974567954688507918) (lf 125908377247941) (lf 125908377247941)) (lf 16175177901) (lf 1008900883457245228))) (node (node (node (lf 598041) (lf 12214255644) (lf 598041) (lf 598041)) (node (lf 103915460059277) (lf 139654889193596) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 7969849205141493235732) (lf 6107619411) (lf 6107619411)) (lf 1024061)) (node (node (lf 5436219409) (lf 15435874334) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 7305550241306580729868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107602973) (lf 6936804518712649908250) (lf 6107602973) (lf 6107602973)) (lf 3375405)) (node (node (lf 32437673615379) (lf 138550143057966) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810909) (lf 7010609501709550452748) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 8560118009296671146032) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 125905692565667) (lf 9298122885732774887482) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 6936768483318561112078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735087) (lf 13691297868))) (node (node (node (lf 1646761) (lf 954875276826345500) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 9298113889528636407886) (lf 1433647) (lf 1433647)) (node (lf 1540279456911474710) (lf 6493974572352735019030) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 8389599345)) (node (node (lf 46732801187861) (lf 1117012562409111582) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 8559955859918876213260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101288655) (lf 7305649331493499338784) (lf 15101288655) (lf 15101288655)) (lf 3227961)) (node (node (lf 1946378253) (lf 9150566944242804670516) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705583) (lf 5682263785514463297550) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789388489) (lf 8560145035292481929272) (lf 132506789388489) (lf 132506789388489)) (lf 3391859)) (node (node (lf 6715398561535624495238) (lf 117661569302606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 8560145012202737745934) (lf 14564270277) (lf 14564270277)) (lf 7583965233) (lf 16644087928)))) (node (node (node (node (lf 1204359) (lf 1080983766396960858) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 136353804124246) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 6493974571253223391252) (lf 5167947789) (lf 5167947789)) (lf 2089209)) (node (node (lf 774698310208405636) (lf 1144034160575987740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 9372081014206750490710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103972048137830297449857048) (lf 7010609507207108591638) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260687)) (node (node (lf 7896026202252887867526) (lf 117659287601196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116994424628740264) (lf 6493974566855176880140) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510288977) (lf 7231979448788838760480) (lf 6510288977) (lf 6510288977)) (lf 3293511)) (node (node (lf 10551816850933027127318) (lf 9298086854736732602422) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 111063963566275) (lf 7969669057857863204878) (lf 111063963566275) (lf 111063963566275)) (lf 1663147) (lf 116557158711324))) (node (node (node (lf 1613957) (lf 113254932398108) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 136354743648356) (lf 12550791339) (lf 12550791339)) (node (lf 16040714383) (lf 8560081965106489327636) (lf 16040714383) (lf 16040714383)) (lf 16712016089)) (node (node (lf 927837190414786694) (lf 12214255646) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855234388183685070992) (lf 9372081032898448162936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9150593986187708924056) (lf 6936696432321592819738) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3178785)) (node (node (lf 12416393367) (lf 8486322024702932336686) (lf 12416393367) (lf 12416393367)) (node (lf 104466222637210) (lf 7010555458514021908492) (lf 104466222637210) (lf 104466222637210)) (node (lf 129757943210180) (lf 1044925280483409956) (lf 129757943210180) (lf 129757943210180)) (lf 3227993)) (node (node (lf 123156108083344) (lf 136351925076026) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172895966150788) (lf 7231844330904412749838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16980484301) (lf 12080685108))) (node (node (node (lf 1253511) (lf 13690830876) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 9298113888429124780108) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 1044916484390387732) (lf 48933972254741) (lf 48933972254741)) (lf 16980476092)) (node (node (lf 10805715085) (lf 17046683678) (lf 10805715085) (lf 10805715085)) (node (lf 103366442524836) (lf 5682263784414951669772) (lf 103366442524836) (lf 103366442524836)) (node (lf 6510256205) (lf 846761397710192666) (lf 6510256205) (lf 6510256205)) (lf 3408175)) (node (node (lf 102264984453258) (lf 9298276001523035996206) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 7231979437793722482700) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 846773492338098224) (lf 1908841) (lf 1908841)) (lf 3539301)) (node (node (lf 8412490009117514285188) (lf 9372026955618059157562) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 8560081961807954444302) (lf 5436416071) (lf 5436416071)) (lf 16175194319) (lf 14228185172))) (node (node (node (lf 1812062219) (lf 1117004865827602460) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 9150566958536455831630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564384919) (lf 7231844335302459260950) (lf 14564384919) (lf 14564384919)) (lf 3293443)) (node (node (lf 83418980840616371656237060) (lf 1035953265466703902) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416639127) (lf 6789077436038792790028) (lf 12416639127) (lf 12416639127)) (node (lf 17114603727) (lf 747685504442744864) (lf 17114603727) (lf 17114603727)) (lf 3359035)) (node (node (lf 2214830101) (lf 7896044233139708969014) (lf 2214830101) (lf 2214830101)) (node (lf 69823216672799) (lf 6789068429939049660430) (lf 69823216672799) (lf 69823216672799)) (node (lf 9150666052579048063144) (lf 1044936275599687736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 131955220676686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 6493929535256949604372) (lf 6107537483) (lf 6107537483)) (lf 1085498367919587504) (lf 17046741118))))) (node (node (node (node (node (lf 548871) (lf 1008918475643289676) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 123159530176596) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 5903651739295679725588) (lf 13758980235) (lf 13758980235)) (lf 958563)) (node (node (lf 10403045515) (lf 1080977167783411740) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 8855401042256591503444) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430036119) (lf 7010510428015306260502) (lf 14430036119) (lf 14430036119)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 1117024657037197342) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 7969669056758351577100) (lf 31339772813353) (lf 31339772813353)) (node (lf 139653010899158) (lf 8560081971703559094304) (lf 139653010899158) (lf 139653010899158)) (lf 3522875)) (node (node (lf 4093878285) (lf 117659958689846) (lf 4093878285) (lf 4093878285)) (node (lf 140200551833775) (lf 7969660050658608447502) (lf 140200551833775) (lf 140200551833775)) (node (lf 909387) (lf 7969876248729490063420) (lf 909387) (lf 909387)) (lf 3408255))) (node (node (node (lf 1335443) (lf 1117019160485757030) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 136354072559706) (lf 15637881001) (lf 15637881001)) (node (lf 1062962225558880396) (lf 720657309608706068) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2089175)) (node (node (lf 1171471) (lf 1080990361923141660) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 8486529217773582450784) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930389) (lf 7305766419586253045782) (lf 136904298930389) (lf 136904298930389)) (lf 3293461)) (node (node (lf 2214797335) (lf 138550008840236) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 7305631306099873546252) (lf 1531963) (lf 1531963)) (node (lf 15101264032) (lf 882793493264105504) (lf 15101264032) (lf 15101264032)) (lf 3490127)) (node (node (lf 18144022470673) (lf 9298140897932261146678) (lf 18144022470673) (lf 18144022470673)) (node (lf 97926681115941660810297348) (lf 6789095451536813932558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584194605) (lf 119855827861534))) (node (node (node (lf 1171591) (lf 138546786844700) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 138553901154406) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 7969822183543728963604) (lf 62128917192781) (lf 62128917192781)) (lf 1024123)) (node (node (lf 3288473615) (lf 1144016568389681182) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 5682236762817187397644) (lf 3959857203) (lf 3959857203)) (node (lf 14698496154) (lf 7969714100451206758426) (lf 14698496154) (lf 14698496154)) (lf 3260709)) (node (node (lf 12416458905) (lf 113261375242286) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 6936804511016068513804) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 828753596270444582) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 11476983971) (lf 8855355991966666555450) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 6493992582353198022670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211047) (lf 1116991672560844852))) (node (node (node (lf 1384581) (lf 15033171996) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 8855446073854818779212) (lf 130304812884109) (lf 130304812884109)) (node (lf 118761551593620) (lf 6936669408524805292054) (lf 118761551593620) (lf 118761551593620)) (lf 17114718399)) (node (node (lf 1543675923) (lf 1144026463994478622) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 6789068428839538032652) (lf 1499191) (lf 1499191)) (node (lf 8389402653) (lf 8560181047596826542106) (lf 8389402653) (lf 8389402653)) (lf 3244337)) (node (node (lf 18143888236565) (lf 117659824472116) (lf 18143888236565) (lf 18143888236565)) (node (lf 1135011022429913260) (lf 8560172032700990390284) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66528037642281) (lf 7305757431078695960632) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 56628540153895) (lf 123158993305676) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028805) (lf 7010609502809062080526) (lf 7047028805) (lf 7047028805)) (lf 17114718383) (lf 15033475168)))) (node (node (node (node (lf 286739) (lf 1117004866834595916) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 138552693194836) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 6936669407425293664276) (lf 14698504387) (lf 14698504387)) (lf 679987)) (node (node (lf 13624369291) (lf 1080980466318344220) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 9298167936022699835476) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526426882133) (lf 7010555464011580047382) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 84022336846697872777953286) (lf 1144052852273938462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511308765289750265880) (lf 6789095450437302304780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843297) (lf 828750297735561248) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 18144022421519) (lf 131953610063926) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796011694) (lf 6493929531958414721038) (lf 139650796011694) (lf 139650796011694)) (node (lf 614443) (lf 8560262131081817030716) (lf 614443) (lf 614443)) (lf 3539327))) (node (node (node (lf 106501) (lf 1144050653854679160) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 126458870415456) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 6936723450620822208532) (lf 44535523106831) (lf 44535523106831)) (lf 1761463)) (node (node (lf 81605370651179753903570950) (lf 1144050653250650140) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030849709) (lf 9372081019704308629600) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930377) (lf 882787995705966614) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 3825410069) (lf 9150566939844758159404) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 6493992581253686394892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731139018789) (lf 8560262115688654241824) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)) (node (node (lf 10625756950164884652056) (lf 9372080996614564446262) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 117111747322053) (lf 7305604285601620901902) (lf 117111747322053) (lf 117111747322053)) (lf 16175177957) (lf 918828890909671468))) (node (node (node (lf 204817) (lf 11677319196) (lf 204817) (lf 204817)) (node (lf 103915728511147) (lf 139654083887216) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461298454544) (lf 7969840197942238478356) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2072701)) (node (node (lf 5435957261) (lf 14362001438) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 6789041407241773760524) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510305309) (lf 7010555466210603302938) (lf 6510305309) (lf 6510305309)) (lf 3260711)) (node (node (lf 32437673631771) (lf 126455514972206) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 828739302619283468) (lf 68723570860061) (lf 68723570860061)) (node (lf 13208364209366475784230) (lf 7969849215037097885734) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3539291)) (node (node (lf 88253503491431971867082756) (lf 8855364999165921312826) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 6936723447322287325198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927759) (lf 1116992772206690358))) (node (node (node (lf 1646737) (lf 16643981340) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 9150621000632472748108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587207) (lf 693636811356061718) (lf 48934106587207) (lf 48934106587207)) (lf 8523817073)) (node (node (lf 10403094675) (lf 1144027563506122782) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 7305577262904345001996) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389238813) (lf 6789140497428692369440) (lf 8389238813) (lf 8389238813)) (lf 3408183)) (node (node (lf 15944730714125) (lf 136351522422836) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 1044912086343876620) (lf 34638576148511) (lf 34638576148511)) (node (lf 136905372803303) (lf 7305766438277950718008) (lf 136905372803303) (lf 136905372803303)) (lf 3539307)) (node (node (lf 88859811120682653817520134) (lf 138552156323916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 7305766415188206534670) (lf 13490512069) (lf 13490512069)) (lf 7584161873) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 1080981567373705302) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 125358687682646) (lf 11879653543) (lf 11879653543)) (node (lf 5436448837) (lf 8559982885914686996500) (lf 5436448837) (lf 5436448837)) (lf 8121131093)) (node (node (lf 81000834017446539126980612) (lf 1080983764853276700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 9298194958719975735382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048137830297584173080) (lf 828744800177422358) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3162383)) (node (node (lf 118209782145171) (lf 102266124582956) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614280873) (lf 7969687071156861091852) (lf 136901614280873) (lf 136901614280873)) (node (lf 794705) (lf 846764696245076000) (lf 794705) (lf 794705)) (lf 3162439)) (node (node (lf 34636696870935) (lf 8043699250522946633782) (lf 34636696870935) (lf 34636696870935)) (node (lf 13356277955) (lf 7231799294908138962958) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 972885277557784644) (lf 1941675) (lf 1941675)) (lf 1089564))) (node (node (node (lf 1155205) (lf 102258473943068) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 139653010145376) (lf 11611234467) (lf 11611234467)) (node (lf 13893197967) (lf 7010555462912068419604) (lf 13893197967) (lf 13893197967)) (lf 8121032761)) (node (node (lf 783705509597364358) (lf 1135002771930857502) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833297) (lf 9298276032309361573990) (lf 132503030833297) (lf 132503030833297)) (node (lf 9150593986187843240088) (lf 6125039693076896153626) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3408159)) (node (node (lf 5973155865) (lf 7600878309163263246382) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 7010510422517748121612) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307766132933) (lf 792723699739787300) (lf 130307766132933) (lf 130307766132933)) (lf 3490135)) (node (node (lf 123156108083344) (lf 123157785346106) (lf 123156108083344) (lf 123156108083344)) (node (lf 7822338331541218279556) (lf 6789122473134578204686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16980484325) (lf 1116987274514333740))) (node (node (node (lf 598057) (lf 927841584031383580) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 8043708269816829296716) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 882786896194338836) (lf 1744981) (lf 1744981)) (lf 2072812)) (node (node (lf 9731956877) (lf 16107044894) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 639588118269378572) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389353549) (lf 8560117997202043240474) (lf 8389353549) (lf 8389353549)) (lf 3440941)) (node (node (lf 50031738740763) (lf 139649654702126) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570745373) (lf 846753701128798220) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 7010609521500759752752) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 125906229436579) (lf 9150566947541339553850) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 7010555459613533536270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 13691314252))) (node (node (node (lf 7379454317793767374980) (lf 981896874993221660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 8486466157483194499150) (lf 34637904994343) (lf 34637904994343)) (node (lf 1540278906820018198) (lf 6789122477532624715798) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8389599329)) (node (node (lf 83417800140907063963435012) (lf 1144034160575987742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308727) (lf 5682272791614206427148) (lf 12819308727) (lf 12819308727)) (node (lf 17114603739) (lf 738678305187987488) (lf 17114603739) (lf 17114603739)) (lf 3277113)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (node (lf 69823216705567) (lf 5903624714399380570126) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803273) (lf 882806687403638840) (lf 136905372803273) (lf 136905372803273)) (lf 3424627)) (node (node (lf 8486285992611741450374) (lf 119860592590926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1044913185855504398) (lf 15638012101) (lf 15638012101)) (lf 132507192074417) (lf 16644104312)))) (node (node (node (node (lf 1597575) (lf 1117012563415990362) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 138552827412566) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 6789122476433113088020) (lf 112713566560397) (lf 112713566560397)) (lf 2040039)) (node (node (lf 918813498284261508) (lf 1135030259721961500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 8855446081551400173658) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509781) (lf 7305757412386998288406) (lf 123709622509781) (lf 123709622509781)) (lf 3326223)) (node (node (lf 963870386017198214) (lf 119858310889516) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1116994424628740248) (lf 6789122472035066576908) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287299617) (lf 7305766425083811184672) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 10551816850933027127310) (lf 9371900852629469298742) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1613893) (lf 8559964868217642598414) (lf 1613893) (lf 1613893)) (lf 130857723052202) (lf 125353251864604))) (node (node (node (lf 122887) (lf 117653515780124) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 138553766936676) (lf 11745452171) (lf 11745452171)) (node (lf 1071970524325265550) (lf 6936804515414115024916) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712016057)) (node (node (lf 927837190347636870) (lf 981884780365135902) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328720) (lf 855766399216762902) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 7010483408616565243930) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 14563877015) (lf 9297978763947629002798) (lf 14563877015) (lf 14563877015)) (node (lf 103366643761306) (lf 7231916387398939181068) (lf 103366643761306) (lf 103366643761306)) (node (lf 129757943210148) (lf 6789194543922755797030) (lf 129757943210148) (lf 129757943210148)) (lf 3277145)) (node (node (lf 123156108083344) (lf 138550948364346) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167501956) (lf 7305631307199385174030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16980484269) (lf 918833288956182580))) (node (node (node (lf 1384583) (lf 13825064988) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 8265123241897275113548) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704818709) (lf 8560262109091584475156) (lf 5704818709) (lf 5704818709)) (lf 2089087)) (node (node (lf 11879456909) (lf 927853678659469342) (lf 11879456909) (lf 11879456909)) (node (lf 103366442524820) (lf 5903624713299868942348) (lf 103366442524820) (lf 103366442524820)) (node (lf 8389402709) (lf 7969840201240773361690) (lf 8389402709) (lf 8389402709)) (lf 3440943)) (node (node (lf 119857170497674) (lf 102266661453876) (lf 119857170497674) (lf 119857170497674)) (node (lf 139100905971885) (lf 855760900383555596) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454243941) (lf 7969840213335401267248) (lf 62129454243941) (lf 62129454243941)) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 113263388508236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 6936804512115580141582) (lf 5973286983) (lf 5973286983)) (lf 16175194287) (lf 14362402902))) (node (node (node (lf 9597722763) (lf 1135019264605519900) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 9298140911126400680014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564384967) (lf 7305631311597431685142) (lf 14564384967) (lf 14564384967)) (lf 3514795)) (node (node (lf 117110136283283) (lf 1117018059967332382) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 6936651388628737638412) (lf 12819292327) (lf 12819292327)) (node (lf 17114554583) (lf 6789194540624220913696) (lf 17114554583) (lf 17114554583)) (lf 3391803)) (node (node (lf 2214830093) (lf 8043618185729653817398) (lf 2214830093) (lf 2214830093)) (node (lf 69823216607263) (lf 6936642382528994508814) (lf 69823216607263) (lf 69823216607263)) (node (lf 8855486620552901755048) (lf 7305766440476973973564) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3187075)) (node (node (lf 1384489) (lf 136353267253326) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 6789077440436839301140) (lf 6107553867) (lf 6107553867)) (lf 1085498367919587504) (lf 17046757502))))) (node (node (node (node (node (lf 155659) (lf 1026932874152804428) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 125358553464916) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 6125012668180596998164) (lf 13893198019) (lf 13893198019)) (lf 958547)) (node (node (lf 11476787339) (lf 1135020364117164060) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 8265123246295321624660) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761431) (lf 747680006884605974) (lf 1761431) (lf 1761431)) (lf 3227913)) (node (node (lf 954862087250813060) (lf 1135039055815114782) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136309) (lf 5903651734897633214476) (lf 66524279136309) (lf 66524279136309)) (node (lf 139653010899150) (lf 6936804522011184791584) (lf 139653010899150) (lf 139653010899150)) (lf 3350935)) (node (node (lf 18144022454295) (lf 119858981978166) (lf 18144022454295) (lf 18144022454295)) (node (lf 1144019321196298414) (lf 5682272792713718054926) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909355) (lf 8560181066288524214332) (lf 909355) (lf 909355)) (lf 3441023))) (node (node (node (lf 1597587) (lf 1135039056553410672) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129756131049612) (lf 7969714097152671875092) (lf 129756131049612) (lf 129756131049612)) (lf 2089143)) (node (node (lf 43432789811215) (lf 1117019159478976540) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124826914660876304) (lf 9150666047623862812768) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622493337) (lf 855766397941694486) (lf 123709622493337) (lf 123709622493337)) (lf 3326229)) (node (node (lf 3825410071) (lf 139649520484396) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 720652911562194956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 8560181050895361425440) (lf 827491) (lf 827491)) (lf 3178833)) (node (node (lf 53328528793629) (lf 8412724203990356328502) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115943860034904068) (lf 6936669404126758780942) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7315693613) (lf 136348502523934))) (node (node (node (lf 1237127) (lf 139646432690204) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 139653412798566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192721) (lf 7010609506107596963860) (lf 62128917192721) (lf 62128917192721)) (lf 1040507)) (node (node (lf 5435957263) (lf 13690830878) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 5903597691702104670220) (lf 3959873587) (lf 3959873587)) (node (lf 6510305365) (lf 8560009910810986151962) (lf 6510305365) (lf 6510305365)) (lf 3309861)) (node (node (lf 14563942553) (lf 117659421818926) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 7010591487311040937996) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 8560118003799113007142) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 93469629776035) (lf 9150503897146556252218) (lf 93469629776035) (lf 93469629776035)) (node (lf 98531217785703672605851654) (lf 6936714440123032567822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523751535) (lf 12214902838))) (node (node (node (lf 1646725) (lf 15301640220) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 9298167931624653324364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295793812) (lf 7010456384819777716246) (lf 14295793812) (lf 14295793812)) (lf 8523849849)) (node (node (lf 1812111379) (lf 1080977167783411742) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 6936642381429482881036) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389304397) (lf 972862187813601306) (lf 8389304397) (lf 8389304397)) (lf 3309873)) (node (node (lf 18143888236557) (lf 119858847760436) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150149804) (lf 891789697402585100) (lf 138551150149804) (lf 138551150149804)) (node (lf 108807751488355205487591464) (lf 846777890384609336) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391851)) (node (node (lf 56628540203047) (lf 125358016593996) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 7305757407988951777294) (lf 5973352521) (lf 5973352521)) (lf 16040714415) (lf 15033491552)))) (node (node (node (node (lf 548899) (lf 1144026464598868044) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 139652204838996) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 7010456383720266088468) (lf 14698504331) (lf 14698504331)) (lf 13651140117477859147826)) (node (node (lf 1155085) (lf 1135023662652096540) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 9372081013107238862932) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769431) (lf 8560081966206000955414) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 95669054717996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 6936669403027247153164) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510288977) (lf 7969822190140798730272) (lf 6510288977) (lf 6510288977)) (lf 3227973)) (node (node (lf 34636831121431) (lf 136351656640566) (lf 34636831121431) (lf 34636831121431)) (node (lf 1144019321196298414) (lf 6789077437138304417806) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 109412288176133264657432618) (lf 7969876249829001691198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 2013495301))) (node (node (node (lf 172037) (lf 94560953024540) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 131956428636256) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551622) (lf 7010510426915794632724) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1144050660230742198)) (node (node (lf 81605370723237347941498886) (lf 1144052852273938460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849705) (lf 9298194966416557129828) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930329) (lf 8560181045397803286550) (lf 136904298930329) (lf 136904298930329)) (lf 3277079)) (node (node (lf 5972893717) (lf 98967723868206) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 6936714439023520940044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 6789194542823244169252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408215)) (node (node (lf 10625756950164884619280) (lf 112162668904506) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840344261) (lf 693632413309550606) (lf 125907840344261) (lf 125907840344261)) (lf 16980517101) (lf 954857687928700972))) (node (node (node (lf 335889) (lf 12080021532) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 138555109113976) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 8560136008302017871892) (lf 5839167571) (lf 5839167571)) (lf 1024117)) (node (node (lf 3288604689) (lf 14630469662) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 6936615359831718608908) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603021) (lf 792718202181648410) (lf 6107603021) (lf 6107603021)) (lf 3309863)) (node (node (lf 50029859676187) (lf 131953073193006) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661785629) (lf 7969822179145682452492) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777095) (lf 6936804530807277813808) (lf 131407277777095) (lf 131407277777095)) (lf 3195229)) (node (node (lf 88255274414891845003001860) (lf 9150512904345811009594) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 7010510423617259749390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927727) (lf 1144014369970962486))) (node (node (node (lf 1384601) (lf 16912449564) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 9298276018015710412876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 7969687076654419230742) (lf 48934106488855) (lf 48934106488855)) (lf 8523817057)) (node (node (lf 10403111059) (lf 1135024762163740702) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579666835947558) (lf 666609716033650700) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12839492374438240485452) (lf 6936714450018637217824) (lf 12839492374438240485452) (lf 12839492374438240485452)) (lf 3424567)) (node (node (lf 33537051025429) (lf 138550545711156) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705591) (lf 8560262104693537964044) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789404841) (lf 855785089639366712) (lf 132506789404841) (lf 132506789404841)) (lf 3285391)) (node (node (lf 88859811120685952419553286) (lf 139651667968076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 855761999895183374) (lf 14564270279) (lf 14564270279)) (lf 7584161841) (lf 16107217008)))) (node (node (node (node (lf 1335429) (lf 1117010364392734806) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 126458199326806) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 6051252713483388846100) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533)) (node (node (lf 81000834017453136398098436) (lf 1117012562409111580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 9298239994716249522262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103972048106303450790821912) (lf 7969822184643240591382) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211535)) (node (node (lf 819738705199775878) (lf 112161729380396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614280857) (lf 8559982881516640485388) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510223393) (lf 7969840204539308245024) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 34636696870927) (lf 9298077847537477845046) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624713411) (lf 7305586271203111387150) (lf 13624713411) (lf 13624713411)) (node (lf 1958091) (lf 8560262135479863541828) (lf 1958091) (lf 1958091)) (lf 1105948))) (node (node (node (lf 1220741) (lf 245788) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 126459138850916) (lf 12550774955) (lf 12550774955)) (node (lf 16040714439) (lf 792714903646765076) (lf 16040714439) (lf 16040714439)) (lf 8120901689)) (node (node (lf 927820697673220230) (lf 12080021534) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 797232803100295312) (lf 9372063014101892137072) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9150562459341049888920) (lf 6493974574551758274586) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3490079)) (node (node (lf 10268893333) (lf 7896026214343152943150) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 6789194529629104635916) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 8560081973902582349860) (lf 130307766132901) (lf 130307766132901)) (lf 3178841)) (node (node (lf 15033704600) (lf 126456320278586) (lf 15033704600) (lf 15033704600)) (node (lf 8412634141899923931268) (lf 6936696425724523053070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941) (lf 11678031918))) (node (node (node (lf 79791760605869320014184452) (lf 1080963973643681820) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 9298086866831360507980) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385285) (lf 8560172037099036901396) (lf 5973385285) (lf 5973385285)) (lf 16980476092)) (node (node (lf 10805715087) (lf 16643981342) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 7969633027961332547596) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107537437) (lf 7010609509406131847194) (lf 6107537437) (lf 6107537437)) (lf 3457325)) (node (node (lf 120409073868947) (lf 9298239972726016966702) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399665325) (lf 7969840193544191967244) (lf 103916399665325) (lf 103916399665325)) (node (lf 15503777959) (lf 7231970450385677025328) (lf 15503777959) (lf 15503777959)) (lf 3424613)) (node (node (lf 125906229502117) (lf 9298140900131284402234) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7305703364793423233038) (lf 1646665) (lf 1646665)) (lf 16175194343) (lf 13825531982))) (node (node (node (lf 1006739467) (lf 1008918473160097820) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9298122896727891165262) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384967) (lf 6936696430122569564182) (lf 14564384967) (lf 14564384967)) (lf 8389533793)) (node (node (lf 83418980732527781374738436) (lf 1080987063388209182) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 5903633720499123699724) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255887) (lf 6789149504627947126816) (lf 15101255887) (lf 15101255887)) (lf 3309881)) (node (node (lf 18143888187405) (lf 7527109351664846848054) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307647519) (lf 6124985643284297842702) (lf 34638307647519) (lf 34638307647519)) (node (lf 136905372803241) (lf 7969876246530466807864) (lf 136905372803241) (lf 136905372803241)) (lf 3506547)) (node (node (lf 8486322021408760414342) (lf 123159127523406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 5682272796012252938260) (lf 15638143177) (lf 15638143177)) (lf 132507057856689) (lf 16912523388)))) (node (node (node (node (lf 1204363) (lf 1026943869269082208) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 139652339056726) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 6936696429023057936404) (lf 130305886822541) (lf 130305886822541)) (lf 2040023)) (node (node (lf 7527046280383705464964) (lf 1035953265466703900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9298167939321234718810) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 846759198686937110) (lf 136903762043093) (lf 136903762043093)) (lf 3178773)) (node (node (lf 963870385950048390) (lf 123156845821996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9150418326558640242840) (lf 6936696424625011425292) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6510288929) (lf 855771895499833376) (lf 6510288929) (lf 6510288929)) (lf 3408207)) (node (node (lf 10551816850382935736334) (lf 8043744286519220420662) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 55531042086981) (lf 5903651735997144842254) (lf 55531042086981) (lf 55531042086981)) (lf 1941613) (lf 136348368306204))) (node (node (node (lf 188423) (lf 119852807471132) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 139653278580836) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 7010591491709087449108) (lf 53331750412365) (lf 53331750412365)) (lf 16711884985)) (node (node (lf 1187857) (lf 1135007169977434142) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 846773493613166640) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586587) (lf 7231844337501482516506) (lf 6107586587) (lf 6107586587)) (lf 3244321)) (node (node (lf 10805780629) (lf 102266258800686) (lf 10805780629) (lf 10805780629)) (node (lf 104466155389082) (lf 792710505600253964) (lf 104466155389082) (lf 104466155389082)) (node (lf 1062977070777794724) (lf 6936768496512700645414) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293529)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 720654011073822734) (lf 47834058006599) (lf 47834058006599)) (lf 15906480301) (lf 954862085975212084))) (node (node (node (lf 1646727) (lf 14227767324) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 8855419052257054507084) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 5903651740395191353366) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884832075838)) (node (node (lf 11879587985) (lf 1080976068271767582) (lf 11879587985) (lf 11879587985)) (node (lf 101167217803412) (lf 6051198665889813790732) (lf 101167217803412) (lf 101167217803412)) (node (lf 6510256157) (lf 8560136011600552755226) (lf 6510256157) (lf 6510256157)) (lf 3457327)) (node (node (lf 119859250946194) (lf 112162266251316) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916332548268) (lf 7969849200743446724620) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755045) (lf 8560136023695180660784) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 116561923440716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 7010591488410552565774) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 14630821978))) (node (node (node (lf 10403029131) (lf 954876376337989660) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9298194954321929224270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 720658409120333846) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 117110136316053) (lf 1080990361923141662) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292311) (lf 7010438364923710062604) (lf 12819292311) (lf 12819292311)) (node (lf 17114554575) (lf 6936768493214165762080) (lf 17114554575) (lf 17114554575)) (lf 3440955)) (node (node (lf 4093911069) (lf 9297996782744185028662) (lf 4093911069) (lf 4093911069)) (node (lf 105015911309487) (lf 7010429358823966933006) (lf 105015911309487) (lf 105015911309487)) (node (lf 9150634525732254580904) (lf 855787288662622268) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3219847)) (node (node (lf 2751782949) (lf 138552290541646) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 6936651393026784149524) (lf 13893214411) (lf 13893214411)) (lf 132507124990128) (lf 927853682484691020))))))
set_option maxRecDepth 524288 in
private def p25734 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c243c6865e8c8f0dd40aa83290c1a191c195858d0b0e197c3c0c7850e8b1e043a284c0864f192c193432f8c960cba194c64b06510cb6325832c8cbf191c32f44c18c921302298c5270a613a3e0228e8e9d1716cc7454e3b808a38ea74dc5b11cd53a0e2d88e829c9b08cc7264deb808e37aa6fbc2131bed37e60248df88137037404d43cf80960f3a704c2371c1112d602384b49b37012c6cd4433809610ca6f2c2131bc9375601b8dd49bb700dc6ed41f3809207ca0fac04903e907de02481f683f701240fd43d180960f421eac04b07a90f3602583cc87a7012c1e941f9809207e20edc03903b5028601a80a0813b00d404e4105806e0412081c0370205040601b81008173011405c40bd808a02f208cc0470231046e023811a823f011c08f411d808e047205dc045017502d602280b4816f011405b409f806a027a051c0350145045e0238116820f00dc08341d9807207620f0c03903c1077601c81dc83bf00e40ef43b780760eda1dac03b07690eee01d83ba877300ec1dc43bd80760ef24ebc64513ad1136069844c9d3336c413f444d87b6113274bc0b5010e02242ce4e9589ea057a749caf717f205b462f4d899b12345428d8d169b13148428f8d888eb304bc01987589d2334fc6a782eb19151046013801f08213a3e04480b69d1b0114024829693af192432589d6848f169c0e582469d170ad47354e85828e06f2736c4ad1cd9296e742887d14b6134c5314e89948a0f0c50e4cbf964206046104c7b9a3a2ee42168d1e97772eec63d8193197d3a1e00c801b02b93a1674284e909ae2a22742c88f099e226273ac8d91466069c437454b8a52173c0f3854a8df700dc01d8e748d031a0437d46d78ee21b5a741c035007610a2740c523037532d601b803905c1306665b8c1b02da2c6a58cccb5163205b460c4e7f849a1672735c5db0bfd1c8e3b887228ef71fdc3ca8035007613b421487d28eb3116c73547578c9608b41b583268dd30b4c3ac87710dd11b563ab877b0da939f62cc85fe9b631b7c38047839b62183a189c03700720c4a36cc7830db10c4e18982de9ccb399402b4e7b85060a2419f4e798bba08ec1bf829c8ebf1d7c3bd87209cef1dc43ac47df8fbe13543e94e75894a1192739c37b12e91a1e3bc868700ad1b0e39681ab0e0e1b0a226c44d1ca7394c02b4e7191620dcc4604e6f8e6e1aa63be86a89cdb12bc03a4e5b828a396a3b9c7810ee6183a735ce6701ee39a639c86a18efe1a82733c3e30935399634786849cc71afc0d84e6181ca043a377c77b0ddd1dd63bd87750c1d1cee3bc873a8d2b1df434a4e5f8e761de435f4dff88e237fc2a44e5d8e521a3e3bf868e9cb7037c03a4e598ae217e272bc49b0d13015c344873c9ca7394c3434e558e76394e3bc872a82c3052403a415f82c2007c0af4e5184b60d8a727c22b06960caa726c2ad1c97177414c4e49865639142604e47872a1182722c7050e121d32398c77b0e611c963a987249c871c243824e418de21d863b887609bfb192c1b78dfc9c7f192c163836d064d38f603982c09c0314a47004e3b81b202da179c10b05e538e61e185489c6f16bc32b4e3582d605ec6074e3384420c8a718c3ff084138be1fa80749c5b389c19e4e2b8d8238a634480569c4f166c26246f38ef21bca39fc73f0def1d4437b4e258aaa15fa340c6810da5388e2d885f89c4317742ff476b8ed6163a70fc5b3081710242054e1d8b66109a70dc23b0b3938661d984208e871e0c3a14e178bb6377a6f9c0571be60c3a25ac0ef023d12c6258807109690af611182b685730af403582b88817176c2ce44078816101c015454d8a52153270ac3ff1c09384e10c82130a791d9e2c7827b0ece1e0436d474b842a0a1415b467d8cfa1d2a708c4a700e9383e3c087449c1b1014200802a9c17009c0ae4e0986b616f41344e079c061e1a702c5bf1bbd1b8611d82988cff19fc3704e038ef61d7a18ec31d0b1d38061e1854c9bff1d843b887329bfb0b1c1934dfb845a0b1c19746df8ee21b7a6fcc1f30bc207da6fbc04903e617846dd4df5861a015c6f9c6f50d131dbc34443cf872a0f3a6f8c039042607040ee4def81be06f204dc03504b6026a6f6c6a10efe1af26f5c1170c5a04626f4c5dd0146026c2d88083047a16726f3c037028201d26f2c1c103b50e66025839907fe0f326f1c049046608d40fa4de18b6e16c42be443388660e641e64d9b8866366a6efc2370b3937761ff859c9bb703b40804dd982b6057419b8dd7898616726eac0ed028204026e9c2330b7e3746201859c9b9f05140d94dcd80960fc403a4dcb8bde17cc6954dc984b60b026e3c2611b7d37166df809d0b7e09a26e1c33302b5370606d81b29b7f00d404d40178092005a6ddc2131b7536f60a281ba9b7701240e081f69b73012410b801783ee005c03a4715809208540fc46fd8efa1c5235ac6fd0f021ad26dbc371015206726dac5b50cad36ce323837b0cbd36c63ba877b0dfd36be32383751b52367c32f4dad83ae09aa299c5270c2e169c2994dab8806131232dc5bb0cb536a63238375029a0d24115832a9b4f05541974da58216066a6d1c1d71b430ecc2a14d9f8f0a36763c086fc8a67072c299431d8f021d9a18dc31d00de0c6a0dcc64902aa0caa0dbc1b700d206e26cdc39907a915ee034806f058115e62bc80730af5) (q (ReplayFast.packedGroup 6 0x3e9611f83389f47150c10f853a9f43050c6ed4f9f81ba10927cec5b101b6109a777c453098115b62eb856d0bf1180e2d78eee8c03180c2c886009c7314a471c4f9b83322eda7ccc5ed085d3e5e7ac806d1d093e5609d811c9cc71a1c7314f93873a14ba7c8c21b056d1b8e34786e29f1f15a42eb85f89f1b0fd41db4f8b8b5a15c429e82d70c851dde1e18776909308ac4244f89838207ca6d1c5bf1b4536961bd8da49f0f0b64234419b8d6e066a232c53908c93e160eb85b904d13e0e1d984669c8316e4720469782e6064c34b4f0987a20f341cc8f089dcf01f406a8dbf013a3cbc05a83ff0bce3b9a2f0c5e105293e0606b81b29eff116c07280f89efb16442cb84249ef715f430e8582885310a42c984228d87034436184489ef308fc19e4f7781ea0c2437b86a49eb70f641c980f71eb60e827bac13f02053dce2dc853c9ee310ac79746d18a8e07ac1e5871d0da137761dc83b50b6e37727b7c02d019a19ea23ec55108fa0f427b5c0c9005a00fc07286830d423daa7b6c5950b36109a7b5c17701ed3da6073816501ed1ace2d6857e82270154028842d03320f14089871d0d653d9e22d839307413d962c08f6380de12e27b0c06909713be60378ef8801b043400681e89ebf0fc41e94f5d8b22165c2134ee78b7e3b9a7adc7070d4d3d660a384b89eaf19042c04f5587be1a1a7a9c073057d3d461048031007e049c7144f4f825e039423781109e9b187425c4f4b8a720ee27a4c0e501ed3d1e22f81029e8b0ee41da85b70a793d0e2a8857e9e8311ac2594f3f81da040a798cf311a420f9c68f4f3d80fe027279dc08b02b93cc67988d1f07c2346c1ed8d1d0efe0fa42a88d228d2f01dc05680930d1e1a5a79cca3113d613845274f378cce19bc5194f35859e03d435186930d8a024c00481ce9e63347c1ed8f309e6719d45294f3188ee3472057c077015d3cbe03e80d5016d3cb626a84d910ed36f606f8dbc9e5706fc0e781ed0a5615142bf4e2f807638ba794c0c50186340a793c07b01593c9606880c717653c8e0a082e09e43116407b477f87da1dfa0e6c1bf03993c7e1a4884e9e3b3c741a1834510953c7648a834f10b13c6e14480d9056d3c661a9884a9e2f0dc41168db70d6a0caa78ac66b14953c4e0a181069e23036c0514f0f82720472786c0d701753c2e35086aa9e13177c2ce4f0780fe0572782c08502b93c0e06a80a29e030df477fc5d30cbd3bf60c98bb89df70d6432b859506793bd61c18ef488e7113c2394ef980d20afa77bc37f1deb08ec19f4ef387063a82778c5bd06b6195a4e6c0ef023127164e6843f13893bbe1ac86569ddb16f432b45318396185c2984eeb86e208b43b64ee984660a62773c2330b390b4e0e582d29dcb075c1704ee38cea292233fc4070b39163e05483f904fe19fc2c74ee18b6e14ea76fc5d11b6511ce085848d08e53b761e18474822f04dc08b4e4183ae14f2715c1e70a962ade72082ee955719ac33a8ab693b70db44ed4aa7954e19d43338aaa954f2adc3358aa684fb02a42ea827c835338ac0d44edb8d0e1a6276cc2c705e53b5e16383289dab04f408e494186ee0db44a04ed38b6e076a768c3ff0a053b3e10b81f89d9b01ac03781b49d970cdc2ce4ec9828a0c82763c3a908c13b160a683289d870ccc0af4ec18272045a75fc5b90a853af62db83b89d770ccc1c44eb988ce051c1f984b89d6f0cf475ac23b0719394e729844a9d67021c05e4eb1846e0ce2757c0811b7d3ab60e882689d57100c70c4735872a0f32307c7350c1d3aa61db84609bd703bc6f54ea787421c1c02b43af8b6e0ebc29d4ea5810a02d2707c2250b011d8e11083188e4b0ff4229875d0ec6383c3928735098210c40c984749d470a6414d823903ed3a8611d83388c8f0dd438286468dcf021405e42a58d0a1b9c1524e9f83ae0b6a74ec3b3093a118274bc3ff1c3316dc70c4e61810a38ea72dc085016d393e25286429c9316dc1d9853a9bff16d432a4dfb8b7619526f4c4770971372607781169b8b1a1437382a69b87088c2c047218e421cc42384da781b202ea3bfc39507a11136021844c8efb192c7244779808a3a5a3bbc5291bfd1dc601a8de88edf00d46e2476d8c96369a3b5c03f1cc11da61108e5a8ecb192c727475386d637ea3a8c07f1b851c6606e8dc88657192c195452f8a4e14ba07ac02f01e915262948548839f00c40e741cd806207321d1c03307450e8601983a0874b00cc1d24095805a0252049c02d0125025e0168096822300fc088410f807e043a089c03f0225043601f810c81f300bc07c40ab807a02aa057c03d015d02b601e80ac816300f405841eb808207aa0f6c04103d907a602081e881f700bc07d43a780660e9a0f7c04103dd03de01780f6878f010c1e343c980860f221e2c04307890f2e02183ca8e231dbc38846cd8ede1b32362c76f0d891a4e3b786928d371dbc34d470f8ede1c62384c7790e1d1b2e3bc86ca8d5b1de435646eb8e121baa35cc7090d711cd63a987348d6f1d4c35b47138ee21daa383c7070e251d0638387408e5b1c1c396471d8e0e1c723a7c7510ec91b9e3a886e68d9f1d4436746c78ea21b1a386c77f0e9d1b263bf870c8d1b1df4364460f8eee183a2c7c76d0b1d1a2e3b4858e80af1a3402b46858d16015a341c68500ad19ee3418056802319ec00847058e0a) (ReplayFast.packedGroup 6 0x940ee8d3103fe41368268d3e9cbf0524320831e835f06bc0fe8785004a397c6af82051a7e419630e81f69f5706cc67f4e5f8c7a06ba0f1c55503ed06be3c281fd03c630cc76481af19fd24162f6890483c71e140fe802502820c7c8178fab1a7d06be8328d5d0f0a07f401281af03c634fc28fc62903ed078e8328d5d035e11ac1808c8b00aa01440278027040a07fc6af8d311e96355c22d851f1cbe41a20d7c7850602322c028804f03fa078c83486bb0d7a1aa435081af00e20fb418f8d5705923dfa0f1c51d1ab506be01383cd08560c046458051009e07f407180251ffa2f4c6ad903b0a3a04340d786bb0d2a02c413981e320d707cc69f5069836206bc833c1771fe62ce2832c78520c707f4830c14906411e163c28d3103fe0be469f505f80aa0e4c1e283a1087e356a82ec3f507711e1617283011916014407180270c560be4310862d1a7e08146af90591aba416c6ac846f02221aac35086c90f0a0b2416b8c331efe03e46ab84551e951e1602a81fd004a077429585391aae0e4c1d2845508b61e14619505b87e20f4282cc14907ee411482bc0ad0971413e21c80b69f6307647d881dca08b052432083f7096d0c06822830105f6353a180d04504060c0469f504583fa413c6a7813b208a0c6282ac3a11672414e209905181b60272827c1fd004a080c1088d3f1abe41362a981f6a08b4114315813b208a07f482446c38d862f4a825c0db1b7d412630e8320a08b07f401290451abe08141088d3f1fca353a823c0b717a5411607581fd05ba04ec17d863d0641410e20984172083027459c503f83fa1aa437e80e3004a11bc08883cb05ca15140f2903d83ee34fa81dc18d0312322c0778ccaa073115422d83b51aad40de1ca83ed076940ce74882131a6140c66af86010bda26327f3c0cd082e024a785c3db07891ac60938211021a0c3437b86b08e5b048c7858fe68d870a446aa469d8ae20e462d685fa860b0fbc1e640ad88aa14342918cff0e5a02b4182839116710c166ad8b3902fa03446ab83e10d3a0c121c8cd5b0a4633fc0be80d10e5a1274286845508be30cc36186a1060b1af40d840ad860a332c0568dec860b0c142918cff1ab6034432c872d0946129428684552042322c7f983911866117c076807f1ab6057475584f5098610842d885bf1b7e01ac2c18d5f0bda24244828667120d3fce0c68ded9dce2f4a182c52319fe356c06886590e5a1294253850d08aa3da45e980ad19964084645818d060a355c22f8c33072303947f943059ed22f4c67f818d00fe034428683e1082a0c1461980ed02ba238447184f50cce2392056c52319fe356c068872d094612742868455031205ac0d580ad0d7a10ac21686c91ab21cd41e68d5707220f8420a83a0860b33fc0728ded02ca332c79e80e5007e00bc67f806b206203e416481af0d761afc35486871fce0b94182831f1a9d40c635086bd035d3da603e80d501391b0e07b8f6901ca332c8078c8a8d3b1a3c3649030815b1cb42918cff0a1a11540d586bb0d3a1a5420a80ad1aae001c22f8ff318651a76396852319fe143422a869d015a001c7f986c318660f8422f8d568e5b148c67f849d094e04ac09881251866353c64580eb20651a7634e86950e5a1aec2248053035540d61128322a0670bec08d5031883605f41d0800b8016024a817c20303fe353c16b8d309eab010c7aa502d802a006c03a502b8026006403a41a9807e061c0d44f41807e048c33d8fe30d5211547a08110a0530e5c1db50278c3e18741e84ea780860e4c7534f6982563da2812c2d51ba9408e04080830b39408623d900ea03f11ec259501d8a720eda7a5c3f51e953ea61098fa8a03710b4056501983263c9a80bc06f00e6047431084b89fc700bc7f15015805e04bc1f38fe2a0270e4c2a383c6a023097415c4f4781da3d1a453c5b3114d403e09e89cca01b03546df4a5b806a036c03a4a5986ba3bb2439ca5b051b0a3443984eb09ce21d2439c28d111213b452c428d89b2134426a887285070a0c146859ca0170f5c036870b1ece104c04e500988de043a39fc04d009e18dc186873f1ccd401e07382cf01e94016289817b08b206ac72fce5f0925400e09e847b0231400621a8e8e9fff082417483089ffb10e41e64ffb8a0a142420484c49ff310e472d4f0b9e1603da7fbc70f1c5200041e24ff5810e0a0c05c4ff382f637b60d58ded01ed3fc61f684390e693fbe01983e31c513fb603d80aa9fd709a413780dd01393fa64da836f13113f9e072810c946f158451b4a6d8aba29b27f2c2f703ed3f8e71486a301ed3f8606a807d01693f7e09b80eb02053f760a889ba9fb704fc0de4f2386363c8c1904fd981b20a2415f4fd78032016404e4fd580fa02e27e9c06b00d20c8a7e8c07100e60c8a7e7c13903653f3609f8106820b03b40824fcb8aba290a44fc5610ac6227a7e4c13701d604027e3c01f01393f16092810e9f871c443574fc1899a280a7dfc09d003e04027dec3f70afd22a610f826a914f0ad42ff48a3914622a42ae88a68f0b050408343298f0a36741944fbb83ee0a527dcc42d08993ede2de86549c4b0fc471246898d12124a7dac5910b2a0a627d9c3dd0726116c1e484970e1e1cf27d8c5b90a753ebe09e847f07de12da712c2191c493eb61ca83b89f57155c0fb4fa9838207627d3c0dd1b7d))) (q (q (ReplayFast.packedGroup 6 0x116c1d2852b07b207640898d4f090614dc295845b07e2048c01f802f0016038c00f802703fe0e9c38586c90e0e1aa439c86830d4e3dfc2b58251013a3c242358111060e125a2b5cb390acb03346ad41ff803e104c04e81fe8907116c091803f005e002c071801b017e19ec02b8e291fc61aa43a087070d460e9c7bf856b19fe05dc59c8ff31ab6043428e83070935044e29583f1024600fc017800b01c6006c089867b00ae3f8c3548707074e104c24180690ad6159467f456b80d2296c0ff45658246038c0bb8b391fe6043417290708907048c005801f002a373404e814516723dac67f43d9874a14ac61980511ab2029c6ab845b024600fc017800b003e005416481d71efe0b7435187111c520e9c05f84131b9a027c0a28b39019233fa1d2c0511ab2029c6ab8c33024600fc017800b004a07741648f7f0d4638a416e8113802a02fc6e681450601029e1f880250a72077416e863d1e8501466198027035e01446ae80a71aae118c7a540a788de048c01f802f0016038c00f80250726116c0898f7f0592077429583a50e161b2437e86a9014e1a0a089c46f007e002c071801f0d3e1a8c37e86a91c52029e1e29009017e10ac053904680a306bc0288c33004a0fdc02a8d5708ca0f6408981dc88cb0b94084801b002a009405f80750292051c6a78e9119fe0ba40f980c30d850f66295839305ca048c01f8109005e002c012867b00ae1bf438383a508aa0f6423281f7150a3a42232c3f70a8a15ac1e4846b096d0f6617281090292353c74882e903ee07cc6aa854505220f1c5e9842d1ab506be1ee83d91aba01546ab40519866048c01f802f001601446ae83f700aa355c1c9846500ae1c1c0d7852b08ba0e920d7c025035e0772232c01b002a02fc03a8147060333fc0f2c0d11ab506be61980511aba044e1fb863b05ba06bc82c405587ee009429c81dd05ba18ec2b2862b0afd014609180e3004a009c7a786ab0d4201446ab8f4b0a7211540ee82c901f101467a786ab0d42048c7d88f7f0a560b240ee404f824600fc005801f07ea356c6ab8f6f20162ce2005c3011916002c6a782111abe013c1f88d5907ee357423783f51aae0e4c6ad806d040634fc02a805103fa038c00f80250aa607dc17282fd0222355435781130e1e2f4c1e2842b016d013e0058d4f0422357c1048d31040634fc1808c8b00aa014402781fd01c6009401381e501da332c2a980f103ee09cc17286210c5a0bf42bf83d11aaa14ac29c8d59032a355c1c9810d0d561abc364869b07463fb42098bd31ed207fe59c84171ab507960058d4f0422357c1048d31040634fc02881fd01c600940138c3303ca3d2c6ab846503ba14ac72f81f709063ecc6ac863b0c5a07fa7d9c02708f9120e0fe800b1a9e080c69f802503ee0b941088d5f0602322c02a80271aba3ec46ac848320b53ec622d83931e9e3f0c1d24e5f8016353c1088d5f0406154c69f4785828e296a232c00b05b907fe25b814719fe11740bd8f5b082a356a0f2c00b05ba00940058d4f0422357c1048d3103fa077429c846681e300940f9862b03e9002e0788d5f041634c401281fd03ca07640ee85b90f0a081469f81f3046609b40058e49003e07dc0ff8069013907fe30e831e83cb07f43c2802501e2357c1028d3f03ee007c005845500aa014407182c901fa18a43118c330aae03e46ac869f0d461a9c388874103ca35740a480ad1e9a01b41f98d571ab60e4c1d08413083241020f2c30119160154028846f207e124c215850d0a1103c6012800b0f0a07f401381e5186603c46ac83f103c634fc0ff8d310aa218f423e84650afd079607e907281e3079416481fd0f0a397c078846300150796078800b0f0a07f40f28d5708c615961fa864120b2397c1708629077714e42bf41e581c60144005845501f21a8c3888301191601540fe839307760e946ae852b0c8241641fb81af8c5215fa005c7850602322c0fe8027035e35640f282c90016159461982e11e96355c1dd8d5d02922a1632083208acb002c0f2878503fa0094817904c877711bc02a80511efe116c34f86a30d4e1bf4388874120be124a005c1e5035e35643c28301191607f401280271abe082c1028d311a7e0b5c0fb8c330a8a1874314800b03b6418c6ae8a850b6616fc2b283ba950b0c046458785035e35640f280251abe082c69881fd040a34fc0f982d7186607dc30e800b03b6418c6ae823304da3b2467f8ff30602322c237805500a2013c80243bb8776355a005c0250f0a06bc0fe8d5f040a34fc0fb86290c3a15140f28301041634c416b8c331ab2322c0058d570a7616b42b290611ab91596028846f1f66116c2b28a8480171e1401281fd1abe081469f81f70c3a082c69881e503ae0c840128785035e07f46af82051a7e07dc2a281e50602082c69882d718660b246ac8c8b00aa014402780e3004e01c40348149028a0ed46ae8cff082611bc7d88b3902ee03d434f86a30dfa1a4c00583c89f63007c6df41e58f0a07f4012802703ca357c10582051a6234fc0ec81dd1f6207dc0f98df90b721874119831f04da1674038841d076907960d78d590f0a0c04645805503fa00940138e5f1aba11bc836852b20de07dc69f81ff1a623d2c6ab839320e630cc22d83a50e161bf435483c903ca3d3a839c14120e318f418f506f8f0a187418d506d83fa) (ReplayFast.packedGroup 6 0x9cc0588dec84e33a440a481ff8c7e1b0a04bc04f1abe356c1f481ed19fe03440288d5907de12240268c33005e002c0138477079a10ac04b8c8b01de332c21c8bd3007a40ec76d8f26812f03446ac802f0016038c0138ac1157e00fc33d8e291fc61aa435180f50c323ff45e9903b021e043422784710586183a028cd5b0086002c0278d5f07be0134619802f03da33fc0688e290d463d5434886bf01c6009c0ff807100d204f40a48c8b1a9e09c46ab817b1fc6025c22a8050812f07b467f80d1009a30cc071802501ea0b241678d3103b2090c04b8b391fe6145c0d54271986600bc021804f1abe0f7c005804d01a21a0c364801f04e107fe619802f0086013c6af83df001601340f68cff01a21a0c364801f03fe40b41f98d5704e30e4c82183a30086002c0278d5f07be0134619802f01a238a435180e3004a14ac2968d3103ba0b240bd80f483ff002c0278d5f009a30cc01781ed19fe03447aa86bf00da07fc286827120d2322a138c50d03da33fc0268c3300aa06c20ffc0430016013c6af83df009a30cc0f68cff01a2038c0ff8c8b00aa3f8c22a901e83ff010c005804f1abe0f7c0268c33005e07b467f80d10cf61aa40ff82e5186601340f68cff009e357c1ef80d1008600bc005867b0d5207fc084802504e23a440fb86291e9909c631f832083ff00bc00580e3021a419c7a041ed8a4606da03cc3ef028e11dc1e885231e99014620983b4809b30cc0908053024604bc0968c8b1aba353c0778ccb009a2ce40b6807903da355c0ff8d59072601446ad41ff87de04520f6c3f3022b18fc056c4810d85014620b8fe70d221c2422e83a0809b30cc0918c8b025a353c0978d5d025633fc02680530242013c6af801f0036009406d8a5b07de0fcc6ac8d571ab6029c82980510dfa1c9c2f6844a80a30e4c80983c71a7e15147f2404f9866006c08a804f025604bc67f83a51ab9013e08a80ad009e01446988c33005e002c071801b002a09c40f68d5d07ee0e9467f81ff00ea1b0c05f80d508d62f4c6ad903b05c61dac64580ef08fe332c6ac807b07b63b6c80d42e38d561aa435086bb01ee06ac22a850d097507fe00d83a519fe0fdc056802f0016038c012813d0292322c6a782cf01ea1a7c35186a50d2a1aa434686c50dee07fc7ff8d591aaa0b8c18082e508ca07cc714827305222f4c81d80b1077e1daa180c0e31a9e002c7bb42e39a7e3a4479541ed84e202b40278c330016038c00a845901ee1a7c351868d0e22155434d841305c6355c1f18fef1ece0e9c1d08d590a56003c1f88dcd1c4a15fc69f854503da0c04383c139028a3a4234dcc33009e02b408a84591f8e155600580e3017e1a6a171c0e308b203dc3538741015a002c00d8d5b202a0f9c063850f017e03445e984931c5e33fc2358139191611bc7f88d5884e3013c0288d3118660b8c2aa86310016038c13842e38c62013c0288d311866002c07180f70d4a1bdc1718d5d0c821c1a171c051009e122431e8c331a62353c17182cf08c62142383cd4f059e0c3a361d057096d06be23f90571f5d045661981af024604bc0968115191506be59c85651866013c59c81af015a038c0058fe307ae009c3618d5d08fa35641ed8d5a8d87038c005869ba02a356a0d7cc33035e1552056c03f015a322a0d7c4551866009c1fb845d1aae0ee41da852b0c76104c1fb804f00a234c4619800b01c606bc64581230d36051c0a48cff1a9e032479a469b87ee15ae23c84b6835f04f40d742718c82353c16780f50d4a1bdc187404f9866013c089827100360e942aac4591ab90e961fb8784809f30cc027811382f633fa027cc33009e01546458051022609c60c08b3884cf099c2ca82708227048c698800b01c6007c00d802514b6036c6df8147028a1dbc1218d5d1a9e08cc16780f90d3e1a8c35486c5039a34fc0f98de305ca15547a78d5880ab006c0778ccb02ca05b467f8b390272296a027c06d07ae0fc41fb83f51ab2356c6ae8d57025e013c02a8c8a809f0fdc6ae83f51aae0fc46ac83931ab60f5c036801f08de013c37e8f0b014f10ac216904680ab00bc005801f01de332c0b68b391dce02745e98413022501466198051191603bc66580a702e20152089c0c71d4d029e01384551e9611746ab40559866014464583a5015a015467f81390226002c071801f002a029c7f18d57017e37346ac8d5b1eb603342099040874b04bc09681159aba353c31d848120b102b60128027008601041d28d591a7e04541f8855507a1029e0288c8b00aa33fc09c81131866002c071801b014e38bc6ac80bf00863f8a02ac027015a355c7a5805508c502b60568d5a890737b459c43a5808601046ac81e31a7d02b61d2811300a2322c0778ccb186603441ec8d5d027a0fdc05643d981a20594095800b01c6007c22d8fe3008600f46ac904f17a50e966198051191603bc66581650256044c00580e3004e01b403480bf015a357422d8fe3008600f46ac8bd3090a3ff2056cc3300a2322c0778ccb02ca04ac089800b01c618ec1d28455015a3f8c25c804308fe35621d2c051191618ec0d7c47b096d044e0d78d59014e0e946ab405180a235640538d5702260e961f08d5a822701446ac83f1004e11f408941ff87e20424071802708ee0f447fe855517a63a4481d810c822701446ac80a71aae0fc461980251aba)) (q (ReplayFast.packedGroup 6 0x7c0138125009e332c0768c33005e356c068804d1c5219ec35786fd0ed604440c7903b1aaa2f4c7528291016e3fe469f8e910856356411280050795013e07181871f8a1aa435d816b024a14640d640058a8e357a001c03307c238a2000cd5b000a000467f800301d6322c0768ccb030e05ac3c74005804e000c026800119fe03440758c8b024a03b46658187007e002c07180250cf61a54354810d021e0b94235804f1ab200145e98f271fda10ac13983cd07aa07cc03890491d21001600180eb1916000467f8125007e009c02680d1001619ec0278d5901da332c0028b390036005406a80511aba050c02ac3ef00e90146005800301da332c0758c8b000233fc013804d024a00fc06881871c521b0428e816b0355013e00180eb1916038c0008cff024a03b466581870d52043417286950dfa013c6af800b004e01340028b3901a2006c00a8025201209c46ae814300a22f4c06a807507e6355c1c98f71078d014603d901a809f009c001804d000233fc06880eb191604940768ccb030e00fc00580e300a219ec354804f021e356423590091aba050c1fb863b0d8501460018025004e00cc0188d571a623d2c29c80fd03b9013e1f880e30016000c0768ccb01d6322c0008cff004e01340028b3901a204940c3801b004a1a54354810d021e0b9423581e3079a3a442158de7203203545e9404d87ae0132002c167005a034409281a88003000c00d8027027e356c000902d14b62ce4002804d87d20f9c1ed8d5f1aba11f46ac400581da332c0758c8b01ae2f4c05f804d1ab210b4002404d81da332c0758c8b032600b401f800b01c6009c0268d5d025219ec34a86a91e4e043c215846b079901360138078800b106434b400180da000c09f81bd0002148c6ae400187ae01b4001813f01d6322c01f800b025200046ac83f107da357c6ab8033015e38a439e8633036a143422b849a8003000c0758c8b02520f5c0368d5b01da332c071801f004a11bc0278d5707ea357c0028001009a1bf435490090222064c1728bd304e202dc21583ca809b03ac645812907ae0132002c0031ab6013c6ab83f51abe03ac645846f02520f5c00287370a1e0e92027c0eb191611bc1eb806d003e0e4c02786fd014e0f12027c03301d6322c094804d807e002c1d0867a800b000c0758c8b01c6009437e86a90792044417282708007356c61980511aba116402a80ef199630cc0b88055012e04e402b804f1abe01446ae83eb009a30cc00580e3003e006c00a8fe301ee010c01e8003000a1a8c6ac8bd30d261c4406b807507da355c7f39054812f015c02a80ef1996013c6af80511aba0fac0268c330016038c67f81651ab6147404b8d5708b60f643ac8fe300d218c431c80411a9e34fc17b8320812f03bc665816507d6002c07184591fc6010c01e8d5917a612147f840578742356a02ac04f1abe01446ae83eb009a30cc00580e3191600fc02a80571aae116c7f1809708de3564057cd5b019a031c59c8bd308723cba04bc3eb0c660e8a02bc055191600fc0278d5f00a235741f5804d186600bc005809700ae33fc22c83011ab5025e01f802f0016038c013846b08de35641f683cd012e10ac3438fe31ab61cac24590390826112202bc055009e357c0288d5d07d6013461980e30036015c6ac83ed015e2ce452d814508b2353c31c83a2815f015c6ac83ed00aa322c01f804f1abe01446ae83eb009a30cc017800b01c6009c1df8d4f028a40b405f80d70d063f8c5e9868f015d0efe1f580e30c7211641d1c0f71cd2125a02bc055191601446ae804d1866038c02b8f4f0d561a8479040579866013c6af804d00a23574645803f07d600bc005802505ca09c41d18b39077e2f4c6ad842d018e0f2c38e8056877f00940278d5f05ca09c402a80511aba0fac0268c3301c60efc748870706320b2479780f508561a7c37e83ca877f0b94645802503ee07cc1488d550c3a0ba47648d4e8747013c6af8055191601446ae804d186615941d143a79aaa0ba46a743a3807e0fac00580e308b23f8a138c5450a8e40f2057d03900ee104c0494055991600fc0278d5f00a235741f5804d186600bc00580e3004a01546ac846f02f633fc13880bf01b6035c7aa867b16722f4c6ad86990dfa1aa421680af07960444139854705ca41aa138cd5b009e357c0288d5d009a30cc1d1807104e10e8e1f5800b08b20e8a1d2c63309310156645801f00aa01b41f68d5b1aae410c1d080511aba30cc22d803f009e357c1f5804d005e002c0128e290d061a8c3648f7f074e0b24295852d03ba34c21d1c03f005e0c041d18cfe8603034418043a3807e00bc1d086890a1a06d21d0c0cd018e120a02acc3302f6015467f43018a3a1a2202ac05508d609c464542e3a062356a138c03f009e357c0288d5d07d60134619802f0016006c22c818116723b9c52d8bd3028a353c31c84970e7a38a4058c0c71ab50156645803f009e357c0288d5d07d60134619802f0016007c01383cd0856015405886870e563ff46ad8bd3207633fc0c0850f1672414c22440b1804e025e7fe8d5b018e2f4a02ac027009e357c0288d5d1ab6409c300863312090146026804f1abe30cc017800b01c6009401381ed19fe01446ac83ef1ab603441f4809700aa05dc6458b39007e3fcc33d86950d52043c086846b05ca0f34215827103e6) (ReplayFast.packedGroup 6 0x2b620680ac890308947ab447f8ce23c521a1c3431e3d11f62658f2c88ef0d4478c44718cee2aaa1ddc0dd07750e9610f83a485ef087c17b419d86b20672232c3f52039116e2e68e3888970fdc23e44478b5a3e3a211c0c71e510fc60698f2487d7192c3a943df84421c6203ec07d20190f661098f8887af04fc79f43d581b23fd21e5c0d51fa90f261f68734878f07046fb43c5807237921dfc22b06de0c9a1d7c573075d058611081608777086c12b82c0874f088c2c140538922014c24a43a587ea0eea1d0c53b03b50e4e039806d056e177416043018bb60afa17bc53903b9039e073812f02e23c82171c5b30bf90a6e06e80788527188c2bc427183123fb2113c1431e8d07fe2c8859904d107ce00788931112137444c41ef811a022c2ce41e58052076a0f1c5db07fe16c42ce41cf82ae00aa0e6c58d0b0e1c8c3b0842f0bda15220e4c283037f03643bc41bb827e06ca0d7c5af0ca906ae0368f6083530a6c2cc8292833b0ce42ca8656822b19b455441099b4a1ae43c68db2809f013c21040f99d7a109a07bc423084e16dc7d640b18162067207ac0d71cb5038e4e684c481631adc3c540af827e3cfc26240ad8046009c0ad84c4814f036c03cc07f1b7d003e00784c7099a132c447405791262a1c2758a9e809f16fc6df8428809b0394396400f801e2274268888a801f13642698a8c8017048c7a440059c521cf424c4001809a002c0028c8b00ae3574007846b202e0002005c0a71ab2010c28680571aba013c0028c8b01d630cc017800b0a4601e467f81e51cc5029e02b80a71ab9015e0028c8b01d630cc0268459009e001464580eb18660004037806b0016038c02b8d59008601e47f181e519fe06ec0028c8b009e03ac61980e300f203dc35387410002143424d86330c6e357c1128d4e80af013c0028c8b01d630cc0778ccb000201bc035800b01c602bc02b8bd3007a3f8c0b28faa80af009c0008073001e11ac7fe400f809e001464580eb18660004071800f1ab201340568d5f043e089402b8d311a9e357416780b101f21a9c3a08637092d02c60568d5f001e356402b8d5d000a322c0758459186502b60568d5d000a322c0758c3308b201e40568d5d001e3564026804f000a322c0758c33005e000400580e301ee0e8c35186391a9e085c69f8041015e38a2056c00f1ab2029e0028c8b000201bc039802708fe409c361404d804e01346ad4057800a322c000806f00e618ec0d7400f800a322c000806f00e6003c1ee83df1aba357c31d80ac801f001464580eb186603bc6658171000a322c0758c33009e000402b8d3f042634c410b8d4f01de332c803806b003e029c0028c8b01d630cc017800b0086013c3518e2903ca33fc35286f70d8a1a7c37e800100ae34fc10b8d4f042634c416782191abe01bc035801f07960f1400781cf0abe02c41858bd305ca02dc08e84f70375015e021804f000a322c0758c33005e0004037806b0016038c00f805717a602dc05a842b04e604246a78d5b022a06a4698821f1abe151c1e587170e361bf435086cf0e9e1cdc33d80f503de0c1c1728567023a111c23d84991ab906a602b8bd300860454000806b003e02dc6ad81091a9e10ac0278005191603ac619800b01c60b3c07a86a307423fda08ac005191603ac61980ef199605b47738b388213015c5e9801f000201ac05a8273016e10ac005821d044a34c46af81bf0da1015e000806b003e015c053c0a71ab501e60028c8b01d630cc07781711995015e021804f000a322c0758c33005e03bc665800100d6002c00f80570796151c6af821f044a34c46a780b11c521a1435186c7200e01e40b68b3880af00146458043009e03ac619802f00161bf4058867a809f001464580eb186600040378073025e04b46ae81151a9d0016000806f00e60014235804f024e04a40d48d4e809f0014235803f0212000403780730016009c02b8d5d0d8618c40d58d4f204e18ec30e86211ab2357c1ef81e319fe013c66580ed186600bc0e482131a620b3c18786f503ca38a20e4cd3f1d22151c4c5404f800a11ac000807300de015c6ae86c3035618ec6af8d4f0c62042407181cd0d6240cc0d58d4f039a0014235800100e601bc02b8d5d0d8618c4071863b1abe009c8138d5903c61ac467f86210c3a002c01281c90062089c0fd827303e6013c5e941f381863d5434c8fec83c701bc0358e80839b0014000807308d601bc02b8d5d0d86188431d810b05c506ae002846b000201cc0378057035307fc6ae4057800a11ac01f800100e6002c071802708de35641e680af1ffa10ac5e98d5b07ce06a466580ed186600bc71486870d5e1a443958057021a06ac172821d204e0b8418d405781da30cc000903b00ae33fa0d6c4190302024e03b8092835700142378d59004e0004039846b1ab60f9c005803f015e06a466580ed186600bc71486af07a20424071810d0aae3a420d4c00508de3564013800100e611ac1e68d5b07ce3ff45e9842b015e00fc084800b01c6064c79386990d5a1a1c08680311a6208741098e90822315e404bc5b71b41024e060809280f709442ce4079859e07341218dbe80af015c59c8419030201dc049405780d63cf476684130a1a1122002c00519fe0004028c06f00d606ca027c2e500de01ac0398db905220e9a002c03f02120004035800b01c6)))) (q (q (ReplayFast.packedGroup 6 0x21266ce87568f0708b442446b5834e05341f586b51b6d185630a8d5709be18546ab86751bf621ba30ac6150f06134427a84eb10c51e0e30a826909d621c230acdfb1d22185427a8a268c2b1854269878310893a9e1f984b69d2337ec1348a52889f0db430a844e9d03134c27489e2898f131c26f88629cc7289c269886e838b07140fd4e5d9cba13ac273885a9cbf137c26dc4db10b539764f684e910dd38e61b588b29c5f16d455b4e25858e0db4762492f860e24ba3abc2c70ead386e51f856314990c9e11683269c23164c32b46ef872a0eda371c5db08790a8e37182a28cff176c33f43b188ce118c1d88e108b57118c23384a3076d0efe0c2817f164109a62d5866704d2289c3378a3306de38941df8e430b0a1e3450e84f71c350efe2d5866704d23894437866d14961bbc1f5892512a60ca62d985dd055a17fa134c3290cda199c2d58a4b0cde28cc1df836f0cba0c94172886f07122364134840309e23e7450e8f0f0366042c09f8c9b03063002194c66d0cce16ac525866f14660dbc32e82c7064a0b94437838911b209a42d8840309e213cc210842713fe0f24797832902fe31ea134c5ab0cce21bc0a6866d149619bc51983bf05ca38bc2d9826912a60fac721878d09e63b7c4ff4e2f8b56199c437866f14660b1c492834909e60ca44ff4e1387e6119a37ec5b107ee0fcc37e8e228cfb089430045ab8cb20efe1df8f370cce0efc1a0836f0b5613cc71785ab0cce0efc2798a2706de21bc0a88e130b0b390c3c687030cfa114c32f8585098138be76b8e25944e054443745ab8cce0efc163834113fe16ac4374e1b9bee27fa70bc5dd052d0efe1df866d035e288c6fd89e909ae21aa1dfcfb70cda19bc1a086550b5e28bc27983be9c2713dc50e45ab865223621dfc66d1bf637fc4fd8a39124227a42e88527077e16ac3804e0b8bb6388a6fbc5d10cbd174e2e981089bdb08cc14b4de5849609642ce4de38bae15626e8c7610a953736610817f188d04de2db8e0d1b9a00aa08dc137023537361d584208d0308dc15b467b845a0d2404882a1064e1a0433d4db99e6e28d22b4c5d70ad12ab62cb829691371804036889a87470ddc29483a2822b2a9c08a8aac8ddf0d241df42ef83ce1bfc37782ee9b6700940ad454d8a9a1cca6d2c1a904323a8a2b4c5ad0ad12a9e3188673154d0e8e0f383a28dab1b5451045ab8c9608ac1fc85aa83f308640fc478386da0b1c325845102aa368426085898b1a16243c1876c9b430db41638155065d1b5626988648b4b07bc0b1432d869208ac2d2832c8b43168415085310daa091a6bbc07f20a135763368a349aaf21946ab84e913c9355e6fd8d56865317440a683750652197a6acc1ef02b5355e51984eb10c935561a688648d5f0ff43574d518b3209b229dc5ad0a75353e2d9826a9a7f0eac1cd4aa58b6609b2397c5631549162e06b80b684d30ab413444738142163c04184c4889f0b1c239844f0b161cba2abc1370aad34c66808c8d031a2f523b3c5290b9e079c3b34cbf84423b22657c5d11b5d162e3258d9d0b1531162ee8dd2812b177470d407780ee030404a44978bba125a620c06d1ea5223e447833e98630cd42ce458b8b161dca2b4c5690bf92cbe2d88904884b0ffc2124ac186b63ac255fc3f30779150e2da8542956f00ec01c8542955716c4554c403084d2a362ee838c91eb408c050489b80d615fa447c23706cd0cb6447832c8b17162c30583268eb305540a6889a8d9b1344275889a8d0f0fa434346af8baa1c4a0f4c1e90d9a1aba367ce5d089107060e081f48a7f16dc29f40118d9e0042297c5a70a5d1d1e5a6841516911a96038806f0b051a6e0a888f484d308cc352869b078e09a2197c64b0e8e1d343ba8e430b160cba392c3c30e4a116a3a9c7590ea51df60aa83fd0ef92a1e01c803504cd2a16011802702b524161ff8426911f182c389488b8b623742444cfd31b9d21460378069056d1e3e06e809e891b123454d45ab8b561c4a3b5c221056d1d6622c845d1aed1d4e620845718891d3e0a08f3e8e7305bc65c4735846e0d5c19e472d86ae3ac2393c06b00d20c8238ec56315691c6e22e8c52883b107420f859c8e330f0c65747179df21ac2388cd5108b230c2387d02301391c2e7f5807f04dd1c2606e80a28e0f164437ec59708411bde11083208dbf0fcc1dc46c38b7638c235fc6bf02f61b0a368c37f1d411b260118e0a872f0e5c1da46c79d6e0cea362c06d00e206ca361c6bf02e232da360ccbf02f605f457446bf981205ac60d46bb852a06a42f38e5a823304f408c46b98af61ac606f81b28d57020c6df46a584da3da40d4469b84da3da47744697852a38ec14e468f9c2607da346c023016d1a1624a833e8d0712dc09e8149060519ee2d282488c7310a4213803b1c1918662dc82550a7a150c1fa8dc28c1f0c8416f454d8ec215322f5c6d70e2617ac124458f80fe02822c3c5b30bfd15ce0f382ef04f6159e36f86f0846b08d475645658dce02f4043833c8aaf03ac08c4555880616c476541f1847207c40e345479e460b6a2a2c4951ef114760f38ab70abe152a24bc2330b661672204c5b30812385a058c5d3015202c432f4495804200940ae449181220d3c59742c5858a0d1476243a38baa163a097c12f0745122e0348f3e890b030434b448387ee3d921dfc2c7077d) (q (ReplayFast.packedGroup 6 0x295e2f4857c94ab3d9c52b84d914a93d9e26b84ed14f9370609f8dc09dbf04e44e6487d87e6118a23ec47d1dbe21f243bc51702fa21da76fc4cd09ae299a43ec47d113a132443e447f88fe3b7a44cc89909c221d2531c4e309ca298a0dec13f01b606f27b2c2891d493d8606d8dce9eb705143584f57827e1ac27aac55f0aba29224cec4eb1339211e06b81ba8eb30ccc1b0469b8eb21a6c4234f539f6e0d7a7a7c21903ed3cce7998a4c9e8f29347a38a349e6b3cd45284f1f937e3c7c529436b937e0dac4c94f4da05636fa39fc1a10a490f8e31b813507c61cfc6fa4f49836614927a3c67714a53cde036806b0af93cce4aa82a1124d159e33c85669dd7086c0ed45a184521682748c5b1084139060798970957312742314aa794a629343398a5088e3199c74841159c8211c45538ab9022911c62388a309c8339045188671149139063378114957319e455c447188e22aea6dcce411b7228c2720ce41149e19ac5284e419e6e3cca70ecd5714090fee1fd83fd13b92a2606f876a83e73bac00781f309be2a2236ace1d1c81131e263885f1f822812263c4c70da93d0e4a482a112393b7e51786691465223e447833a970719a43f74113822630ca2bbc5750aee01d25c0c5db0096011476f43cf97060f3c5c0477985061de2058c37d01611f663ec87db00e93d0604e80a30b66408a08bc0eb022d015602580548acf19c4528427f85e6159c13f4ee58276273276fc3ff087909ee2e7827a9db30db476c4db18cd628c20dcc22d04fa36c40dc4e9f845a3b7a13dc36b0eae079c6d8827a9c07087c0ed4e01a046026a6d1cbff031a2df2648cbe51a22063464d474f97ba0634648471f8b9a3802345c3570e6a3b9474f8da30e9d14a61ba865e863b17341e185290d160c74701871f1f32116a79ac2491325183e0328039006e018c3074d85989a11746c24bc1978206646404f2d8ac6157c5204f2b931a0a344dc46af8c961aba794c5d91c453bae27281f28983114c0aa84c08d5f05541fe86af0e021d24775860d09813c9e2d88f2588061082790c24f1f4d3c7e1a688709e33166c2104f1589f627724bac37306f225d2785c66711b13b7e1b8832a9db717741568eac9d9b057c79e823704d93b2e06e8f3c8d5f08b4357432f865e13020ffc5b303fe17fa2a6c54d08e924062ae89009d2319a45244e638cee28c272cc5dd111539362fb859c9c83283442f84d91405387673184eb09a2218a558c5610aba2ac270dc07100de15f43214c899f4e17fa51fc5710c011d761f783d08e4702140ad46e98b5a3962365c0df05811ab61d9842882c70084012816288631c8c218400d8d5a1b2c00646d984aa3ea2180c0d9037e0c0405d46d384b60a6a30ac3591509184e09f8dda8bd70284051858f0e123c4400f806902021afa2a5cb1d03023072192c0a10b1e090419e42498492294c1928dff147d14ae00f844f80d20402192c8710492294c17789bf064a3a444b882c3035e184c2958e1b089e3bc4493444f869e1ba2192c24914a60bbc4df83590cb1092643886151d9a0c9431882ef137e113c49383550b52191417285eb0b32170c2ed85dd0bae28044aa8a47045214a40f38f5d049218042ad854b0eba0c741fe8a2909e218ba124c08f04520a7c14d8249067e1b4c1b486d904f517ae2d88e230bfe322415887710bd537462d880949913088c2d882b701ba17ae26c8427080628a2192c5b1064a0bbc4df82e50e5a17ac2ff82ad071917ae17282ef137e2a343964325889e193419283671d220b94318831b05de26fc26c84ed145227bc278840309e636ac50f8e1d11b63cbc19984b504b6042c7268c8919262e3c13c8954864b25c41a98e9105ca18c418d82ef137e0c94227c67514690c9617284d9145238b42788a1f11b612d40858c9085df18c41728325051a0b1c1348a0f10e2113c5298611069a19cc52682ef06363a444b883610bd6249c6e8855b09b213b43748a2913de3aac51f45eb90e20d3472085dd0bd5390619282e5070e25541b58d6285df09a42278a530ce6293443882ef0ab637447208a3f0abe3b2a6e8c87109b213b451489ef1b56100c2d8842705361802177c28d04d2283c2278a530ce62934438861105de249c6e88ecd89da27ba6e8c5a90b6237443808e7709b228a47558403147e3e4c21042ef84d2113c5298673149a21c41a6832912aa0dac1778ecb948e175c2f5c5b309b213b451489ef111617fc1278f6c889f09a46fd89ef10e2113c2718a34889f09a4438864b035e29342278dfb0caa37fc4f7859f0b7a28fc49385270456374404887010bd60fec1fc8a2909e62802762c09707663e1a6e8c3491ba13ab62d885fe8e2703947f1468587f61c4a2d3c23f0d0910962d884248a63169c298448187ee120272fc06b0b051ba62d3853103961ba26e8ce2511b518563398a4c851b18541468e5f1aad0bbe3ab82ef0e0218d46e8428d9d5a13d414642ef858e0bbc3ab4eb7868a0d244b88a5314b2249a756c61504d227bc2748870889f0d0432c428d889e185422a828c889f113c75b8a26889f06bc75b8ead089e355a756c6791445113e7628eb71d5a233c27c844f14213b167628eb7068a0d24513896714b22472762ceb710c53af66ff88669d6f133c269861510b53ab630a82691452133c4f74e91860e25c26dbc6791499) (ReplayFast.packedGroup 6 0x21ba378c86b0bab21b433c88648b1b1eec702443186b6196a179c5b90b3909fe05485d505e609fc378858d08611266094846f0931231629c81e508c91a3606b8ffd08721a3245ec5570c5a045a097c0a701da04fc6ed872d0f85039623780e5025d12ce0a384b28e0b2e8c65b818d18c10b1638282c4863b303c65e8177162107360e6831c912f02445998415166121ee2c780e090ef375431f84629057244c085892a9047269c0858a92903f349420d8b26854b17cc152481d82a222f234dc69b1189204e03881010659202e32a85930989201e6738521198920160b68167184120061f3849a8ff7036403a45df87fe177c21e47f78092086403a47f38c3a15f2032c065138a2762032c0651386110c4e0476d8eda17cc2f78ce88edb333c2f68cd08e9b00cc018802d166114b6691852d1a351d260f385cf06ee08b41638e990ed90cae116837306551a6610f822505bd02ce05982ab1bd90cb6709846283d3118c1da410f82521264737810e815725d4498836f127d00364f482a1128500263a4874d1c860cb2003c201001a1a640558007001207a23f7c3731dfd1fa610d82da8b97172c32f47e5842607023efc5d70b5e16720ebc35703ad1f4e2a98dba8fa30ffc7cf80d90d0b1dfc21e46498c921a123e3c16b02ea344a3e2c0ed00fe376c02d806900563cf4200839a8d17040401281d883af075c34582370b721c2c39a47c380fe056a3e0c40f09891efe2ad8e228e3f0b0c715437986f21c7a390c0ed02b510be1e185cd07fa114c390842e8aef11f43ce8a9e8027004c2bb4055802601521d8c013076119fe009867e826f004c09b4161802605823dec0131cd91da60098768880f004c20347bb80263832015c013005501d600980748d1304a434447b78f6e106c61347b7967e105459e47b589aa218a3d9c5ad03b51ebe02d81b28e3f079c38f47ad8bb22a3238fc71f1c0e37da3d5c12908de10b472a47a1883221da0dcc371037106c609881b08f3f0d3475b41cf8116073a02bc37d00ad1e762668a628a53174429447258b9a1c923cdc66f1b6d09c606182708f3305040a18642865b192c196479583de376236cc2d90db11e4e12b829a88ef11dc1aa835312211e461a68e248a6714cc51c477b893e118a3afc5910b2610f237dc7fd0fce19ac33887f9035e1fc2377c191033231fa367cb01083232b233dc3f5076615fa0e7c013047e073a30bce0b1d36088c2d885db07fe2cbc06e8e15012a0ada2b6c43b086a167223dc2df06cd0bee23d8ed4827704ec17d8487023906fe6d3843b037d07ae2d8856c8023010400881ea807300e44558aa309ae29ba01cc03909da135444b447788ee213a307c81d0f42136441545a1825a0c2616783088a9318ac316853f8efe0f4c1f7846089cf01b40358580882f17241e18561073f15243af842e86a300bc0168adc806f0b0c183803684df0d5c16d426d824a04c45c7410f8252043a032c4450882272a030c5bd04ce09b40e181dc807716b42b8853c807321ec26c8a60802b16442cc826e8027005400987fa806b2c6c0c08c1a8027004c30d86270c1d005e57a818d1589004e37787d3002600e42ad853f0076005c30d803480731bbc3dd803b0ef61fdc3e980130f560d4436780388027004c030806500760afc3bd84e706c22a1a189c6771dc5019e0c8819918e500ee00a87fb0076019c3f986750fca3a0c27a87de85a713ec27c83cc80cf1dec3fb403580ca019c2c180130f6e1fa43dd87ab0fe61fbc2b18034857705dc0b28b0a80c708b413d403b8c36005a01cc0130f6e1fa43dd87ab0b421fba01bc61705a500d600980610072019412182a103960aec69b40178ff6005600b87f7002a06bc3f7401580261edc00b87f70cda00dc01a8a590fe61eac6fd801506261f4c3e887c712ea1e54163867a806f17a4009806100ca0afa01ac6710cda00d47db86710cda1ed43d986fb1bf61ebc3c884e90f5900d67178035007200ec1508037103e1f040e58b2d1a6637ec40284171a6900de717803710461f140e580631bf6202a031c039006a2cb4048879e806f38bc01a803b0df637ec1cf803703961efc3c980630f7900de01b80350f861e74409880701e60244571439f806e00d401c803b165a34cc615879901220e7c3ce47998f3220021cfc39f01221e6a613c4191ac12e0e198859c8a7f00e401d853e89cf004c0308035007201942df8237057e09aa00bc0171706193427347998f3203cc3de401380261dee61386ef802e13a43ca4013802e004c3fb8b8309cf1dec2d884e70fa5005e37780168e2700fc3894c279bf61f4a55bc2991bf206a2248c1cb0921004e37780128fb3309c594816d19890b4667682d11a0d1bbe01b803b08cd0a3665e8efd18f1004e009861b0ff5018e1cf8091167900561ac8cb480271fec0098015002f018c030806500ce1f6200ac7f30fa2189c14687c680271fec77a87fb0c4e0e0c11d85e500c6018403280670c46005c14e8061002a004c78284ff016d1b3e2db8ab68127024c21686ce87db0fb437741f392aa015e1ba893e801f07cc00780569eef0ce40af496d92de199c4b641e983d204327b2c0d91ec93dc62f482c09cab0f9c2248e5509251a2623786889edf10640494f6b8bde3d9a7b4c2251bcd3d9e31a8a488a37146c518471382461c4a43ec87d076d))) (q (q (ReplayFast.packedGroup 6 0x4ac2f786be98e30cfc1b14c3b9b9630ea5f5c18f03222e425b6c17b02fe05ac60644dd89ba217a59ccc7119c6061c65542a1854205fc0c28b1a854333fc0be8b3884f70a8413d4007824e001a07cc4290046101407c488397d610b46c345c58b8a17244414b5582fe352a571c175030a2c1a52ecdbb05bd22660bf817d16a9224e4498d2a8e5f2cac39784e50e39224e0be8b6c806b00d40be817b15c5021e04380b6857735ec15d816715c520e641d844110711e76199836288fb11f444c88928aef1e742bb84ed09b229726f6cded11ad046e0b88cc281d703ac08d4ded8ce62362003c2eb000d0afe14282be9bd3050c79f4d9980e636626ecc06d00d212da6dbc3f70b02366603784b69883310477c84b69b23097473f431f82920c7a6bdc2bb181135e6586817718153586460834d11b135460398f629a9705f40b58b0e9a8f21b4427830710a52c9e0c08b269a8b086c3fd4c718316063c6384d3b82923f4425c4d3782f62cb268ac17d15dd0d161a283531379340e0988df299ef376c447836099db34540c28b2699ab33a40ba8d8a96b3093c12f859c8f8f1f1c6724b2b965605f40bf8b5896572cac0c28d18999b189c76a4c9990821584421404f809e0272643cc8702fe05ec6274c8d8c4e1c9a643cd19030630a2634c5911aa129a66348a690306061456e4c6982fe05ec0be8ae694d32c7c0c08c1e913f158c2b08a688a5b17a444f412b825605ec0b58c14825714b40b88cc6824704ac09148f99a4623e464148a395e630a4595816d198d227e44f88a287df0fbc1e94c618b7e109a579c17b02fa2bca044c0890179316e0c08b2a9857070c0ef4c2786ea39ca5fac9fd088227aa5d5cbab1b21298e1b68a6297c7101c21e40878042021c7dd4bc38bca3a8a5d5cd7b05d232c203dc26300f52d464c58987130a10bc4c144859af22f8c64c8cd5090a2d42557c445155d2ac61cd802a859b3a244ff42cb859a305c60e82cb183d2abe6bd8d3b059e316a38ecab10e3a2aba12ac255057128ee0c7818d17dd048e0918bf9024e307251bca370316061c6464a37999a063c63048b98a0640042624445917228dc51d41ad8af61112068c1ad01a124060178031005a2b7a222c1ab1c7a12e2221c443088a277247ecbc31756320a47dc90111fa158447d4bdb87de37a25ecccb1031e36425d5c1991a450bb65fc8c2103322dd2173c2e71ade329c1758d4a85cf0bb464a82e7190d0bb617482ed1a8923e617482ed19ed0a3647c828c9203158c4804b8b8b2a3c6245cc5631f951bbe0ca8cba87d300fc1f446a39756063463445438b0215e410f854287e32e643778ca6819f033c1f8428d851a22e45cf819918bd14b62968c2488471a8c1f8412b8256108a5b8c207041a33b2351c0d3184d1a4e1118c008be308241088d368a5b306c2f88c2887d3010401e8b8a86a300fc5b842d18a5a33c2024c049042a01d2166c2d1059a0b3c67740d181a20d445ba8bf915ba30746818c2881a3031c0688b74835b03040d6800b0d461a4c5ec83e9163a3dbc5da4bd997863dbc59541ad818206b45c44b8797be063c5c74acb959633340cc8c6095f31a9c3a088009597065c0c98c8c87432b2c57c8193161508e62ca823904660e82543ca87185509c6674827117e92dc601e8b888e27344c389472f8e5e28c2091c12d0256048c63a47fb808a1fea5a1caef0bda2bca59fcb270bda2caa543ca870312061c5b84a8797f2064c5ba48f991722a1c0c8818f170d1c4e485867911f10fa61f482110e2503265ec85ed17b5030e5a185ed167d030606180c901812376222844311b934166828bbe819303340638ac681832c9c0608bbe8187032406880c315a9350666385ed198534f65df85ed17851a1e3af8502835b00f40178af7190631d40d6812d0d0d34163778d1e9a073dbc1f4803f024e08447324bfd984a17b46144423826204945fe40d5808a035403a43f188460fc45ec472f8ac21cba61dcd030bda341261bcc3b0bda30da5bbc8c106de236a596cb77165a2dc269ac21b04420b7a699c067031a3232692c7f90cd21ff268dc3f7097132b66568d138ce6398a668c9ff148a1c94513494d8bd233424a2c8b11292251c4a6872512892f2e5e587e699cf248c150895099a32a9c238866d149d333e5fe8c1d031a2dea65ac5e908ff11fc7a34cad946619e45274c2b96e630140c68bf693ef11044fb4c27818a2efa600c6230b012f5e5d78517831a31b2289c5170a2636625e5c6770ff12e761e484668d1300fc3444b77831a06446004b6196662fcc59ec18f17392cce0c6819119552cc648f82a112952cb60c78b7e960309d413c8b7695a717cc5b64ac594620c4c4d54aa38be6316a54fc36905ce06a44984a9381562552348c5b11c611a1e3438690840b04f425c42019526081410782011a8d08165498d3d040a354a549c203042208346a0468784221a1a545cd5715152a365db8cbb032631da543cc67197a06345d44a6386ee24fa40ec81d117322e40cb818b032a2e2245cc28d0312061c5c9481d91722074419400784ee001a4ecc859106e055443149cb916e25a40d3884e938b2f2c5eb824515a5270e20c841516c1270632a85bd058101360c9804c890b10642168484934f06bc435497590b61324431427f83ce0f0c13f492b82163212489c8650cee) (ReplayFast.packedGroup 6 0xeae1f98e49075637646ee8e5a90630fcc214482f9606063456a481d8c4e07da3fdc3bb0c3617a43fd81118c4604423fdc0490776186c5eb90211bf6198c6f687771a6e0462258c48301910eee1dd80491d2a186c258804907762a146568dff10fa119a0d6cfb70359120e2f985ef17b103263bb8d3301910eee24185230c3601241dd833314d210be32c81188777120c02484f5092a148c27d85e90c36408424486230f420eec6ff8579085e1ddc2228b60885f17a42bc842f11f61f1e5798bfd03022cfa1ddc5e9023237b469b87771a0a0fdc6e183ba8f43188c72d8e610dce01ac31385e504763eea241c61b00921f1c30d8f971aa217a43118483195a37fc778819d03c206b40618c3b0f42272c69d8aae8f8f0ccc0d847a98bda17cc6af4783882a10642f68b648eef23f42f68d04877717cc01a427f89d2281207dc2e716a101361bb827e8093198c1dd80fb0286148c27d84f5009a186c0248f2f097f10a4160c45f1d4d01262ab828d058201246fd884287ab34f4693842d1a5501262ab828d0bd2188c08883ef0286012425b810307e637ec770801f085223ec04d87c719aa08e4216888302fe34f2024c28d0c46050c6fd84a308be39242148b8b11f603740248627067e08e425f83d5103a05840b588f8897f33a45d8842d19c90b062ab828d0bd2188c08884890eda0b0425f411187ee36dc2c0821f022117160c18b6d02e232ea25fc83f107a20ec2e28c99108212fc3bb46bd8c46189c5e140fb8cc61e0c1dd84fb0d7a3cbc291804d1bf6333407d4783809a0eec6fd84a509ea1b5235ec04d077613d429186bd1bf61b5235ec4290bd237ec25283b30526228c08c447d88063b4215dc2bb18310eee1dd866308f909ee41a8833106220bc420878304f51a860bd816b02fa2b6a34fc18103062c3a23ec04d1bf617a431186270c363b542418e490bd2120c7cb8d130e261c7423e44239bf632b2067c0cf0845145e6a5869f0312145a34fcbaf030e2e620cbc19718da2ebc0cc8ce0832f065c5f78b98832f065c0c98ca68d2727dc4f2461997a6332c0c98c8a87ab1e9c33987a884ab2fd433989ec81f70a346f640c19a2626a42f480c0809b013432c825509ea03ec43943bb8c3612c2138cc9f17d2064c66d40fb8c36013432c80fb023320e443640fb84aa128c29184fb09ea013432c85e90c3603ec1ea87090776097c1278feb0d26007c08c827087ab0f5401c8a550ce611044f642718c36095427a84fb0a46129c25180fb009a19642f482710e123f5c06e8f2f0776097c0248f730e1e188c332833b051a358447d81611b06328466f83031ad60ba440e40fb809a333432c80fb07aa3cbc3828dec87ab2d5467640fb87aa3cbc38280fb088208e21eac5f305410b0661d816b0ed909560268659177506c632c8cac81a305a40b28c4e809b186c026814301a206c42588d991bb213d42f4810710e62964160423991d619cc47441b181a2186c0d884a30bd201343118dc31986148c27d84f50aae122411c8dff04a908e6068861b0362128c2f4804d0c46370c661852309f613d42ab84890472095612a82710a5a198c23e427187aa17b41384255885e23ec13842398c46117c2a0861904aa086c11c866318e109c6138848582d605f458b447d9672348c64181951a8106c6068861b03610f5613882a982d605f45894271967e05cc6a041b18bd206b412e8655195903ee45c88e081a317a430d81b11bfe0a4c06885230eda01342ab84fb09ea03ec61d816b0912188c21741b1809a050c2f4861b03620fdc25b845f07ee188c2c0821f0c46198c2bc8fa31d7e165463841b18c3603443b68523187605ac0268557108603ee3318a3681a3186c02681431a361db40d58e851821030e06185ef15a5030633c8ac4809b17a430d8bbf009a36646ec89c10c36013425884f510e501365df85e90c36122422a8bd708fa143427a84fb094e0aa46ff8655199a2e7414985bd0c4603042f48cc3114614b4026842e818338ec01185aa809b0304543828d202209cc77a8627050a0d7c37b82c9024603ec34f86a10d2a1af4026827103621212026c0d100990aa623e84a3094e13ec5df8ccd11c60f546d382890ff60aa463848e38c362f5c23e84f509f6238c61bc6630519238e4218a55023600e422088b98ce6238a23ec5e90c362efc0d58d51138211f2451c11b0bda228a23ec61b03562efc5eb8cc308fa13fc45c8713113a33346bd4779886a1de25dfc61b177e202c6ff8bd7186e17a424484fb199a188c149876d187605ac3b6842f0a5a061c65885f3191d30de5df85e90c362f5c6ff82930eda304661d816b0ba92f5e2918f96946f28dc61d4aa38a463d62422cc370bde2a8a421c8430ce621125dfcbbb0a4613d430d8c11007220e6339886e885f20ec41c883f107a10bc4204a37946e17bc59c489d9a2622ac33c889c9777186c6564b958be61eda351cbbb0d4606240c38b948e0b1c1463f8bbf18e62f5a661c25b0e1132c6658876c98ff17cc3824c738312061c2f98b98977f17cc6a5404d977e31fc6618c251a1a33ec175804c8e0b1c146398189030e2e32639cbb3032631ca608c6bf0be6046e608811b184935ee543818102f605c45834d4b98fe2efc0c98cc29963061c6584c1182f605ac608447d8aee11f25f7c19517dd046e0bd811a8257)) (q (ReplayFast.packedGroup 6 0x6240c38b90936b03b401549a9963e05cc65d497582fe2bf24b0c0f7097d24562e38dae9223361422b845918911c6e38d8d8e825304a409a8c74824b04c40928c9691fb384426248f99b5611ca289c51311f123ee0368e5e91f326344ed89088a2726341b788f88a1f144c695850f1a5923e61bd88c291d3063c0c88b9a91c7049c64047ef8b2a0a5a3c6c17d1a211a464ba84e3099a278a1a1cf1d068624422e5c67112d509161228cee862f196423f8505118a0c5c7168a3310ca142427684eb13ca281434881e30752073a1b9ca3310ca0d5448f432b946621941a98968862f231418b832b11a2247c4da8a351b7208ac1b98e3f08ef18844c4437386ea390c3c685cb0c3a28b2195c8c50a0a26d451a8a33062e219427689e5188a36ac4a5814b06e61fbc6cf832a862f28cc6aa89b4862b0c5c18a434b88ee21bc492834f12dd04461a58111122a0d544de434b90b2212c1a5886e918b145428c85111a5122e60768d5889bf078c5978599049e161a26ec4dd09ca137c50644dd89ba21ba3c0c3fd0f0237da455c8ab10c910f62ed843d1d35227e44f8a48915f26e40a88a229157288426c8a32915329244c6830712d509a679a89b3130e09a4512472f899a138c52f427784ee1cbc13a827915911cbe3978ad084ef22a40b6827704ea09e45d04277975209dc66448a9960230bc13b8b7e9147228c33a866f115d228e455866b1159227e7958a088f371e6c524489d8bb2161a44cc1491c65221e44088d88bf717746d285fa8977318c5d2818d19710fce0a183f308be12ea441c3f70c01220633a88d685df26e4177898c90ff260c183896086270c4c52548418b62210221ec1c9087921f615782b100e91d9615982b500e90cae3b2832b123e31144a548458b26165c2ff484386ea26f2420cf7d0bfd0c5618a80748e9302a43a4483f804236ca41ec8df087e239a41dc67910d90a0e747828290733fa451a483585020a2c2ce481f9596207a1b5c67911ad02ae055836b152520ce3388992842308445de8c7d03263302108c211175a063463542118312061c5cb420b87fe3a3a0d6c165035908061058211040237c4697409387b6024a211c63108451a4e7678692857f085415f449987ba1262390c0850e41168610485a08913036c24445f1841a17c22e6c21f118910062008d3e873f17341cf4093819a024a40fcbd5171a06545d140679a62019c5c6818f176507ce613899280af07cc02b8371137d1fee47e8b3316791f1e1ae807c8f0721b433688708eef2bdc0c08bf88e8f2b1c0c08b748e5f09dc59a42cf96f22f441678bc4884719b479a43bb8776108c27584d914e11c764228181018517865b88ceb041233f205cc5830af201ac10c85e10171178e0bd85e28963227c25847138e8e106420d8d748d3f16442ca82948233046440f40c181c203022e2c69f0b8a2db40ba8c048d3f17145b68c1e8d270f6416d45df913233b2221c4430d2512fe2ef84be8d0b0a6c53445e382fa2bb22e0c6a10b822c1c0c08c048b8305cc0b88adc8a87150c5938c248b4b21c433888648a8705ec68a44e782e21a7a25fc3ff1eba1a14214401782fa005a258ca6d14d512267e38f74890703b47834431818605cc3b6442f86c60d8413082de88470eec53984d314f90eee43f888709a222021d5c84502e21db21a4caf318b630a213dc6730fe9095626b898684733d4c1b041b194fe0ff455041ad82ee005a07dc44110b903266bc816702ca2b92060c8a900e9012602480c901da03040d6807f0c3603ec113814301da040403f81ab009e01e4383859309860eec39685a4835b030406481430c3612fa060c049019203b430d80c100fe3cf40d580fb89ea0572060c0490192050c79f861b009203240768143018213fc27d8bdb1e0a13fc2f180ed0ebe07bc0ae40c18c36012406480ed0182396c0d584f51e090306064861b01f613d47cb81430c46346c22f86270cc606c42a080c10cb20eaa060c0492042186c06481430c4617a47cb8d1b17b635440768341204a0404060819d14b206b406186bd187605f4258827a8183344c38980c104721c7444e8bab034e1e0c53341b18192050c30d80fb09ea01246ed82d9036103ee064845f0bd2186c02490210912188c313866306920fdc2c08dc30902150c10c80fb172a09521a4c6630cc2032402480ed06920f5679d8f7687571cbc44e43498192117c02480ed028617a408082d90a8205740af81ef0e5a0d642e0411988321054591411186920d3449240c987563b9c2f4861b0192044408c43bb8b7e1e5208cc5e90c36032402483ab1e7a188c27340c9823201241d5807f1f4e032211cc777047223ec1ea40c9819237ec1dd85230c36108a08cc0c90776148c27a80490756186c2f4862302be10c408c84230da63bcc620411989ea057c21885231c92108c3698119088a321a211cc3b08462112064c04907560eec27a80c91d86148c30d8ecb187621140bd842e819301241d5807f01420eec29184f500920eac30d90210f8e19646f6877709063b2c06447c78da609840af8c3b108a3824211c17b02310eee30d84230c360eea3d0c3ed205210f21ddc04903563cf41d5c61b0bd20eec088866300921fec1d584f509f6057c24a87a0875701243fd83bb1eba186c7b684290756188c1f98aa31bf6344c44e871d0f8d) (ReplayFast.packedGroup 6 0x17645348ddb00de3e8407687950b5a16cc2d881e10696362424841ef80f607bc3878567036e37fc311872f1bb604147d080710e8e1b24471474786662b042b381b71bfe188c3978dd50c4e376c2bd806900de3e8427f8655118a396c4fb85911d46201456e472f8af22bca387c1ef06251bbe04684c302b907be0d7807b06ce16cc6dc85d91862130c21e83670b6601ec6dc85d903de30c4261815d01da03bc1998335036e15b4443816581a21b040c881990eed034659a874680f71c3c1af881f0cb61bbc40f88070e1e01ec0db8afd06be028c7e9872f0e120594035806d1b6a160c7b580d0903f0c4c377c8070dde207c403870f06be01ec0db85c515fa16c48118c888ddf1c3c03d88f883172e940c586ef18ed1c3e11c8eed0e1d05460a888ce8e1f201c47e8db906261c3c312881f0a061ea474d4887910e234258ac1b70b8923f611c807b11fa36e411c807b11fa36ac40383130e1f16cc2ec88a70e1d201e11c807b036e26a2351c8d1036e0dac35147058e0a1a8a28dc4bb0a363312351ca49143228bc457848f100d1a164628b148a2f1a8c20a851680f71a1403d835f17831964189468580f60d7c0af883f036e38dc34280ed1bb63e845cd815b00de022c0ec8db90bb2356444585ad118a1242342ce3709861a14534858f1b7216c45b88bbd8bb2167203dc1b700f603b46ea8fa1173608e477683450626056c0458bbd154901ee11c807b1dda0c4a03dc15f036e08e453484c31c6e36e42ec8b5900f607fa5dfcbb30c6e35aa5dec8c514622eec5d98b2a977717d42fb81ee976718d43198d6897631d3c68348e39bf6238a5d7cbf31666348a5d6cc65031a2e9a5d5c18316e9062e0c7818b18c92e966888c9b030e335a47bc6330c6e35ca295c0bd0a5602ea061c18501851ace30086b30bfd20f641e88f697472f9464d819319ad146e31b851a95cf139c57381731819178e2ff816f8c02175c2bf41698bc6308c0c08b2482cb05940b7816902f230220b2ccff1866059466548e39bfe3aa2092c129024a238c687444f80420094227809c974301ac0378fbe973703b43e14b9988f2012221ec5030c4a141a212c42507fe1dfc21e431f9aa20c7a40fc5d90bb6141a0cbc81f0be6065a58ac15f146218dc58a4b97962a18dc2888a30962b2e5c58a817d19892e5e0b5817316512a2e462812b15151ea612f80dd0e1e11f45ac428f851e15b239cc7a91b1617bc6ad40958d3e0252030cdb500c11cbe39c872e972b0ccc1af49db8476392a2b3c56713b52cc659881750306302a5c6cc4702e2335a5c5c2371d5d2a9e527896f060e26423ecc1a90155158e55384710ac50c4e6568313145d04ce7da813282ef05dc3ec4b7982e22e7a5b8c5951cf92db62ff86010bae07e2515cdfb15f912464f28969123e12445154b45987e06045a34b39987a06045a24b3582fa05ec5614adb830a05d456d4b199eda0cfa4fbca3113ee25a239ccb3902f21ce213ac27516690f1e1e38b1896ab094c132859c961b339c524492f926224bc4a84ae395c605cc0b88ae495c72c340c08c0a826708cc099826a93532d5457189a896cb32f40b88c208b7716f42dd858e96c305ec0be8ad896a300bc0188c1682ef05dc5788167182505de0bb816516290f1e1e38ae102ce301a1e3c17702ca2c220b7c16f196d04ce77483c7035104a60998128967f0374145870e967b0f641e386e0800f001c6b14041808200f45e64245963e091467f4b39981605a460e400797ca326c0038d48966b09e45e6416f82de306a4fbc3071311110e683817b187903464fb80d0841f083c221487f90fe27f2397ccd3187a0594683443f8e5e10fa598ccd302e230f2593c41d08d12c6e4288dee962f37ec4f74a478cea286a4aeca010786291a1a1cf1d06862572585cf431445133627284cd144d0d161a2895d069a25ba1a9c35314a52c1e33689ea9603248c336892094e729cc4fd49f593ea11044f14afd814214ac0514af3888a0d2256ecb3702fa33f2202c3c9084210141cc806d1b7d2b4e569817d02d62c2a569ccb702e62c6a494c92902fa05ac5864929925232e2565cacb02f605ac6054acb997205c460e454b8a9605ec0be8ae4925305cc58e400d801a24a2564c2bd0bf12b162e083330d812abe334894e92cf259c4c3830714490d4e1a989709547288c3398a24839b0f0c0e64a938b62109a53fc3b308c1271e33689c694fb28943368a2894e719b44fe436f86de263a538c4eb09da277a536c667144929ae4df8a678cce26ea532c66713d5297e33389fc94ab199c4a84a398cd228622b1c94d149514c62b18530873f0f0c1cf416d8c6618d46b840c9819205b251bc0a31b7e10742d8808308411a0611d868093ef27dc0b4816f185127de60a8179198d276e5188d5d145d034666f80d11a3123a60a18bda906320c40a184b8900b2cc4517431d863a2014590816515d105b660e8b1d02da32e23b6c0dd04ae3d320e3c76d1876059c06140c5847e071a003c0c5000d110e2218a2e8be3164c2cb85f8840f3ed471042018be2080469c82071aa510fe54e84d714c90c4e6568312841f110c4fd843f13d108061078200888b111451c8f2d1491237610e8302872b0e54232483d91ba20f216bc2d70645070e0e18eea8f3723a45e045678ace1e6a4e5c375135d20d641a838a9383))))) (q (q (q (ReplayFast.packedGroup 6 0x1236384825f167d111655d848d151d10fe47588ef116a22fc1bc8902887b0dec49843e38be623521d3c35d10e10a965078a0d0cd22822125c9ef13da19a44f441c38496070a05cc3a70171034e06982a4806700cc1f143dd818e1eaa1eac3dd0d1103961ee80e4858b0dd4162434d869a26ea1e3c66710d90dce2d2886a86df115c733435d90d619a44374275843e0b6a137c065011209d413784870c4e12d2137c8bd0b8904ee07787c281130194007813b04ea176413780890e6a0cf419280811f4e3ab2044c13b04ea176404480dd1e8216c48118fa70c4a1ea2044c27500ca38dc1ae84fd01110d760328275027638dc2ec85ff16e2161c2d88a37022206ac6c484a084df003c032835d0bb2189c25d829b0f260acc791826e86bb17645cd82e10f2612ea12bc2571f210aee00d805b020504ee032813b13510ae63f587f50abe1fb213ac065100904ee09d800f00ca0d740d78a6901da0dbc37782b907aa13fc3138e6104ea195c4434275835e29a444383c7165617dc21384cc827701941ae8a6901da0dbc1ea84ff04ea04ec03281af14d2221c32d82bb041d04ee007806506de29a4076835d07aa13fc13a8627057206bc1b9835d0c4604ea13ac6e7010a3a840ad413b854204ec107869304ea252a15cceb105710f1e1b98a311aae18d450280ff0dee2ec21b7c0650cc60d7632c8db8857714443cd427785d62c22107c3bf0f1a2d4a032c1b700c907060e0830282773ed42fd411f8bb21aca08eceb908c5032622386b280cb03246fd806480f7053c0a689b280cb0324032880b001e032403d87c706b21c3c03281af0b820b544948685173210fa03dc0c91bf61c3c312800f01920d64387806500f6047416a88bd023e22dc66180a3101606ac38286a2823f19544948593172e23a42628686823b0324032807b1bfe06bc2e08cc3014606ac47d84631515032603d80c900fa1c3c1b180651dea0474638835d1d650476331870e819303243878065117a30dc44340c98e1e1894387806500f60d8c313800f1dea083c23e836f04ee04ec08e811f05be01bc0348851003e03c46e380c905750dbe77a83130bb216c42ce8241100d09de1b1888706260a342ec85b11705083e387806500f60d8c3138ef5041e04ec08e811f00de01a4428801f01e2028c15d80b50193198c1e3827701922a7c18e420f8e1e019403d8627110e083c78185c0841f2a1c2e080a302f605c40d587270a36046a08ac8450dc50196032870f09fa140421e406580f6019408a8f3f00d201e4007870f041e1c3c03281151fbe0dba08ac00f00ca01ec22286d31736163c03c8359066a01ac0d58461083a198433d8114888b003c3878537041f0d646fd815f09fe37fc0d786230af2083c22288928a6f1c3c032800f01fe27341b7c31300f6188c032836301da1bbc2ec8c310b620dbc44385ad0b6201ec3ce84cd1cc2226c72d44cd8cae128651984ed13c90dbe27f857686930dbc4dd42959452135c4f74065903e1c3c311800f052a0d6432a8dff1bf606bc0af85bb0af213fc36083490c4e150c03285ed09990a56387807b052a163c2508312852b01ec1b18335001e207c3878313110e189c31284b502ca0a5423d8c8d1d4a396c80084ff1ba215da14ac5d90c4e188c6dd82951a6a398427f856d0b4e1eca14ac5ff0c020a5429b86991d4a01b42bf470f8e1e36e233dcead0b62102c30085d70e0e11e433d883d918a387240fc07b1d861e746fd84730caa16bc2b384ff041e150a35fc5f51c99196e0a1888308f212e232bc1a70a2a34120e0c62b03820b7a195c32b12822632266c98d06da20f2248c5ad078904ae47d812a86bb166c2ca84ff084e15da1adc5990b2a22e2195c98d1c72230a09ac1310269022626688aa80f7003c1ae808904b60994195807a837f0bd41c44089836e003c1ae8313001e0d741ab807b037e0974126835b0bb20ab415c800f06ba22f44438089186d0ae607682b886b7170418985d91bae057a0dfc00f06ba06fc03d42b98bb216cc6ac41bf913a0c4a03dc00f06ba36e2007c1bf0cae0ae403d800f1de22c5432d8afc8573195c0df807b06b628ac40f865700f60d6c00781bf0c4e3bd445b82b9063606dc56589f71152124435f48b78b5e176425088f4903f195c387c1af0acd195e32b800f00f636e4331833a8caf06fc1b3826504b636e4195c32b062512862ec85b11c0217fa1b5cdab0a0d003e0df800f0b7601ec32b835b1bf6163a195c5d90bfd003e189836b036e06fc0078db90bb2189c18d88c509760cac4fb829b16b2110c07686ee801f06fc6dc85d909760a6c5ac87a9098617c474383f70eca128400744bb8bfe161c2d8858e86d70c4c0df86d306ce09942ff85d91b7107be1b588d4837f07bc0df807b0626159c7788ef50c4e0ae418d81b712521c3c56940898b3a15b404441bf836e12ec0f78627063606fc3a3c777125106fe3a38fc900f607bc25d8ef5036e207c146888f067e16bc0df8b70903f198c25d4807817a06fc73548059c6e36e23bbc8b711ae0c1c45d4135824e04d4640440b8a0a102c2844747836e07bc2e0472f836e170225dc1af1b71062625d8189176a064c63a41898312061c5c7470f900a22a4248c67919cd07be0f78bc103de38dc0db81ef14d2376c034806f00f6124419c868116e112460db81ef1b72) (q (ReplayFast.packedGroup 6 0x1a2631485c30ec61e5c27687c88b871d8c32687210b8636ac3cb87630f46170c27684f109e612f410889e10ffe0f0c3cd861d0c1f199c40645c38b8600ec3b1864d0cce183a2e1c7630c521e8c0228047051a006402c809d0e8a1e9433380890d12203430f85c30a151e963b1879709b21ec23a2c0890e8a0e32344c76301121e5c02380910d121f84085814f15e916f604485bd0ec51e6e40c8dab101118a631080890c521d8a044c79b00b61e5c02c81b5008e186c044476d89ea13ec27c86230ed91e6e27a84fb09f2188c3b1876d0f2e13643d2476d80b2016c0d980190036057410887ed0fba0f0c3eb4763835e1fe23afc6670f4d1d3669287f08e8b08cc15685dd1d191c863fc866b0fcd09ee3fc827b0fe11b7e5e587f08d2710b40c68ca48d1318a430f87dc8c531ff433387f48b872e043ea45bd8cd61ff22ddc5dd0f8d16de054837702a1163617a82da88b713cc27887d708b61f722c2c5b7155108460258045008e08422bcca6513dd153e3e18a0e869b21b41a68a4e8a7b19d44c744cd8b7e3c22183c965130a0c1c50d44b18f6a216a1a3c345068e21ba250c5d911150d1e1a284a1068e2162250c345109d108e0a58f1687e3272c4f743499a0a28ec1f842ef9bf637fc2268ab90c3e128427c81af101618b4314853d05de09a426683890af212c421183491e6912c667184d709610bbe0d782ef149114f60d780351df63bc457e831b0a7a22a4494813f0366040403681de8a7b3cd433689eb09ae2892250c44d09f206bc3844485836e09ba226c1af0c4a187c2b3443791aa0db44dc440390ca0dd6032865885ef13f402442cb81de3b02154c1431bd5095e2a784371ebd080607b903683d73d2c01482f683bf009c47141c7871a1eb414b403b807618ec29281c70076186c30f863b043618f4310857103d637ec06d8201002604fc23181df0a15086e2d883ff0bb63a6c8118b591f4d077e78781a11dce16c42018f2509e6131482e814b014e009c01480ad06523d3c2c685c3071a077c1bc4201838e036c3d741df83be08044aa8109128d08061bb8151015227fc4f884eb10b9077e4c98983016224c20e3c61b155616c4482861f0a1504c602d8059036500ee310803b0c0217c454980dd0b6210842fc85dd038e080429e81df02620acc3de8643028a1d8a098c393026212941dc80232095080606e825683bf18042d885f90bba17c4549842103be026c12d8023072604c42528f4483bf00ec30085f1152603746e782da838f00ec30085f1152603742d8842100be00740e3853d077212946e78642838f016c02e805f0ed900ee30085f1152616c42108525095e129425681c700ba007436f876d0075071e3008525095e12b43b285f1152616c421084a501ba1ef410d853d0772008c7d341318c862a24292412b96ee0dec1b689be81a7146416540d1a04636fa05cc15508a609f41fe87450db502de1bb892a80870c0c3ec4035835e129424e8dfb0b0a1e6c32c837506b237fc0d784a5006a19542de85930cb237ec2dd812b098a135c51140358f3619641ba83590caa16f42ca85931bfe06bc25184a7094a12742868523006a13142e0845f0202046419f8027004a006c00f866303be142c05b89290552010c3af83d1089618ac24285ed1151010e08c82a9085610e43a681190086270a05bc2f50635010e1ed8043125204c405b8075016a07f41398e7b01a62b4a05bc0d911f62b4c0e38201089900d63cd865906ea0d6432a85bd0b2a37ec6ff81af0946129c252849d139a0ccc6ed85430d1213cc27a81590b562e74014816903be010c1ed890101a21b9c71d80b7017209cc01a8fd30402048c06940d182ca0344250842d14e51a26253865906ea0d646ed8dfb1bfe1b242d543758f3619542de85931bf637fc0d784a3094e129424e837509e6131427a8473015a16ac29189cd076e1c842c281190d1226e44908a4d11aa32bc4fd46898d12249c46d8a010122110441746898b8e19b449188d71b5e26ea2c2c9e9160e1a221bac79b093a37ec0d783750b0a27a4344c04913dd161626b8a23009228a21bac6550b7a06bc2528b010f3637ec0d784a506ea29242e3868909ae16121bac79b093a06bc33688d51372286451188af06e9161634989e90cba24542c2468991e61a244ea4585938e2722266cfdd0cda1332095ccc315fa028c788812a86eb36a41ba85848f3706bc24e879b035e129438447eb92a62abc4ac866912a91f1e5b882968f87199c50547b39a6a0ada35dc64d0a6d085e10b86ba8f57220c08f47a994722a623cdc04910d50de646488b11176234c466837911b5157e45d855f13051e4e2d98dde8e3f214477586f705b51c26438870590d619b443646e39622063c57a46a391aa19b446b469b80d6086c766469391c219b446f46899b5e0b144968a5912e51a1608589908cf7042c4c7466186ee264a24dc3070e3d002e1f3849b1cd2002a32dc5950b3217e232bcded11a9128625089088a9b236c46a866911b101362e783c3009a042c0f3860d0a9906460c88c928bf7334450e415197be2f3c1758b9280f701ec0a888c08abf26144c3872513150f1e43783c710e114de46d8f0b11ad146e1be895082db23dc0b68d928a032ecc5df8d8c887f10fc48644cd829e1a6a141cda701b20a0a25dc37b13211286472844111d9) (ReplayFast.packedGroup 6 0x2b9a0e4c5ad039215a2160c143058107961fb87f6837b11ac34641a581ae3f3a0d1c0c71fd9049e30e877e819b05240e784b8813b29842688a6e811f087c29c81e51e9500b629184b2803b37340bd81831a210016318816711a2219408b81b7000a00b463c8f3116423b9c5cd8483097a187c047872d0b1e0a6c03c882b0c36104c067848b0692142422a842b08921cac394873b0e1a13bc1aa8d11204a0b4400e88011a41023e5dc807f18f203b40828fa102021154690807100d22e2c04e8dbf0692104c76384cd07ba3472016c8d102ce045c0db8005005a2624085861f142500b643288d10346069457f8ee702fe326c369902500ce324c10687e3172600f4318802d19523e84113863b0592328c59983e51a0500b65c9803d005a0f9c1a4402d9a06395c1648455020900160b38117036e06f401f802d0c622344432808f204a05f47988d09024e0b4469080cd061e001472b8e290216115437a810505920c2a187c2090a6633c2066c0cd1a3d0b466f48fa1044e127c31d82d905a21504411408f811e0efc3c641bd90ca05f463c400388aa2bfc59d8b4716ba00fc093820d061e1bd437c80030e822d6c400845f16bd059e0db816710ca06f445e82b8837b21944688cbd051a3b9c0be8b1082cf234443281bd036e0c7408b816702e62c82299c20d0406340436c8cf882cf061c0b38afe837b06dc4688ee7037a0ae443241bd822e06f414644178306303a1fcc0fb073e17a41d3439f873e03ec48984f50f690e7e43780fb873e217407d878310da0fe42ea84f910c2105c311886888b706dc462439f8caa186c2d286590c3616d442e80fb073e187c25284630a4a04fc285880b0d8a116c471439f90ce0fe442f84cf10c613c4430839f0c3a21a222dc6151bb50e7e2ae839e87bf096c75783df0ed6177451b432f86e20ff40aa86af0c121814305832e884b176c2d88ac91d3505be01d816f1d59091e3628efb006a09ec09f81df020100360d786270c42003435188da801b116c77b81af1de2091c5858ef70c4e3bc479981a11df61094435894f12d624840a78f010162135c3c4800d13f5109677b86271de23ccc3108424848f189c0d78ef71df6091c29986271bf618842a284d714f9151658389ee8a67288c26b8dfb13d1091e778884d068221ac425884f10e2171c1be82290cbe1e2436b82471d79003673b800d0d863a5c1ce853288b7189c3168ffb089b00d429244258cda2c32203ced5022e118a200cdfb13bd0f3e42886b0876308dc38585450d360772145c28b07190ebe5018dfb13be135c42f438387fe37842ce431789ae26ca18ac06f00e23dec2ac42bb806a3c4a15cce3516c902ce2f380b284f700d4231421380ae39c446d42118426237200cc01917c5073e00c8314836b006418b41ad803221f20cec0190ec9030600c80c082ef006431c416980322ac20b0c019039d04de00c8784826b00647b440138032004a098c019076104a600c867e80eb006409b405f8032058202ec01914b5016e00c876880b30064203404f80321eea025c0191bcd00ae00c802a808f006403a401d826a04a4687401b803a0d5c2ec86270b6217fc2fc82230036037c15b868107063bd430d81e30c4603d40dd8ec914ba0a7200dc01b003a0d5c30185d90b6217e41fb85ff04463804313861b20c2198c311857f163210a429c822708f5006e292801d0c4a11f400d40458c36019200ec01d0c4a198c19c833b0c46186c779862701161cb47d38fa50b62109400c871f10a20ebc37b83d305ba10044da401b8bb216c42ce8c31003600762ec8eac80370cc4120809b163100663d18045008e016c02c801d036a017400d8019009636fc02783cf0202067430d827a809f198c023404b808a007402e8ef10dbd011e00e86fa808b006c00c815b008a00740258047089a202c3438654808f007402e86de803b06b409880590036006400e805f0b7a011c3778dff0a4a00d415d83b9009e0ae2023c5bd035a05a4098879700b6016400d8019008a011c108845b1df63bc40808dbf02ed16f60d68131003600640ad852508b71e5c01a82bb0b8237ec7eb43cf8f2e006c00c85c10572056a0d6c76d00ba1d320bbca8702ee06b42378e9282d305a41e7876d1a490f3e02e8797102a209c27884d910350ae63cb8045008e09262e08a69066605920b4c1691bf604c43cb805b00b2006c00c809d0b82040c17787dc82d33a1c27887dc80bb01643d7824900ba3a1a044c4a50a49017604484f30b7a1d8c0b4805d0cce204202ec08909e205a43b185bd00ba199c40b405d82d21d8c2de875f0f2e006c12480190112056c02c84c302d2170c5498b8b1e4e10742eb805f00b601747a6876309d616f41e7872d06d237dc3c4876105710f3e2de87970036092400c808902b60164261804509e605a42e18a9317163c9c20e85d7073a37440a5805b00be040422d87b9104a02a405883c302f60f3a22dc7630cce16f215cc7db0fda116c75582b88b871e5c3b184ed0c1e16f20b4c7970ec613b4275801b0032022427884f300b60164025801d00be187401d809d1012278440187ff078612940b4846102023e2c1db408981121bea2dec0890ff9092604487630f2e170c12484ed101d092604485c30b7a208431487cf0076092441645c38b7a18a43b185c30f961a2401d86670f99))) (q (q (ReplayFast.packedGroup 6 0x2df40c08ace842f01ac10b431780a20c62186c15f09e603d2177c2a314950b9e33489708547264452988d9143a171c084429393fe19a450040cb89ea0e2a03bc0cb04f20a8c03b427f8af227b213dc00912bd09a609588ba840b016c54483930539000e10d808900063d6c001863d0c0103ae0b984190053337466c8c6507ba2e9a009c4b110dd000e009821b0c3a393c3108571007612942308f8d00523d3c013857520520fb430f846301d6186c0d786310a1a02240d0813f1b8206cc08080bf01ae0b242dd8115071a142c262814b04d210fc10282e70006294a134c38d01d60de413482e7000627bc276887080070dec001841913c2174c4a1426990a613b44c04013843612942318e4f0112037c09f8012843706bc10d8a0d043600ec538885e8457360422c8c46843700ec0d78e5c840b26b44cd80b1127904765688aff031a2c82068c0a3083e0342069cae720961712066c86301a6047443281611bf60334284861f1145058610d8b2e823b218c0698f27075a3aac6d58aab053601e4035816e81a737ec43183a7019b13f430d8eab019a213c27a88651b56081479381af09420ea40b08c2b06ca0d6c231811d0c4e0c7c0694205819a186c11584fd1d5620dc27a84ff04f6118c1968b9d040a09a213dc22b09fa3aac41b84ff1b563e847e48461079209a6313827a845713f475584f510ca36ac2f4804908c6376c30986230d4a14b428740cd8c3613d427e8dab019a118423381ab00f220c2066c4fd1d5608ac6d58627096a20dc27a84ff075a0f2413481ab019a0fcc16e827b03c306bc0f0427b90ae221444888a10c460a4c08588a51eaa1c62134c4fd1d5636ac31384b509ea219441b846301fa09a442b88911492228431182930216123c4528f55196509a62d885d900363562115c4f51bf6244a0f0c36300360d9a0efc67710d5072e33a886c824b19ac432411b8b6639ac44e850a807f1004006cfb70826002400681a10cb200fc092858f145617ac0d783e30235049600681a10cb200fc09281cb08c600d446885210a85072e32c803f09d2232a092c00d0342196401f810709c6234201fc00d034e06842098009007e163c51585eb023617cc0d78a2f0a4a13a401a8a08807f00fc00681a703420494350849f031e2d84810852508c609fa092c03f001a069c0d0810709d2281409284d71441049632a85af001237fc201880b02ae376c409806f0fe61e62083c0090576149201fc00906bd005e0b5801680672c0c5b5846f16cd003627484e30826135c083809103960034502852509d2138c20984d7020e02440e5800d1bfe2afc08c841309ae13a42398a02801b002432a85930b5e003401984c50b8217ac231811b0be600d454e40338cb2002411c858f08c600d4201877b0066403c57b4033893e188443b898905d2152a006c6550b5e19640048dff1f9228ac57b803f001a37545ca8ddb1f422c740928b2100de15ec59482e90c6e07842f08033061a2c8c37c83ed0e821264592400d8cb2002411c86550b2613140068a2b1f922bdc17788cf130e042c50841cb801206dc0e5861301f63f320e5c0091bfe01440f086c508263c4427480ad077a258c50381cb112d041e27484e30012041c115861303bd08ae08384e3001208ac7d08525123d08ae27484e303bf246413d891e820f135c405891c81f7002432c8247047102b613d81b68033002408081df020d002600480fb0caa16bc6fd89e909ae288c05684e9141100266fd80fb0012006403d84d709d2280a03dce8113bd006607d80190cb20d646fd8a5909ea01ec48b89af13de2454463407b81f6002452c807b09d2246203dc65906b2006407d800909ea01ec2748a0e80f7171c27489b11b5e232a004c0ad1bf603ec32c8359001218b430f862504d2135c2a24009845637ec32c8359003203ec1a0807b062e231c4d789e313c20d544f784fb07f6277426085c900110d562e38646862f03ec32c8359062e03ec11584d7119e0d5448a8a2886ab03ec32c835900f6006401a8dfb02be08ac0488a5906aa2c4c27d89f486ab028c06d8524845703ec6fd8a59122e135c48e40ad8cb20d6400c80ad006a238c0b3c6c50a4903ee32a85af10d6006432a859f0cb20d041ac8dfb14b237fc0b3885b1096219c42c80fb045613ec43885c706aa188442943558a4e37f4380864909e6218a0b3c6550b5e1c1400c8dfb10b621c427d80fa803319542d7835510ca00640b343558cb2019400cc0190cb20d6430d86210711006632a85af003218843138566803319542d786590032186c03286f082cf20ec43540198caa16bc1b986550b5e159c32c835506b20064289812b1065006632c835902ce2a1441f8a591bf6163c0db86550b5e159c22d84790b221b04076815b0c3a0214284875d00310d5632c83591bf629641aa445b8caa16bc2b3865906b237ec52c845b06ab21940db81671072163c1aa41679bf619640b3861b10160194348886482cf19641ac84cd02ce06dc462880b08f21412266c6550b5e18842b344b38a2a347a0b3c83902cd12ae17a82dc863b051418e44a994da289a030ca5900c1127e5628a6887cb10ec1f2448b80f62762224c41310e50ffe1ff896081931a7406443e581b21de21dfc4a90956011a1aac0050d810c760a38e1a861f26744d6430b9d5e28da168c4e715b6) (ReplayFast.packedGroup 6 0x346c2f88db90bb23bcc3c982b680570484080810d0286039c23c82c1025a0ce40158021177637a429d84a30266011a015c101021a11e4090802b01ce04b419c86030212198c16d81d11bd20b04076814309463e9c0ae81ad085213cc1c685490c560f1c2ef827f138613b4166402b81ce04b419c847901da00ac02a840d00b2198c285405581ce04b419c84790582050c35f853b026601541cd413381ce0ac415a871f03b61632096c47901da166c120823f0d02196c0368dd901d215441e984f31e750486073860306760cf434080dd1352198c1e3410d8a4a231413788648203040431380e705ba0434087c66306710436340861b0e4d040617082dd01ce180c080872d06723a8442882b70b32196c0e1806d0dd2111c29c83210fca18b408684670d0504362928db88203040429284631079040623c82dd01ce0404084c2f50c7e4182080c52501ed03ee07d81010cce19ec50d41018d0a287207dce2d029613b449289ff143a264404885d112ea042207bc1b7036903ae3018db881d303f422f816881cf08843f440e58c3e186c0da4053833a161a01ec03d11b2014c46784d9106d031e12381b680a7031c02984f511a207bc30d8052818f014c27a88d1035e236430d888080a7014c04ec54d007b00f46fd88c680a7014c35d81af11b2236c335800311a101ee0a2831680a706bc46c403d801a20da00cc67d02dd002e005813f028e00640058139028a04fc0388053106e00f40b880e915de0f9c03d8ac30a1a0a24087846b08de1a34576407b827e05c457783e7027200f4074814502962b8c005812100f604fc57783e70a1a051409080710512043c235846f15da10cc400836f08aa0804575407b818e03a439b873d0d2a1aa47a881a3021a2b7c13982e505d60f64570405380161444468401995e205c441b400b828e002c5b5807101d6064c0058145027e2b545778b4d02e2039c22c86370a221a9c072874116ce06f4029400b828e051400c864301d606540c9806f00162d3c56b8b5f16de17b431a807a8017006407581950326002c0a381450c8604fc0378ac315d20a245a1807b949201ec300405d88b2281200cc0eb032a064c02e812d013a002c03880f91eba10a47b6813f00d201bc561801915d1027603880f91eba10a47b6814700d201bc56b8b5f003340042c580b5084e03dc1c18b2f052214d418a400b81d6064c0a281210a2a11640b880e700161a9c147801880bb04cc07581950326052c09f814700d2145404e8ad715e22d7c800817101f605140a3812100d201c44ef845d0202017204ec13301d6064c0a58145027e01a403882bb08aa116422b8ac305122bac80083bd206e37fc57684c5013a11bc30f89e0857704b44ef428f8e820a3a144c63715c904ce0a580eb03260a240a28147024205c420a851500ba04cc5668ad701ce116431b8af8826714540349001026603ee262886501f6004a147c145024201c41f3849308d611bc34686371695017628a8b6300ba039c22c8af8826701c40994289827e01a40388ac3082a4004575812d02670ef46ff84c5089104b609f814708c504061de83b50a6a008c05a828f0b1503ae09c8145027e051c0908ad9160a2bec07384590d4e1d0431b851110022c0a03dcf1b1fb20a242d9830080bb18dc5a4403d82e22b6200cc6371599000635886c500a206cc02e8001003200f403d8dfb1bfe003447d871d13d101ee01e80010d8a014435888450c022dc43ef8dff0afd01de05489508087010c05489550cce254a021ca010cce27fa01ec6b103661b14028805d0002010c00c831700f600f42b188451f3a04cc0db810102e606140c085231826313462c8c390eb20d9c20c820d18a6090c03b403d8ac621147ce813316e218044a680bf036e1434291803d01d618dc5a08b6b15e20834017812d03063ee45ab8b6906ce090c6a78dc5072a0f845b142799402297c4ff41338ac6211406b81b71f3a0404099852315ad04ce29181811709040631b80eb949e13b44f540b38a36294203dc0d700f62dec0c08acc80f7158c03d8b3715ca2dc4300884515c63e740c18b3906ce1d646a7858706522d1c2eb8279074a1c4c4a1407b8ac621147ce807b083209fa03dc1811885006636281b70032184c021800103661ac42b18845098a01842b188451f3a136426b89ec80c312a4514401985760062021c6c5036e148c27a80431bf60064006846300f5010e0db84f50daa06dc291846308aa06dc27c84f50a4600040d980d70d8a014402e850d062e1ac43098fc90202009c169804316e2046c1b3834b067a122c66d80eb161d010e0218c010861010e52486230cc616044478361068a1402003c00d13d1000630d81b301ae1b14028805d062e1ac431081ed0266184c7e48101004a000430f861d03ee006467b80b30719000601286c707120184000906500862e8c0034061868a01841a1413383da1884362805100ba04cc0db81a10cb2118c168814b00061b5415284f109d60bba099c6b1062e1b140db8051036601740f6835906c20d9c11b864308c6000c30e8f370b7209ac29c8429063d02ce1b08367046e035c09980b3052e1d64285859709890d66321861d035e37fc79b4177955212540bb43558b221fba191ce81075d0c5e02883230c420c5a196c3ff07690a4e14989fa863f0a94274824a8633)) (q (ReplayFast.packedGroup 6 0xc8e00389fe8643001c483431f800e2a5218ec00715350c5e0038a1c862b001c54b4301800e2a02177c00712ad0b8e0038a5285a7001c52542c9800e289a15dc00715650ade0038366856b001c4b742a9800e265a14bc00714190a4638d845708b23142147ce27067d0a2664f8d7f03322fa204fce59092e027a04dc007035626e2040c0070136096c0408c7084f7001c22a84e9089213cc1fc4275800e293a135c7390a02292210dc00708521edc12541cd800e0a9410d81cc84d32dc40408f20848f001c443424198be05cc57b423f973e05cc56341f383e605ec5bc40778dce3acc19f4043800e010c03b41d19e1a1492030c06109f213c430f84d904690186316800709f2294c120861f09ee27fc2e884f100c214dc0a784bb0cbe1e043c4860708a239dc50684d7093a09fc11f8e9d12a60ca451e85dd03a22494711839d0ab614ba120c4f9000e187c2b1423f8e7e02c211ac00700c107ce5ba816b16e506f600381bc83df001c0e6413382662f720e8c5dd0b623b6c756842908420ac435541af800e243408589ac824316c42ed81ae801311fc003c009000d00d630d800e800f001c30f8007006a048430d8504835f3a6c3e88424833708cc14b8dbb04d62e8422781f6824300d409081d1033606ba0e8c61b035f37ec09081af048200d41ba419b8c3e142206ac0e701a905c621b898c8257257450f403f825607cc1344007800e00d401f412189fe001c004803512d225c40d785ca807f003c427400d824200fc29e803d03360484006867509961ad40b8419b8396048630d800c82131c0c085814d034e066a01fc627001b003433584cb1451003633a866b0c9a139432985190a1a003445684ff007a3ce44fe84231b55003630d8870800f06bc0848007006a042401f8dfb024200344f241219bf6003433889ee821306bc01a8373007f186c01f82c910da00d400740c78c3600da056c037137100fe3188037007d01660848c75176a0664684403f934e00d431882c9001d00d66fd80590a46016401f80510d8a002430d8889015a00d47e68dff09f606bc1de8121018d041e6ec852480b3113402c40c7911a0fe44ef40599bf602b401f84f50a4a13e427d8049035e016444684cf10f102b60d78007006e186c01f40079bf6001a01fcdfb007e00d60048034807f00fc056885a807f02b442f84cf007d02b66fd803f097a0c8a01ac035015a149201fc03f1bf6218c00689e2815b196411c80ad018d00fe0d7803f03a1028e0a18524807f37ec7db8235047e091c08381ef007e03cc00689e9001219641af803d04ea01f4051858f0142020c543806909e2038a13ac03d001a127c01b837b0c422602123cdfb048d08fe6ff8dfb03de002436280511f9a0ef411f824789e60906100886a847f002401f807b0002051c090861d063904862c18120846b37ec004884f001a09ea100c3f910b507be00480351016118c056810683a321c40068b16815b184c05641218ea6048401b8f66839b153c50641c3844a41820deca290cd2289a0d5c9bf0cd226f20d1c037113d06567af8600832708943d5848082d30fac7228eee821b1b9c5dc8333176d00de08681690cf200dc20141918d8a01442c04037821a00dc0c8800d09f60e7a0c8c037021a17a40068708806f0434004810d006e37ec42d4037821a00dc6fd8544806f05a40868679080600dc6fd8f14806f04346ff8169007a043433c84030322064c0a783fd1bf6257c48b89e7069e14c43aa875b0e861bac31384f91dde00dc4c2419389ea37ec4f141919f6e04320b8c9fd09fe28920b4c10d10da00346fd89ea821b17a42b18313021a19cc0b484fb13f905a62f483130ac613e401e810d0bd2158c1898169021a19cc50d8171131e042c2f485630322188c521419187fa114c2d1864507860734399847482e317a4313856282d313d455141358c8a193c087410d8bd2158c08684f9062504362f483130ac613ec2f485630c4617a4189856309ea37b40868a4e8267359c2168d64824304846cb845d18b9048622c8120825b199c4c7412188ae315a08ace4707a1043e163836d08a6162426084531b41043652285610bf504265c3818d032104068258f1100423b4c81140fb8e8e20da07bc5dd0bfa0b8c248835481d73a541c440e786fa198206ac43d12a9016643a83f911290156292883c805700ac02a852501d500ae0158b71021d015602a802b0c02220c0738143021201ac02c8623023d016601586011106039c0a1810900d6016422f8b71067a0aa407680550c0603dc04280d502ba210455284791a3613cc37386d1078e00f479a80fb04fd03de01586011106039c0a1810900b2015407b80e081d7015407540f796e20cf403f845f0286180442284791a3603dc2798f2702020c9407485b304690426023813504e904062a8853e81ef180428586c908960452073c02b16e20ce4255802b0c021a6416e805520c10166015888300aa180402c82dd08f2411202cc1430ad5015601586010c76187c02c402b805603dc30f808901ce04041df805482030ac4080865b067200ac310861b0719040601580f7021a040407e85f70bea15c40848795067103de01580f7021b0cf42cc865b0dd204260e1863d05b503de080802b0c3e37a402cc52500ab186c07b402b821a11e40158101021a050c07386030356) (ReplayFast.packedGroup 6 0x189c27c801309ea186c01b898d087e109c5118037015a04d4169401b8c4e13ec27c8623018e006c10a803c8037013431184fb0c36006c04981d08037013427a85d91d5a13e400d840707a1006e00d815509f613e431184f5002600f42ec828d02c607ec05c8391016e0c720aac4fb09f2188c30d84f5002600f400d804d1f2a0bec0e881930c01048626c8994803700f430d804d0c02018c31181f90a4613e478784fb1e1a004c27a85d90035018e1128ec8809b188c27c84fb009a071401e862700c6186c2ec84f5197e148c78787151b4e006e1f080b900360c74123864f127e043c4a440b9928e26142db89f280c713e43138623007a13ec0638214809b0aec27a85d90c4e186c0e2862309f213ec01e804d00c624dc49a893b12720d8439284d50ab6388c4994063838a00f453184fb09f2188c15d861b0bb2189c27a804d1b4e0bec25a855705722132026c7151b4e0a7c02680b9045a0dc40aa806304fa1b6c329884880c7048453a865300c504861b88135021629ec53c81e70241055614f81551332136442a415586e208b4054827d17721b7436d86530e6236740dc8e9f064e267c4d181870c1a3b7205cc9b7017225ec4be897909aa1c943df897681730ddc0f38cf9179e06340548121139d013605c89b707520e540268372817308b41b88155073a0d7c05c839e82ab05541b6831f0e920e4a0aac371069e042c09081e703620d9c0aa81688577031c15d862713190b0e27a81c502bd0aee06381c50c4613e427d82e5065613d415d84b50aae0ae416142bb853e0b9415d82ef1b4e0bee0af828c85df1914172832b118622cc47888ff11ce08b403183fd0ca21d9a161c837110a2294448804d10990af6229877c842b085450c42bb85760c520e2c663002502ee199802b1bb5024e05d806b0f5501165b882bd0cb5004e02280930c4e188c30d84fb038a004c16182ef006e085421342ef867e08dc2cc8595079e17fa161c0450c4e004c0e284fb00ee00f414682fb0a490aee4c6832105de0c0402682ba80370d941d682c30645004e3128627096a011427d81c500ee0e8c30d80370126188c646831b007a373c396821500f2006c01584f5204a0594009434f86aa0d641bc834f009a0e0a1d1c1c50c3600dc02284fb0126189c311862500ee12d401e82150bb213d42d3831d03f602dc1c8431d8abe1efc18e40b7816e16dc0f389f8872313ec1cd89451292156c26a8f2912850c761d6898709aa2602123c377021632a45c98c93015218dc4fe4215931a253c520804d13f5071602284fb0c46179411d8ef509ea07140428e5b0d2e01ac2d3881c838b011427a85a70476179431186e1053a085440e41ab995618cc65440458c4e011430d89890626188c0e281ab03f21c5430041ab8c3606aa0e2c045048e188c30d8a2d03ce0712123c04511a2186c3318a310126189c3128989021604841bb81c5929606ae2268ef28243321417d8f951a9a18dc6a140458cc6186c18981ab0126189c31181c5131e290c123812109fe27f4026804512a1048630d86230c4a140c512831d024213244f5431d8c360116779804510d9071604986270c46189433a83ad06ca0c747798339067612d41cd81c503ce02dc01e431d808a0dba161c04d073506ae30d81ab0cc63ac4032822983960dba0d5c6630c36113475840938c4a0c7450981ab0c361894049843f0652246a049c6630356189c31284fb045201dc48d84fb063a189c311861b0c4a08dc3968eb1067e0c6c1838bdf087e17642d9879309ea1bbc6cd80ed082235b42098ead1c0235bc5a38b45012508a6466894706ee26120d5c6250c36112c21f85d90c4e188c4c28a17128e08a4161803d06ee06aa161c6230c4a285c225894704520c5c2d48645063a284c3138985003600f44f083a309f627ca0d5ca1b130a0c1c4b282c3093606ac28e855b053e0e4450a444d80ca2192225cef304860c7430d862514260c5c27a8a1109aa27840f0843e863b186c3128a470c4a0c5a016c44b00da04fc0168523097100b601684a5036d06be0d7831c805b112c036802c8897148c7ed444993ca0ebc33589ee888b0b5403d443f806e286221ec4f32002396c262414987ee05240234437871237441c641ab8b9e15ca003c007035509e600382788527001c149424b800e092a13fc00704fd004e00380128547001c151430f800e0c3a1a3c007068d10ce0038aa6885f001c3f54427800e195a212c0071ca10d36003834c8847001c4214353800e0d4a210c00708890a9600382a4878f001c1e343a7800e0e9a1aec00706b90d2e003834a868b001c1a24313800e0c4a20fc00709b904460038110859b001c16641b1800e06c21ddc00707751036003842e8807001c4894401800e31c21ffc0070f390fee003857687f3001c65a43f3800e1d621f6c00708f500e6003803887d7001c4b643e7800e158a1f1c0071e3d0f8600389d687b3001c74443d1800e21ca1dfc0071ce90d8e0038362877b001c49243af800e27b21d6c00713210ea6003897e873f001c4d2439d800e26821cdc00712a50e5600389d08727001c53b4383800e2a0a1bcc00712150dd60038a3286e7001c4e9436f800e21ba1b6c00715210d9e0038aa086cb001c5224361800e24f21afc00713350d660038ab486ab001c4d5434f800e256a192c0071379)))) (q (q (ReplayFast.packedGroup 6 0xaf62f483a6812b025400442bb8d7e0022159caab00110ac63598008855f102c004426f84de0022156c9db00110aae5b88008853f2db4004428f86160022103c20700110a0e72c800884fb137c0044247908a0022118ce4b001108be70f8008833b0674004422d91060022114c5e9057d08962f486ca844328fc004421d8c2e002210cc7ad0011085e6e88008842b3d0400442119e4e0022101cead001107fe0ff800883f70ca400441f99bc600220f4c569001104a6094800883cf1bf400441e3965e00220efc88b001107562aa800883a3125c00441cb881200220e1c1e30011070634e800883733e7400441b1888e00220d6c5e91df106ae7358008834739e4004419f8ee200220cdc5710011064e2b78008831b1774004418b8bb600220c3c5d7001105c62d9800882db16c400441678b5a00220a9c5e90af505261568008825b0acc00440e78bfe002205ec601001102a6279887f125e1ddc27a838d01ce04b405480bd0dce1f02054c347015208e45f2412d89e20c1c3bb892f09ea3cd4780878b0d6e21fc1c680e7015210cc147814b033e042c0964141886613646a3410994363cd4333831681fb29541cd40f1833231da064c7fb175d002600482d309b221aa04cc099062502761108216813703741ef40818da6020204bc1410191013e32081c2803708940a440118d9a0b8a004c01100120c4a008c01105a600245514011801213d41f34009812e288c008816700360a3c716861d098a165c2c9800909ea03c4172838d1b56129423182b70a4a211c0dd82ab0335006e0b384a508c600246ed86130145002600881c5001200440e2804f00360b4c1d384ed0495013e02784a508c60b54230861d0c860fd42be80510a49013e51180110c3a03f4279853f01e20b9401e8407038a013c08582d30526194c64e83c31481013e07e87a905a500464dc80fd143223541698011144603c417280fd09ea05c40848a2e8023002407882e50a26288c07e804f05a60e24152809d013613cc2528461080e0a4c1e487a9058e0b4c322810b1952329455e83c108da0f0c329864f0eea1dcc37f87870dda38fc76b87570a523b64178822f0462054c414801082130034084879081fb288c27e82d3149a19ac2788a2e81e3288c4c680f1149a0b4c310847081e313d451782d30cea18845244097809e2822008c2030021013e43584eb05a5006e7c18e4900360fdc53f401b812e013c724821f076611840a1801b0d59013e02780971c92087c1d9846102861a2a027cf83012e075407e804f1c3103be07780f1060505a65f08c95031a34320b1cfa10a4905560aa81630c360b8a0b3c61b0011058e0aa861b146a13944384155807a0dec0aa84770cba1c3a0aac66b0cde09d401e866b06f618841d641378382084416f4135921e0df449341338a3212ca08fc3e50505043e3338db081ff12b444183e681f71b3c20d84151605035e53583248193087416b4073827e051c038846303d224440f7402d8bb600b408880730a4a129c251805280e700b40888e8b1b9e06cc09f84f7001a0b741a2402d81f61b1403984f302be176c27b800d005a03241348dc101b62c9c7a040c989e6057c03980fb0d8a13dc006802d0bb62cbc573813f0d6206cc06480d70f421182016c02d026e2b9a07dc4f301120f1c11a816101f3135c13f407389e6057c2ed807300d601bc028805301120f1c18589a881a306b42518524819b166c556405b9fa239ac02d88990a4902e619483e68033211470c8018816f0e0400940ad951a27045d64099890a024e1148864801b0034430404d883e281402684eb083e0dd2026c04d06de219439a81df10be21c40f084da810f21c41e3804b06b90136092836e801b00341d3804b078e0036006804d09ea2192006c863001a2194026c36f012621ac02581ca801b0034049886b06de20dc42c864b00260e140258853010e21b2006c36f106e2164426822d06e20034431804d10ca13ec42e832f0ca20af2026c04d10b10036426836f10b213d4006409386de20dc42c85a30126219404c884d09f6217419784f510c50266049886500260dbc41b8859070a214c27a813510c5024e2f481df06dd00360068864810f1844087404b90b2012c426800310ca0136006836e80970ca41b7800310ca132c270841f019a216a00dc099008d004e009861b0c4e012c0d1801b009a059a00dc01b0652012c02680130c4e13d42f2861b0c4613e427d83d301260abc15881ad010e02b414e81f702c6149409f8ec914ba0d8c088877115ce351c09983ba815b006c025832901260ac427a87711eda0f42043c4f51e5e38ec07c83d08097012c04380930159021e00d86270bca188c27d806d00e6021c35e40ad8c4e186c01b898d149213e4203804d0026188c0b88427087e02dc0858e0f195218dc649404b809a189c23084f9080e186c01b80130c46012c0568dc3016f00dc4c68a4902e2109c21f810b035502b6524807307ea1494764817102d9012e026801b0c4e118c23084f9080e004c27a85e50c360ac402580711e91012e15882af065206b4025813f01fe0d0c11c80d102be062c07d404d8c4e013427c8ed50a46004c27a82fb0079013602680ad0dfa128c27a83d0815b006c27d84f501260a0c0d685b1094e0f42049c01b0bca186c31185ff023e180410c869e809b) (q (ReplayFast.packedGroup 6 0xf4083817b02fe368a083cbab0219014e096805b06fe041401e81c504f2010c0588369018209fc0898fa1093e3cf402984f1020d044e01e84f102260f2c0f98fc90582145a089c03d093e3f242958112825b14940584113802e08fa082c237020a00dc1174105806e071411b81c3078e03c607c823481630714387405b81e209cc0718237067e071401e80c10e1e016c13c8077008602c4171810509d607ba082c2e3006e1c3c04984ed04fe014c15940fd9c8207ba058c14b06fa02c40d0817b02c62dfa078c1c501e202e407e405b838a02e43878037046e0cfc060805b045e169a078c1c512aa071405c40e3838a0f1a060c1d706ae0304362805101c200dc06540e19eb61ac409f82dc819705c417d40c186ae023601b802a810f10ac0214073822605fc0c18c1a80af08dc1288b9b05c20052029c0470a4a036c0dd8462808f13c425184a5094e01cc0238057010e014c0ce80bd03fe061c2cc8257043e15fc1d28f8503a61f142334087894a00da039c523094e129425184f300e6129c25284a3098a165c01b805280e7130c01b805302e207440ce80bd0b321b9c06040578a46129c252803d09e213d4279824306823cbc023825b04ca098412990211bae01cc03380b9006e09e41e38043017a095c02b83571f4240d469b8059021a2e24174812c80af00f45cd80571a6e31ea039c75107e63aec07682f505bd011e25384a5094613146d5840f006e165c12380530f1d010627884a701c61314020806b007a148c252803501c2011c16b81ff01de061c1d280bb08cd011e02381870406163a023c4a51f7a38642c74041807a148c27a84f3094e129425184f1003610f402381e5008207f40c9821f044609e40ca8247058e033c02180e3176e2f345f48bc717222f9c5ee826d00620bac09583db07b2199c6fa4071807a3cbc5cd828c80970b9c15a4035992200a65f5808c802b00540db80350052057c0658029002a0c34025803504720d14000807102be13d41c4862105fa00dc163407185022a140af84f50712188401b828300e500d601480150c26012c11c8345000207b409c81b70a1a1b14542815f007a0184279830d05120f3401a8be51b0235f464d822b085a11bc1ee84ed072500d6009803d08c60734275842305c50056014804b007a08e400a8035068a01c409d8fc901da2e6c39182a10be60a22038c04b005208e400a834502be00f4038801309fe021c730813b1a222edc7e480f080e30504014815f009608e400a8345098600d4542803d029e398409d8fc91baa376c7d0835b020a32440388153007e0c0c143846105e6374c1db414f89e60fe20a0c029009608e400a8345006a06b46ed813a80bb05fc0c182ec806b00a402e818b031a1b9c01a80150472012c01e8345042604ec7e48c9080bb053c0258141006a005411c803d068a021c02e8d1114d2015c7738fb501cd053e0a0802902be130c01a80150472012c01e8345010e344402b81d105360acc58f85df08320fc20a0c029002a08e4025834502c604ee01e8a69003a04ec7738d37011b3e6c63b405d80960d1400a8239005200f47e480ed06b61c8c14c8213192100d600a804b002600d200ac66300ba00a400a815f098601fc1c581d105360284155828280bb01741c4806f8c4200da02ec029002a012c1a2823902be2e6c27a82f7010e362468b846300ba307a00ac04b047229a401480ed00960d1411c815b011a04146ed806f1f420d6c542883f1b1200540ec81410a4a012c1a28239010e091448f4141811a01a40378f7105761e642928098802b01bc0388c610282053c00a82f31d51053e12c8de50cca20d20a0cc6904ce0bcc0ee412d96a217841a88123019e0a9c6e286e50de604b41ed8c2502d2168467a412d9a1633cc1848c22805308e4014410f82fa05ac371402980520d1c025803d135217147e48ee7015901ee12381b8805308e40db812d0026199427a834700960184291850d00f600f4362800100d204e409f8ae716623b9c0a0838500520c04087402984e22b9c134828f042a05c42098b27083a167448883991406053c014412d836e0d1c025803d025a0004034813f15ce069c01b81fb033d069e09f852308c6000c00382a5029a337422c8c0c825b0d1c025838b0002084c09f8b8c821f18642f982708127141c030850a810f012c01e81a7077e012c007861b009628d4276810f0cd2187c22481610a11012e043812d0096003427c8092825b0034094c40309f20af2077c4c309ea077a02dc1710356016c094812d01dd077e0e8838a8283186c054c03d062a3cd40a089670e1e13cc43f85d1086600dc054818d07d60f1c16284ed14ce09fc11d81de862b02640a084f512cd002670b800880b7016c004402d805a0022068c0d10011006600c8008808b01140044313890a0022185ce9100110c1e21b8008817702ec004404b8096002204fc09f0011086e2f4821a84d717a4135426984d20022180c5e90e2d06462f48190832b065400440f781ee002217dc5e3001107860f08008852717a4149424b8bd2092a178cbbd0011071e0e380088007000c004402b805600220b0c1610011014e029800883930724004411b82360022177c5e90d7105be0b7800885cb1e4c004403b8076002216bc8a700110b4e2f4842e858f16ec00442bf95260022152c5e90549) (ReplayFast.packedGroup 6 0xacc11281910e3900a602184f3006a02dc016803d0da2159401480a7079e00dc02982ab067212ac1a58318805313cc01a86d10aca010c0ab80b7007a149480180530052041a021c061006a00b402180650a4a02347d04065805a00d403080430a46029c09f83d70d6211843158065012e0e9405e80c304d50196309813f0d62014405c80a4808722f427984c3016e00f415b83ff05b20b5431580430d8a03d429180a7027e0f5c0dd86b108aa02fc01b803189e60f4c286820700a601945e48bf117da2e4c5ef803104120f52032c053026a02cc4e282cd0cce04aa021c2b70c560b641ff88bd09e6056405b803d0a4a37a41f782c101d207c43738037042201062c7827f008604640c780fa806b057c27a802d022200541b1862d00e200f403280ed0e4613cc1ad806f05b6026401a838b098614946f48143006e034402080bc81332e6c0af8111107e0d8c0288523024e0f5c0ed84610b0a00dc2e680bc80df04441b1803d037e0be401a82050352084c0604065802a00b41b1815f09ea044416e84ab06220be409d86b11f0206a4291821308c608ac0f7402d80ca00b4310800f002a18b403780719dca22f416e406f80e200b40378621001e057c0328525008e00dc6f481fb01de00a400e4071805a188401b809e80df1884313870e805b189c032802d046e0cf2016c06500de00f4109838b0c4200b40388cd6805b188401e802d00e3053406b402d80ca01bc016838b0c42084c01e8037013213cc0cd8070805b0f8c310834d012600dc04c82350cce00b4269829680df01bc0fd40658c42064c310806f00ca027c007815f01fa07ec109838b0c5a2a1401e84f30a4a1b9c80780471bd20c1469b8c7b04f1027e007815f01fa00540fd838b0c5a20fc02886c5013e18ac0fa83031b9e3d6c06d80ca80cb01bc310800f007a0194098810f03f60e2c10980d7029a066c27980f88337014c7868ba8821f01bc310806500e300f4007813101ae053407c84f303f60e2c10982b9197a22f4038810e81f3024c11a827d01f1065613d84d3049636ac0de40cb82e20aac6d680ca832700dc1894189831a0ac2094c1250221026e31e809b017904960e883868193023c16f405d81b61dba014c03d06d229a47f0805d0051006e25a833e801b0dbc00d81250192003400141138006003a064c86d0cce006e006811310e1003609480c900190066292822d017a411400d801910f5060e00a81cf081901ce0c28073030602f20c2c525011237a2039c52500e617bc31d8c86830718ec292417f8cd20a8a093c12701c200547508eb1079d049e06f8dcf03760b743588147036e037c0dd80511f9e373c00a817f0c86118c0c18185038a08a4310804b057a0a94030891101e6049c6268bff185a312c275846f073a0bac61e4185802a00ec0b8819b02a60ec20c1c225000505fe0db801501be06ec6e78f65001e00dc053874b079e04c40d183c702f702a459c40a58a8e163419c4087814a021c1a44179856e29a20b1c9ef09da0b8a0adc4f30dce1312066c15309ea092c15284e9057902be362816302a6148c01e84f109ea13cc028815b1e1e05e409f84891eea02bc42386b1004a065c1c680cd040207dc2a9843082f3092c14982a5088205a20adc62102b505a60b48c5908ba36520b4c45908ae31520b1c3970989054e27a800302a5056e27a815383de09fc27483c6829f34d434c80bc82833cd44c78667075904f60888ae68273136427689e28243095409082a88263198c00940639eb6018c05e40fd89ea03f2096c61b04dd04760ea858e81fb071407e84fd0019046e6de82aa8227198c0e28625001a004c07e41058b26047c12340fd8c360c4a071c1a500a204e43588f0f1d820e34012823b0a3e0022064c1c50579031610582be8183014c5f2409f9e1e3b7c09c86b1013e0bfc19f80b9806e0aaa04fc1390366036c3588edf0aae00341688037013e0d8a043c69318f5020659682ec80870d2402180030c7617b40644043823a004c23c8349006e106413f82b303c6142a007c1c5001e010c1c6803703f501d620e805a801f038c060804301520c6c03a8087000204fc007803d046e004c05c833901022d14058c01301a901d607180870182000409f8069036e0144362806100ea00dc04fc247098a046a03ac061046e00dc0b8824705e2046c065815900ea04c413f84e903dd01d62df804309ea055c7928037017202f414f816f0a72031403a40878182010c18d80a901c600f411b800f00c2021c07e80b1020a01641998bb1030a060c58e8ccf00fe120c6ed84f5098601a41c68037013d0416773854b1bb603b4034810481fb00f40c48ee7125102c6058803d1bb603b403480fd020b10f478240fd80b20ccc0bf874e816300f42a58acb1dce0164667833302f21d3a043cfc9096a2b2a02dce311e4a142a021c1c5078e010c08281c50125014e0438278808707141e381c50182014c0f68001027e03f41f5804301e6118c0f7404380b60dfc082803d038a09e402180530182000405881ed1e1a04fc4448b8516f6118c0e684eb0c6e09d207ec0530182000405881ed007a071402d810504f20dfc0218f0d09e204fc23181ef01fa2e14275842080a7016c1bf8105007a071413c8043016200dc1b4812d00a613c4159821103ce0f2c1608047096e04f40f98333020f))) (q (q (ReplayFast.packedGroup 6 0x704035806d056e009c026861f007202840118021076e076c234803505bd00e6000801708fa07841834035809e02f2005c0010135002600f80130012100401c801f06c6012400984010012009c00080170326148c03180e3071a2b8c0a08035050a1ac400580430302301c1758bf6808709dc57a400b82e6002a01ac0270069002601385c100921c3c03e801f056e004c20080270002005c0308219071a0a3c022848d00121c9c47a82df02ce0f1200fc013067a009c09e80130002010c788816d2096020c1788017003e3b0403e803d067a0444183803f1745010e01385c48073000400b80db04320a3a009c00104d2010c00980270b361664000803905ca00540168057009636f416e405780020934155403980ae00b401c8363000208ec58d82aa80af16642ca8001002a08ec1e780e680730004016811b05b900b600080028027166c00080170072004c016800f03a202ac024c131032500b602485990b2a000401680df01cd00b6013802d056e0d8c11d87b3009716642ca800101cd00b6024804b0072009c0168ae68097036c7574049800209a4021c0270b8100e60c980170262010c75a8001026200e42cd8027002e0e1c094823d01a5010e2cd8001002e003c0924039802e0cc41c3823306c5004e2cc8595004e000415c801300a2039c06f824d0d020d8a013c0391b82009a01cc0270002005c01b8131007a045c030803900fa0a340218219071a08ec02288f900650116098816d00e9010e00b8117007a009c01b803900fa0a34098838880730004001803d0262005c00783891dce0a3201bc0371ff6000401c4037800204b2013c001004e078c02180371eae01ec7ed4043800204c41598092806f00041b5826f01fa187c28140278002009c1fd80fd1ff600dc01cc61f04dd00de01383fb098a00047ab8246804f0004001803700c2000400b8117007a009c2918247098a006401c8049002e045c021863700890126582817318dd0116631817315f5010e000801700c5009e01b8061002e045c01e80270032000412384c4806f01840988017022e00f47ab80270282042c084403382720b2426b83ae804f09040b5817d15e9006600b81210216278426b84ed06d9004e5c68175082d004600a840d05b9000600c8061006e004c0008011004e149402480430031009e00c80370026000400880611eea009c6e088470d8a031c02e8429015e0f42008c3d70309001e02e84288003001c0008013003236ac06640078026031c15284d30379000600c82c30032052c00980170002057c41f80eb007e13cc261801100660c3406680070b32022c7b6904b16aa015a019c01900c2005c25a803d0d823b9c0194011802600dc00c80110d82109400e4011802a1b147ad82ef01be033416e818318c1000600c8061002e000400880dd0536097c12d824f1e7a016c20e828b1d610046000801900c2005c25a8037007a00442928a69049212b42578e61086a10ec6a280d900be36441f640118002004c15280190296018400b81a10d8a0bbc0bf804504ba047c025805d08520334008405d87720ed419685850125012e01386c902ee0332022c12701c20d4a000c013054a00640308017096a052c01b8001066601cc0d0817f00ba1c7431e82dd00960d4c0798c330be6011202ec523066e0ccc03f805d1ec2029c6bb82630c860b740f5805a8003004c152801900c2005c25a814b007a0004773807f0066068406d80a702fe373c5c5872d0672012c6e380f3008a17cc61a8bfb03320b3a019c0670be60d22000c0370e3a18ec00c871d00260a940308017096a052c01b8525034205fc00081450066019402580f3008a17cc61a8bfb0e220ba418740658e5a0322022c017180613ac0d74033843617cc0b44001807a005c0008f810e5a18f430e82df14ba023c0d480b10521004e01b8019094a118c0098019006e022409f86b1002e018478784a5007a01443628dc1108e00042188197018e0e2439a86c70c3a045452b8ec50496058c33483bd062e024401985f30741004e00c8017008a004c0e280ea800f068400c803d00c2005c028817f0712001c149879f156e3c5c1694045803200dc0448dc100ca211c00b81a100c2052c0bf86c500a2129430e8115008a295c2c2816280cb006401b8089027e1ac472780c3088a1ce2022c01900c2024c25f8294808706541524019803200da016c33b022100a6282877b098d006630d83f8802f18840c98621006e006400b802d005204fc35886c500a204c412384c50126062c31582b0805b00b415b801500021b4419e803700d20112014c019002e148c028802d005200d4788904b01b600846e782df0202076c3838539075602f201ac0370262091c15f80f108c602ba014cf5b079e0b7477b8362802f006401680170b8a0d8c77b80b70b8201f40f980290079005e00c8061005a00f42ab801706c604444d4807d0159005e00c80b71dee005c01b8035020a056a00bc017016e006401688f9006b00dc021401780323bdc05b803d00c2155c00b823f005300dc02984f30051006601b8019006a02dc021c093005308740784019808613cc01a81570986018405b802d007a00a415b83ff0c5601942929003006e053c00c81651cc201dc07f8188803305642c7807d1f4e085c00c813680cb00b4315804300a2148c0538463019a) (ReplayFast.packedGroup 5 0x2c00380090c261cb4076813f0206115409780170596000401e8f570dde3e040db80510d8a06ec0f682ad0262018476480bf037202f4155833905b2004404980310282014c058855302a100460db84f30065002e0008003036d001e008800b005a001a008c009000203f40af400b836e0012003c00b000e04c40db4007801607b400b800900160b2c00a8001000e03b409f83d71f0211540c986ef00c200f46e08f5700a21b140af8a85071206ec23082bf019602f476480bf08ca3e340f48030800f002c0048001002e06dc02886c502be2a1418684f11d92118c008800702a5002e024800b0325001600b800507120014004801906b62e6c005800104de006c0104019800a002c000801704de006401f801d0d820d8c129801b82e2007a00cc017071200160008017000a004c005870f0002002400283330056002c00c8fa101c900660008005002e0864004836900160004014811d093d0016005870f0c3e0064002800900160004284850502c205640e580a102f1006600580050e1e00240008fa10c3e142428281b503960ada002c009000200ac19a872d001609bc30f80090002002c157816d0b1e09bc00b81550d8204cc002400b8012002c00c801b1736057c2928de9008e008600b803f06c6083a00dc0190012002c076801b030a008200dc03d003200240058017022e03b400080030dde003c29282270616010200cc0170712002c0048001014602ea005c0010006002a009c1fb0719002e00580090002005c00780130e4e01e453483ff066a006c72d80c5010a02d4279856d013a1b240b390610b560152009c00b00320024007801305ba0cd41ff83ed0002005c00d8061004200940ab80930c5e062c21a84390392380c1e281f88043018400480850002005c0ae86ef09e6398403b862f017a154c04a401b807a005c124848700350066005800f00260b7400483ed07fe006419a83410002005c369807d0b1e01e459e80cf0462104c0b681c300d200f46e4812300ce0d2404083e91a6e018406a820d005e04347988405010e394a00cc0090a9601f403c80690012005c01e8dc900b1004e00b831b01520adc1a58442801700240008017071200fc0af8061003a1b04261836300222d5400581870c5d0026004800103f6009c011800900261cd40988020802700d400480270e6a000401181310026005c030803d1e1e07ec1c780ab01ae05340cd8c6709e6070c00c40358002000c01140278002008c00481130029008e0db80368043009c00b80ab070e0ae200fc61f055d002600f80270e5e00b4004401f801200040018001002e007c0098401043200241b1828f01ba)) (q (ReplayFast.packedGroup 3 0xe3419980e1024e05241a5400b836e001c004800b002200b4007801905ba0cd4000814f05be005406f87b3014e1ac40a3801b0566118c0a9401b80020634003800f002e169c0ed816703621a3c2ce81050539006600a8009056e0d2c09340158022002c0038009000202f40db80150076088400c872d05be1734701849502a607b42304019800206dc15580070672044c15b40158022002c00b8009000e003c0538015056e0d2c0bd4015800e003c3628051036e000405e80110016002416f80151c0605bc24a815303da118a00ac015000206dc0988017036218ba00ac061036d00460008017036e01440018ec88017) (ReplayFast.packedGroup 2 0x68001000a07140034001800e0024000801700160ccc19b81b7002204c41c6800f0026000c16e82db108e03dc3e981c68027002c00b8001036e04c40094003800e0024005834b014e06dc30980110666000400b800302f5003e00380090016005c00081b70262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25734 : (runProg 6 (evenMask 217) (s25734,get4 s25734 0) p25734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s25734 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4474,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z5607 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z7044,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R u65 Z207 65),(R Z4851 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,Z5748,Z1157,Z1157⟩,⟨(R u123 Z2225 123),Z7197,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3341⟩,⟨⟨(R Z487 u78 78),(R Z5048 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u123 Z1387 123),Z6756,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u111 Z2444 111),Z7425,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3594⟩,⟨⟨(R u46 Z670 46),(R (R Z5431 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1592,Z6893,Z1592,Z1592⟩,⟨Z2717,Z7736,Z2717,Z2717⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z5625 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7073,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z279 u78 78),(R Z4890 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,Z5830,Z1186,Z1186⟩,⟨Z2272,Z7255,Z2272,Z2272⟩,Z3413⟩,⟨⟨Z546,(R (R Z5123 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1445 u96 96),Z6784,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u64 Z2474 64),Z7456,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3683⟩,⟨⟨Z758,Z5479,Z758,Z758⟩,⟨Z1734,Z6919,Z1734,Z1734⟩,(R u53 Z2754 53),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4746 u78 78) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,Z7120,Z2033,Z2033⟩,Z3098⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1234 u96 96),Z6455,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2321 u47 47),Z7300,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3472⟩,⟨⟨(R u68 Z586 68),Z5231,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z6824,Z1500,Z1500⟩,⟨(R (R Z2610 u113 113) u122 122),Z7576,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3732⟩,⟨⟨(R u65 Z840 65),Z5521,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,Z6941,Z1776,Z1776⟩,Z2805,Z4286⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,Z5684,Z1119,Z1119⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7176,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,(R u123 (R u111 Z3254 111) 123)⟩,⟨⟨(R Z384 u104 104),(R Z4999 u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6735,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u46 Z2362 46),(R Z7364 u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3543⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5341 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6856,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2671,(R Z7661 u104 104),Z2671,Z2671⟩,Z3789⟩,⟨⟨Z916,(R (R Z5589 u32 32) u96 96),Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z6986 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2845 117),(R (R Z4440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4496,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z5613 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z7056,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z214 65),(R Z4860 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,Z5766,Z1163,Z1163⟩,⟨Z2242,Z7227,Z2242,Z2242⟩,Z3355⟩,⟨⟨Z493,(R Z5053 u79 79),Z493,Z493⟩,⟨(R Z1415 u32 32),Z6766,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7435,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3620⟩,⟨⟨Z707,(R (R Z5436 u32 32) u96 96),Z707,Z707⟩,⟨(R (R Z1602 u79 79) u96 96),Z6902,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2731 53),(R Z7754 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4717,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z5631 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1976 u104 104) u110 110),Z7080,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z301,(R Z4898 u78 78),Z301,Z301⟩,⟨Z1209,Z5848,Z1209,Z1209⟩,⟨Z2282,Z7260,Z2282,Z2282⟩,Z3422⟩,⟨⟨(R u4 Z555 4),Z5134,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z6788,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7474 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3690⟩,⟨⟨(R Z779 u32 32),Z5492,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1743,Z6923,Z1743,Z1743⟩,(R u53 Z2762 53),(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4751 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R Z5647 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2052,Z7129,Z2052,Z2052⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z6718,Z1288,Z1288⟩,⟨(R u46 Z2350 46),Z7323,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3498⟩,⟨⟨(R u68 Z592 68),(R (R Z5239 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,Z6831,Z1508,Z1508⟩,⟨(R Z2634 u59 59),Z7588,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3738⟩,⟨⟨Z864,Z5531,Z864,Z864⟩,⟨Z1789,Z6950,Z1789,Z1789⟩,(R u53 Z2809 53),Z4324⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,Z5693,Z1124,Z1124⟩,⟨(R (R Z2188 u110 110) u122 122),Z7180,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u1 Z398 1),(R Z5009 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z6739,Z1347,Z1347⟩,⟨(R u46 Z2366 46),(R Z7386 u104 104),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3568⟩,⟨⟨Z655,(R (R Z5345 u32 32) u96 96),Z655,Z655⟩,⟨Z1553,Z6864,Z1553,Z1553⟩,⟨Z2693,Z7692,Z2693,Z2693⟩,Z3805⟩,⟨⟨Z938,(R (R Z5594 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1837 4),(R Z6995 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2859,(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4544,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z5617 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R Z7062 u104 104),Z1919,Z1919⟩,(R u57 Z2947 57)⟩,⟨⟨Z248,(R Z4872 u78 78),Z248,Z248⟩,⟨Z1172,Z5794,Z1172,Z1172⟩,⟨Z2263,Z7238,Z2263,Z2263⟩,Z3375⟩,⟨⟨Z517,(R (R Z5075 u32 32) u96 96),Z517,Z517⟩,⟨Z1423,Z6770,Z1423,Z1423⟩,⟨(R u64 (R u46 Z2466 46) 64),Z7444,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,Z3637⟩,⟨⟨Z713,(R (R Z5441 u32 32) u96 96),Z713,Z713⟩,⟨Z1659,Z6907,Z1659,Z1659⟩,⟨(R u117 Z2737 117),(R Z7785 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4734 u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5635 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2003 u47 47),Z7107,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3052⟩,⟨⟨Z306,(R (R (R Z4924 u32 32) u79 79) u96 96),Z306,Z306⟩,⟨Z1218,Z5860,Z1218,Z1218⟩,⟨Z2289,(R Z7281 u104 104),Z2289,Z2289⟩,Z3428⟩,⟨⟨(R u4 Z563 4),(R (R Z5209 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z6798,Z1475,Z1475⟩,⟨Z2582,Z7502,Z2582,Z2582⟩,Z3719⟩,⟨⟨(R Z784 u32 32),(R (R Z5511 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1752,Z6930,Z1752,Z1752⟩,(R u117 Z2782 117),Z4160⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4789 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1108,(R (R Z5651 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z7137,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z6722,Z1305,Z1305⟩,⟨(R u46 Z2354 46),Z7341,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3506⟩,⟨⟨Z609,(R (R Z5244 u32 32) u96 96),Z609,Z609⟩,⟨Z1518,Z6837,Z1518,Z1518⟩,⟨(R u123 Z2647 123),Z7638,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3756⟩,⟨⟨Z895,Z5540,Z895,Z895⟩,⟨Z1815,Z6971,Z1815,Z1815⟩,(R u53 Z2820 53),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,Z5709,Z1128,Z1128⟩,⟨(R (R Z2210 u47 47) u59 59),Z7186,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,(R u64 Z3272 64)⟩,⟨⟨Z440,(R Z5032 u79 79),Z440,Z440⟩,⟨(R Z1364 u59 59),Z6743,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u111 Z2428 111),Z7402,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3577⟩,⟨⟨(R u46 Z659 46),(R (R Z5351 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1567,Z6884,Z1567,Z1567⟩,⟨Z2703,Z7700,Z2703,Z2703⟩,Z3830⟩,⟨⟨Z954,(R (R Z5598 u32 32) u96 96),Z954,Z954⟩,⟨(R u68 Z1854 68),Z7004,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2878,(R (R Z4456 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z5621 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1939 46),Z7069,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2956 57)⟩,⟨⟨Z270,(R Z4881 u78 78),Z270,Z270⟩,⟨Z1179,Z5813,Z1179,Z1179⟩,⟨Z2267,Z7246,Z2267,Z2267⟩,Z3385⟩,⟨⟨(R Z541 u79 79),(R (R Z5117 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1441 u96 96),Z6780,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u64 (R u46 Z2470 46) 64),Z7451,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,Z3647⟩,⟨⟨Z722,Z5456,Z722,Z722⟩,⟨(R u65 Z1698 65),(R Z6911 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),(R Z7835 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4739 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5639 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2021 111),Z7113,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3072⟩,⟨⟨Z330,(R Z4952 u79 79),Z330,Z330⟩,⟨(R Z1230 u96 96),Z5871,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2293,Z7296,Z2293,Z2293⟩,Z3467⟩,⟨⟨(R u68 Z577 68),Z5214,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6819,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2602,Z7520,Z2602,Z2602⟩,Z3726⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5517 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1762,Z6937,Z1762,Z1762⟩,(R u117 Z2786 117),Z4244⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5664,Z1115,Z1115⟩,⟨(R u46 Z2149 46),(R Z7158 u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z6731,Z1331,Z1331⟩,⟨(R u46 Z2358 46),Z7355,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3536⟩,⟨⟨Z645,Z5309,Z645,Z645⟩,⟨Z1533,Z6846,Z1533,Z1533⟩,⟨(R Z2662 u113 113),Z7645,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3780⟩,⟨⟨Z911,Z5568,Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z6976 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2834 117),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4845 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,Z5727,Z1137,Z1137⟩,⟨(R u123 (R u111 Z2221 111) 123),Z7193,(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,(R u64 Z3281 64)⟩,⟨⟨Z464,(R Z5040 u79 79),Z464,Z464⟩,⟨(R u123 Z1376 123),Z6752,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R u111 Z2433 111),Z7414,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3587⟩,⟨⟨Z664,Z5420,Z664,Z664⟩,⟨Z1571,Z6889,Z1571,Z1571⟩,⟨Z2713,Z7716,Z2713,Z2713⟩,Z3854⟩,⟨⟨Z968,(R (R Z5603 u32 32) u96 96),Z968,Z968⟩,⟨(R u53 Z1874 53),Z7038,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2906 u104 104) u128 128),(R (R Z4464 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4476,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z5609 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R Z7047 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u65 Z208 65),(R Z4854 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5750,Z1158,Z1158⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7200,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,Z3351⟩,⟨⟨(R Z488 u78 78),(R Z5049 u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1388 u89 89),(R Z6758 u104 104),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z7428 u104 104),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3595⟩,⟨⟨(R u46 Z671 46),(R (R Z5432 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1594,Z6894,Z1594,Z1594⟩,⟨Z2718,Z7739,Z2718,Z2718⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5628 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7075,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z280 u78 78),(R Z4891 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),Z5835,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2279,Z7257,Z2279,Z2279⟩,Z3417⟩,⟨⟨(R u4 Z548 4),(R (R Z5124 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1446 u96 96),Z6785,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2487 111),Z7459,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3684⟩,⟨⟨Z759,Z5483,Z759,Z759⟩,⟨Z1735,Z6920,Z1735,Z1735⟩,(R u53 Z2755 53),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4748 u78 78) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z5644 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2038,(R Z7122 u104 104),Z2038,Z2038⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u4 Z339 4),(R Z4975 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z6713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2336 111),(R Z7301 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3475⟩,⟨⟨(R u68 Z587 68),(R (R Z5235 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,Z6827,Z1505,Z1505⟩,⟨(R (R Z2611 u113 113) u122 122),Z7579,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),Z5525,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6944,Z1782,Z1782⟩,Z2806,Z4290⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,Z5685,Z1121,Z1121⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7177,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨Z387,(R Z5000 u79 79),Z387,Z387⟩,⟨(R Z1340 u122 122),Z6736,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2363 46),Z7368,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3546⟩,⟨⟨(R Z650 u78 78),(R (R Z5342 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6858,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2677,Z7688,Z2677,Z2677⟩,Z3791⟩,⟨⟨Z922,(R (R Z5590 u32 32) u96 96),Z922,Z922⟩,⟨(R u4 Z1833 4),Z6990,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2846 117),(R (R Z4441 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4502,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5614 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z7057,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z218 65),(R Z4861 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,Z5770,Z1164,Z1164⟩,⟨Z2243,Z7228,Z2243,Z2243⟩,Z3357⟩,⟨⟨Z512,(R Z5054 u79 79),Z512,Z512⟩,⟨Z1418,Z6767,Z1418,Z1418⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7437,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3632⟩,⟨⟨Z708,(R (R Z5438 u32 32) u96 96),Z708,Z708⟩,⟨(R (R Z1603 u79 79) u96 96),Z6904,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2732 53),(R Z7757 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z5632 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z7083,Z1977,Z1977⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z302,(R Z4901 u78 78),Z302,Z302⟩,⟨Z1211,Z5849,Z1211,Z1211⟩,⟨Z2284,Z7263,Z2284,Z2284⟩,Z3424⟩,⟨⟨(R u4 Z557 4),Z5158,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,Z6791,Z1471,Z1471⟩,⟨Z2560,(R Z7477 u104 104),Z2560,Z2560⟩,Z3691⟩,⟨⟨Z780,Z5506,Z780,Z780⟩,⟨Z1744,Z6924,Z1744,Z1744⟩,(R u53 Z2763 53),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z5648 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2053,Z7130,Z2053,Z2053⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z6719,Z1299,Z1299⟩,⟨(R u46 Z2351 46),Z7333,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3501⟩,⟨⟨Z599,(R (R Z5240 u32 32) u96 96),Z599,Z599⟩,⟨Z1509,Z6832,Z1509,Z1509⟩,⟨(R Z2635 u59 59),(R Z7599 u104 104),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3739⟩,⟨⟨Z882,Z5535,Z882,Z882⟩,⟨Z1790,Z6952,Z1790,Z1790⟩,(R u53 Z2817 53),Z4344⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5695,Z1125,Z1125⟩,⟨Z2189,Z7181,Z2189,Z2189⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z415 65),(R Z5010 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z6740,Z1349,Z1349⟩,⟨(R u46 Z2367 46),Z7399,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3570⟩,⟨⟨(R u46 Z656 46),(R (R Z5348 u32 32) u96 96),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1564,(R Z6869 u104 104),Z1564,Z1564⟩,⟨Z2694,Z7695,Z2694,Z2694⟩,Z3806⟩,⟨⟨Z940,(R (R Z5595 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1838 4),Z6999,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u64 Z2868 64),(R (R Z4448 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5618 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z7063,Z1924,Z1924⟩,(R u57 Z2948 57)⟩,⟨⟨Z250,(R Z4876 u78 78),Z250,Z250⟩,⟨Z1176,Z5796,Z1176,Z1176⟩,⟨Z2264,Z7239,Z2264,Z2264⟩,Z3376⟩,⟨⟨Z518,Z5095,Z518,Z518⟩,⟨Z1424,(R Z6773 u104 104),Z1424,Z1424⟩,⟨(R u46 Z2467 46),Z7446,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3641⟩,⟨⟨Z716,(R (R Z5442 u32 32) u96 96),Z716,Z716⟩,⟨(R u1 Z1663 1),Z6908,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),Z7789,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4736 u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5636 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2014 111),Z7108,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u64 Z3069 64)⟩,⟨⟨Z317,(R Z4933 u79 79),Z317,Z317⟩,⟨Z1221,Z5864,Z1221,Z1221⟩,⟨Z2290,Z7285,Z2290,Z2290⟩,Z3430⟩,⟨⟨(R u4 Z564 4),Z5210,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R Z6800 u104 104),Z1476,Z1476⟩,⟨Z2585,Z7504,Z2585,Z2585⟩,Z3721⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5513 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1755,Z6934,Z1755,Z1755⟩,(R u117 Z2783 117),Z4162⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1110,(R (R Z5652 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z7140,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u46 Z3174 46) 64)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z6724,Z1310,Z1310⟩,⟨(R u46 Z2355 46),Z7343,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3527⟩,⟨⟨Z611,(R (R Z5245 u32 32) u96 96),Z611,Z611⟩,⟨Z1519,Z6839,Z1519,Z1519⟩,⟨(R u123 Z2648 123),Z7641,(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3763⟩,⟨⟨Z897,Z5557,Z897,Z897⟩,⟨Z1816,Z6972,Z1816,Z1816⟩,(R u53 Z2821 53),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4839 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5715,Z1129,Z1129⟩,⟨(R (R Z2212 u47 47) u59 59),Z7190,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,(R u64 Z3275 64)⟩,⟨⟨Z459,(R Z5033 u79 79),Z459,Z459⟩,⟨(R Z1367 u59 59),Z6746,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u111 Z2429 111),Z7404,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3583⟩,⟨⟨(R u46 Z661 46),Z5394,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1568,Z6885,Z1568,Z1568⟩,⟨Z2704,Z7703,Z2704,Z2704⟩,Z3835⟩,⟨⟨Z964,(R (R Z5599 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1859 68),Z7007,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u64 Z2879 64),(R (R Z4458 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1942 46),Z7070,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z275 u78 78),(R Z4882 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,Z5816,Z1180,Z1180⟩,⟨Z2268,Z7248,Z2268,Z2268⟩,Z3386⟩,⟨⟨Z543,(R (R Z5118 u32 32) u96 96),Z543,Z543⟩,⟨(R Z1442 u96 96),Z6781,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u64 Z2471 64),Z7453,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3649⟩,⟨⟨(R Z728 u47 47),Z5462,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6912,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u117 Z2751 117),(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4740 u78 78) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2023 111),Z7116,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u123 Z3086 123)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4953 u32 32) u79 79) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1231,Z5872,Z1231,Z1231⟩,⟨Z2294,Z7297,Z2294,Z2294⟩,Z3469⟩,⟨⟨(R u68 Z580 68),Z5217,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6820,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7555 u104 104),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3727⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5518 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1763,Z6938,Z1763,Z1763⟩,(R u117 Z2787 117),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,Z5670,Z1116,Z1116⟩,⟨Z2151,(R Z7161 u104 104),Z2151,Z2151⟩,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6732,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u46 Z2359 46),(R Z7356 u104 104),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3538⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5310,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1535,Z6848,Z1535,Z1535⟩,⟨Z2666,(R Z7646 u104 104),Z2666,Z2666⟩,Z3783⟩,⟨⟨Z913,Z5583,Z913,Z913⟩,⟨(R u4 Z1825 4),Z6980,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2835 117),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4846 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,Z5729,Z1151,Z1151⟩,⟨(R u111 Z2222 111),Z7194,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3325⟩,⟨⟨Z466,(R Z5042 u79 79),Z466,Z466⟩,⟨(R u123 Z1377 123),Z6753,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R u111 Z2435 111),(R Z7417 u104 104),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3589⟩,⟨⟨(R u46 Z665 46),Z5422,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1572,Z6890,Z1572,Z1572⟩,⟨Z2714,(R Z7721 u104 104),Z2714,Z2714⟩,Z3861⟩,⟨⟨Z969,(R (R Z5604 u32 32) u96 96),Z969,Z969⟩,⟨(R u53 Z1879 53),Z7041,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2907 u128 128),(R (R Z4466 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4486,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5610 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z7053,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z212 65),(R Z4855 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z5757,Z1160,Z1160⟩,⟨(R u111 Z2233 111),Z7218,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3352⟩,⟨⟨(R Z491 u78 78),(R Z5051 u79 79),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1396,Z6759,Z1396,Z1396⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7432,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3596⟩,⟨⟨(R u46 Z672 46),(R (R Z5434 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1597,Z6896,Z1597,Z1597⟩,⟨(R u53 Z2728 53),Z7743,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1973 u104 104),(R Z7076 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z281,(R Z4894 u78 78),Z281,Z281⟩,⟨(R Z1207 u32 32),Z5838,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2280,Z7258,Z2280,Z2280⟩,Z3418⟩,⟨⟨(R u4 Z551 4),(R (R Z5125 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z6786,Z1447,Z1447⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7462 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3686⟩,⟨⟨Z760,Z5486,Z760,Z760⟩,⟨Z1736,Z6921,Z1736,Z1736⟩,(R u53 Z2757 53),(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4749 u78 78) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R Z5645 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2044,Z7123,Z2044,Z2044⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z340 4),(R Z4978 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z6715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7302,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3493⟩,⟨⟨(R u68 Z589 68),(R (R Z5236 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z6829,Z1506,Z1506⟩,⟨Z2613,(R Z7582 u104 104),Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u65 Z849 65),Z5528,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6947,Z1787,Z1787⟩,(R u53 Z2807 53),Z4302⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,Z5689,Z1122,Z1122⟩,⟨(R (R Z2186 u105 105) u122 122),Z7178,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u1 Z389 1),(R Z5001 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6737,Z1341,Z1341⟩,⟨(R u46 Z2364 46),Z7381,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3547⟩,⟨⟨Z653,(R (R Z5343 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1551 u78 78),Z6861,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2684,Z7690,Z2684,Z2684⟩,Z3799⟩,⟨⟨Z926,(R (R Z5591 u32 32) u96 96),Z926,Z926⟩,⟨(R u4 Z1834 4),Z6992,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2847 117),(R (R Z4442 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4504,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5615 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z7058,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z219 65),(R Z4864 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,Z5772,Z1165,Z1165⟩,⟨Z2245,Z7229,Z2245,Z2245⟩,Z3359⟩,⟨⟨Z514,(R Z5056 u79 79),Z514,Z514⟩,⟨(R Z1419 u32 32),Z6768,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2454,(R Z7438 u104 104),Z2454,Z2454⟩,Z3633⟩,⟨⟨Z710,(R (R Z5439 u32 32) u96 96),Z710,Z710⟩,⟨(R (R Z1604 u79 79) u96 96),Z6905,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),Z7761,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4728,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5633 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z7097,Z1984,Z1984⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z303,(R Z4902 u78 78),Z303,Z303⟩,⟨Z1212,Z5852,Z1212,Z1212⟩,⟨Z2285,(R Z7266 u104 104),Z2285,Z2285⟩,Z3425⟩,⟨⟨(R u4 Z560 4),Z5169,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z6794,Z1472,Z1472⟩,⟨Z2576,Z7481,Z2576,Z2576⟩,Z3696⟩,⟨⟨(R Z781 u32 32),Z5508,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1749,Z6925,Z1749,Z1749⟩,(R u117 Z2780 117),Z4142⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1104,(R (R Z5649 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2055,Z7132,Z2055,Z2055⟩,Z3158⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z6720,Z1300,Z1300⟩,⟨(R u46 Z2352 46),Z7334,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3503⟩,⟨⟨Z602,(R (R Z5242 u32 32) u96 96),Z602,Z602⟩,⟨Z1510,(R Z6833 u104 104),Z1510,Z1510⟩,⟨(R Z2639 u59 59),Z7600,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3741⟩,⟨⟨Z885,Z5538,Z885,Z885⟩,⟨Z1813,Z6961,Z1813,Z1813⟩,(R u53 Z2818 53),Z4360⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,Z5699,Z1126,Z1126⟩,⟨Z2191,(R Z7182 u104 104),Z2191,Z2191⟩,(R u64 Z3269 64)⟩,⟨⟨(R u65 Z418 65),(R Z5011 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6741,Z1358,Z1358⟩,⟨(R u46 Z2368 46),Z7400,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3574⟩,⟨⟨Z657,(R (R Z5349 u32 32) u96 96),Z657,Z657⟩,⟨Z1565,(R Z6872 u104 104),Z1565,Z1565⟩,⟨Z2697,Z7698,Z2697,Z2697⟩,Z3809⟩,⟨⟨Z941,(R (R Z5596 u32 32) u96 96),Z941,Z941⟩,⟨(R u68 Z1848 68),Z7002,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u64 Z2876 64),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1935 46),Z7066,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2949 57)⟩,⟨⟨Z251,(R Z4879 u78 78),Z251,Z251⟩,⟨Z1177,Z5809,Z1177,Z1177⟩,⟨Z2265,(R Z7242 u104 104),Z2265,Z2265⟩,Z3382⟩,⟨⟨Z535,(R (R Z5102 u32 32) u96 96),Z535,Z535⟩,⟨Z1435,Z6774,Z1435,Z1435⟩,⟨(R u64 (R u46 Z2468 46) 64),(R Z7447 u104 104),(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,Z3642⟩,⟨⟨Z717,Z5446,Z717,Z717⟩,⟨(R u65 Z1689 65),Z6909,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),(R Z7803 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4737 u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5637 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u111 Z2018 111),Z7109,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z328 u79 79),(R Z4935 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1224,Z5866,Z1224,Z1224⟩,⟨Z2291,Z7294,Z2291,Z2291⟩,Z3462⟩,⟨⟨(R u4 Z566 4),Z5211,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,Z6809,Z1481,Z1481⟩,⟨Z2598,(R Z7506 u104 104),Z2598,Z2598⟩,Z3722⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5514 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1760,Z6935,Z1760,Z1760⟩,(R u117 Z2784 117),Z4178⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4802 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,Z5655,Z1113,Z1113⟩,⟨Z2136,(R Z7146 u104 104),Z2136,Z2136⟩,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R Z6725 u104 104),Z1326,Z1326⟩,⟨(R u46 Z2356 46),Z7351,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3530⟩,⟨⟨Z615,(R (R Z5246 u32 32) u96 96),Z615,Z615⟩,⟨Z1520,(R Z6842 u104 104),Z1520,Z1520⟩,⟨Z2649,Z7643,Z2649,Z2649⟩,Z3775⟩,⟨⟨Z899,Z5563,Z899,Z899⟩,⟨Z1817,Z6973,Z1817,Z1817⟩,(R u53 Z2822 53),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4841 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,Z5720,Z1134,Z1134⟩,⟨(R (R Z2215 u47 47) u59 59),Z7191,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,(R u64 Z3276 64)⟩,⟨⟨Z461,(R Z5035 u79 79),Z461,Z461⟩,⟨(R u123 Z1374 123),Z6748,(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨(R u111 Z2430 111),(R Z7405 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3585⟩,⟨⟨(R u46 Z662 46),(R (R Z5418 u32 32) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1569,Z6886,Z1569,Z1569⟩,⟨Z2709,(R Z7706 u104 104),Z2709,Z2709⟩,Z3837⟩,⟨⟨Z966,(R (R Z5600 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z7025 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2892,(R (R Z4460 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z7071,Z1957,Z1957⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z276 u78 78),(R Z4887 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,Z5819,Z1181,Z1181⟩,⟨Z2269,Z7250,Z2269,Z2269⟩,Z3390⟩,⟨⟨(R Z544 u79 79),(R (R Z5119 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1443 u96 96),Z6782,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2472,Z7454,Z2472,Z2472⟩,Z3651⟩,⟨⟨(R Z729 u47 47),Z5472,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1712,Z6915,Z1712,Z1712⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4742 u78 78) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2026 u104 104),Z7118,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u123 Z3087 123)⟩,⟨⟨(R Z333 u79 79),(R Z4958 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1232 u96 96),Z6197,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z7298,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u68 Z581 68),Z5220,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6821,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7567,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3729⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1764,Z6939,Z1764,Z1764⟩,(R u117 Z2788 117),Z4266⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,Z5680,Z1117,Z1117⟩,⟨(R u46 Z2154 46),Z7165,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3211⟩,⟨⟨(R u68 Z372 68),(R Z4991 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6733,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u46 Z2360 46),Z7357,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3539⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5327 u32 32) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1544,(R Z6850 u104 104),Z1544,Z1544⟩,⟨Z2667,Z7647,Z2667,Z2667⟩,Z3786⟩,⟨⟨Z914,(R (R Z5587 u32 32) u96 96),Z914,Z914⟩,⟨(R u4 Z1827 4),Z6982,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2836 117),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4847 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,Z5730,Z1153,Z1153⟩,⟨(R u123 Z2223 123),Z7195,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3337⟩,⟨⟨Z476,(R Z5044 u79 79),Z476,Z476⟩,⟨(R u123 Z1385 123),Z6754,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u111 Z2439 111),Z7423,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3591⟩,⟨⟨(R u46 Z667 46),Z5423,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1573,Z6891,Z1573,Z1573⟩,⟨Z2715,Z7734,Z2715,Z2715⟩,Z3866⟩,⟨⟨Z970,(R (R Z5605 u32 32) u96 96),Z970,Z970⟩,⟨(R u53 Z1885 53),Z7042,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2908 u104 104),(R (R Z4468 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4490,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5611 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z7055,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z213 65),(R Z4857 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,Z5761,Z1162,Z1162⟩,⟨(R u123 (R u111 Z2234 111) 123),(R Z7221 u104 104),(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,Z3353⟩,⟨⟨(R Z492 u78 78),(R Z5052 u79 79),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1398,Z6764,Z1398,Z1398⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7434,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3613⟩,⟨⟨Z706,(R (R Z5435 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1601 u96 96),Z6901,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2729 53),Z7752,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z5630 u32 32) u96 96),Z1018,Z1018⟩,⟨(R (R Z1974 u104 104) u110 110),Z7077,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z290,(R Z4895 u78 78),Z290,Z290⟩,⟨(R Z1208 u32 32),Z5847,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2281,(R Z7259 u104 104),Z2281,Z2281⟩,Z3420⟩,⟨⟨(R u4 Z554 4),(R (R Z5126 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R Z6787 u104 104),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7472,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3689⟩,⟨⟨Z762,Z5488,Z762,Z762⟩,⟨Z1738,Z6922,Z1738,Z1738⟩,(R u53 Z2760 53),(R Z4112 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4750 u78 78) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z5646 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2050,Z7128,Z2050,Z2050⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z6716,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2349 46),Z7305,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3495⟩,⟨⟨(R u68 Z590 68),(R (R Z5238 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z6830,Z1507,Z1507⟩,⟨Z2623,Z7586,Z2623,Z2623⟩,Z3737⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5529,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1788,Z6949,Z1788,Z1788⟩,(R u53 Z2808 53),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,Z5691,Z1123,Z1123⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7179,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u1 Z392 1),(R Z5008 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z6738,Z1346,Z1346⟩,⟨(R u46 Z2365 46),(R Z7383 u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3550⟩,⟨⟨Z654,(R (R Z5344 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6863 u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2691,(R Z7691 u104 104),Z2691,Z2691⟩,Z3803⟩,⟨⟨Z935,(R (R Z5592 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1836 4),Z6994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2848 117),(R (R Z4444 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R Z5616 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z7059,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z228,(R Z4866 u78 78),Z228,Z228⟩,⟨Z1169,Z5788,Z1169,Z1169⟩,⟨Z2248,Z7236,Z2248,Z2248⟩,Z3373⟩,⟨⟨Z515,(R (R Z5060 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1420 u32 32),Z6769,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2465 46),Z7439,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3635⟩,⟨⟨Z711,(R (R Z5440 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1605 u79 79),Z6906,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u53 Z2736 53),Z7771,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z3973 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4733 u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5634 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1998 u47 47),Z7098,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u123 Z3050 123)⟩,⟨⟨Z304,(R Z4903 u78 78),Z304,Z304⟩,⟨Z1215,Z5855,Z1215,Z1215⟩,⟨Z2287,Z7276,Z2287,Z2287⟩,Z3427⟩,⟨⟨(R u4 Z561 4),(R (R Z5195 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z6796,Z1473,Z1473⟩,⟨Z2581,Z7501,Z2581,Z2581⟩,Z3718⟩,⟨⟨(R Z783 u32 32),(R (R Z5509 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1750,(R Z6926 u104 104),Z1750,Z1750⟩,(R u117 Z2781 117),Z4150⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,(R (R Z5650 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z7135,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u46 Z3170 46) 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z6721,Z1302,Z1302⟩,⟨(R u46 Z2353 46),(R Z7337 u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3505⟩,⟨⟨Z603,(R (R Z5243 u32 32) u96 96),Z603,Z603⟩,⟨Z1517,Z6834,Z1517,Z1517⟩,⟨Z2645,Z7633,Z2645,Z2645⟩,Z3743⟩,⟨⟨Z888,Z5539,Z888,Z888⟩,⟨Z1814,Z6962,Z1814,Z1814⟩,(R u53 Z2819 53),Z4368⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,Z5705,Z1127,Z1127⟩,⟨Z2198,Z7183,Z2198,Z2198⟩,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z424 65),(R Z5027 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u59 59),(R Z6742 u104 104),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u46 Z2369 46),Z7401,(R u46 Z2369 46),(R u46 Z2369 46)⟩,Z3575⟩,⟨⟨Z658,(R (R Z5350 u32 32) u96 96),Z658,Z658⟩,⟨Z1566,Z6876,Z1566,Z1566⟩,⟨Z2699,(R Z7699 u104 104),Z2699,Z2699⟩,Z3823⟩,⟨⟨Z942,(R (R Z5597 u32 32) u96 96),Z942,Z942⟩,⟨(R u68 Z1853 68),(R Z7003 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u64 Z2877 64),(R (R Z4454 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4612,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z7068,Z1937,Z1937⟩,(R u57 Z2955 57)⟩,⟨⟨Z254,(R Z4880 u78 78),Z254,Z254⟩,⟨Z1178,Z5812,Z1178,Z1178⟩,⟨Z2266,Z7243,Z2266,Z2266⟩,Z3384⟩,⟨⟨(R Z540 u79 79),(R (R Z5115 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1436,Z6777,Z1436,Z1436⟩,⟨(R u46 Z2469 46),Z7448,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3644⟩,⟨⟨Z719,Z5452,Z719,Z719⟩,⟨(R u65 Z1692 65),Z6910,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2744 117),Z7810,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u111 Z2020 111),(R Z7112 u104 104),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4939 u32 32) u79 79) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1229 u96 96),Z5870,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2292,Z7295,Z2292,Z2292⟩,Z3465⟩,⟨⟨(R u68 Z574 68),Z5213,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z6818,Z1487,Z1487⟩,⟨Z2599,Z7510,Z2599,Z2599⟩,Z3725⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5516 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1761,Z6936,Z1761,Z1761⟩,(R u117 Z2785 117),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4809 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,Z5661,Z1114,Z1114⟩,⟨(R u46 Z2147 46),Z7150,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z6726,Z1328,Z1328⟩,⟨(R u46 Z2357 46),Z7353,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3531⟩,⟨⟨Z644,Z5308,Z644,Z644⟩,⟨Z1531,Z6843,Z1531,Z1531⟩,⟨(R u123 Z2659 123),Z7644,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3778⟩,⟨⟨Z908,Z5564,Z908,Z908⟩,⟨Z1818,Z6975,Z1818,Z1818⟩,(R u117 Z2833 117),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4842 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5723,Z1135,Z1135⟩,⟨(R u111 Z2220 111),Z7192,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u64 Z3278 64)⟩,⟨⟨Z462,(R Z5038 u79 79),Z462,Z462⟩,⟨Z1375,Z6749,Z1375,Z1375⟩,⟨(R u111 Z2432 111),Z7412,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3586⟩,⟨⟨Z663,Z5419,Z663,Z663⟩,⟨Z1570,Z6888,Z1570,Z1570⟩,⟨Z2710,Z7707,Z2710,Z2710⟩,Z3840⟩,⟨⟨Z967,(R (R Z5601 u32 32) u96 96),Z967,Z967⟩,⟨(R u68 Z1864 68),Z7037,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2898,(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4650,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z7072,Z1969,Z1969⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z277,(R Z4889 u78 78),Z277,Z277⟩,⟨Z1182,Z5821,Z1182,Z1182⟩,⟨Z2271,(R Z7251 u104 104),Z2271,Z2271⟩,Z3412⟩,⟨⟨(R Z545 u79 79),(R (R Z5120 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1444,Z6783,Z1444,Z1444⟩,⟨(R u64 Z2473 64),(R Z7455 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3682⟩,⟨⟨(R Z731 u47 47),Z5473,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1729,Z6917,Z1729,Z1729⟩,Z2753,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4743 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z7119,Z2032,Z2032⟩,(R u123 Z3088 123)⟩,⟨⟨Z334,(R Z4964 u79 79),Z334,Z334⟩,⟨(R Z1233 u96 96),Z6453,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2302 46),Z7299,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3471⟩,⟨⟨(R u68 Z583 68),(R (R Z5222 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6823 u104 104),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2609 u113 113),Z7568,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3730⟩,⟨⟨(R u1 Z814 1),(R (R Z5520 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z6940 u104 104),Z1770,Z1770⟩,(R u117 Z2789 117),Z4274⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,Z5683,Z1118,Z1118⟩,⟨Z2177,Z7173,Z2177,Z2177⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u68 Z377 68),(R Z4998 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6734,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u46 Z2361 46),Z7360,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3540⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5340 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6851,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2668,Z7650,Z2668,Z2668⟩,Z3787⟩,⟨⟨Z915,(R (R Z5588 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1828 4),Z6983,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4849 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,Z5745,Z1155,Z1155⟩,⟨Z2224,(R Z7196 u104 104),Z2224,Z2224⟩,Z3339⟩,⟨⟨Z482,(R Z5047 u79 79),Z482,Z482⟩,⟨(R u123 Z1386 123),Z6755,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R u111 Z2441 111),Z7424,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3593⟩,⟨⟨(R u46 Z668 46),Z5429,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1590,Z6892,Z1590,Z1590⟩,⟨Z2716,(R Z7735 u104 104),Z2716,Z2716⟩,Z3868⟩,⟨⟨(R u4 Z973 4),(R (R Z5606 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z7043,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2909 u104 104) u128 128),Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25734 ok25734)
