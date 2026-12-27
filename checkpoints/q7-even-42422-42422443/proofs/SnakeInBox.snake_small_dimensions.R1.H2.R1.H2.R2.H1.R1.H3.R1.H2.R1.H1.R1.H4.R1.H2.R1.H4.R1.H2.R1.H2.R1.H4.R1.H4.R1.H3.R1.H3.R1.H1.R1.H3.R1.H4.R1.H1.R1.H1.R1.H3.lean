import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35021 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539301) (lf 1153049058291286042) (lf 155655)) (node (lf 11745435815) (lf 1144040758250029158) (lf 11745435815) (lf 11745435815)) (node (lf 11953940559313576148996) (lf 9372080991117006307372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389501005) (lf 1135043453861691488) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 113254932381703) (lf 8560081975002093977638) (lf 1812045835)) (node (lf 130304007577741) (lf 138546787024924) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 6442975284) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986798679) (lf 124807724400708) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 963865986829303854) (lf 8117540284307098763344) (lf 5570256915)) (node (lf 12550824099) (lf 139646433361948) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 8486466146488078221370) (lf 16577667287) (lf 16577667287)) (node (lf 141304358953151) (lf 140753059471464) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 51131384569869) (lf 139646432968709) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 1035914782559698974) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 1026933971449659468) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 1153035863346249742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3482023) (lf 846777895753318456) (lf 1597579)) (node (lf 11342766245) (lf 86865713807388) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 95662612414510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1144050653250650224) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 86870478716958) (lf 7010609521500759752752) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 6442975260) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 1135020364117164084) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 1022438072698765348) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 47830836371475) (lf 5100699655) (lf 47830836371475) (lf 47830836371475)) (node (lf 16577454265) (lf 783713204097630238) (lf 16577454265) (lf 16577454265)) (node (lf 14564384969) (lf 9371981919621785370682) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1044923083876270092) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282391) (lf 138547391594572) (lf 105014166282391) (lf 105014166282391)) (node (lf 95507501207548606221221916) (lf 9372062969021915398174) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266394278) (lf 1144039658134208588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 7674584206371291693076) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3375485) (lf 990896382364319806) (lf 319495)) (node (lf 11745468587) (lf 927836086473162780) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 927837188266770478) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 1022399588314824718) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590043142) (lf 86870479208478) (lf 7674701319752812838968) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 963883575726948380) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912791167120) (lf 1144040757645852724) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302812229816) (lf 1044959919931719728) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805780631) (lf 138547525812276) (lf 10805780631) (lf 10805780631)) (node (lf 66524816023605) (lf 837756399626174494) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761487) (lf 1035941170838618176) (lf 1761487) (lf 1761487)) (node (lf 3211535) (lf 1153042460281896972) (lf 3211535) (lf 3211535))) (node (node (lf 88521290481808) (lf 117656804655190) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705567) (lf 8412553061706957799468) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117020816129425608) (lf 1026933972255146062) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 891800697216483350) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187975) (lf 86870478536732) (lf 7674593222366639472676) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 1026916379263352860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 1116988373153480750) (lf 13893197963) (lf 13893197963)) (node (lf 8121131061) (lf 124805308399638) (lf 8121131061) (lf 8121131061))) (node (node (lf 5436219409) (lf 1026915279751708679) (lf 1153035866567475262) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 126450683084828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960776175764) (lf 927843783054819386) (lf 120960776175764) (lf 120960776175764)) (node (lf 141304224653501) (lf 1022431477776384068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671579283) (lf 1144016568994218042) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 86867861667870) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401323098192) (lf 139646433230912) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277083) (lf 140748226936846) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 138547525812320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 8412679162496524402732) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941675) (lf 1117010363386036310) (lf 1941675) (lf 1941675)) (node (lf 3424599) (lf 1153049058022850582) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 855774099891798052) (lf 286739)) (node (lf 8486285992611741450374) (lf 138547391594608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 927837185984856110) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 9371981942711529554020) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 8926265372) (lf 1153025969352065062) (lf 10403029131)) (node (lf 130304812884109) (lf 927843783054671900) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 139646432968756) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2040055) (lf 124809335013468) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 1153042465382170712) (lf 10403111059)) (node (lf 33538930286613) (lf 6420241643651337650206) (lf 33538930286613) (lf 33538930286613)) (node (lf 16577650887) (lf 9371909862027747311674) (lf 16577650887) (lf 16577650887)) (node (lf 1153061708850118846) (lf 720657313635139596) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 17044242358287) (lf 113258757996620) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 1144001175227203614) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 1026938369496236108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359023) (lf 720658413683654676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 990893083829436472) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 86867861291036) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 95665028333614) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114718415) (lf 1022399588180606988) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 86870478913566) (lf 7674728336952530599984) (lf 774698310208405636)) (node (lf 34637770711055) (lf 136347495432220) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 1117010363385823284) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 936839988602601510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777031044749778950) (lf 117656670355508) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12013854871) (lf 86865713987614) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 9372062984415078187066) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 7231916387398939181068) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 963883579015348302) (lf 12819112095) (lf 12819112095)) (node (lf 138551150198956) (lf 8412499018511429255212) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908841) (lf 136347495825484) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 7674692292762348781588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3473789) (lf 990899680899203140) (lf 1368199)) (node (lf 11745452195) (lf 1035922479140667420) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 9298122879135705120814) (lf 14027399365) (lf 14027399365)) (node (lf 811059) (lf 936826794463068174) (lf 811059) (lf 811059))) (node (node (lf 113811198828687) (lf 1134993976576671774) (lf 7674701321951836094524) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 113257214492700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027391120) (lf 1144050653250650164) (lf 14027391120) (lf 14027391120)) (node (lf 1024123) (lf 1022424879901212728) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 102263641702458) (lf 12416393365) (lf 12416393365)) (node (lf 11511308769138242289688) (lf 86866519392286) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1695903) (lf 1144027563506122816) (lf 1695903) (lf 1695903)) (node (lf 3178773) (lf 720658413281001486) (lf 3178773) (lf 3178773))) (node (node (lf 88521290481808) (lf 117656670568534) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325179) (lf 927836086473326636) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 1117005965339525198) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 1044923084547358742) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 95660598853639) (lf 8560081973902582349860) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 1135002771930857500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 9372080992216517935150) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980582645) (lf 1022431474689376278) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940559) (lf 94567060602924) (lf 7674737355146901635140) (lf 14026940559)) (node (lf 97318524526737) (lf 139646433230876) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761367) (lf 102262098198586) (lf 1761367) (lf 1761367)) (node (lf 1153060609204256988) (lf 1044959921408114758) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 113258757996608) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 1144001175227039774) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 1144039658134208576) (lf 1876195) (lf 1876195)) (node (lf 3490079) (lf 1153012773601722382) (lf 3490079) (lf 3490079))) (node (node (lf 774711505958748292) (lf 139647037456480) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187619047669808) (lf 1135001672419639340) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1859787) (lf 1035953265466703968) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 855771900465889306) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 140748629737510) (lf 1335429)) (node (lf 3825541159) (lf 1135043454465704056) (lf 3825541159) (lf 3825541159)) (node (lf 56630687883331) (lf 837765193303277614) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523751535) (lf 9372063007504822370404) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 126452897726492) (lf 1153035864956862502) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1035930175722176540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 125351037075508) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 1022413883442593828) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 774706004842872862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1116994970223116346) (lf 1777753) (lf 1777753)) (node (lf 141304291885304) (lf 720660612170072076) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1288063580369010710) (lf 9060483148) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 68723839311925) (lf 9298185920734395400222) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273252903) (lf 1144031961552699468) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 828750302298963988) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3408249) (lf 936852087324147772) (lf 565253)) (node (lf 15637815465) (lf 1116979577059786780) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 963865983540887598) (lf 5973286983) (lf 5973286983)) (node (lf 13577312605488510992464) (lf 1022418279878557708) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 963857190736281630) (lf 1153030368069730352) (lf 1171471)) (node (lf 97318524510375) (lf 117653516156956) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 126450683084852) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641238713) (lf 1022420481317765168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7895918115861830975622) (lf 125351036878855) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096216887446) (lf 86868935213086) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1663131) (lf 6443073600) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 113257214492677) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244527) (lf 94562295382060) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273498665) (lf 963883576398102606) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 8117504222524730900500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598021) (lf 3383707) (lf 972891879459455056) (lf 598021)) (node (lf 1417261) (lf 1144008871808172060) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 95665028595758) (lf 15638077641) (lf 15638077641)) (node (lf 2007219) (lf 124805308383252) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581174406) (lf 94566925893676) (lf 7969930291925018607676) (lf 7600842271574581174406)) (node (lf 26941189365801) (lf 117654187327516) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836757) (lf 963872580610555962) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050675347548) (lf 1022424880169648188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14564139161) (lf 102263641866298) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1026907583170478110) (lf 1531963) (lf 1531963)) (node (lf 17114521759) (lf 1117010363385823296) (lf 17114521759) (lf 17114521759)) (node (lf 3293461) (lf 828750301896310798) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 125353386082400) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 1135001672419377196) (lf 12819226783) (lf 12819226783)) (node (lf 892971) (lf 1026938369496318038) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 1153024868766679062) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253521) (lf 9060122652) (lf 8560118002699601379364) (lf 1253521)) (node (lf 103915460059301) (lf 5100699676) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 963872580610506804) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072821) (lf 1022431474957811738) (lf 2072821) (lf 2072821))) (node (node (lf 11879587985) (lf 95666437521454) (lf 1153042464039993412) (lf 11879587985)) (node (lf 97318457409680) (lf 1135032458745249820) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 7896134307331279798330) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139544861982818492) (lf 972891876976427088) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 33537051025429) (lf 6442975239) (lf 33537051025429) (lf 33537051025429)) (node (lf 855787295844155546) (lf 8486430102297896402974) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1876069) (lf 1144040757645852736) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1153022669206519822) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284316102788) (lf 1117018059967332359) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5570601027) (lf 9150611975841031946284) (lf 5570601027) (lf 5570601027)) (node (lf 1941613) (lf 1144039658134208608) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1044923084815794202) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 936845490254381104) (lf 1335431)) (node (lf 7046766629) (lf 774706000279355420) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 837765195719196718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 9298276032309361573990) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 139646903238684) (lf 7674674293757002055728) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1144016568389681180) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040730831) (lf 139646433067060) (lf 16040730831) (lf 16040730831)) (node (lf 66527500640313) (lf 1022425978070679588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931263069331460) (lf 102263641554996) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416606375) (lf 783713200876404766) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769417) (lf 9371972912422530613306) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 855771899526365196) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 8926396492) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 1116979577060458526) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777095) (lf 138546787385420) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 972865490375082004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3506553) (lf 882809991307231294) (lf 1613957)) (node (lf 3959791659) (lf 94561490010140) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 7896134300734210031662) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488242360368) (lf 1022435872064864268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43433863667727) (lf 86870479077406) (lf 1153040263674527792) (lf 43433863667727)) (node (lf 97318524477583) (lf 7516815388) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 139646433230900) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303956054201) (lf 1022431476434206768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410069) (lf 136348368306228) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 837756397210255390) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332555702301) (lf 138546787221568) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260685) (lf 1153025967607234572) (lf 3260685) (lf 3260685))) (node (node (lf 10671546511) (lf 1135020364721520718) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956079) (lf 1144008871808237612) (lf 69823350956079) (lf 69823350956079)) (node (lf 108807751456828358694338600) (lf 113257214640206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 792721505414152214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3506559) (lf 140751985180760) (lf 335897)) (node (lf 33538393350181) (lf 95662612267036) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214723) (lf 9371972905825460846638) (lf 5302214723) (lf 5302214723)) (node (lf 135256306630834) (lf 1022424877485293588) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 3288473615) (lf 94566926254124) (lf 1153042463503122492) (lf 3288473615)) (node (lf 62126769446957) (lf 1117010363385823260) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832672917) (lf 102262098100282) (lf 14832672917) (lf 14832672917)) (node (lf 114852565098911132447113276) (lf 936853182742134846) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 32437539397643) (lf 102263641997370) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550600218) (lf 1134993975837982750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323098192) (lf 126450683084864) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 936836692953399310) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 9060614240) (lf 1351717) (lf 1351717)) (node (lf 1144019321196232862) (lf 1144008871808434220) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 109412288176133264657432618) (lf 1135024762163822678) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490127) (lf 8117504223624242528278) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646745) (lf 8926003228) (lf 7674728330355460833316) (lf 1646745)) (node (lf 97318390243469) (lf 125351036878876) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 1144016568389681204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121147495) (lf 124806382223408) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 95666571935790) (lf 1153035867104346182) (lf 1204243)) (node (lf 3959857203) (lf 1135033558256893980) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 9150512904345811009594) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141374) (lf 140752723771472) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 51131384569883) (lf 8926396480) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 9371873817837565493278) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678076773038304280612) (lf 1135043453861691456) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7674728318260832927758) (lf 3227943) (lf 3227943))) (node (node (lf 10846892702916925472774) (lf 1144039658738401380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1613893) (lf 9371981911925203976236) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 1144040757645852768) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 7674701303260138422298) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 792723705108496420) (lf 155659)) (node (lf 127005338427555) (lf 136347495825413) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907571876035) (lf 837765192095268910) (lf 125907571876035) (lf 125907571876035)) (node (lf 8389500973) (lf 1144050653250650208) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812062219) (lf 113258757996572) (lf 1153018272770555942) (lf 1812062219)) (node (lf 103915460010125) (lf 139646432870428) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 126450682822708) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114800375) (lf 124807858618438) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 95666437881902) (lf 1153040265822011472) (lf 10134659219)) (node (lf 12550824083) (lf 1135043453861691420) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 963872582355566650) (lf 14564384919) (lf 14564384919)) (node (lf 17249067247) (lf 720654015100207116) (lf 17249067247) (lf 17249067247))) (node (node (lf 10478164998020038606868) (lf 139646903238720) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064504349) (lf 86868935573534) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497435301) (lf 1117005965339246668) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 1153040261392826382) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3506545) (lf 855785095008075832) (lf 1335443)) (node (lf 11879653543) (lf 86866519113756) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 927837185984954414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 1144052852273938544) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 86870344597534) (lf 1153024870511509552) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 125351036977180) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 1144027563506122804) (lf 13893165199) (lf 13893165199)) (node (lf 141303956299993) (lf 1044959919126413348) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256524826167014998022) (lf 9060319284) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416508055) (lf 9297942726354516951070) (lf 12416508055) (lf 12416508055)) (node (lf 16711885015) (lf 1116994970223247418) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 140748226920460) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 138547525812300) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 9372080983420424912926) (lf 139100906021037) (lf 139100906021037)) (node (lf 8781695141208057757862) (lf 126451354222668) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 7674638249566820237332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3391869) (lf 1044939577892864062) (lf 581639)) (node (lf 11611234467) (lf 963864884028997660) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 9298086850338686091310) (lf 14027399367) (lf 14027399367)) (node (lf 958515) (lf 124805308334094) (lf 958515) (lf 958515))) (node (node (lf 113811198713999) (lf 1116979577932939294) (lf 7674728341350577111096) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 113256140750876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791167120) (lf 136347495825460) (lf 114912791167120) (lf 114912791167120)) (node (lf 9187586568371679461560) (lf 140749300326448) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393367) (lf 139646903238708) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119897) (lf 9150422816960100646942) (lf 66524279119897) (lf 66524279119897)) (node (lf 2089175) (lf 113257214492736) (lf 2089175) (lf 2089175)) (node (lf 3244303) (lf 1153049057351761932) (lf 3244303) (lf 3244303))) (node (node (lf 88521290481808) (lf 1026938371710943318) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216607263) (lf 9150422824656682041388) (lf 69823216607263) (lf 69823216607263)) (node (lf 1117020816129425576) (lf 9371972923417646891086) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260743) (lf 936836693490270230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 94567060045852) (lf 6789194542823244169252) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1035923578652311580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 1135002771931398190) (lf 1663171) (lf 1663171)) (node (lf 8389566565) (lf 1022408384944848918) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956877) (lf 1026915282100977708) (lf 1153040264614051902) (lf 9731956877)) (node (lf 91882494582086001678942224) (lf 7516979228) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134155184308372) (lf 963872580610654266) (lf 134155184308372) (lf 134155184308372)) (node (lf 141304224522429) (lf 1022435875822960708) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 102815008776331) (lf 8926101568) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 86868935409694) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 1035953265466703936) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 7674584203072756809742) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 139646433230853) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 1026915279752134700) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1958115) (lf 1135024762163953750) (lf 1958115) (lf 1958115)) (node (lf 3473751) (lf 792721505682587674) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 936838893184614436) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 138547525812336) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 95663954493486) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484269) (lf 1117018059967430756) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 6442680327) (lf 7674728331454972461094) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 963872580610506780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551566) (lf 113254932774964) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114783975) (lf 127558583844968) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 1035923580867362862) (lf 1153049062720471132) (lf 12013723795)) (node (lf 31339638464533) (lf 774706001621647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 1026922976333529146) (lf 14430036119) (lf 14430036119)) (node (lf 141304359002361) (lf 7231790286609372577804) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 34636696870935) (lf 117656670355532) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860061) (lf 8486529181489698734110) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003056068993060733092) (lf 117655261069388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 720660612706942996) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106501) (lf 3473779) (lf 140749837697080) (lf 106501)) (node (lf 12416524453) (lf 1026907583170199580) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1135002771931004974) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 124805308317708) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174300680324) (lf 927828393583034398) (lf 8117450194722365145136) (lf 79174300680324)) (node (lf 91277957943850287122169894) (lf 138546787123228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1135024762163740724) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303956283609) (lf 1044959919260631078) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10671546515) (lf 8926265396) (lf 10671546515) (lf 10671546515)) (node (lf 16577454247) (lf 86866519293982) (lf 16577454247) (lf 16577454247)) (node (lf 1117012018962432152) (lf 9372080998813587701818) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3211529) (lf 7674638245168773726220) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 113258623926350) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198956) (lf 9297942734051098345516) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243941) (lf 138546787516492) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309885) (lf 1153024868632461332) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1630343) (lf 3506557) (lf 936857584882286662) (lf 1630343)) (node (lf 12550791339) (lf 94565516541980) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 9371909855430677545006) (lf 14564270277) (lf 14564270277)) (node (lf 111830139851395718072385586) (lf 1022431474152505358) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 1144001175697211422) (lf 1153025970828460092) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 1117005965339246620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 1144052852273938484) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 936849884207251512) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 927843786880041018) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 927828389891932190) (lf 16711622825) (lf 16711622825)) (node (lf 2089119) (lf 117654187327552) (lf 2089119) (lf 2089119)) (node (lf 3195157) (lf 1153003977508569102) (lf 3195157) (lf 3195157))) (node (node (lf 10805772432) (lf 1135024762768031830) (lf 10805772432) (lf 10805772432)) (node (lf 105015911243935) (lf 963864884029161516) (lf 105015911243935) (lf 105015911243935)) (node (lf 1117020815994978472) (lf 1135020364117442638) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 140748227002390) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253509) (lf 95666571690012) (lf 1153018272636338212) (lf 1253509)) (node (lf 97318390292645) (lf 1144009971319816220) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 102258876825652) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712114405) (lf 1044959918186889238) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 1116987274514333740) (lf 1153030369411907652) (lf 10805715085)) (node (lf 797232803100295312) (lf 1035953265466703900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 1116994970222952506) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609204256956) (lf 140752723689542) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12550627467) (lf 117656670355520) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 7896134291938117009438) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 126451354222656) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 7674638246268285353998) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 1035953267547095140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452080) (lf 1144008871808598060) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1859755) (lf 125351842578528) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 891800697484918810) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 828759099197292592) (lf 1597573)) (node (lf 7046766631) (lf 1135043454599921784) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 7600896323561772761134) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 1117019159479058534) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 9060614172) (lf 1153040263003439142) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 102262098051100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 126450682921012) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 1022418281489170468) (lf 2023655) (lf 2023655))) (node (node (lf 83417800140907063963435012) (lf 1144009971790233646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 9371720695450234617886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 1135009369001033786) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059068) (lf 792721504743063564) (lf 17249059068) (lf 17249059068))) (node (node (lf 1288063580369010702) (lf 125353251864652) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738221912093) (lf 1035914783230836766) (lf 35738221912093) (lf 35738221912093)) (node (lf 108203214782563847118798918) (lf 125351037239372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 846764700808478740) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3424633) (lf 972880884343177276) (lf 1155205)) (node (lf 15637881001) (lf 1134993975837704220) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 95663954690094) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992432) (lf 1022424876948422668) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 25840603766799) (lf 86867861291013) (lf 8117504237917893689392) (lf 25840603766799)) (node (lf 105015240155307) (lf 6443073564) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412305) (lf 7516979252) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641107641) (lf 1022424879364341808) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1677910037) (lf 126452763508788) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 1134993975837884446) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14765605018) (lf 125351037075520) (lf 14765605018) (lf 14765605018)) (node (lf 3178765) (lf 1153024868095590412) (lf 3178765) (lf 3178765))) (node (node (lf 10671579279) (lf 113258624057422) (lf 10671579279) (lf 10671579279)) (node (lf 35738356244511) (lf 927836086473228332) (lf 35738356244511) (lf 35738356244511)) (node (lf 66528037642343) (lf 963883577471844430) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 1153035863748902932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 204817) (lf 3408255) (lf 990906277968969808) (lf 204817)) (node (lf 26941055131661) (lf 95661001654300) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 1116988373153349678) (lf 15638143177) (lf 15638143177)) (node (lf 2023651) (lf 1022407285298987028) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574514024582) (lf 94566926090284) (lf 8117504244514963456060) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 1026938369496236060) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449541) (lf 102261024358458) (lf 16443449541) (lf 16443449541)) (node (lf 14020088513050675347516) (lf 1044959920737026108) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1035914782559436830) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114456223) (lf 1135024762163740736) (lf 17114456223) (lf 17114456223)) (node (lf 3162391) (lf 846764700405825550) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 126452763508832) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 1144008871808335916) (lf 17114325167) (lf 17114325167)) (node (lf 909355) (lf 1035945568885276758) (lf 909355) (lf 909355)) (node (lf 3408207) (lf 1153025968278323222) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384593) (lf 102263507337244) (lf 7674692301558441803812) (lf 1384593)) (node (lf 95119232770189) (lf 113254932578332) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 102261024309300) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007269) (lf 140752723329050) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 837765197262700590) (lf 1153049061109858372) (lf 14027071633)) (node (lf 97318457376912) (lf 1144039658134208540) (lf 97318457376912) (lf 97318457376912)) (node (lf 47834326425623) (lf 927843784262795322) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 1022438075651555408) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069845) (lf 9060483136) (lf 51129237069845) (lf 51129237069845)) (node (lf 846779546229620890) (lf 927828392173748254) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 64328477483045) (lf 136347495825472) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309861) (lf 1153024868229808142) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1117018060974129252) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 9298185928430976794668) (lf 13356277955) (lf 13356277955)) (node (lf 7584194661) (lf 126451354222688) (lf 7584194661) (lf 7584194661)) (node (lf 3473761) (lf 140748227035162) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 972874287273410608) (lf 1597575)) (node (lf 3825606697) (lf 783713199668314140) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 9150422825756193669166) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 9372063008604333998182) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 139647037456412) (lf 8117396151526836600880) (lf 1155085)) (node (lf 34637904994347) (lf 5100797980) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027448463) (lf 963883575726948404) (lf 14027448463) (lf 14027448463)) (node (lf 13872496543863466164312) (lf 936838889090973732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83572884127876) (lf 8926003252) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416606359) (lf 783713201681711134) (lf 12416606359) (lf 12416606359)) (node (lf 12691792317210438467608) (lf 1035930176393625658) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195139) (lf 882793497290637324) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 9060614220) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 1134993975838375966) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 139646433230924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 990879888884596756) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3539321) (lf 891817190561988670) (lf 1105927)) (node (lf 3959808043) (lf 837764092583575580) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 927837187193028654) (lf 5973352521) (lf 5973352521)) (node (lf 13577312604388730732592) (lf 1022438071088152588) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81604190059559036492267526) (lf 1026907585385365534) (lf 7010609525898806263864) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 136347495530524) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 125351842578484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 936845487771353136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 136347495333895) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 7600896314765679738910) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725987057693) (lf 139646433067072) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 1153029266142167052) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1135020364855738446) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956063) (lf 837764092986343468) (lf 69823350956063) (lf 69823350956063)) (node (lf 136904835916005) (lf 1117005965339394126) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 828750302433181718) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598041) (lf 3539327) (lf 1044956070567280732) (lf 598041)) (node (lf 26941055082509) (lf 927837185984806940) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 1035923579323858990) (lf 5302214667) (lf 5302214667)) (node (lf 2007157) (lf 936830092997951508) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 94567060471852) (lf 1153049060572987452) (lf 5435957263)) (node (lf 62125695672337) (lf 1135024762163740700) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443482261) (lf 1116994970222854202) (lf 16443482261) (lf 16443482261)) (node (lf 141304224719069) (lf 140750239850558) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404098780955983101962) (lf 1116994971229945914) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 94905178115550791936065562) (lf 1144001175226941470) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556802136) (lf 7516979264) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326231) (lf 972865489972428814) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 136348368306272) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356260921) (lf 927836087681400876) (lf 35738356260921) (lf 35738356260921)) (node (lf 1958125) (lf 1144031961552781398) (lf 1958125) (lf 1958125)) (node (lf 3539279) (lf 1153035863883120662) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1646761) (lf 9060220956) (lf 1153030367264423972) (lf 1646761)) (node (lf 130304007577765) (lf 126450682724380) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 5100798004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147479) (lf 124806919094328) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 927837189676056622) (lf 1153040265150922822) (lf 1543675923)) (node (lf 1532083) (lf 1144040757645852700) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713690646) (lf 9298086856935755857978) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1720444884832075838) (lf 140751448006736) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537050976269) (lf 9060614208) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 963857188119035934) (lf 35738222026797) (lf 35738222026797)) (node (lf 107598678076771388835266596) (lf 1144050653250650176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 1153029266276384782) (lf 3260711) (lf 3260711))) (node (node (lf 88859811084653856798556166) (lf 126452763590758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530236715075) (lf 1116987273641852972) (lf 55530236715075) (lf 55530236715075)) (node (lf 8389501029) (lf 136347495825504) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 1153025968546758682) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 828752502127525924) (lf 286731)) (node (lf 15503515811) (lf 136347495825415) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 95661807009838) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 1144052852273938528) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885902347) (lf 117656804573212) (lf 8560118003799113007142) (lf 2885902347)) (node (lf 130304812884133) (lf 102258876825628) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 7516717108) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 124808529707088) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 95666572099630) (lf 1153042464845299792) (lf 10403094675)) (node (lf 33538930286643) (lf 1144050653250650140) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 9150548933142830039098) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067199) (lf 7674485122781442850828) (lf 17249067199) (lf 17249067199))) (node (node (lf 10478164998020038606860) (lf 139646432968711) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570860085) (lf 1116979577060327454) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 1144027563506122828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 1153042460416114702) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3539313) (lf 936849888300892216) (lf 1597587)) (node (lf 12416524455) (lf 927828389891653660) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 963865983540789294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 1022395190134030348) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 86870478815262) (lf 7674701315354766327856) (lf 81000834017453136398098436)) (node (lf 25841409253391) (lf 126450682822684) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714383) (lf 117654187327540) (lf 16040714383) (lf 16040714383)) (node (lf 141303956299961) (lf 140752723410980) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84023517438318590189256710) (lf 113258623778868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577405079) (lf 9371729702649489375262) (lf 16577405079) (lf 16577405079)) (node (lf 14564384921) (lf 1135009369001164858) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 7674584201973245181964) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 139646903238732) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685099180) (lf 7600842279266732589100) (lf 12685099180) (lf 12685099180)) (node (lf 9076843046387410583718) (lf 1117019159478976588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 1153018271562596372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171591) (lf 3416479) (lf 140750240350270) (lf 1171591)) (node (lf 12550774955) (lf 94564442800156) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 963865984212058158) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 1022413881966198798) (lf 974947) (lf 974947))) (node (node (lf 96217938911371) (lf 1116979578067157022) (lf 8560226100085774745656) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 1026933971449659420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027440272) (lf 138546787516468) (lf 14027440272) (lf 14027440272)) (node (lf 9445854497302006923448) (lf 140752723509296) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14563877015) (lf 102263641604154) (lf 14563877015) (lf 14563877015)) (node (lf 11511056563710483300376) (lf 9297996769550045495326) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761439) (lf 1117005965339246656) (lf 1761439) (lf 1761439)) (node (lf 3260687) (lf 720657313769357326) (lf 3260687) (lf 3260687))) (node (node (lf 10805821592) (lf 1035945570965700694) (lf 10805821592) (lf 10805821592)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 1049465172316979368) (lf 1035941171509903438) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 972865490509299734) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384583) (lf 95660598853637) (lf 7674638258362913259556) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 95665028186140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1144009971320356910) (lf 1663115) (lf 1663115)) (node (lf 8389566517) (lf 1022424877619511318) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715087) (lf 94566926385196) (lf 1153042463637340222) (lf 10805715087)) (node (lf 91882494649641645356941328) (lf 136347495694364) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134154915709076) (lf 102261024456762) (lf 134154915709076) (lf 134154915709076)) (node (lf 139104664395965) (lf 1044959921273897028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671579275) (lf 9060319296) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648923) (lf 1116979577060163614) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 125351842578496) (lf 827491) (lf 827491)) (node (lf 3359007) (lf 1153011674090078222) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565667) (lf 139646903238752) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441187619047702584) (lf 94565516967980) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1958091) (lf 1144031961552912470) (lf 1958091) (lf 1958091)) (node (lf 3178841) (lf 828750302701617178) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 855775199403425830) (lf 1138821)) (node (lf 2751782949) (lf 139646903238768) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 1035923578652360750) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1144039658134306916) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 9060483100) (lf 1153030367398641702) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 102261024309276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758518798) (lf 117653516156980) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114783959) (lf 17181728928) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 95666438012974) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 774706003769131038) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1035930175722487866) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291885304) (lf 7674512144379207122956) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 34636696870927) (lf 117656804573260) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 1026907583976079390) (lf 35738221977645) (lf 35738221977645)) (node (lf 9003074083391570215076) (lf 1117010363385823308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 738678309751390228) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3252619) (lf 855787294031331388) (lf 172037)) (node (lf 15637749925) (lf 1035914782559158300) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 1144009971319963694) (lf 4899528773) (lf 4899528773)) (node (lf 16040714415) (lf 1022407284762116108) (lf 16040714415) (lf 16040714415))) (node (node (lf 94567463469188) (lf 927828393717252126) (lf 1153029268558086192) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 139646432968732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1144031961552699444) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956283577) (lf 140752723427366) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 9060483124) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 927828389891833886) (lf 16577454231) (lf 16577454231)) (node (lf 1810635) (lf 113254932774976) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 8117360102938608271372) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031895) (lf 113258758144078) (lf 105014032031895) (lf 105014032031895)) (node (lf 16912982188) (lf 9371729710346070769708) (lf 16912982188) (lf 16912982188)) (node (lf 66527500755045) (lf 139646433361996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 1153025968144105492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139271) (lf 3539325) (lf 990900780410830918) (lf 139271)) (node (lf 11745452171) (lf 1116987273641295900) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1026916379263762478) (lf 15638012101) (lf 15638012101)) (node (lf 2023669) (lf 1044959917650018318) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 1144001175831429150) (lf 1153029269363392572) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 1135020364117164060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 102259682181178) (lf 14832836805) (lf 14832836805)) (node (lf 1007675) (lf 140752723574840) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 963857187447767070) (lf 16711622809) (lf 16711622809)) (node (lf 17114521807) (lf 1035945568885194816) (lf 17114521807) (lf 17114521807)) (node (lf 3227925) (lf 720660612304289806) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 140200551866543) (lf 94564442964012) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 1144027563506401358) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 1153018271696814102) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 8925904924) (lf 7674674287159932289060) (lf 1384581)) (node (lf 103915728511147) (lf 102258474123292) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 102259682132020) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 124805308432410) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 8560226106682844512324) (lf 11879456909)) (node (lf 97318457409704) (lf 125351842578460) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106587159) (lf 1135009369000869946) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609204125884) (lf 972891875365814352) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 837756402512576650) (lf 6442975237) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221098) (lf 927828391100006430) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859779) (lf 1117019159478976576) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1153018271159943182) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 125353251962980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 1663147) (lf 1117018059967332448) (lf 1663147) (lf 1663147)) (node (lf 3375457) (lf 936836693758705690) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 846773497706807344) (lf 1138823)) (node (lf 3288670245) (lf 1144050653720461432) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 7896044228741662457902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210991) (lf 1135033558256975974) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 136348502523932) (lf 1153042462026727462) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 1116994970222805020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 7516815412) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023639) (lf 1022420480512458788) (lf 2023639) (lf 2023639))) (node (node (lf 10182728842672787832836) (lf 1144009971924451374) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025196665124454420) (lf 783713200071098398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1144016568389992506) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059064) (lf 828750301762093068) (lf 17249059064) (lf 17249059064))) (node (node (lf 1288063580368977934) (lf 126452763508812) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 68723839311917) (lf 9150620975343705309214) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 7516979276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 855771900063236116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3449251) (lf 990895282852692028) (lf 1220741)) (node (lf 1400875) (lf 1144001175226662940) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1135002771931103278) (lf 5436416069) (lf 5436416069)) (node (lf 111225344864161882050265136) (lf 1022425976460066828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 43433863553039) (lf 86870344859678) (lf 8560226095687728234544) (lf 43433863553039)) (node (lf 97318524510351) (lf 125351037075484) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 136347495694388) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956185305) (lf 1022425978875985968) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825410071) (lf 8926396468) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 1144001175226843166) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810525) (lf 126450682921024) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7674701295563557027852) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 113257214492679) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956091) (lf 1026915279751774252) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243913) (lf 9371909873022863589454) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 1153049057888632852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335889) (lf 3441023) (lf 1044949473497514064) (lf 335889)) (node (lf 24741897609229) (lf 837765192095219740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1135002771931267118) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 1022418280415428628) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 927836090298646572) (lf 1153035866433257532) (lf 1187857)) (node (lf 62125695688749) (lf 1035945568885194780) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564237461) (lf 1026922976333267002) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675216444) (lf 140752723607612) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 32437673631771) (lf 1026922978682372154) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 86868935311390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652339712158) (lf 1144031961552699456) (lf 139652339712158) (lf 139652339712158)) (node (lf 3211543) (lf 855771899660582926) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 126452897726560) (lf 12013838499) (lf 12013838499)) (node (lf 17114325151) (lf 963864884029259820) (lf 17114325151) (lf 17114325151)) (node (lf 811051) (lf 117655261151318) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 1153030366324899862) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646737) (lf 102263641554972) (lf 1153024869706203172) (lf 1646737)) (node (lf 103915460059277) (lf 117653515960348) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 102262098051124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 124805576917028) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 95666437619758) (lf 7969930297422576746566) (lf 14027202705)) (node (lf 97318323159184) (lf 126451354222620) (lf 97318323159184) (lf 97318323159184)) (node (lf 65426780905495) (lf 8486430117691059191866) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141422) (lf 1044959922079203408) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537051025421) (lf 125353251864640) (lf 33537051025421) (lf 33537051025421)) (node (lf 855786745484361882) (lf 9150512888952648220702) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 138546787516480) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 7674701296663068655630) (lf 3162407) (lf 3162407))) (node (node (lf 56628003282983) (lf 1135032459349426276) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729795) (lf 9371972904725949218860) (lf 13624729795) (lf 13624729795)) (node (lf 8389533805) (lf 1117019159478976608) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 1153018271965249562) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 990888685782925360) (lf 1204363)) (node (lf 7046832169) (lf 86864908501020) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 9297996778346138517550) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 9372081023002843512934) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 783713205641134110) (lf 8560118009296671146032) (lf 42334217805837)) (node (lf 26941189349391) (lf 113254932676636) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 113256140750900) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543863466164280) (lf 936838890701586468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 5100699653) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 7600842271570151194654) (lf 12819308711) (lf 12819308711)) (node (lf 12691900403601495359512) (lf 9150620990736868098106) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227907) (lf 936836692819181580) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 136348368306252) (lf 10805829787) (lf 10805829787)) (node (lf 68723570810909) (lf 1144001175227334686) (lf 68723570810909) (lf 68723570810909)) (node (lf 135805189808295) (lf 1035953265466703948) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 1044923084413141012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3187075) (lf 936853186835775550) (lf 122887)) (node (lf 3959775267) (lf 94562295316508) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 8412643134799017001006) (lf 7047094345) (lf 7047094345)) (node (lf 974965) (lf 1044959917515800588) (lf 974965) (lf 974965))) (node (node (lf 81605370651179753903570950) (lf 1035914784774340638) (lf 7674692312553558081592) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 138546787221532) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 1144039658134208564) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445854497302812360920) (lf 1022435874480783408) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5973155865) (lf 136348502523956) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 837756398552432670) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 963883575726948416) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326221) (lf 8117504218126684389388) (lf 3326221) (lf 3326221))) (node (node (lf 12819095695) (lf 1144027564110495822) (lf 12819095695) (lf 12819095695)) (node (lf 34638576082975) (lf 7896044227642150830124) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608659657) (lf 1135020364117311566) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342661) (lf 846764700942696470) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 139647037456389) (lf 140752253616220) (lf 598057)) (node (lf 33538393350157) (lf 963865983540641820) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 9298194936729743179822) (lf 13893198019) (lf 13893198019)) (node (lf 8389599349) (lf 1044959918052671508) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473613) (lf 1026915279751708677) (lf 1153030369009254462) (lf 3288473613)) (node (lf 62126769446953) (lf 1144031961552699420) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443285653) (lf 1135009369000771642) (lf 16443285653) (lf 16443285653)) (node (lf 141304224719037) (lf 140752723623998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10404224882845061103626) (lf 1135009369605242938) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124557991190806554) (lf 927828389892030494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556802128) (lf 136347495694400) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195163) (lf 990879888481943566) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 136348502524000) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356260913) (lf 8412643133699505373228) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941731) (lf 9371972927815693402198) (lf 1941731) (lf 1941731)) (node (lf 3244369) (lf 1153040261929697302) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7379454317793767374980) (lf 9060319260) (lf 1153035864822644772) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 7516618780) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 113254932676660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800679) (lf 124807187529788) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 927837189810274350) (lf 1153042464174211142) (lf 1812111379)) (node (lf 1466531) (lf 136347495825436) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 9371873833230728282170) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 140752723837016) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51129237020685) (lf 138547391594560) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 963857189192777758) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132933) (lf 1144052852273938496) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 1153030365788028942) (lf 3309863) (lf 3309863))) (node (node (lf 10847144904496058220550) (lf 1117019160485757030) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 1135001672419770412) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 138546787516512) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 8117504225823265783834) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548875) (lf 3424615) (lf 846766900637040676) (lf 548875)) (node (lf 15503581351) (lf 136348502524016) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 95662612316206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 9298194966416557129828) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 6442680325) (lf 1153024869840420902) (lf 9597722763)) (node (lf 130303739076749) (lf 102259682131996) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551622) (lf 138546787123252) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16712130775) (lf 124809066578008) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1026916381478387758) (lf 1153049061915164752) (lf 12013707411)) (node (lf 33538930286629) (lf 1144052852273938460) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 9298122885732774887482) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718399) (lf 1152999579327774732) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302559) (lf 113258623778892) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 1134993975838244894) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 117654187327564) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 1153049057485979662) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3359091) (lf 972878685319921720) (lf 1597603)) (node (lf 15637749927) (lf 963857187447488540) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 95663954591790) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911023) (lf 1022398488668962828) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 86870344695838) (lf 1153025970023153712) (lf 95117487743115)) (node (lf 34637770743823) (lf 7516717084) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781587041621250719886) (lf 117655261069364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775456473) (lf 1022424878693253158) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777027746147745798) (lf 113258757996596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 837756396002246686) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 1144016568390123578) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7674593209172499939340) (lf 3383707) (lf 3383707))) (node (node (lf 10805829775) (lf 139647037456460) (lf 10805829775) (lf 10805829775)) (node (lf 16912982202) (lf 783720899605282860) (lf 16912982202) (lf 16912982202)) (node (lf 9076870067985174806694) (lf 1144040757645852748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 7674674278363839266836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3441021) (lf 936856485370658884) (lf 1237127)) (node (lf 11611234443) (lf 1026915279751708700) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 963865985285799982) (lf 15638012103) (lf 15638012103)) (node (lf 974899) (lf 1022424877082640398) (lf 974899) (lf 974899))) (node (node (lf 113811198697611) (lf 1134993976442454046) (lf 1153035866164822072) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 1035941170838618140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912791167120) (lf 139646433361972) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854496202495295672) (lf 1022420481854636088) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805780629) (lf 102263507484730) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 9371783745845017919518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2089167) (lf 1135020364117164096) (lf 2089167) (lf 2089167)) (node (lf 3326223) (lf 1153002877996924942) (lf 3326223) (lf 3326223))) (node (node (lf 10805821584) (lf 1035945571099918422) (lf 10805821584) (lf 10805821584)) (node (lf 12819325087) (lf 9371783753541599313964) (lf 12819325087) (lf 12819325087)) (node (lf 9150634525732254580904) (lf 9371981930616901648462) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 990879889018814486) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 95666437472284) (lf 8117360116132747804708) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1116988373152940060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 9372062977818008420398) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564533) (lf 1022425977131155478) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 94565516541959) (lf 1153049060707205182) (lf 11879456911)) (node (lf 97318524526761) (lf 138546787385372) (lf 97318524526761) (lf 97318524526761)) (node (lf 134155184144532) (lf 1035930175722324026) (lf 134155184144532) (lf 134155184144532)) (node (lf 139104127525053) (lf 140752723673156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550660251) (lf 113258623778880) (lf 12550660251) (lf 12550660251)) (node (lf 103916399583387) (lf 1134993975838081054) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 1117018059967332416) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 7674593210272011567118) (lf 3408159) (lf 3408159))) (node (node (lf 125905692598437) (lf 139646433230855) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 1116987273641721900) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1958059) (lf 9372081014206750490710) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 846764701211131930) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 972868789715271718) (lf 1204357)) (node (lf 3288670247) (lf 139647037456496) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 837765192497971246) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584211047) (lf 9298276031209849946212) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 125353386082332) (lf 8117504232420335550502) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1026922976333217820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 6443073588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2089207) (lf 1022408385884373028) (lf 2089207) (lf 2089207))) (node (node (lf 801725406134829203) (lf 95666572230702) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 64324987297813) (lf 8412490003615593103390) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004270018969750) (lf 102262098362426) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304291885304) (lf 720658413146783756) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 34636696838159) (lf 8926265420) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738221977629) (lf 9150611968144450551838) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1135024762163740748) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 792721505279934484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 303109) (lf 3375481) (lf 882808891795603516) (lf 303109)) (node (lf 12416589993) (lf 86868935032860) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 927837185985052718) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 1022413881831981068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 94567664820356) (lf 963857190602063902) (lf 7674737344151785357360) (lf 94567664820356)) (node (lf 91277957943849737030778894) (lf 113254932774940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 125351037239348) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641238745) (lf 1022418282294476848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429708439) (lf 125353251864628) (lf 14429708439) (lf 14429708439)) (node (lf 16577257623) (lf 86867861471262) (lf 16577257623) (lf 16577257623)) (node (lf 1810587) (lf 117653516156992) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 1153018271025725452) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1035941173053407310) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 837764092583641132) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 1144052852273938508) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375425) (lf 7674728321559367811092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598023) (lf 3359103) (lf 140750777221190) (lf 598023)) (node (lf 12550758539) (lf 1135001672419213340) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1035923578652721198) (lf 14564335817) (lf 14564335817)) (node (lf 2007267) (lf 140752723230734) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 783720902088310828) (lf 1153030368875036732) (lf 7600842263877932630150)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 16443482329) (lf 927843783054721082) (lf 16443482329) (lf 16443482329)) (node (lf 2072701) (lf 1022421581634715708) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 102263507648570) (lf 14563942553) (lf 14563942553)) (node (lf 136351858360472) (lf 86867861569566) (lf 136351858360472) (lf 136351858360472)) (node (lf 14430101663) (lf 117655261069376) (lf 14430101663) (lf 14430101663)) (node (lf 3277077) (lf 792721504877281294) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 125353251864672) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 1026915279751872556) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 9372081009808703979598) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 7674674279463350894614) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646725) (lf 3489890311) (lf 8117396144929766834212) (lf 1646725)) (node (lf 97318390292621) (lf 4295393308) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 927843783054671924) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980549861) (lf 1022424877887946778) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940557) (lf 1135001673023848492) (lf 1153035866970128452) (lf 14026940557)) (node (lf 797232803100295312) (lf 1117018059967332380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65426915254343) (lf 1144016568389828666) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060608667254972) (lf 1022435876628267088) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 15944730714125) (lf 8926265408) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 8412643126002923978782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859747) (lf 1135033558256894016) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 7674674275065304383502) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 1117018060839911524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 1026915280557473836) (lf 4765294659) (lf 4765294659)) (node (lf 1071986468854513834) (lf 1135032458745249888) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408225) (lf 990879889287249946) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 855780696961564720) (lf 1204359)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 837765194645454894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 1144040757645934694) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 138547525812252) (lf 1153049059096592422) (lf 13624369291)) (node (lf 1433647) (lf 1135009369000722460) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 138546787221556) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 1022424878559035428) (lf 2039929) (lf 2039929))) (node (node (lf 10182836929063844724740) (lf 102263507337268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 6862972508620426952734) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348761) (lf 9150611983537613340730) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042680) (lf 846764700271607820) (lf 17249042680) (lf 17249042680))) (node (node (lf 88521357615255) (lf 126452897726540) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 9298194927933650157598) (lf 68723839311901) (lf 68723839311901)) (node (lf 108203214782563297027211302) (lf 136347495694412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 936836693356052500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1351813) (lf 3473785) (lf 140750106132540) (lf 1351813)) (node (lf 3154485291) (lf 783720896249823260) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 1144009971320061998) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510795824) (lf 1022431474018287628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 25840603750411) (lf 86867861291015) (lf 1153035865627951152) (lf 25840603750411)) (node (lf 105015240155303) (lf 126450682920988) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192777) (lf 138546787385396) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303956185273) (lf 936845486160740400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972893719) (lf 9060614196) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 837756396404949022) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725987057741) (lf 7516815424) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244301) (lf 8117423153333391573004) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 113258758275150) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356146207) (lf 1135001672419278892) (lf 35738356146207) (lf 35738356146207)) (node (lf 66528037642341) (lf 1026933971449806926) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 720660612841160726) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598033) (lf 3473791) (lf 140751448309840) (lf 598033)) (node (lf 33538124898317) (lf 95661806960668) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 1144009971320225838) (lf 5302231115) (lf 5302231115)) (node (lf 1859763) (lf 1022420479438716948) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 963864887183458348) (lf 1153040264479834172) (lf 1140973581)) (node (lf 62126769446959) (lf 117655261069340) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443449493) (lf 1035930175722225722) (lf 16443449493) (lf 16443449493)) (node (lf 14020088513050138345532) (lf 1022424880303865918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 32437539397651) (lf 102263507779642) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665754) (lf 1116979577060065310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 125351037239360) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 891800696679612430) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 8926396512) (lf 12013854883) (lf 12013854883)) (node (lf 140200551768223) (lf 1026915279751970860) (lf 140200551768223) (lf 140200551768223)) (node (lf 614443) (lf 1117010363385905238) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 7969930271034297679894) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 4295196677) (lf 7674701308757696561188) (lf 1384601)) (node (lf 103915728511141) (lf 6442876956) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 1135009369000722484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523817079) (lf 124805711134758) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252850316) (lf 95666437718062) (lf 8117504250012521594950) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1117019159478976540) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 927843785336537146) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093884496544902529086) (lf 140751447810128) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51129237069837) (lf 126452897726528) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 9298086841542593069086) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 139646433361984) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 1153025967741452302) (lf 3211559) (lf 3211559))) (node (node (lf 56628003266595) (lf 1144039658604183652) (lf 56628003266595) (lf 56628003266595)) (node (lf 1017924579749298371) (lf 1035922479812231212) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7584194637) (lf 1135033558256894048) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 1153024869035114522) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 140749300826160) (lf 1335435)) (node (lf 7046897705) (lf 837756396002066460) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 9371783754641110941742) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 1135043453861691504) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 86870344499230) (lf 1153022671488221232) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 117653516058652) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197967) (lf 113257214492724) (lf 13893197967) (lf 13893197967)) (node (lf 13872496543863466033208) (lf 1022435873675477028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 47830836387863) (lf 8926101556) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308695) (lf 783713203023888414) (lf 12819308695) (lf 12819308695)) (node (lf 12691900407449987383320) (lf 9298194943326812946490) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326211) (lf 990879888347725836) (lf 3326211) (lf 3326211))) (node (node (lf 88521357582479) (lf 136348502523980) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 9298275992726942973982) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394310) (lf 1117018059967332428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 140748226986004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3219847) (lf 972881983854805054) (lf 188423)) (node (lf 3959775243) (lf 94563100622876) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 8486430111093989425198) (lf 7047159881) (lf 7047159881)) (node (lf 958563) (lf 140752723214348) (lf 958563) (lf 958563))) (node (node (lf 81605370723237347941498886) (lf 86870344990750) (lf 1153024871048380472) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 139646433067036) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027440328) (lf 126451354222644) (lf 14027440328) (lf 14027440328)) (node (lf 9445854497302812360888) (lf 1022438073504071728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893333) (lf 138547391594548) (lf 10268893333) (lf 10268893333)) (node (lf 35737953542169) (lf 8412553054010376405022) (lf 35737953542169) (lf 35737953542169)) (node (lf 2072797) (lf 113256140750912) (lf 2072797) (lf 2072797)) (node (lf 3162383) (lf 1153035863212032012) (lf 3162383) (lf 3162383))) (node (node (lf 7010483411371519295630) (lf 117656670437462) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 837764095133827116) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835899593) (lf 1144027563506270286) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 855771900197453846) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 86870344319004) (lf 140753058922600) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 95663954444316) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695947) (lf 9371981913024715604014) (lf 1695947) (lf 1695947)) (node (lf 8121131109) (lf 140752723279892) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 8560226103384309628990) (lf 5435957261)) (node (lf 62126769446929) (lf 125351037239324) (lf 62126769446929) (lf 62126769446929)) (node (lf 134155184308420) (lf 1144016568389730362) (lf 134155184308420) (lf 134155184308420)) (node (lf 141304224653533) (lf 1022425980218163268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 102815008776339) (lf 1135009369739460666) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 963857187447865374) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520556769360) (lf 138546787385408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244315) (lf 1044923084010487822) (lf 3244315) (lf 3244315))) (node (node (lf 88253503491431971867082756) (lf 138547391594592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356228145) (lf 9371873825534146887724) (lf 35738356228145) (lf 35738356228145)) (node (lf 1941707) (lf 1035945569556414550) (lf 1941707) (lf 1941707)) (node (lf 3342673) (lf 1153042460952985622) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1006739467) (lf 113254932381701) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 130304812916909) (lf 136347495333916) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 117653516058676) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 124807321747518) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 963865986695086126) (lf 1153049061244076102) (lf 1812127763)) (node (lf 1466515) (lf 138546787516444) (lf 1466515) (lf 1466515)) (node (lf 14564384967) (lf 963872581281824826) (lf 14564384967) (lf 14564384967)) (node (lf 17249067255) (lf 1044959922884509788) (lf 17249067255) (lf 17249067255))) (node (node (lf 51131384569877) (lf 138547525812288) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9298122870339612098590) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132901) (lf 963883575726948428) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 8117504219226196017166) (lf 3375405) (lf 3375405))) (node (node (lf 10847144907794660253702) (lf 1135033558861054054) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953832472922519257092) (lf 1144008871808729132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693613) (lf 139646433362016) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 1153035864151556122) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p35021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202641088088f3f213c3cf86f78d961bdc3238354a453377c42052278c660b3c1625225833a0712911c1c51d19488642287eea3cf479c421521f8fda15728e5c3cd0c5617bc298846508c6472c1ba521d90821f4642887d08b2f159c2cb51f5877647d290dc67d0c2e1bd290cc0e70199472e18091caa42f17a429952158826164a909c1c520b948460e29036a41f16ac319520d896a15725fbc5390c0a02745fb47918796092c3c8520b8b864826117834e8a17142c19d52078c3e1bea902c44d00f9480e12282fb06e547368fe83730a660c0418191cca4031cbc02f51ff86ea47f62f68532a3f7059c17851f9845a1722408c811108a1f4a8fbc6110de9204e40985d8a3eb1b2433f86f88e431c8442151f3895a18da8f8c24b0bdd46a612291a8a3df182c88d51ed867a0faa37dc6cb0df547ae127816b06e547a603a80790385479e39087ef0ab9479620f81c6a3c7187437d47f5908621143d844c5898a1f42391c7230fe947861e391c4a3bf19c427151a985f646a2178c2fb078e0dba176c2f100e60bb28eec2cf0c6d476e230845d0051476636586d123af46bc8eac6cb0cfa185c37b51d3879a1c228e8c3d30e11203e2b5856f04111c9e393880f0bb1473e36c85d91082214440751cd88ca118c01451cb860600a28e4d1ad10a9471e2b6856f0051471617d8374a38719fc37a47cd90421f328e0c5f9095a115c04e847aa37f18cc8dec843108a206a8ddd11f103146e630891b78d961bda8dac2d90c6d46ce2b4866f0c0e161a8bec5690c1245f28d8c695025e0cd28d7d199109d1e4617d919a8e4b1c943c851ad906a201a8d5c23705aa0aaa896d12d0bb1165e2098596a3530f1c1b651a78ba2175c31b829d091546962eb848a8deb1b2c37a51a38a1e4686288855ea33f19c4374519d82a20d3a8cdc16706e9466642888408f1b20843c6519781a6034400e807102610d261a4805f0f3a1cbe40b872ea32b0bfc32c519387e6108a8c8c037044207440f6518f81e2072a054c03304fa02a28c6c1070cb1462e34a8130a31300d417f811a838f1a4c0e351878a0219628c2c43f087641528c1c035029201f28c0c1d103d5090e0248241048608228bfc5690ada101a887d03b0866410a24ec49d221d45f612285eea2f705442299176a2f3087410c9002a2ef0124112807c86d705b41b585310bdd45d60828149023545ce2848658a2e3124c263516f8096111c03e516da0be18bc82b516b84fa0bd28b4c705203d459e2b5868b0cb14596082811aa2c70d8c0b6516181d607028afc03301511db641f876c8f7f05340e447a1907a1efa3b3c7a1108a1d9a8aec3bd0172064a8adc6070cde1baa8abc45100f9454e0b081650051377e428879e9b8b44ec2ac44c590a21fb225fc4bf00ea13125fbc4ab08ae11ea5c9ce1715ea2fdc5c98ddf0a92213c6e287270fda368c8a3c539227f12ac2ae511985a64462899c6cb077e187c11d86fb22aa0d622c2c5690b0944ae34a86589bbf1b2c2a285491bbe371433f861d0de9444e36583c102aa0e1c11c835898b7216c1f387b78e4a1eda5fbd12b1c26385c8898c5b1c2a19a40c38af5227e1bc45fb9132a27f385c8898c5b0a7e385289dd11f0fd944de17d8658a2672bd46d181c50a7240d25fbc60b17ee0e4c6b54c5b98b6346c1e0913722ad32fe36b85d106a9316e365915318b632fc4208727109e1bec30f9146997f1b2c89f9133197d447633286032275316e36591150496091462d8bf70c3e1bec42787271082447289dc39b0da5447689f911ca22b0bec1b651139c2e44ec8958e131c2e1b2c88a8d1b22261c9c3d7884122b6385489f8377197f1b543328cbea2b7061c33483a315ea35ac0e28bf722320b4c62d83c505f61a2473f8658a227213c8898e16a2b31b8c3895157a2ae2bd28a0c6cb22b144f636591410e4e210489e87a10e42214c8acc6f90df618f42e686d2a27b0d5c321913ca2af1b2c0aa853b22821c9c42086d50c7a190c37c835722ab214c8a2c8450f414506365879f109e0d5c32386f8a22b1b2c8a287a10e424452889c6cb222544e617c8354a257385c8a08d1b225644e48a9c3af0786316c8a8c2fb229f092c1b65139997e385c33b86cb0df2213c39387af2282346c89591391c2a1a5c6b5871506820f941c68bf7229b182c8a5c6710dd544ae89c8e151c2e19dc34b81871ad61c540e283bb225641148a3c3c518b5450670b86770d960f0437c88530e421e848a09145a28a0ddc8a551419c2e19dc36583c10df2214c39087a12282451c0a9914b86ae0be465f51498a7e1bc28a3c697228a1c547fb514582aa2bd28a1c4ab0ab1450665f838315e944e689c913f8a762bd289ec3590ba21b4a89cce170cee1b2c89c88410e4e213c37c913b877635aa89cc65d1c2e1b2c89986d4a26f0e2c57a5135889a1722899caf5072e35aa898c5a90d3944be17d836ea25b2114408512b8d960ddc1d18bf7197e0d0489151298cba180436951278a2a19ec892c66106821a7a891c2d30c3e0ee41f186f722431ebc88fc851109d447630186d7073e2bd288dc6710de144661c983e6a22f1c8c42c51158d96214c889c6f90df619fc30e8ddf0a823712888c1530a65071e2b58627040e169a0e2c1c500e2071a887c3f50851443622b8413090d170e038807705e917062e0807b0b85) (ReplayFast.packedGroup 6 0x52408d52c185f20d5a89cc1dd22714afe04780d2a57b463408d50e3a0be416434c902a9fa73f4c27890e2a5771c6c3a052b98ce61612953c66f0b094a960479218a51f023c06652658a6e495630086d0905b12ac416525181d20342925c0f30385473e364823b0716473a91ec2310b890b9602f879505c948e6072807ca45f145434d435d84760d7290ac2310b91472e07380d0816702cc8b551ab87e610928d3c5ad0d35465e08f812122d71c6438f51398cce4a3a1b5c1b506d5448e0159264a21b092c8e54cbf88ae48ba5fec621234d21463648cbe8127011404948458ad24a9241fd24f247920f63659122906b1a0490a48338a7648e2416c619221920ae3658bfc8fb3159c3ec48278d964a9a410c39524a9207e3669138902f00fc92842b780920ada40ac22f2495204e30a91aa901b011c8cb480381da45aa1acc6cd06b115de2b28576822700b408945938ace164a0f0c02f03c1078e01781e283bf00bc0ef43ff80620ffa200c0310801028e01580a2813f00ac04f40a180560282052c02b0149049e01f8126824b00fc0924129807e04a2091c03f0245045e0168116817700f405d40bf807a02fa05ec03d0179030601e80c083f701040fd41fd808207f20fcc04103f10466016811883ff01040ff4115805a045220bc043082d10660218418882b010c20a46f98d961be22cac5670b291e0642287808ec721143b147cb908a1f2a3fdc8450ff51cae428872a8fef2144401476590a21d923bdc8170ef51dc640b87708e73205c39c4745902e1d123e1c8170f851c76416871c8f7320b44064779905a1de23abc82d0ead1d36416874c8f0f1ee43c347cf8fee1f3a3b4c7f70ed11ff641088128fd7208440f47e9906a20ca3ccc8350f311ef641a87fc8f5b1eb43de47df8f5a1fa23e3c7ad0fbd1eee3d687c68f571fac3d547958fd61e523bec7eb0ef91dce3f587728e3720fc38d4775907e1eea3aec83f0eb91c6641e87188e6320f43ba464b9056192a395c8270c95176640a85d880bf1cc402f47298e56017a38fc72900bd002e38f800a8e3b1c74005471b8e36002a8f1c6cb23c50d56366835486bb1b341ae43578d9a0d5a1adc6cd06b51b4636486d08db31b2436c46d78d921b5a894c6c9225115e62b285788af715942bd5219808a48628c5c047231502a607680a8a327012c8c952b78c3a470a24ec04b093946061109180a2eb00d48ba5165806a4592104c0490411109602584248853012c21444238096108a210c04b0841109e025842683d700dc0f540ad806602b2055c03301550fde2b683f6823700d408d40cf808a033a069c04501a5169e2b585a68263011c09840d1808a0342065c0450195033602280cc815f00cc05745878ad2161a2c5c5690b1516962b585a48b4715ac2d145a18ad616822cfc56b0b3d07a601b81e883e300dc0f841ed806e07b20f7c03703dd101e01c8406a23b1b2488e45898ad216222c6c5690b194a5e01b9296901f0124407517f807245fa408c8110bb12ff61e192a68e331c6400540938196024404985ee97572ff45d58c2b05aa2f425d5c2d705b22eaa5fecd7518c60b4c5fe52b5884a15b432c52b38cb2043c92652b18bd61962926c5eb0bd202648e35117a49a0cca3ecc6170b291bf6365861d09161bf488b87d8a55f193c32986bca55b092c1e282c8a557011402482c6a55317fc0ee8262a54f186c33e86fca54b15bc2f581ed051d4a8e22b84ab0915491e3369246a1133ddc1509088a5370d3494d52a18d0e19b4363c5230d811b16362864d0d8d4a7e0a781caa53b05140a186c0a5370d2c03e52999ade104c6a9529780ca00640f652959e323e540be9040a52740ec7aa8483207949c633685270d791ea63d487b924e14a4611d83bf252148862b08843a442210a948c61f0f3f1b243cf528f8aca1fe43cb8579062216a419e86bea51b198c2fd86d38d921b4a945c68323a5475e1dd91d68f371e6c3c2c8210f094a2629a84e6a50f072474652859ca238ac941c16f1cd94a0689083e48dab1b2436a5139847644e293fc26d0bdd46667cf8f2302de3fca3cfc6d323321e7a3ebc8210fad49f63d883e6a4f73c5c0b78fe6a4f319b435f5277909a1edc1f151d78d92475c36952758d120bec939c66d0cb149c642d91d4a4df0c443ffc7ff10421e6a3c1c7fd106a1e0a936d26d05f60e9a936c6890cb149ae18b86588f1321443c4526983ba3a52933c5751e013aae1068eaaa4a7494c02f526580be494c05252639bbe1eba930c0350072139427385110a6a1562403c807106a1f52427c84f10a2487a92fc8210ffd1cb6416872d00bd497658c83bf166d496e3fe8835108d0ade15b8208a4b31f943a9c83d0ea5492e0a6924a9353120c27889a8a4af49545dd8385176149561c4839b18d51d2e41f874aa4a71cd4395525181f60492927c04700920cea5dbc38f07262eda414c8351052192a39fc83d0e7d1cd641f8734a49b06ec19b524b81e201f2924c04700920cda923c5290d8149164e789d100f91cbe02f872f0fcd490e0a681ca8edf20b43b75241a2420f8a91fc15100f948f619d83330212050c098523b8a76157291cc3972069474e31591d2a46f1a2c3118708a46b14fc8cf523381e207223f0c8350fc148c6877857520f948be30984ad0bb22044243522d8fee1f62915c7b90f51)) (q (ReplayFast.packedGroup 6 0x4fdc9eb9038a7f701cc2e253f98ed640fc9f084d1208205dc8b28fe8a7ef096c9fb800300fe3d54074903d01361dac81f805b00ae13542668f95252a410408a846f0e9e1ce405253f784b6026c3b5903f00b6015c73f84d5099a134c9f88f95252a03ec04f8fbf0e6e1d3408c830b20460c96192831b0cb14fd61948658a7e740b43b9c6e320891cee04d876b207e015c02e84d5099a4fc494a8009013e07843b9873aa7e3026c3b5903f00b6015c26a84cd1f2a4a548b8c09f26ea04523b5c43b086240f481d917101d23d54249876aa7df16040f65171886240ec21d903d085645c23b5c43f208610dc81c843120760fcc21584070b0240242b8843b207a017421184c30b1e166c07780f5201a3c6480b81cf05421daa9f6c0fd02de04523b5c25b03f61dac0f053eb80ae0174150807f03f6028c39a8776a7c34f8481f843b207a10ac038843122e240ea9f4c08901551dae398876aa7c314949f0903d086a40e4217903b235610f4821859b201a05147df814b1f2a03ec0a8902300ee016c02e842b0a52172c2b8858120120c2c0e7811703c64f9e3b98750a7cb01fc05e80a10e831cd43a053e38c1217bc1398586a7c301c49efc42b09914f7603884c0a7b70bfc01440bf80fe02fa9d8d3b10e854f6629586b520894f5e21a903d085a40ec24984bea7ab10ac23f842f087640ec81f83f309fe10829e9c08701c6033237bd11f1bbe1bda9e8c7b10f5e451488f86f6a79f195c3298336a79b1b349e687fd0f4a215c37b53cd8c8a19249e5d1b7279345541aa53c7845207b29e2d1bf0da1476e8ed9390a78708ac0f553c181e21efa902c03924094efe6438bd1070233729dec7e90d394eee323835499af0e2c1cb8cd6a773036480c53b782920d3a9dac08301794ece06d8f4ea7631d5c09153af841e07fa9d6c6930b4d4eae7458e770b223a0a8d5c44123554ea63f48854a74f073c0ef53a384f207aa92bce5d061a3a8a5ddc37b070e29ba51dca3b06f20e041c18a3c9477495c51d838f1775495e1cc838d1509208692b882106fe0e445d7537d872a29ba958c39d072228f23b3c3bd047645743b38358a3d7213c37d46db8a5e4df48f593a30dc61b6c38a82fb0d124ac29d2c38f07c94e8e8f5937d0e2547ae29f91eaa7430bec895539d848a0dc29bdc65106e54d768d786d6a3d74df429a8187038a4d748f58aff1bfa35d41dd937b208a1c8c746855b273a0d7c9d08de30a2a4e7c70f53a18a6a15742a08dcb095636aa9ced037071e33128f5c187038a14bc29a8e8d23d60ddc9ce82fb26de4e8442987210daa196c332865d0cb21a2466153a1a6964e829b7c2fb26dd4e8662391f518514e761bb8e8d0a820bec34a86590cb61b54420911f26de4d2c6148c4127330eec8f151eb8a5e061c0e28ff3206e0bec1b991eb048a092c176901f015a3c8c0ba825d14954d760c381c526fa14d46bb8e231bfe4d7474687230aba0bec9ce8de527324e7e3449272a73b15046e6cdcd095636b29cdd1af0da94e666ff92f51c4148e691c82c8a72f03ac057539581ca03429c9c74b0ea94e4631285eea71f038c05753898c3e46da9bed37d27114e360c48f54a6fb14bc9be538b876e02e47aa53898a5e4dfc38282fb26ee4e1e1ba9385848a0eb29c1c4ab1b154e0617d8334a6ff14bc9aa537da6aa1b8c9bb537b90b24d7471183bb030e071438986fb208a187c1e28c62a6bb212c29a935d16024c9466353798cba1b529aac2fb07924d549ab537785f60f241b753758e721d3a9b9c2f906f20d5a9b8c07105e54dbe1e2824b06e94da69009368a6db0b4c80f536b8cee1be29b4c7e70a394d9e30583a30dd54d9633f86f8a6c7081c19d535d87764d729b0c6010dad4d7e0848130a6bb216442586fb0df2173431e86d0a6b733dc2558ce8a6b318a49abc68f07921c229aac5e706e94d4e1e08cd8a6a3182c37553318cee4cc220fc6250d22107c2cf534f88a6172a9a6c1dd0cce15e29a5c3c3240d4d261c2881ea68f0cf419a53458d1e18ac8e853438cd21b029a0c67910514cfe17e8208a67b0904148533b84820b2299cc2410bdd4cde2fd860317dd4cd664a84ab193d4cce1b28658a6631b448d786f8a5634ac41b9532f8c023652996c08700514cae30186d0a6531a142d346d98cca1b62993c5a90b414c961ce86650da90ab605c862105591cae3958840a6471cb43a1532181721884951531f8cba499298ec5ed05214c6e039807703854c662d48586a62f01d40e453158ce64c4e2208406a6231c8c41c530f80e21322986c15506ad0a1614285eea6171d2c39453098c121632983c23907020d6a982c37b04720d62981c62d0bdd4c06122836ca5ff210c2ad52fd87761be297dc5fb0cc61b4297cc09101a54bde30183950da54bd628a855aa5e7071482252f18b521af2977c5a925db10242cf52eb8a221a6a974d1af0da54b9e17b9272a5cb189c2cf52e383aa07a2970c0e905914b7e1f98420a5bb14dc93284ab24414b6e311868b088a114c2cf52d98c461a2c2d3859f044e172a96bc40709bd4b5682b904f09063d828c5c10923151b661ce86d8a5a7181c33786e88127024c25352d1906a1a6c3fb882ea59f416482784f11f954a9e30392a6a59b023c06552cb8cda149c36051cf88ae473a964c2330b894b1e32f85ad0d394b1611985c8a587) (ReplayFast.packedGroup 6 0x297aa28c689226d513e22b8486a89b15ac89b544b8b5218c2a09c5b70d3529861838578946f28dc33e8a630cfe297433b944b14cd28de52b86110dea214c390941314d22984533866910b21c8c42b87eb289a296425a85f70c6e0b6451b860b0de214d42ae544d874628dc16c85f90c6e12d452c4a618c221bd44298721282629a442d87b710ae1fac379869714ae1c545308377074628dc52982d906820faa530c61122b629842db94312876182c51b544b8ad6512633693a0a88f4874368544590aa1fa434d5443a23e486aa20c209066550fe2d5943d8c1e50c2a1dc53f223550e68db85d306a950de34e94358fd22072a19c2d904c550c62fc82d90c6502160428a5ea857113420354298b761b0a434c413256e215c3eb848690cf0fe423a4085810a50ac53441e58a8e12fa042c08514d607942ed860b0c0e296451b8a6114ca197c25a8a670d061c2c3848a5705da0b6485b84bf0aa607148b441e5810a29ac0f28a6710cb1c2c91a47b9a4c60f8a2dcc7cf104502160428a6703cb19845294085810a29843338a52810b294ca158a690c0e15c434b8a590c8618f432d886910ce2194435942910ae214c52b8a650f9a1f5c3f591450c2217dc25a86310c6e16a410e82d905be161c2c28a3707f210140f2853f0de20ddc1d18a55076a4dcc1aa8153010a175c11e8479013e1cdc29987b908ca117c0148a5b01f2121c38e8433081e16e2a17c6110bee12d4318542d84720d52a15c66514a550a68fb8a64a84f16a41678632a84b118c2035423a81e215aa10c3bb18b646daa0fd4130bea507c36986651815507e1ce8c0a8ff71fec40d541da77a2152a0dc5b70af2505c34e54198b6e15daa0bc7fb1061504ea0992650bea14dc36b866514a60e5c60254158f0e2092a09c5f528261b443328c06a82714ec52984d314ad50462d58576a81f1fac319540d8ad249caa05d11f0de9502633283850da5501e8dd86f4a80b0bdc9cf5403a37618c2a00cb931be54f960bb818927c94ffe15481f88217042c32c53fd810e038c05547478f761d1a398c7310e3d4ca62e293290b951cc63a98731024607e40c393f9852e032a9fbc14d01ca48129f8c45109914fae35b834e8f2b1eec3ad42e380be1e5417147ad87fe1eb439e53e78b924f8e03b852aa7c303d426453df80e214aa9ecc0ef098d4dc603b9370a7af048c00481f8a7ab4d1417653c585e608bc11886c4a52f111c21351718c9a138a8b7c14f2086443e03a81caa087053c295503980f2072a806cddf0f5e0f923b7c0eb253d1dae1ea81c48e6717d49e2458381ea131c03d82f289a717d433283910da512563498627040e1682248c7eb0f690ff62ef85ed05190ce610b802f007e04d490043318672195419843fb827603ec278812683a714ac33686850cb1016e2698658809f015c02d93e10ed640fc027901703a603d407380ed207a3d5478c842f086a01fc81d903927aa13542668f95252a41041fe846f01421cdc399874d0e7e045405e80f901f6061c0988fbe83a7074c81c843527be40f20e9c04f202e4f8401c93df207a10bc21e903b208608c48b7404f83a640ec217903d009e3c6407793de83a71dac81f804f1e32074c9f0842b09fe4f620e9c42b1cfe410c887843d087240f481c80ef07e6101c33984c1092a12449f180ae809f013c80481d307f610ac0128583207610b481c85818b02101a2c1c76b207e4f8421583fd0b051cee08686588b0708b40118025084a14ac2dd81ec87f710ac821910f087a10e481e903907fa124c96f41d3809e40241fd81d30442160a2d7c497098d160e82184392072443c21583fd23564b7c31286930b41141607d811483a7443c821843920720fcc21e903d009600dc2158e7f080e160c1fe91ab25be189424885ef03a600a412381e887fb1dac27f903e87f7013c80480370ed640fc9f0842b045a0fec357867309a6133c2e3903920824a5c0f881ed2322163c21a847100fa09440e6900d207a03a49f543fb809e4024116876b207e4f842158e7f07fa40ec21690390b020fec35385c70d2214aa1fec76b207e4f8421583fd0d4e141429543fd809e40241168e7f27ae40e42c083fb8cb204660ea81ec80bb075432c40518b02172a027c1191f2a4fe439d90390b5e096c9fb81191f2a0ff4113900d039e1dac81f805700ba13448208471014a1cdc399876f03c20fec9f08051009e046c8b280f90e3202047f4473b82323e543b584d5207d0ff601a876b207e4f848b7903b085a135481c411981361dac81f811102324a549eb84cd207104662d793f704b64f8439d83fd023240ec2169039240a011c0228fbf1eaa03ec03f93f087fb016c02b8005001245c208cd3f70b5e4f84025825b0e76481481c842b00fa003c009876b207e016c02b805d27ce1d3c08a8119000603ec07e830b013e3efc7f490230e6e141c3b78131084a0c8c0f081ab0b1e40341fe93eba7d63d529f3c05700ba1ce43b880a507fa078239dc05b00ba089c119900d2046073c185811927ce077a2d7d3f704b6026c3b5903f00b6015c02e842b2086443c21c903907e613542668f95252a16bc39b809f0006001408a84070e9e15c43b881e08b5f026c3b5903f087240e426684d5252a3e5401c93e100b60174215874d0ef2045408c800300120c2c39d90230b5e45dc0fe900ca7ef))) (q (q (ReplayFast.packedGroup 6 0x35c42b98d7682b327c42b4856b02b22a945538aa30b5617cc74486171d161ad474385570ac505661bb856b02b233644bd9401190a0be490b815302ca2d5490d83c10f53214c3c9d14506ad15ce2d58e8b0d6a51cc2719165242d158ea01921a82b327c40ac86b70d6a342a1f8c0ef27e10566329864f1d160564a4386c30c9e485c0edd17509c50566141815903b63a22170c3bf0f52207a0edc5690a7234ca0acc56b0c9e16ac4bb8c83242e02248e3810527ea1ae4271410187460ddc2b4856b0c16094449d8f471eca1b8c2b981011542355c6ac8cd31ab616ac4f8948b04fa3a2c6ad8c81154215a42b5864f0d6a0564a4685c482b315ac6ac85691aae25c44b685e30bd6158c105822702b20ebc1df82c5184d05662d585f30c2e19f433382f90d96475442b885510a6497c3f58829228a15dc2bc86310c660fc440f835703b60384170815902ae1c6c3c949f19ee245aa2b9c5690ad601bc03680330b8a5212080c57306ee27c4888916b0201523622684de8203522c080516b8ca6193c8d5916aa9173a247458e2b28e605dc0be8e6d22ca3942a44c5eb051e21140398077045a072c74551118ae627c4a448e8b28e6222c736916522215226329864f01d645aea4481cb28e61b0a888c64f1d161ad4271488b8bd24442443c19f0669040636585630ad215ac5708adf14ee221c4458a8d15c619f430b82f90cce0ed42f991b710ae2154429885b24be1fac41491450f6e15dc2bc86310c660fc49b9835507ca10d410a81db01c2040411f833f22d5342ea3985690ad6193c27184df0236040c22685c5044e4f3a4f8c6530ad6193c2d48d0b0d860ed44f894832912521c1418e750aea3a04225917ea91346ac94f54879d1238ac0bb817d1cda51a4728548395c216ac571457386ee1adc2b98f711d16342c1da9482a90b15a42b5803913a6273c4eb85ab131e3bfc71e84711dc93dc67b8814d00d2072a685c5690ad6343468585ab1a1d520e19e856b1d1238ac1f287b10f5e451488f91d51a1a32c4570817726e515ce19e83770ad600cc1418f7129063a2c4f88e891cea0f942b987b30f621ebc3cc9145223e47546868cb115c20be49b98173062527c62f485690ad6342c6578de913e24752a41c5690ad60ed46868d0b1a1e52062d58e8aa8bb03bc264416582ca5172a3fc22b03d951760b091c6a7eb39ec73a830b1ca13dc68d592429e8f24ec1d1864f0c163d1c68a870b28b93d1e2f4860b1e8e054c7b886e30a653dc6327945c9e8f24ec32985e31e8e3dc43858709036a39ca7b8c93b0c9e182c7b893f50dd151f632784e2a8ef041404491c6a7eb485c9fa856b1bf215a46f88dff0b56193c74586b528e6459427154738ad215ac03c80770b894fd64f2864f259746ac94f81cb028e138a8d5c07301e203ac4224f7b80e6072a7b8c6e31ecb182c91a4f4786ee15a40e28f47197235846f88b890cce0be41d983570f4a497c3f5853f0ad237c42b58df91d1237fc2f9860f0b5615dc318846b1b353d1e49d864f0c161c2c374852f1ce524ee49d8dfa93e3214c8a2911126e524ee2b48ded0ad637d42d585c1127627c42b585690b8237d46f685ab0e2a3c024f8c56b1bea15b42a985511b7610a46eb84131dd124ee2b585690b8237d46f685ab038a3a2a498c0f5098d1cbe33786f08b3b184433b91b6865f00fc1978f4a8a1b1cbc28d44dd8bb61784164432f80823da472780431efa0cbc2ce93f500863df40208f69065e166c7c3859d1c9e1944339832323223dc47b284dd1f06016c26b8f7b28e63d1a197c0411ed2010c7be80471c9e0cbc19483231ee224c4283850d25423e0c339919112763d9426e8f8692633dc40208f6900863df48d58f7b13e219b433991911eca24ec7c384dd0aea3e0c49884d728ed24ee113893a93e3010c7be91ab1ee201047b492b500f6111422392cb1f0627c4a3dd19128e251e6304858493e33e1c7bd8f650b1627c249dc4470b8d1376339866d13e21a647bd893b09ba51de1858f46a8eb040c08d49f18d3215d44f85473861615d4498450d8a1a1962a38c1d103d151be076915ea8db07b48c8822d0b4151ae2c6822d0b0930be25a84b1185d51a60a59164a833197ca0c54678d4a1ab432c546581e24a7aa31c3a32875518629186bc946f28dc53253678cd24d9aa2ec53f0dd151663448334a8af4ba437a48358ace20d2a2ac18f1ea5513697b91bd28614b461e4837494c71a3c89b4a37946e29ac9688a6314ce19ec976c54314b9298e968945514ba19b433a8681289a298a968d2d10bee2962968ca3714d6297ca2b945525a229742a5854714b6184c25894590c6e18c42d48a3714d61a0c52f8a5b0962184c0428a59097e115ca2e8a6924ca21243eb882d090e4bb4531545d946e29ac38581c522d9516634180851036206439087d114b220b49328a6314d215ac3349136a5a3297c51b8a6b0a8e296c52e808514ce14549688a63097e297c52e8a670a2a28dc535854714b612c42a594590e0a5174a2fc1c520a1517651b8a6b14be12c496d90430a56054452b937128b7406481e83df2049516652f8a5d14ce145488192db2086415aa2bca3714d651542a5854714be296c25886230e06297452d8a630826071482790570886109a968c6130ace16cc9685455946e150c535545390921fac3184a37946e) (ReplayFast.packedGroup 6 0x53660d7935ea9af13c4092426981fa0c2c089426184c217441344051889a0142a6ac1450a0604c202fc0410866164402f877d8efa07f2a69c6e30e215346213842900ea008406754cf89461082821c14f262e410aa66c55508be14caa65c2330456161aa64c4a3251d531e291866d09c90ad69c981148123024415a80cea98b110425192dea9871ab41a7515781ea455aa60c2b90412007c06754bf810602eaa5ec28d052603b405554bb811e471aa41d48315bd52de2f594b6a973011403082cd05e5395e1da83c11651395672b8e931d8e0c3472a54b785264f1c14854b58c5e3a12a59c64f07f21392052c46d01be0292a58c3090272044aa57c133295b03ec09154938ca6195c19d924f025649326b1c5b31ac536962d58da4a293452477284351de93aaea498eab1d454e9e18693a6a95748043a78114a953038c04380caa94f00dc0198292a94b020404f53c78ad215bc9e3510f80f2443aa51c6570ca60ccaa50c1470395527e0d382cca93b05049e74e57a93a395c1838e52a93b0c241858e94a937051ca4cc0eb0395525e73d8e7d06123942a49c21904263a3a8a4c43d08723b82080c60b0c9e04048a454918ae6517422784e4a91b0c7499d5485802a01840555481810e033a888c62f2221448e2229122a8eb27c478053f580e601c41a7525980f201ec1a749f18ad215ac4f851ab834207028bfc06923553dc60cd81970669146e09292590a3535b608d84e295eb16ac6b649f193e22bd4648c5b30b6e2baa49dc0d72401158e8b2806313f9078609f94748203182c080893b03c2158c74589f38d2e52222b1c9f30389078649d81e10202193c30585a9192239ec2b191ab253e072c6998147290132462b4856b192216b465783411aad324665883411ab124ee0f081010d2e15a42b5860b1ee245fc7458c910c163dc4080869722fe3a2c0f08569127545fe2b4856b0466171c03c834ea2d715a42b7947e9a1724ec648cde90b6e37ca49dc5ad0b6637aa3cbcddf0f2d125e32784de83c3040434b85690ad61704685916b089e5214080869704a25234745893b02a20d3c112822f0456082c73b8e791cea073c24b87770eda07842ba917f1d01125e2b5856d03fa07e42c882a11d06390c24b842292773a242f4949129260a0ca4b8539192224ec9fa54978ad215aca4b8a7b0b5a29e2a4bce751cf615a49fa834109aa2a8ca4ac5751d01524e73d856b290e2bd44b885b306822a92a48c44f0c9e052c8bf84e6a91f46449e7548da90a1b8c746548b808600fc733516b9a1604048b5807b08a21124a45516b8c16342c8b584c8a9171a5c32784df09ca1b8c9db8d32a91315a42b585c0a90b182c685916b02021a5c2b4856b0c9e3dc494f81cb00f201dc0a385c71a66520637184e29dfb194c2b5856d0a1e124c2114d0b82021a5c2b4856b0c16342c7b8856323564a7c0e5807900ee051c2e3947d0dc634ce7808efd0d323b32685ce8d1a1604043718d3295eb15a42b58af50b5a2bb2965c6530cae15ac2b7820907a60cd2699c6970ad215ac2e092cb0d2e3a2ca408e7b22fe3a1474485690ad63a042358c91068234cc2d68d34a903194c32b8151069e14ac1128503067651de3828714992315a42b58c930b5a3242965ce851d121a5c2b4856f00f201ec229844b069e07b47458e811cf639d42ba846b1a660d046484d0b9d1a1b8c7448d0b1d0d040629f8100a49315a42b7822d03d945ae034807301de03d442251238ad615b427f8424a2230a84171486d90da21c403e4f478892101a73fc2270665347632986572491342e2ab8e84990717a4503c53313fb00d4a3b49f38ac646ac0e58077028212e632986570ad615bc19a833707a20822080c64f0c161ba41d1810109724b2c2b1c06900d6072a25cc7150972158c0368037006a01ac49c834f27e9158e2b4856313fa281c2d58d1713e6485c0b2870519062e3a503cd23140e485c0b2870519062e624fec56b1a3a27f490b81650e0a2e54641c3b31cfd27c62b4856b10532bbc57e85ab15ed158e2b585690b823a2a25cc56b0ad217046b68d67290235ca080c64f0202056601c803509cd0406305810113e23a2430583a30c9e1ba4385815913e20ddc2b4856b0ac6342c25c8e851e8e137c224857310523a2c91e94889053194c32785a910521b0c19e8c829e8f12e4742852727c251744228073099112e62b5856d04a212d425c84b70aae3a1c35c86b50a4e148c73d8e8b084a087c3178e831cf2010c13e94871c5625c419f91229a1727c42f4856b0ada50046858e7f1e8e12a42ab8e870d6a149c2918e8b084a3a0c2c88e77222206d429951118bc617a42aa83d9057e129a685c3b507762d044ac8d0a9e8f27c474291d510b2216c39187b707ca0f9c19e82cf2342194c32784df0d8615cc2d494889a17059490b4c838ad215ac3088c83076a2a442d58a8e99074a0437d49718ad215ac53e8a7b0b5629e22b1c5690ad6158c57d8a8315e62c0430786670b5617cc3278e8b0d6a3a1c26f855707f218c43fd85768ac7158c2d488290a521ae4a43828304fa39e44b884d50ae64fd4742862f198d25c62f4864f09ce24ee08d81050a6520a6329864f0d863a1c2ab8e8509be138c8ba85731cda05dc7154573889251722b1ce8b29161ad4743855707e23a120acc9f10ad215ac32781591ad2)) (q (ReplayFast.packedGroup 6 0x822b04c60f0b6619e42ca45898c121622b03c3df2081581607e8112ac0716cc33c869ca5a3091417d92d0aaff0914abf5601895a5542affc73b02d957f61e89362abf70ec411d8358abc308ec1d895e0abf3184caf655f78c5a117c2f755f5840e0ccaaf9c693040e0cdaaf8c19b03815056a0a8636a83701e403b85ca8c8f17e40ee85b7283615e4323926eabdf17cc2db8630abdb12b431855eba8321fee3fd8630a64f4ff40df42ab8f1a1fac155863303e64c9a3dcc23b05ae1ee41aa55e98c461a2c2d055e78bbe17b414955e585b20f9aaf1c03700660a2aaf0c1552bc2575a233c4670c6d57863d8914506b1577e1be837b149d5776010802502d9576e1bb9150abb34fd43df55d7876e0f9a132c09d0c0a0992aeac6050ff9574e11782eaaba305ec0be9034ab9f4fd419a55cd97360b5c59155cb871e2cca8f9c61323e557262d986329c3316dc70c55c78fd618daae2d3712465506e2f9941aab87022c05555c1874646a2adfc5f30b6e50643fd8632ab7b03b405755afab5e4072addc6150c6545461e29150ab5f3e3c0b98fe2975b56bc5d68bfeab73012c20e8028ab4f08941045181a3020b1416682292b4d56de2f985ab287e1fec9a647f78fee2062049c5e70bd617b404955b5828a04c2ad9c5c3246556c611882f4ab5f0b641698c64a6c71a4c9b155ada04e0f7c80d55ab8b6638225d6c2d7175956a61b28532a4330b1490c82cca8d7008406652c5a8d617242c251358bf2099273fc5870b1a113489a92c51cfd569e07382f4ab4b092c1e58374ab47022405655a18e4e2062acfd25f0fd615e412c8632ab3b081c3498495066616a419e869ca84f189c16294270b41566e2d48632ab33040c098554b8c2a552aacbc5f30b6e497c3f5941908d618c2acad41d0b39564e11985caa84718442f9859d0b6e508aac8c2372551563e9ab85e72afd489e3138495040e16a491355799082174cabc558d848a4452ac5c1c7092a56262238420a41f0b5c90755878c3e0b5c62d86faa86f50dc31952e9a5d246daac2d40924524d22986c2f907064c32a16c2f9070250b28cbc03f232d476e2b591da83a7448c0e9405f8426017aa5cc06529714ad602592b4997f17dc65f557d86f255f2aa7c5f52a9d552e2fa954aa76306249d846f786f61bda355c2130d55548e06d9522aa6b19dca9a54ef810653baa9ec1a903894f9606b93e490d3187443453e788a64f9a422c5dd1089147e21f851e84d304e4134552581b65492a78c0db29e153a621c94e8a9af04dca6b40a381b6028aa81c4632a7953060ce81c2a74f08349d353f781ce5302958c23327ed2eee1c08bba87370e6c95852c78cf24b1a13cc0ed04f14fbe11693eea993053ca814051845a01422c0c44d0b0145fe2ee917ea83317cca0c54b78bba52daa40c1b3299120d630c8834817f035c05f53a384524e8a9dcc0db27714ece07093b2a66f17d499b47d98cfa1f6240bc133102d0ade11182b6900708bc4014a55946e2952048c0e701210cbe01e832e81c7038ca4052df88824b7a8c9c4412325460601b9180ab0718b406482ccab030de416b957ca4ef0e4416b927709a555fe1e49114aafb0ec43dc94dcaaf748ac42686d4aaf3377c1aa55778b9a17449e5450b838e081c285523f845e48fa13cc22904f20bd2abac2310b9555ce21d80e10e3d55c607780aeaadf19cc2c5556d8886124c213556b83564a3aab4c6910b49559e03d807505e5559601f81370e59558e3358586aac318b4253451f827a1a6428f555f81da54e2aaec0e72599556e07981caaab303bc9f455578e9e045aaaac0f3253d455e1189156aaa7025c04a85eea62b03cc2645171a2e2138c27093150a1d0f5e31583d70e11554622b8474aa9f0b6497b954da37a18daaa5c2d70c6555262218422a7bf051c0e053b1a9d603fc9d842cb80ea4f7a161c2cb0bce0b0aaa3c5bb0929319e63381c71c351cbe303872eaa8b216c37d55438d2a143aa08c5f3282155068fb913b0abd54fea6c8532aa7b0084012953b82da14caa9cc08922bd54de2fa9408aa6b1974a2b5533833a14caa98d11f256d0ad607d82b48a0b04cc2824ca98d320c2c654552f80e6070aa96c46f02fa54ae03f952a8d570aa43554f7b80ee3deaa95c0d7014154a60e781f8aa4f00c421a9200aa4b020ca785523831a53c2a90c1870385547e0c381c4aa2303bc05546ab8b2207fa085c6ab0d46042a0e9c445029e13fc0e947ad82de020406f92532a210a5623687ad2a210a2e14585e10529074e0e98424aa3b13a4093551b824e1e5420c5519a76252faa71c14f29c5545e2238424aa2b114c295551383d251e40f6551181be11b4050550f829e52b607281c8856b04cc15a94acaa1b065c9af550b80fe035c05e5509821604c2196c327065a1962a83c445084149ae190926a91972334465807caa0b08cc1a75503889e14aaa80c00d002a01f2a7ac1af29e953fe08594d4a9fb113ca7dc0f3098153e608d866d231953de11985c68117022c04685eea9eb140ca7254f3855202eaa38c22128e153c624180bca9df0624a76c2a1017553ae0c493b4a95700b4a5554e987de164420b41b183624b32051c07f08da028aa73c6710dd953960a2935ea9c700cc075807ca9c3113c26454df8eea1f02a6ec3790762207aa6dc65d0da51bde1da82390ded) (q (ReplayFast.packedGroup 6 0x383a68fc66d0d81346e25a8dc49a1b12fc82b4ce7888a109266bc2d723e52a466868a9119ae347c29d8d1b19ce12d48f38d0d19ae347c68d85f5152214ecb8d4d21811e05b266bccd719cd340634386c299af346c29f8cd71a1a2a4429c84b50aba1fb488f8d01097e07148294d018a8234042a397251a415ce68f49314ae6f0d049b557358c22500c8fb536b87764a049b5573381e20bd2b98d3750a095cbe8de9630a843184416c839328415cb61a083e2ae57180429e86d699af335c6864cf58682198434e4cd799ea339c66b853915215ca628a9124ae4f0b648f94cd78a8a3404673854b1a424adc42c872319ae19c4b9388570f9a115c25585590a22137c1fc84750bee346ab93c53f19ad5c9633f91f6ae47152c38a57218772561ab8bc6890d85335e68f8ce70c022a4468f971719ae1b5c420854b1a421514680911f256e33d62a48cf4ae3f12c42fa855910861b42b8bd7171a195c7639092faae37335c36b57198cee1bd2b8bc53b15215c5639086d6a7af0eec54c47798eae1de49eb571380fe02eab88c27d2abd5c3e33486e8ae1b112c01c804501ce48fa9dbd3b70d1253e2b85c3a323dd5c260a39164822f04ec07e8116ae0f03b417a47f58fea4a32b82c0ad2b46093c1b95703803a01c408d57018a2a4b72981c24b26055bfe29c8c36adfb1fac3d256fb86fa0dec52856f981f652aab7bc5350da9594e8d994710b411ffe2b487feac530e4cb1455df8a86594aa91c37f2bbd53be0419522a8ff0364a77415f8bd6057a9a6c5ff26994ac602292b0a82f0754a3f473180821cc2937c5ff269a077493752c78bfe16b49a69417258d5bd66248c5d0826310ab79c15306ad167e345859ea7bb01e49ee56f18c0e58bab77c5b72dd15bb63f596e8add717cc2db9413286a5ba630984b10c615b9e30786309023115c40856e58c4616842cf81f308120abc246922d0f1d5b8e5cb85b317355b8611d8354a3e717dc8f955ef8c2612c4af756df8bbe446a92dd25b0da15b761be837915015b6e1f98406a8f319cca3c549f8352527ab6cc4b10c6d5b5e25a85f70c6d5b563088630ada71874aea56d1896236aaa27c4ab289d146e09b851aac4318c4b108478ad9f07449f756198c025862b66c4b52d755066a0c941307f2144426f54138cbe504ab65c7e90f45360625884b51b015b2625a8c8aad8f14fca7356c58896139ab61c3f909cd5b06316933aad7f464c28756bd8a2a1562b5dc5390ab9045e9858116ad7316cc41a479382a61e4ab5bc61d193d5ad612082c684d709ac13d85eead6705d479156b18c2218745b956af873208dc16a8264ad5b55dc97456ab8c5a4ce2b54c5df0a6557ae2db95eaab7356e42d3472b8bea1b42181c5650e564bea0b4c30302d20dbab53c6110c3a36e2b52c047008a06fa011c02302d94bbe22b863125de121aab9d1af256d080e12482028e331c64ab956a388a21302b50c23b0e4d575622b95d4ad3f19dc8fb47ff8ad6170478047838f064aa218ac1dd269a1ffc18a569d878646da3cbc2f9047207741ad879706294f2e1df861f04764f2ab4dd55302d95a660aa83c10f5246dab4bc5ed05911fe66ef87f8ad2b193419b47278c42115c39356938bce0a42b48c61f2a695a3e297936ea873447c6ef9438ad1b187437a5347823a4d1a6f4c5b71bd155ee1c2957aad170be43959408ad1317cc3fe53f784464fdab43c3bd2b095a166cc8dbd095a37f2b3fd67f191d4f6e17e93daad070ed489e568182aa57eab3fccb3095a3272b3ec0ad2b460234299477f85b21bdc3bf8264acf7568c79156798dee1dfa41ec3410cee20f2b3bc61d08ae4f32accc13f2b3159ce1dc9388acd359a4b3956758e2a1bb2b39cbe9072e2912b38c0c9058559be5f282d318a159b61cb837d1a2559ae0759242ac97592c65b838f15cd59a61ca839315cd56960b395a4a70b588c0b39384accf17e48da5665a23e1672b31c5690cde44dab30c6110bea4ba29d2c3412749597e1cb86d4acbb593c1cb8a8c907b0e3441e47a38f462154a1c565b8772305ab2cc6112a6955eeabd881ea737187c1dc8397273646dab2bc3b50762315a8f8c62b23e159563db95d682d705ac0b491c6aca7151cac55277868249dab27c3792c9d594640f8c54ac9f0df453b564d82aa1d9a3fac7f507c9592e1cb839114ed0d9e1b385eeac930b6416b8ba6ac8f0e8cac6564582aa3f9aae3c7f30962184cae3564382f63c42b20c2fb07924c061d19300ac7f068c0e2563d829e0722323c3410c8d453e1e6914e8b3f188c2cf53398c16040499c563b85ae56ea868d0d10dc64402b1cc7eb0fe558de1d888250f6e583ab1ac6070b1958c616b9630ac670d04ac056318c2a18dab17c039006e1632323c38d0c8d58b60308028964b0ec4592534182220c4a0b1c5672681057e32982fb078e47840b1924f02be471ab15c143241158a611b82d304c906160aa8184a89747849c2d38505e1509e1e892268c93512c36145d58baa19241aa42038406509a1b8c3ad06e1589e21e872cac4b05bc78f562382ce4782b10c5a907f21612b0fc24b07960dc2b0ecbf50b562fe2b0dc6850b3d195632886550d85586622b87fcac2f16a424a56158092012c2d356138bda0a3a2c4c589120d58460fc877b8ef61d62b07c2d707cd572630795c8ac1b0edc156560b83a2) (ReplayFast.packedGroup 6 0x2fdc15744af8c161c54374447388b2214c39097450efe2b9429b8da888b30ab47108de113b64adc1e082afae8e3722156c2ad0a960aba156c2ad18c2152c5cc85471b9235cc6dd8766855b0ab422c854b0a8e1c145cc8dc9095e12fc23944af8efe12ac6d444739ff20ecc6b944598a8e150c6f08531055a1c146e4854b173218ac23993391ae62fec1d9930506f61e943d38ddf10121da43d7819107ca047419e833103e6081c22c44738e2e0ab222cc5971c250ab61568d96855f34445cc42ad8a962e641de823b052e1b343bf82ad1c2615ac34586230a8e150c6e48621017236a425f84570956204495196e51c161f4c3ed85bd0e4a0abc0f985a707ea4b7c210802101a639247bc912d08e617c430086051e0a17bc70f8bfb04ea456a156c54b17321dfc2a38dc90a860ab43f187d7264236a2156c54b1732151c6e4823b077a1e2c0fa81f71bf61e3c15680b90efe186c2b386cd140a280c6f08681082611643e98da908ae44b42f88601246a387a22cc48d091e12bc259845b08b2465c27e84fb0996145c38c4dfb9732151c6e480b90efe186c5018769245a150c6f08413091a123c25784b308b611648cb81948f172e642a38dc90172186c157878b235a165c2a18de08a170bec103936f26c6142c199814329b136ee1bc8cc29b2f4d14630479f8c3e1e7a6aec60b074609149bd86f09a23055457e4be7a88621025c2c38b227906b619981ad066d2b9636a86651985276e37d86f923aa478c30f867f1c26372463091e51bc109962fb861505aa5054132477faece1dfa3ecd1d523921f623bfcdfb1aba2e1470186111b2e2b944ed8d1106fa36ec5f382390efd36ee5c28715196a3d947004c538f6a583a5c2cdbb170a314c6fd8d5d05ae276c6888ae52bc2574a6ddcae513b634441be8d5c970b152caaf8ddf0f5e18ac6fd8cb51c024d146ae83e705b22f9c080860b04824ce4afb84651b2e12fc6dd84ad17095dee2218424970b276c6888ae5170a055465a8e01038a40c47f6903d0dba05b4380873aaabf2b944ed8d110a962e140aa955f06ad5de633f91b6aecf5d9c6ae45978d02165a65acdd70d9e32d462997778e2e4d1265acdd72ba65ddc4ed8d112d0e32d2bbbc6011b2d5d9e4ed8d1107660ed4bb38b84ac57485c299845f08c611942aa93db2c555dd63389674ae9f0b548f956898aca5a2223ec23b2e9d11de23e85cf08ed5dcea6e96fd2c754f261d9929186f657926ebcdfb1c06276c68885f50c22375c5f38239071235746fac3b50f3f1e7c6fa8643279137d68db863d0f3d375e70185f513b6344465a9537070a1994424884125221fac88f8c530482357430885f513b634441da975723aa19fc6fa8dd7244e47941e88dbb27322e12ae9c54b170956261d9930caabf276c68882f9196946c62fa86d28b430ed49dd43f58b4e16841fa95889bdb08b40f549db93b6557c9b749dbaee60f1c4ed8be71aba314c1698ded23624fd4ae99243202d46c65728c532eee380cbba89db17ce357416982372ee60bec8d88dd70cfe59cc42b878504ca365abbbc54b2ee55dd64ed8be71aba0e4c572577393b62f9c6ae955f26de314c1698ded038a0bb480b83c90e2a407aaafc9db17ce059c572955f06c635740e28393078a5dcc629555f95ca276c5f38dfb02ce37b46ae81c505b2405caaf8f19013a365abb9c2d305da4052bb4c1e1066958ae34786589cff19c49d04dedaee6314c17d8d5d1bda380c1dd95a5170937b6347977318a618ac9a282fb2ed2092c6ae83af13b60eb436e86e11bda0ccc19d962b058937b66fd8cb50d1e2f9ca3882071cfe37d4adb8dec8b2f18642cb5769aee65da298cc6e1263218cabb9cd5d076e2e141dc97678a96380a8d4c67f28ad2776113833093b746a46f689db1c020e8c8ad96410e29276e6ae9753170a46a46f686090ad227744ed976707760edc701910d18a55d9eba981c52ece5dcc70197750e064112bbac24505f60dd48d48ded0a6245f2bb9c6cf0de61c448225767aea62e146ae8cb507220f146298dfb09a6595616b965510991b6629e86010db15d4e1229622a35346a41d1871723520e8c12297532c462e12ba9cd5d030e0714ba997672ee30f248225767876e5d9aba9ce0106ee380c9468841223e47d49cc8dd70a8236ea8d4ccb52afe380c6ae91a922a2314cbb68e0107224a34420911f2ea55dbe88f91b8aedb182ca1d576b811200a2bb4d15118a55ab63798714aaf30ed4abb96ad2af21b4abb3d34518a52c2616c8b08892312441f357658b6e16b46b557638cf25baa408c5650bfa204495147f5872e1fd2917c67b245d57b630995ecaec3111c21156a18d9a5a82badd75b0ab95d7e856857520d548ee29d975b24755d762d484090b3d5d6e42192faaeb31254548575786fe0ed4974469d8c2219dc424884710821fac3f4911f0c661a741ef859cad3b187cb4e55ed8b6e57b2baac3db2519504e33b969f2752504aba9c61f26961bec1dc8b56a40f0ee49035751a35e1beaba7c3bd06b15d361df86faa7771bec37c85d327755d2e42b934a972b16ac5ca5749877635caba3c54917315d161c58afcae87184437d57418b5620d2b97d72f24a95cfe2d596e6ae7b16acb7455f58ca21934afa4345a4021e741a2573b86fa5782a0ec677283a5a7ab8dc8490fd6552a707c5b30b56))))) (q (q (q (ReplayFast.packedGroup 6 0x7b403b807300f64f1c188856b0ada52dc0d6924d036e04c468d870f1a460a5c06384231ae63c047668ead1dd6257c1a0859118cd35ce38785690ad635a46b885ab0ffd348e2a080d09a37194c3278d118e261afa0d6c6570ca60ccc1b1808f035a08041ec4cc98ca6195c15d82b90665281632985dd0c9e2812661ce7d1cf60f8473c41eb8ad215bc13b822903d5319640781c50bc617ac1e884b9033e0b22163c6530cae0ccc19b81410342178c2f583d9295a0b1a5ffce8b296a39e25ccc7131d19281638a86c309a21bc43894311998e28341888d2702be28148b58b9917fe3a348bf87be97ff15a47068bff03ba3a925ccca05067a2e642b48e0d0ad6385c157870f258e04045ff4b99940a45ac2b48e0d141a0c44693815f069631945cc8bfe98cb281419e85691c1a199c50683111a4e057c5ce8d770bc6040471185fb07221b4c42687b707d60f9416783b7108a31949fe92ac940b28341888d2702be281438985691c1a15bc0808bff03de2e660ee81c51ce9281650683111a4e057c2b486530ad6193c50285c128e61b0422985c52a5e3a32188c5690ad6194c32b864f06222e6450285c128e6276c3608333066e114c2e28e8d00e646aa5ccccc70e2635dc5cc83510ad238342b7810117fe07bc0ee83a51d292feea9981c4940b15a4706856b1c2e194c3278a048f37070419981a1066d0c46663879b17f60b3c19e8d77173215a4706831117fe52dc0768d771732490c73e479b97f60b3c19e8d7717320d442b48e0d198e330c188c2f90cce08e40ee92a90f360c42630c44b09c52fee5fd8351074a0d446304cc397fe318608083a697f72fec6bb4b9986f60dfc5cc4bfb8ad238342f585dd22d6331c146837924d22ffa5cccbff0202388a57ec6c108a648f2572c1092975281635f82af0b5a3c02501c5e30bd648e440749db8ca615a42b5864f0b82089c36084530b8908062f185eb04020b1a4b0c44f098d25162b4894492bf332465e85ad1981255657d8b050b662c024a6cff302ee3c8a432c8651f3d251633993a092334ef442348f38cba4e6a432c17d1e451f8e16b90a68fb74e1c1b7478f875a45423c5d0410dc640b238cc37f0dad1a769ed912a8b4b20b4403883489ef486c54842a589ee257c152894b0a22150422f8547129a258433f895100c2012c0228067129214dc2d284c9094d169630686f51a36256227bc2a51296005c00a845f0a9214fca9d42a592a2144438c82a512be1e3c320863d0a461f8c4a685a50ab21fc43f687e1223e13dc95b84130f15169634e8950854b0a9438c866b12a2012c02485110c0e148c4a687e30fb614d437486b50d461c2c2d2896112922a44408c45710d11f6e3ed85588fc712c44ac47db8fda447c95b886512c11e3e4a8851125ba25223c5c9610c362a423b3cf3f1ffe05bc7d9471980c6019c295895b08fe254403080650e32258430d8551152217244ac84c7039212c42d990548e33256c4a885110e4a21643918949228614e443a42a588fe018403384c70549168e2a1852a854b25544a885110b46257c33182a512b61c6442388410fd2447c39289610c362a4433c91a68e4b1874b8c471992aa4bec34ec53b10e90a964aa85a312be17ec364856512a2012c024804512b2184c258869d12c21c6454886850b4a169c2d486b50c4e5ba47c090f9212223cc40d8485054a44b238cc5fb243616acb7688568d3b25444ac84b10b46257c4aa85fb00ca019c30d8a910b8a16acb74910710361c1435c872121be2514baa90c48b4725544a8806500ce14442d189610c362a4434e89590b8a12c42d591068d3b186c548870b12b25d8c4ad45a392aa144430e85a30d3a1c64392895b0cee1bd442a89450fd2449448c472592a2018c030804b00921ad4ab4895903922a4425885ab20a91c662a2869d92a2018c025804900ce253429592b70d6a1a8c42b85a512b21fac54885f32e79168e4aa85a30d3a256a2d1c9510096012403280670a4625344a492350956115c2ed93290b4621a4548469d8a22504c4ac461b8c461a2cb0a45bda09a120c82944fd8cba17d4308867709fa16f41ed83dd286d16f627e865d0bea184433b859d2b2a215c1f0940e89fb17d432e869d29b513ee313820707ea4ce2248c2d7092258c2265c38f2b0d12ce1ce91b0895f3c9c79a831d1e6111ce334945087971a5417e8658855f093c6d442ad8ce21bfc999424f855e0ab46918473015a11941278b990db6568c299424f855e11cc1568d23272e56f46b9824f17f60f3c1e5871526da3182239c77f055a348c57e82af17f6027429c824f08e60f3c0d487151e4511ce1568d231732071436d8f1e849f093c1578bfb0efe2bf42398b990a9615242a28e211b92378430e8bf70cfe502c3e44473855a348c36d84730a8e5d247104473855e2fec57e809d0efe14e46e484bf09563cf49cb9052849f2bf41568d23055e11ccad180ad049e4712239c2af17f602743bf8539055a348c79b86db173215246e484bf09563cd222cc60b0de10abe22c82ad1a4609143bf96472c46387c38b8b99038a14dc1574459855a348c3bf83c9078e1c545cc81c515fa14e4157c6db20b90ab657e82af055a38842a28b990782276c4299145261a330a157c4731c3e1164338853f055a215c42987cd228a12bc5fd8afd1b520ab4710877f2226) (ReplayFast.packedGroup 6 0x2814780443f887210fc7714bdf8ad615b4212854108452f6676f85751d31281675685911dd527e67808ee70aea3a920cac1951d1526160d287be930315a42b592c88ff34d343fc942c8973490c0e58141038a01dc25c4887868255f240ace7904b239f23ffce2b1cf2096c73a47bd8ade15b4034962c832f065c19d4765844e08222bdd34d0f7a211c88e4577a5063942283c223101d0d2e21794aa8693085c10d8e908623134429942db8c9e139a130c56b0ada141c212425f9d1e15d475342018ca6195c2b5856f066a0adc9e74195a92a39d209fd25b0aed031606283110ad204fc3898715020245ac35b81951ad209845e982db1911065609f871302020c442b4856b032a37c46fc8cb92b6e2faa0cac349018a04fc38a86b70d7245ac3898101062206540e28e8b1d0e39d42bd82d91cf203b407a8e2b1d0a097c2ab8e7d0dc63a220cac34900c201a403a80c5027e1c5435b871302020c442b4856b040220540798195096a2f646d38da12b6e3262100c56d0ad20d2403a813f0e26193c08080c50e2a101c35b86b90bc617ac10082ed01ce0f441668323037e45d42724201820208041884349818a04fc38a86b7069a0d2c389810106220bd40e582019cf20b642bd8e8a832b3bd475c82d90af504fe062813f0402065216dc1dd1d45080606283111e02221c1a592af040215ec16c8ec505ea03c47464201862215a4100888713f227dc16d852725350b6e8bf8e8c840345ac75285690ada15d477381bb8896101a0cac0c506220984780813f98ce490c74640c58ca6195c09f947318ce03144ed8333066e46ac74640c79d4a3b1412d8e3e818b15ac2b4813f0b821ad43ff86970b520c442b78713020237b40628d691ae226144c08bd3191217cc30781dd269a3a4c7488e9f0f7a04f416d821b103a0d2421d8630818b04fc3898101018a1b8c63387ff28e60c440638195039639e20dbc6530cae193c0d0819b256506565d682d922a22f1c1bc8bb8818f1ffc09f8c6728e63ac47638e7d175a0f7c0e483d11d9d03162b58569027e170435a8c6728e6347432780c5279e089c50240c5827e15ac2b485c10c9e1ad463394731a3a047450280c5027e1ffc2b585690b821c4c2ee864f0de204040638bdf104a1edc40c876506ee1ad4a3983110ca6195c1138333075e06dc10080b103762fe416c819483770ddc08095e517d506de062813f0ffe1c4c080856b0ad217040638bdf104a1edc2ee864f0de20ddc35a9473175a2fe45c495d718ad031609f856b0ad2194c32b80c50b8a089c88b40c59a3a194c32b856b0ade01bc03d84b90256471c0dd81b7018a51020ddc07b097204bc09f844708a21ffc2b585690b821c4c2ee864f0de204040638bdf104a1edc40e91ad06ee1ad4a3985a90bc617a42f584a719822fe45d681bb059133066ed8df9106a36fa65ecc6728e6072a633c5690ad6317e03a93fa832b06545894bf98ca6195c75e8ebf0aae39e41f38eb901e607241d781a306692f7e2d4831117be15a42b58bf5287a38225efc56b17be17cc62f8df917f212d416c863a98bf17cc307943f0c6212d45f54bdf9b4e50fc5ec40c7827e15a42b585c10d6a193c26f83110ad235a42b5813f0b821c4c6b0810117a6260c32786b50ffe16a468e86530cae113427185c5044e0cdc08191c7018e20743de934d1911031e2b58d710c1e15a46b485f30c665ba416a8d49185a031c1004b998c1e5132502d20509bd257e2b5856d2ec11ffe2b58569027e1704329864f046248f403a845305ea1b040808712827f0c44329864f027e1afc3ff88878ad6257a09fc13f0e2915ee2b4856b2c3909862b4856b1ad216ac6b841ad985a0b545e9413f8ca6193c3618529035a098409f8e8b01ca194c32b81c9034a221a09fc311027e194c32786c30cae148c2b58527256a06b4130857b29c203cc745457b9c9a3ba42f185e90ad6129c77a84831b8e35245ef95b7194506b632786530d8606b42b4856d0a4e101a0d6c311035a2e642b4864f0af6139c65e86e31ca915ee2b48d69062204fc5fa82d90bf2194c32786c30a4637746f8856b1c12195c29392b50a521444502857b1d6a104c6e18c5f09363ae425a8da098bf15ac2b48e090c1e178c2f484a7095218dcb1c855e8af715ec1764261862206b409f86530c9e1b0c2b585ab1ae22fe416c82610aea3a44a328e748af70e948b2936e84c30b642f9856b1982199c1c681dd0af63a5c40084d5099a1e1c7298ea104c205f457d4b998e26194c2b5864f0d7e3c044afc95f0b6e16ac70d495f8ad215acad58e10858f18bc762413f8ca6193c0808d11020206b468e83110bd617743878d731e020b1c4af813f173204bc62f828f22c23a3262fc311035a04043878d731e020b1c4af8d1d173204bc09f9233020231663878e8c9733040c01a8ecd2b322e6474681970342067c76e924d07b609f476a4b999d9a3a3476281a107be3b724afc6530bd6195c2b485dd0ad615bc19a93cf056e0a3c7468ec501d6051c0e082d707a231642d58c5e858f15a42b58f011d4a3b3472f830b12bd06b632986570ad215bc0f6919103de01cc03b8337020206b40958d1b0e1e4a1a0d6c56f0ad207bc080865723224f1c01b8d1d0bd6471c0d6828301120dcc1638b98835b00dc68e91c70ade15a40f781010ca6195c8c883370666)) (q (ReplayFast.packedGroup 6 0x391c1308ede8337000472c8e81028e078c2978e6f02ba15142a081c323d203ac07980e517be066c7708e471dbe3994130c483031228920aec0011cb23a040a3949903c614bc73780011cb23a040ae8e3302ea3b442688147231e17ac2ee853f04c245ac0ff42618ca617ac2ee864f0d8649240ffc28f0759078e74081d38bd22fea0aece8103fe000472c85e30bd215a42b5814703a605740e191e9263603c407980e517be171c7598ee11c8e129c76f8ee50c5e120c0f18b931b7637020aec56b0ada061c2a481a7033a06a40d185450852391c7378ed71cca3b7c04180ff04c23b441a9815d0ebe1d843ab874529ae549477194c91dc109862f4953329a63b9a0e9c1ff0bd2074ca998ee70a7e1c320e9c0011cb2051c2b4856b038647a498d80f101e6171c7598ee103a63b920ffce8103fb152c0e241e38ad215ac68541b7834e07120d8c1472ab506ae0228d22833f15ac2b6977a8337051c01a8047020649340cf94ac81531344771400180023a0202cc51109c900060008e3301d612e2000c0a9000205bc7378e8100b2066c0e2405980b202a400081ab02de39bc74094a30ca6195c6328f71263506ae740819781e212e2054c0591d92086c10b8eb3278e3a5a000c1971dc2016476481390002399407d81ab1c6606c408980a901c2080475941b180b23b242b4856f06160c2474b8ed1050607ba0d5c0011cca03ec0cb8ee100b23b2409c856901be02a4089830b291e3a5a054c0fb007e3b8402c8ec9027200b42b5856d0e921d3c3a99201085610bc76f951d084900060cb8ee100b23b2409c802d0ad606c4054879d0e9e06dc0008e47007a1ca43b681ab1d2e0c2c089800903c629ec1a389f31b8d077e2b7856d00665daa0d5c1971dc206dc0d880011c8e01649e38eb3007a3b2409c802d0ad215bc8c8924903de3a9c7728251222100060cb8ee1036e02a43a781b1008e01647648139005a15a42b781ab1d66000474b803715ca39bc07e81130612464492481ef1da23a9c772825105063804719873503410006054874f03563acc0cb8ee1036e06c402380591d9204e4016830b04d2044c737800100122b9439480330eda38cc12d81de8357016476493c71d2e09a473781ab199255720dbc0591d92035407080db01be3acc7238e331d021e6c043819f1d4e0ae406540a9832e3b843b881b701c2036c0548eb31c8e3a9c0fcc2230572203a0e9c62f055d06de01681971dc206c402c8ec9027248040208ea700b23b242b491911d2e0c2c43741b1885610ec21782611dc5068604080dd013d065e74080f309710166740805901e6490a060c2bb03610166740924303f23acc0608ea7034201643b680a90e6a194c32b80eb01ca38cc72381fd00fe027c0b78e6f032e07120d0c111034201a403080eb01ca06dc0e241a1829a030475381f91d66083c02c876d015201040e9802d2be2070473781a1034a39947238133264651fa0fec5690ade094412d93c31d2d07e65fc8e8081533b842b4856f01c2036c06f8eb31c8e38cc05493a31b863b4474b8251274d03060e98ee1044a203c06080e101b63acc15c8e4683a710ac0e940c181820c8c7328133044a203c18e8ed71bf600b42f185eb24021d6470181f8818308944078297063a3b5c1918e650ad215bc0ff87590e8a07f475982b91c8e063cb8980c11c6611fc24193a31dbe3a5c4af82191dc907f610a81fc83ff0c7476b83231cca089440785e30bd6380ca578eb30592062c10a821d1d0239bc74b8ee501ca520401b8edf22f60fec77140598bc617ac3aa8059044a0c8c18e8e03101e399476b81f9a95e3834164818b1d0239bc07294c083a715a42b58ee10876452477186bb29ed01667538dc9063e3b5c3bb86570ad215ac2b681f900b204ec7408ee303a6068ca6a8edf003a07fc77286bb08a653da0ffc6ab0b22391c0ff80e527f107e618f8ed70eee00b421f8de11bba3b940fc81cf03fb45ac74b41f9a7fe07f40fc8e470b220a5c0dc80d109463b7a6eec43f063e3b5c0a180410eee08cc8b58e97039e4ffc0fc8e47052e0a7c0dc80cb1d66003404395011c6610ac6ee87289bc3084c6f08ee4887f15a42b58075087e084c9648ee4887f035403a831f1dae01043bb85690ad61ca421f8ee529ee45ac35d8e971dc6073c21d93ff1dc203a47234dc99d4e01043bb8755005a194c32b856b0c9e399409980fb295e049c2748e091d66083c7068e0b00ea03546e492b50e52391c76f82a1081a4eba706c13301f6049c27486530cae15ac327807902a24ad477183fb1dbd372632986570ad6193c03a80d501d24ad46e487289c17061c0e48e809c13061c9e08e809c0708bc18e880f06460ae476b8e651c8e063ca574e018082084c3944dfb808200fc75383231cc937862b4856b1dce1adc2e0479b83e63784078833d0ca6195c3cd4de1867a52726eec0df01ae3b84723804522ad3726770842f1dbd371e2d68ee4887f10ac21f843304c3098476f4dc3810e51ba054c0870151316e62d91d493b7194c32789db0d7d36ee2d685ab055d36a602280490599368631991bd23612bf632985690ad6193c57e86be9b2f4c8ca5f4d7381ca4f7a6b4ce610312390a691c0350ade15b404781050051346e63395b0975b398c73585911ccd06b65d681ad1aed33062b4856d1e8d2fe60a6918e940b) (q (ReplayFast.packedGroup 6 0xbb417a8297044639dc091877b2a51028615c80a109260c5221fc009019608be00e95108197002406a86530cae02a674280db01c2390c73c81f9019502867368d690ad215ac2b78b911c0e06fc15b93aa80af00cc2b7856d0151002625c80a10012037406b8e451cf2035421f84ba8013080425c80d701aa00240fc92431c85002610085770572028428f819f00a6015c02a80d5000212f41178e871cee4eac74183ef09e21064a8d87c500121df2117c7bf045e178c2f5949f05e512f610084b901ae035432986571cc212f4720451f8ca6147c28745778972037406b80df01aa3a147258eb9040207e43298657097b261419d40a18972028406f8e8501ba519475c40a181aa4a7c22784b901ae03540508e42892f00041fc8496897312e471a8e2b097a448c0d38e2501b638dc0cf851f88863bf225ec4b91c6a15ac2b6851f033e12f4214451f897238d48918e2b0ad615b48f484231dfa12f62518e3701b6389225dd4b3000112e671584b9036e389225cc4b91c5238ac06a80db01b238dc71784bb03960ae471e8e270ca6193c03c814d029e3bf49e38e310d8638e46548e2c897703647178e2b09e2519471c44b99c5611460a380d5039510fe0a381a70385032e19d80870576032a215d23f0401097e00083f917b2164412f43158ad615b4aa442b988a20d1a112c3ef082906f6b08812282bb150429541178bc617ac2b5856f044a08248bb831d01ea4b82087c6670629040e237952a819706f4065405f8dc61c5a000c001022e017a07cc0ff0a35028624d84c680bf000408780a11c8615a42b6942b19823a2c0ae8e75043200bc742843d05721354743805f1cf22ffc07080f92aca078473040f981c21f7426c8e8909aa3a1c2ab84bd08de4ff4715405f85723a1402280390ade15b402f80df1c56021c014810304020ae4022856d0ade00e4742805f01be38ac04380290206398426a8e8709b23a242ab81f901ce194c2b5822f2306110474193ab0a1e13c46e9405f82ba39d40fc8e77039e039c15c84d51d0e06ac7458e85087a08640178045007215bc2b6805f1c56021c01480f90206398409b873080bf39dc02084d51d0e3a2c742843d1cea0864017842b24021f9c02f8e7b09b2147c2ab8e8880bf3a2c73a8e77005e10ac0e7822f2306110402f8e8288571354743813d1cf608bc8c18441275639b42b584d91d1211bc0bb8ab685733a2c742843d1ca24ff471580df057210ac09c813b1cf65c34743442b82ba39d40fc8e77039e01047458219005e00e4394874b08564fb4736442b83f239dc07380450ade15b40478ae50052398407c873085733a149fe8e2b01be3944745843d02ba39d410c8045007217ac2ee8bff0ffe0a3c47382b915ca3984172817d02f63a2473e86e307590ae671585771495077e0fc86530cae0cea0aec2b903be0ae4744916b1cf63a2c6608e850ca615a42b7864f09aa3a1c361869902ba4e8c0f58e2b1cfa06042378aba85733a2c8b58e7b1982194c32784cd1d0e1b0c34c93c702bb2ffc157410f81423a340db8e4e81430004050815d021d09a62f995ea821f15ac23f91930ad215b474184830571028600080a102ba12e474140a1821e02c400085e30bd215a42b58409014209a466084a71dea2b1c56285ab15910b9609996f885733d1c74240a18812043c05885e30bd212a425380a102ba000474484cd081215a42b682e528560ae2172ce870812194c730850f09e22b0215cc56b158e15a456286530c9e3a2c9d585ad15960c8c361415d8002045e2b4856d221e101a050c409085e043c000811702ba02820efc5690ada193c630840682bb14d42f4853305720002050c5e90bc602c425484a701b600f42b4856b1cda02842158e61158a2b1c44189fd03be394407c813302ba112ca55820b0b621714745415d8a6a51f2050c0db0ad215b4715840700fe11bc050844b0e7a3a1c3e385570975045e29a888a821f00042f4815d021e39b421f853319823a1406d803d0162178c2f485690ada133426c8e8704d23944203918502763a2c746802d02e201d42208e7d015e129c74186e304a20a0c13e84831cea39e48bc8bff022e37046e582e505c60c2c15187f4887f39b4715857702ee1364744410f82ba000421f921709b2043a163cf01058e3be2087c001016217a42f580990072194c32b864f0b8e043c95987bd0d57018c0e545c7816200e4023924d0256071225cc5690ada4c4a21fc00101d615a42b69039080d04fe33185fb027d05060a0950c8857011c08481de87f73944744817d1c550ae62b4856d0572101a1a3c5690ad648f215cc07500f253020aec0010ad215b40dd815d0c9e14bc27142698ad215b4a15415d8162000432985e30bd215a42b6864f09aa136466082691d0e3a24742815d13fa38ac203846f089a110474584a71d0645d42418e7b0d861a646c1415d9d0a3a1c05885e30bd2011c025815d1cc2129c4d48e8284d315a42b68407028e067498b426183c2143a0f1c147033a492a0cdc741013d04a63f287530251057632980470096143a054c045265900060008e590ad615b40ae81e30a5e39bc740819b04c2061c2a481a7034610a47238e651dbe020c07f815b0ebe1d5ca6b80a884c3066c0008e591d02051c0f1852f1cde05742f185e9038647a4acc80f301ca2f7c7328ee1094e) (ReplayFast.packedGroup 6 0x19fc28388570fd615ec4ef8a090c2217cc2e385a90b5610fa2e3c631096a26822bdc24f001e00e402c8035298e272c33f850710ae1fac336803713ea2824ab7858d0c2216a42f886090c6623bc16c897c8a0f003c37a86111411093e02c866d007200d4a63824f0b8e141c2fa857b09ce14d436886d70cca0ddc468892f04821824a5345c7849e01643368039006a531c2fd857b25124bea2bdc00f109221043f5911f243615ec2e386112e4a5d0c46b83af0482489a2e3c0132b16003c4e4867f0df225e41d783b504aa255a2bdc5c7001d093e02c8039006a531c007857b049e486c2e3c9c52e4a27ea127c03900b200d4a63857b001e00dc42b88530fd61c8488e89330c2e093c497956f0b5224d4a18891a849f180c331928d2bb6093a2bdc60300b2003caa384950b5215ec42b88530e42447449a892f0c22198cacf928c8af7171c2bd89352e4a24a22e3c9ed2e4a270a283c037007227b42c6860911c90b9601f82e48713198c932424fa23a1b4c1c48916837f0ed4a1640cb8ce2139a02cc06d00de032c2b885cb049e032c0df865f001e19dc01a8039092a26542d6921b10aa141c3f489a10d3619c402c424f849e032c0df85b70b5a16a400786f3092a50022d8c725235e4c7a2d7c03300723d0c879846d220d093e2d7800f037e032c127806d00de003c0df8677019615c437985cb092a147ca008a090a0e486a2d7c0cb037e197c00786770a3e277c2d7815d0a6a4954420911f23ee275a2d7c9ab0b62274cb0b800f0a3e277c33b85ae8b63003c28f89df0cee16b42d7c7250a0f197c01a803910aa214c3f487210d364bec288853509c111468a1913b0e490956125936f05f6479410386932b0620fa127c5fd0c2216dc25a94032d3d06fe00786f301961dfc28f899d0ae201a401b803900da01bc12785cb09921c3425a9231220d032e228800f0de61b2c0348033006e00e403781bf0efe27bc4ce80cb0ce6163438685f10c12093c264825511d506fe0078037007206fc4e780cb0ce616344ef81590c12275c32e85350b5e23620dfc00f08a21bcc0348037007201bc28380cb0ce6163438681590be218242648535037e268446989990cba16be99588410aef447cb4f41bf8d9600cc01b80390aee06fc50482558c2212d479f907d21de3bdc318846904aa56820dfc677006a00e432e931f037e211a2bbc8ef11ca4c7c3088561896a514a283c451001e264c379806900da01bc2e589ed099212d4883851f0e19114601b80390b5255bc4f789ed0b6612544f5443f892a27fa007c00f134a147c0078a0d087e285450b865d0a0e1cac42587230ac219cc22889e48ac32854506806900da01bc4fb85cb0b6e2794264870d096a441a283c53713c905760358035007201bc0ae84e0887f003c4f2866d130610fc50b80350072139427385110a6a156c44c89a50fde0e5c3009714887f19b4283400f801e158421f8553118600d401c857709c214d4007843f0aa622d4272865b0ce619c444f88bb118e17ec36888470fd2153445785150cf644944514577887e1584035806f0a9a14aa21fc51f0aee15840078035007210fc270854b09ca14d446188ab116a196c33988a724aa22ec30088490fd65bbc45f4577801e152c46345618cda003c01a80390a96139427388a3116a144429a853f10be231c45383970c021b5c42587230ac212d445f400f87a616bc2bb800f0c5600d401b80390b6219b4341870910f214ec27285110d6a156cab787ef2e3a25d22d8c5af0aee003c0358035007201bc2a1852b09ca19cc2a3896310f2259c4ba84ab247516be007896e8b4717d436b4577801e25f428fc6710a0f14fc0ac4451896a4982007c451001e4d1429f8716897b0ecca91902c89734014186902088a300d401c84e1001e10fe035806f0b4503361bf96dc801f00d401c866d001e5a3c273400f8cda00e401a8037268a1c2c007894f12ba255c27286b5128e21ccab784b52476254a007c3b300d601a40c381c9001e00e401a94c7026200340b683d3019a10ae7f4938d1f7d0c567cd96251fdd0b6e3859344845f19ac98440cd80d200342a3854b019907ee03f80d703365c4a0efc495040e1aec19841cfa69a0e043c141bf8fd24bac272419f8bea4762065c66f2de1030602480450bda179416640b588825b6a054c4430b5d0286015803d1275021e02b8c2d0766307a02bc3c10776303a02ac4d70cb1014e2db86110bf619dc8fb88572a6a507492f8a60801716dc27e40098016002406a80531cd2036c72080870155014e0058e6101aa00041fc864f00a6053ca7e85490385014e0d884e4809b0304000400b809a002c06a800107f2193c94f84e4809b1144005c00901aa194c32b80a90012014c0508e6d01fe08bc7368009006603542b4856f00ae390c06c80831cf24e8c15c8e75009a002c025819f088610ac28f404d8ade15a49d1800107f20ae40ca8e6d00ae35a42b58507056e4dbc0df8b3f14560e2c73e827d2ae1002e0008e8307de3a2c0268055006239dc9d581cf00161c6c3dd877729d202d40fd40a180120284aac8e8481830fe416d40a181aa0302029c0d500a6028474280c181b603847218e790182077a050c0092ab2014e004805300aa035400083f90ad215bc73680ff019610fc02b8e431ad2036473c93a3057239d40ca80a10202)))) (q (q (ReplayFast.packedGroup 6 0xceb8d84d2802300447c340138bb61c22008d0e70552425a006c761001a259c3b0800f001a23ec4d986150a3e26e4300848509a60b5c42487eb0c6e12d44d5400d801a003c4868613090a147c4888665095a0044467954f11e90046007800d121a12b4309851f1222180422b806900de1d842618159090a004401b806d0026033c42487d70fd6121c31884090b5200cc2cf820912121644830401382b2121401a8037007201b403790791f5e0c2c861829b002601ac91b85c5045e1722035c06b00da4faa009c1590072121401b9079006a3ebc18590c3053600043b0806b002601b403790ed054e167caf4923708420c64a619172854f003c0088013007201b4037820908462424845859121d10a6e01c870521dd033e30086650da61b4423887768067003c01b80390b5215d42c4400d863a0a9c034800f00da0a6c177806f0ec2130c00680cf090a00cc18782d50f06096c2448f04861f181411b8069001e01b414d82ef0c42115c03787610986121428f8035006e3aec7d190651d6e0c3c186912d2baa206c42486370da6282218ec29b0a3e239418e88ee854f12b41534489806a00cc01b8f0d1e4a3cac18582a3054212ba14dc77b05360a9e25589d68537147c3bd8a090c02121433286c90c4201a4037876109860564006800f019e01b41538e490912495442488412c325a8417989571ed60f2414d8f74854f1dec28f8a090c02121433286c900d201bc3b084c3017222fc3cd82a3054e1e74393884124ca275a3cec00f00d201b41798eb68f37147c504860100d201bc3b084c302b21214035958512ae0f3c0e5903c8f07147c5048601090a1994364862100d201bc3b084c302b2003400780cf006600dc01c8e9b20f23d8c79280b908e222fc92a884910825864b5082a712ae0f3c83b477b80d201bc3b084c302b2003400780cf0a3e00dc256831d0ef63a6c74e8f630172231c3be83d520ed1df62fb82a3054e47cc39388188ef71dec28f800f00d200d403682f312fa0b5c7d1477b890a147c007806900da0c2c3bd82f312fa0b5c84c477b8ef6147c007806b00d201b4179897d069e0b5c11790b713ea1adc2ba90b48ef7147c0078069007201b4179897d05ae42a218ec4ad0bee01a403787610986121401a803700721b24332831d0da61b443bb847120f20c347d74777806a00cc01b8f0d061a3c92244c03300723de42388f04863b12b42fb862108ae01a4037876109860564006800f019e1214008806d109221043eb87eb0c6e18c42d4831d0912392420487270b3e0a641048f66863b12b42fb8035006e0a8c14e82a10e4e3aa476c8e5b1d360c741858eca8ee30b54ac8476d8cca1caa3b0c54702b305644c18a0d0a3e285c0078913090a134c42487eb0bea58c44f28159141a12d44d2475f8bea5a1a39ec18f1f711cc618590028e371c5c9ab448582b2250c38d8553126a003c478891b05ae01a403682f30c2a147c49f85f50d9205644a18035001a004c01c806f019e249449584c7096258c47b590b71d6e206c38b94c7084242bc2428705225a0a9c852471b82b2250c38d800f00d224d4478891b05ae01b4179806b039245a238dc91b001e23c444f83b700d224d416b806d05e601ac0e4901689c312c420990f888d31ba430583a482b3147c234800f00d200dc036815905e61c6c835415982b2282439884e088d3056450484e108d21cc616b897c88d31c6c0ac8a0909c2003c0348035006e00e4036873112fa0bcc1dc8fa5127e11a4186830b11de0f8c11787b513ea1fac2f9975f087d162e0b78ff488d31cc438d81591412138430f86cb001e01a4019803900da094411b85f903ba0bbc4fa90ad1e5e3b0c335858b10362684234912c8e631c6c3988159142201ac036897d127e0d3c1a0909e8e63003c034806d05e5162e01b80392c5e162c2f8959a8e371bcc389469988de42a22d7c2f92795138600781590a3e24420aec3bf0e350566398800f006a00e40ae81591082447c47b97251316531c4ce86772d3a1514453415982ba056429a87310e56199448f415d82ba16bc27088490d324992270c06900de1cc4264803302ba12d436786f30b5e1c3479f803921de11a401b907d1dee18440ac853509c217d4365800f0fd61ff431886370b5215d4ab789ef120e0a6c2ce45af82ba1cc430881590a6a1384b9284b50bea003c01a8039298e23fc49486652e5e25aa270c4b50bea003c01b803910ae214c3f587210c6218dc1c486d70b520b3c1bb956f2bc6241c16a88de82bb1bcc01a803902ba375ca63888909c2214c39086d9125513864df867f23ee1cc20aec00f1206056429a87310cee19743958841223e59cc4b741598e621b3c379806b00d201b4037815d0992138438681590ce6172c2d787410e7a32d23a0c537096a4412270c035007213820aec03500720574270c66d09cd05764c7803500721384288873102b22674339867713265bac0ae89868e7b16dc9224731926a1994007890d0c3e26644eb92651082447c39891c313911cc6007890d006a00e4a638545055e22fc33b969c8e3708ec3cf46998cba199449c465f877e4d222fed1f70bdb46bc39545c79bbe447c1e093ba8af7215c3f596d48a0f490437d443f8c2218ca127c611286108be01b8039045d016693d8f92801f016400780350072147ca63824f1396) (ReplayFast.packedGroup 6 0x2784395888d0a7a264202ac9c11056215c92f867f00aa2744397892d06ee16bc4a883a3111a236ca10897280ab018c033941107f219c491a84df09ce14ac351918900a90a96022804b039216f401d845f094e07d4152921b10a61c8420888590e46178c0318017002a14cc0b6877713465b3444b47778ce2446c91a95a90236196438a86a309c5104693287bd0e550a9601d81c90096011408f845f094e18944e3972510ae1facab0890b132e12d42fb963112ed07d60e4803b0096011422f84a70c4a18f40fa89d523ee216439189972d9a22420fac1c90076047c02580450242117cab085bd03ea241441588570f0a0a944f0866512590a964c886430c7a196c3788377279625441d1888d125a5abc46d41f58c7a00ec08f91f710b21c8c0fa898d2d9a22120fac63d009601140e4803b23ee216439188570fd6117cab085bd00c601840e181f5054a12d42fb855d0a7221acb18887a854b196c47c89a30de20ddcb90896483eb012c02382a510fa14ec0fa42a5896a07de29b855c83eb41347e384f10ab50486025804508be558445c88b1113a2304b9288570fd622a425a85f72c62229208fc541039102de33486f08167148c1ff403b934e07243bb86251402283c316891510ba23344f484b50a822734152804b009200ec02280471fb2423c87b8f7f023e04840fb81f5081a104405b80b28eef011402581c908be129a2dec5db0bbe129a228c71525a507260e489a7039226f44f484ab0b7a0a9629c889a83930a943ce801b00ce1eec0e488a9080e1e0c2aa87770f36144422888c48f0722a429c8860839307243ce87bb0f061f123eec18f1f851f1e3cd87108f8b1e743dd855503921f1442c87230096011c34a91a28f8b4e644b241c98f3a1eec152801b00ce101c25585bd00c60184a4287c508e2072482347c580c601840e48f1c8b7b01142de47bb854a1e7400d8067080e262403180610386220ca4285390ef73c7c829846d20910a963ce82a50ef622b449386650f76214c390926513111eee025934b243626bc0e388fc8ef70a943bd879d0f761ef629d887c8f771dec3ce80450b7a1e0e258899a8ef71e7415280450a6e12ac2decf7f00c6018402581c90b790a963bd82a50f062312152c77b054a1cbc3de42a58ef61eec15287bd94261e0e3cd8554854b0ddc3ce804b008e1f1415285c70f7a1fb449e89370962157c2aa85110f051f16303866f25a6018c0308017002a006403283a322be07a40e4811b0b0e138c35a899f112a23b4255809d1e390a960258047054a256c3c185548f7b18741e085c705f2478c40c8853228a207c986835706aa054c11a85d10a661794435887d255612ac8ee88928f7722b44dd89270e5e0ddc4b489b707765d0c429885b228a1edc1f382d911aa0e8c441958912951dee03180170ef622b44dd89270cde1cbc1bb8d6d0d2e018c03385110a5619dc4a2894b0b8e20bc89289688ef719dc39288550fd21dec46488a10cde1eec288912511491eee03180171ad91dee39288550fd219dc02580470ef625042aa95430a2244944bf477b8f3a155439288550fd2018c00b801b008e1eec3bd87bc8f771c9442c872300c6005c00d80470f7614443dec11b22e11dee33785690ef60bdc8c347bb92461e7e255855e8ef7144439783770c3a19dc00c80650cc244943bd85a9236607a4b85887b2d320a923cec9ad0aaa1e6c3bf86772d1a21543f4879d0a2224b489289728f3b012c02395428f37012c02385230f071a1c287477b8cee5114b4647778096011c26f864d0a1d1d86252849f0bdd1c9e0b894b0882b48b441141a184ba05d40d0439b87364df451c40078e8a1f0c05e8007082918861f7842d0801171601580d70e3d1646ab880ab0502022a2c4d137074d147e03a80730b91130e33d8613082616cc257c593100e121a244c331267e0cd2242c84f2e8511d635286ad0e750ffe33684e2863b113c9f0430f805a00ac78442b7969a2d543098b4908ae12b42fb82b716b61b2c43492b716a6215c3eb87eb061e1a14177862716320ffc5fe9689063a2d42187cb55169217dc256861316b64adc42b87eb0c6216a43e6845716ae1c3caf68b510c0e19bc953962107f211d429a872f061e0e8c585809d14410c3e5aa8b490bee12b43098b5b256e215c3f586310b52115c4348b53092a0ffa15bcb55169a0c3c15b8b4e861f2d345a787f316aa12b41878b572d7a14e451042b78bee0ada1ffcb19166e08ec3668b55169217dc25684570c2611fc5ad83d9256e0efc42b87fd097e3b6218ec5f7095a115c3358613061e2d6c3658869256e2d4c42b88530d0a0bbc3e687d70fd61c842ed85e723e62ff4b1082cf05aa1ff404d8b0b0c7e0a441d1837723622d62187c5f70e162d3c5ac8b290cca499442482b78fae0adc4168b5285df184c3f587d7095a4bba15bc4b50fae1facb74975d054f115c309848685370a6c7028539160d0a6e29b853d15d108be343866d28c1073e33383810472073c93783df0ff10566103958309f5049682283df2055033e21b83fe80df04dc092406d896a12b4679406b86c6042419d4069801a01f491f82310d7d00e600680f522ae48fc35f4037866a0adc19b40358bb6179c149400f876e405a006c51f001a26840068761130e26644b1800f11ee17d424284d310921facb1884b1131d)) (q (ReplayFast.packedGroup 6 0xdf42198bf507820e940e2902c86ab0d545e742f185e2174c5f886611769174e47185d305f64e7c29f80548ba710cc5fa8bf305e22f3c344865b11c6174c47283b917510bc617d82f111c22f3a178cbcf05e22fc434482fb11c623a45f9853f00aa49ca474c2f117e2174e52383970d9e0bec1d68ecf273d0bc62198bf50cee2f3c2e98bf311d22ea4178967291d3174c3c748e188662fd41dd83b9161e56945d445d388662fd45e788e917524dbc2e983bb02ce2c3a2e9c8e917522f3c4708bb506820ddc2198bf50cee0bec1f287b30f5e1fa488f959d0ba523a65e788e1176a0d041bb843317ea19dc1dc92812ce5238688a85e128751b5623184650051174e8ea8bec88672f8c5e785d31752152c58783b708662fbc17681c505ae1c1480b45d38ba62f0436a85d31782092c1e683ad22291b56471824b079a10cc34791150dba23922e9c6d517de151c2e98bdc8fc740349b945d38962150c5f0867b0a2a157c3f887e90ba51b562198bf10e162fcc5f793370a8e2f7425888e923ce1c62219cbef179e4d145d482d708660f245e0934517522f3c1ea8b0f2e76291a219cbcf268a2ea43f18bcf268a2ea41db854b161d0d6611d83bf06b10d561aa84330a8a2f821aacbf30a962fd436a8535148e2f5c5f183970c020d5436b8be110961c8c89f854117b91b562a58bf517e6238c2a488e117ba17a423184650c3a2f5c47786d51782059c2a2885d17c62f841bb83548dab238c36a86750cee222c9398bf091c32fcc299815302ce2f04a919682886714fc21985df0a6654cc5eb8be302ce152c0da8bc1148e2fd41da8539208110ce219854b17e910ce2198be291bb14e45eb44338a922f7495b88570a922f74a1d86710fae10cc5f6882d17ad10ce2b58693226e0e921aac35510a61c8421986d686ab0d54587867f11c6486c95b967317da2f740958ba8886718045eb4355877610cc5e08355176910ce33f83bb0df221543f4843317e2174eb948bb4886719fc1dd86f910b61edc42c876910ae1fac34484331752174c1bb88f117e62fbc4708535016e17c446e963091c319fc37c88590e46157446ec4b517ad174e1dd867f0df221643b4885b0f6e1a242198ba92e422fba219c2fb22a20f149b7837702a60f949a3819086ab19fc37c885b0f6e214c8a2885705f24dcc1bc94dd2aee0d542e985d717de0f9c1f2833f08660554523443385be23744708b0f11d61fac3eb84b12dd20b7424584870866365a47ac2f906f20d52478c397148d239e2ae88430dad1f8e14b8bef05da1f8a178c8530e4219744738b0f02ce588c17891fd06ee5bda473c8e717c523be29e8a468a0f0b3c28348ed8cb2137c1fc800091d715245ee48e791ce214c390865d11d2291cb2f8bce91d314ec52348e7830e4d2c90d8ba911be2fb2472d13726de14bc02a41cf85f2073a462c5ab2699058e33d91ad0fd2058c2c984eb0d35099611b826488cf184411c82d9076a0dec37b88c5279a206423348df8c4e092c1e2820726de095490c808f0599236e1ca82391be9236603c930e91af17dc25a96e68c0b18148da40c381860ba4b5a45ed8bda5c9246ac7130d7904ae103812a91a75b1427148d1876a46dc8aa9372919f159c2098cbe82430e1409047798c2612c445d454d8a9a154c098415b81fe06240ad41bd8222138a002c6092ac5000e10787790e8602ec00180050379106e0d49232825718949d6841b01920f44166824d0492222c014812b2bf923361df9388918f1a142dd866b0d7d231611c861105b259e489a46438c8646c2461c2212c1522fe1f39263103d22ee2ac96390c6122d616a95ba915f17d49ae972491571a0c3604851811205b236ac37f076a46dc42991450e421b5432188508f730ec43dc48a9805600c422b85f7095a11e2453c83523924ada452c6072875228e98f921d2641045e0a493b6801b003408b489f801a280a34ec00d0d392276006962a91330034adc488b801a4f6a444c00d22a5057e006815e82cb00340b24879801a524a439c00d23b52116006884490df0034959485f801a443242ec00d239920fe006917680530034014407d801a01f234cc83f0d3242cc23690aa8d3311c434c483f9e5a3cac2358f2890570d8c1d34827ad860002407c2cb29c1201eba891b08ff318ac31182088feb3d840c78fca8fcf04d409144cb8772132a27dc69309f51f162f995ec8607198c181410f8bfe043a3cbc5f30f2d0a9e25682a680af0f0c02b47bd81ca26121fac5e507e90f2e2b783ca8967199425947bb86fa5a023bbc3810eed044e09981128e4f03f43934225885a089212ac3c504a91e7606b971286d7554c1b543038d920c0a049c5e101251e5e307920e8f071b2cb6947778cce1e5a323c6652af517463308646830b0df40c245bd8bf250ca23ed6072039104633b959487370124a5c41f58bee5802089c0fb022507261cd839f072e0e745d8416ba26e57fa090c721228a0be4a0485d106a9047e33f957880ab00340b592168077011402581c90b7a00ec08f845f094e5584312812100aa276448794010786209c429885b228a1c843db81f5141650ec1bb8893054a25641d188e9223225ea152c15508f907d60fa8665126d07d6932899a80ab072401d811f00960114090845f094e18942f195610b7a07d4152890513aa20ac429872100aa) (q (ReplayFast.packedGroup 6 0x19c4b85860b135e234c065844b00b614ac03b8119133214ca469c703009a1c5c338860b04da234c2f749af8e76554c2a5816c935b23ac47784b1155d20a66488828935326a47cb49ab8c1219cc2c6828f00b61014123888a850b1114213427184e20a124d4cfed02de3c724d2c11b0d1e46324d1c14b257926869b895670a55267e0be8f12933b0f249c049998bbe584a4a5c94b18460b545e4492b92561dfa45fc2d7117d2656b1c8636921b1ad4a8a443da532351a14ec6b51219094e129829d03f50c1e21e8f8d1f220c1c7c9430d932a0c347d4830b20e5263e4c78f96932f04e4a5547319f1e1cc48094995861a0c241838fa0932717d4a29898a9323383c70c8e06931f4094185900a931719948d8430da0da3e9c18690bc92d709dc9718658921b114c8fc402b805a00c40158f0a8e03544c08c896a84930fe4000890d04ee08a4073947103d20bb497182490c56016c38082cc8ed71dac7c481351f2126264af8b6092f759fc25896c8861f25ec6b18d668207040c187495392de254a4adc95b01c2037478e4987861e3e5a4c2cb1905aa2c2a469c8d3284a139a3ffc1950ffe0bc24c1c4b1096a34b24bfc97f171e16cc5c540e3a952154c071497f8b6e2e524bec65109cd0e86347848886a73f0c8128135204a3fb48188f97207a0e841a9497b8b6e2bd24bcc18b1fcd25dea3894792321172616b8b08845b17242e0822d2c6924f680c842ba04a0f8481842a188560a847a6818f1f6d1ce639c8f968c7724f431d458787f20004141828904ea161ca1285ee92eb1c044b9c35f0cb124f6070893c92df087410a821b042641c24a9c21312a525ae2b786588427082ca3d821292a7085c10f90688e733e3c3178f9c8b8b0f4c19840bf8b8a1cfc05f405da78e08a402e951289730124111807c887b12e41d0c3090616401a187c3a11f360c3c7a28f891e123e444a98f9c8743036c7a24103895225641d085050e9e1ce44b5843d20523c540818f5092d7416c7af81031e410e86254895907423d224b4c24b079a0b324b3c4b5096226223fac7f5208918e631c877e852b10d414a476b827204cc7dd41139f2e3c74089876b1f8523f602288fc92cb012403e496381ae037c7b5443d887a087c172495b9e26037c80c495992b625624afc4b509622d724aec7dd1eb1256e06f80db1e05256678e80d71eb1255e7f98f6103123f2a1d0c03d005a3c3c7e48fc71f7654b409c83a08fbb1f7481e4953820610f401f8135043e494a089c02d1ea23d647a48f5f027200fc089821f087a4c2a4a7c1310d1e465231dd3b927663daa31cc5b31bd10ade15b8b4a8b9b1fac31d85cd0c7111362fa865d1b41108e22683f3016a16ec211494b85b20b5c5d249479f4e3cc47b7876b1f9d250e3139614928317d43bc493f895a34fa478cc2f11e230ca49ec0d91eb11106025844100f9066e0cd950a824f03ec0934939ac9224e249dd2df09cd1dae03f876a92732f3416a8c26926f209c38b87130d061b0c29480b32a11042e0858130926b1824499c66b0b090e861d08736925f14ac274881727261412496ce6d1cf639442f58e7d06e60c240b88a6f14da24a408080cc8f5b10d43d647ab8e0a1c423a3c4832a4a1d1c11247518ea2426c10a906e8ea3085c10d906684271d44109821d041e4212109c75120fe084c84e47518422087c10d90808743087cb13435382e258141a987510f560e82495c2af096a12c46c14477813611da494ca3b14da28e41bd8a6e924f05c40ba8f08854310ac0c6818b1e91000e1508002834b06949ca476bae62027a1fbc1372761045e08b83f71e8211ac79d43f788da11bc87840998e161a0c33480990dd2176c49481c4822f43bc79f8471220902663b5814d244a1c2c3418669124e07142a989290bb6179c2f285e30c4659ac08b81cb18be01d403080e50d7a026429184270cb20fdc445492983521c22493c1c507f200043b5814d244a1c2c3418669099a1af422692b124e6072c1ea806101d648dc38492c90bce17942028099111524967b6848321611dae38586690d061b043b592370e1218ac0e2929f034601cc244458b8b163cba08bc5850d76532c2b4811709c9248e6d982d71871247e40e96e8923741740c08f22922f41740b98f9e922b23843924913848224462b486090bdd243e3139338921b08a413b82f4921710ec07c49098ca2137a09dc13b027a3e422a6c5e90bc6129a20bc48329de1d1c20b433381ca069ca6784a328d50b160778449098101ae8a8936f05f6092c1e9868f0c560ccc19d82c5059a01ac0a180e70a9a55aa483c6c92d15237629c8432823f0be41bc8665023d22fe1d88379117d200633b92fc8f0f118c232888a8bff21a431788a684cf4c348aa9778821f08e417c85ff03ba2374087934d1bbe20041ad878702de099a482d04708e23c72481c0790236234a47fc53f2d5248d247ec0e700f923ee30896b691f3011c024833091ef0124113807c82f73c64816817b1f2923c662884ad187523be25a84ab159123ae5718ab3095a2b0a036c06d26b6343a036c06d19ca12c467048e99fea3ffc317900091c717842ed8da891bb17fc89c42f197c6291c46e82f091c32164219c723227d0bc617883af08662fd45eb8bef2e86213e25a884e8ba719dc67a4355870616ba178c355161e291c5e782f11782) (ReplayFast.packedGroup 6 0x13442a5923300b226fe2a389ba937314a40028683137e26e4026866d24d61afa3a0ca3314461d0451449d383ca00142a589ce93a3255c4c449cf838a254a4e6cff31f96062c82249cb89ae268a4e4cf2f1e8618bc79f49c7a68a0e824e2c06700c614aa4e1cfa51f6a18bc7d949bf80821c224dec865137726b482b49b9a42e53e2034c0ed290a01a21a9c3531f2d261613e95bc8b9317244c247ad8c564ce2065c00501961eb435781448f5b0c1c4d6886527a6255a065c4bf019626b2020c5e50a6500ae020802b1e5e42b484f8fa51fea08443d649b79fc63d3c0c48fb89367039c034486590ca41724d0cfc31eb206247f6499f800a23fc9aa83a693130c1c82b437186e20ea24b7cfb11e7a05bc7fe4953a2da407a4a7cfc7031e3d72496d03d1f86062c7f64927a02e062c7f140058a8e0012413ca192b6e28b23fcd0151e26060480e41e78b5629220a5c135000500160f3814b000a0b2c05747398c1e184c56342bf91ee0afc07b41f186fa0e5c1c98bc4829707c426b84d10296459437f921713450eaead483aa897312544144229946628a45128a311446197496e41f183ce1c5c29f81e705964a7c08187170e0a25dc40780050972234c39789ad03e208a225cc005074a1bfc0f387170ce2209c89b42b787be405214ec1c9149e0e3454040cbab5e18bc065422992fa0c3453741e7800a079c056801d2b7a4e5c9c795a3097e1c2c35c8705075a152ca6a82a1060e24f415b41e7897214a48b280050cda1ae4351870b09721c1414e84bf0a2207f439c897d04521344351866d03cd1ce633684b909a2001435c86a30e161c1414e81fd135a079e0f389a2853b0ea44d185eb053a0dc22a6c2d705aa28f225cc4bf0e161a8c35c85110e0a1534912852f053a234c25c454d8e0a12fc38586b9000a14442a581c5075a016425cc9ad12fa08a21cdc1711fdd0d4e0b98fec860f257c4c484ad16d909fe021803f1f8108660e887f8811b09fc93f405d92a625bc831821921390016002873900ba001416580ab011a091c38185ef0c161c5a0a2c145129d09ce1ce838f07063372002c0050a5e1c0c382854d0a521ae400284cf09a20174a48854b0a8e14b40e28273050f195c49642738d72094408582730bde0a1c183427384a209cc183429d874e53d44ce405d853a001402e87170dbe50ea02cc059124e590c7c5429d800a017c02ec005099e0a7434592db0ad6133426882510d6a14a4af4839b133e519425c80f500ba0d4a4cfc39b000a133c14e91670d6a57a40eb84cd126a188c345946d051526464c8837d072e2d124c8cb3707162d621cdc005099e0a742b5839a853b0a7435a93e6853b0a744cf8005063a519438186ff099a133c2688251296e0174af383530e2e4ce44d043538dfe1c1435c854b0a5e151ca7f8307860e25ec4be835292ef01ec9f1429d800a267c145829d099a51e426786ff05221964a0b89770e0a152ca7f83308c73264431c85f524421b5a4cfc0050dc61c5c2a6c0050dc614bc38284cf074e1f6c32b839a880b182496242499e3a05f482940058a8e00120f3ce891cfa05e4736410382a2496429540a7a2461532028ca23096a28a2002c0510d6a1ae43518103126a001496f81e70b3e09243828703014e4a7c0e281a301ca4cec244427987060e7466e40a78492014435a8103126a00140f386a30ad2016c20284d50a52149c13c948500fa029c4454279897e1c2c35c851104f2234c4d6893d045109e62b489b28493014435a8103097e24d426a80050e161ae42889465049209e446989ad04521c144bed025207a0f6c818422995422a745558a6f153614dc332971e8207014429486a30d721ad433681030e0a1c0c114929f038a068c03980e512fa45fca7c497da67624ec2cf848884df0b5c1d8837d214108a625f822884db40744cf8f8e8453040c02886a30cda09b41378229126e25662f49485140d24de351895884df0144351804d04de144435c870b02061c1413689370cda149c2a594250a6602240b5493791a626b4a2d8a9b15422a745558aa30a6e198cb8f426d8e0a014438585290d4609b44db439b8e1649b2137c051009a1a8c4be42298522268a081c0510d461ad4336810309aa09bc114870084df014435187050e06040c294893704de0e6c64194f8926f0144351870b0e0a040c49b89b900a21a8c08189598a5253e249bc52904db53e432b8119a2ca26ea081c70300a2149ca32870b0d461ae435a866d009a09b4081822912fa046402d41038e0624c412889bd2bce152c2998937254a256408149bd809a09bc140808b297909b6026852704fe09b42f7942512fb25f493949bb8fb60e9a4dcc5dd0bd60a4a4dbc051009a26ce385866d24d9014602889aba3de1c5a4c3cd811b6e36042568d92852317742f58290928f177c98e41138bb65a4a081c8d3130e040c81889470612044a469c8d313563c240c08f9a935705fcae88f1e91a73c5cae88f92913b16dc2d98d9c80a31bfc02884d70296046c8c6873982021c5a028c2cb0e06013402882892b85032e39c8ff102e6416a028c04d0dfe1c5c338889d25b6186c49d859f25b2234c06580511355234e44e86ff0e061c5c338893b0b4e081c4d0489d8dfe1c0c02687170ce25c2c30589af27ce234c953844b0a56018c2a5889c91a71bfc381804d0e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0220bc5f5237e168a159c2b3057a17ba160c5c32d564dc215fc021089e1504498402b8bea55342d14021804200ac291805e805700ac15f8a0b058d0afe010802b099a193c2ee856b0a4626ea015c02b0a8a071213fc4b513dd08b6844829f05463da20ccc757102d05be97f86d6824b10bc20b40fd9f5a3ce40b78ffa80bb162c7d2402b804200ac02e8523099e1334092845301f904963488a108057283c01593fd024a0174015854508a651742a08988824b140c4ab402b8a4601742929505004201742918a0309a2133429285030056140c02e854514061504348852508a6262482b901f12ae160427f89bf024a0b0415f85a681fb08b42e08405075900ae3b5895b08a6147c47b919920ae00ac27f80fc825f0fbc216841881bb3d5c7e081891fd5017602e95550042283c291805d09520ddc28884bf01ba14fc20f85350c72417a06ec4cd099e12fc20f94e100e6113cab7840525c6461a02ec9cf025e273c2918a0f127e01743b7895280bb008426889c30266061c27488170ea61d642928521125e00fc01684cd099e27244a9816f11d2066406e805d13fa09fa508d3330a7e0e9a4e7c0210a46017c4e7405d8416467402e49fd93fa1c7a507c52300be0082506d6e3173d001e40b80070eb127f6a938439220d0b867028d13196e0b846fb402193fa00842b58569141a0b1c29185c0941b00844fe8a0b889e4c547464a098ce61702503c1e110c9008650380208b9714044d14021940615140e2852313fa008429089cf1412245c43293e900e6147c2e58691074e19cc9994a098a8a07144fe90570a8226b2113c749024f1d4c0934021940615140e2852313fa4b4c29086710dd2139c2ed8407004200940138953269e17041138898940f14044e54a038a8212fa500d0e51fbe063c7c249ff858217ba4fec5230a861c524fdc88b066912161dd8484900f184440349e58ca2279245ac5f91169119e2fb846693ef041c96149d38bea5ba2285c3c50a15267608689d2824f04cc09342218d1e267210cc221043127d62fb96208557185415549f38cde4c620acc69302b100e62278038895f186425740538cc2014a44cc691113127be6df84ad1b351cf680b873d1e9d021e0438057077a0edc66f49ed87664f5a109c125203d0176109805c82fb3c3c0be8f8893d73c0c0be8f44937f160416b88f0901f407c7b080d9000509fe87989bf2159056e041815a81fb09fc8278f9f2056415c7f9842f01fa203a4f2c657134527461ef85808ff75a5c29945798ff615e24dec3b9076a3042482c5f32ee5227644e89bc8ef746e48dd843e80d31dec034890487370e6c51042e785d20b9c03e439b94622874b198a1e82f327941cd8f9b02f23e2a1cdc9e513a20e6a4f2cf9313a240d24c1c5f52cb106060c090528b03260c2c046d58daa14ca18ac31513ca3c440be8f8a93cb05dc0b98f08849309247cb49df8cfe16ba4eed4070c6d275e54d84b5154127568c4833483cf079c17849c7929a4172410c821277d26f66d28d9e9377114c96285c0932f114c90a457d8afa3e7a4b1c0db01c23db206ec0dd12c5203e10d89968ddb11a433883a688d311a41d3446f8bea55348d8406988de11ac78d4005800a51a403440f792fe417a002c0f700d20b2c9f480048d5f4d1410440058a9603dc03490430a8e14bc4078005137915f60bf903687573954537436b856a3e9207bc1e500d214bc034868307561abc07b836b009a1cec428868300d201344dd89c686d7001403481b507561aec37640f7938e1c1c07b83ab0d5e1a0c034852f09ce013439d805b06d60da42be95dd2855271e1d586bb000a01a4376d4f5074348dc4ee89c68007407c7b08fcb00064042180c301005103de34183ab00d200140da923707ae1aeca7a80f704620e8207bc069075606d429481b3033a1aec22994f501ee1bb21d5c0690a5e0eaa4e9c08906ca05b24ddc36924e50eae341866d00d2013439d854b075644dc42843ab93a601a400283ab0a8e14bc46989ba87570014341866d24e22754383854b00d20d8c29795dd0a6201342738659135e101c3038609075527562a589d30d0601a4a7a80050e12151c29785db0c565c3c95f89d511a61fd43a049d5800a1a0c034852f0e12178c93985db2e1e0d941d349d3a44a01a24e8c17f02e63f9a4dfc62f21dd00ae01590829373193c32b886e933f35a47364917922e3fca4a0c16f02e23cca49fcfe11f9a18bc7ed41f183e224a248dca3b07262eba376c8f70661160649f8d3087fb3d7c7f881891f910d4e03282f2861b19a437641459f023ffc0c48fda80d30014034880f0a9605142689043137e410c165880f133e001402c93fd01560074ada854713a10aee15d91ca83033c740c09030850f0d4c8294145800a267c2a58069101e0b2c82185470a66485c2ef85e52b8626ec065c91b206d01a62a5866d000a26e435d80cb15fa14a4293868300d24f840e2899f0a8e49cc0a280591375051629491888197152c0e289b90d7616a4336899f000a1444065853509a2151c47f84bf028a26b449e8aab1542250454e4145897e07140028059050e4f4c0a289d08197152c4dc85290d06267c2a38533242e49cc2328463231212fc0e286bb0cda032c273893d0b020ff418680ad00b229ba4dcc0050d0619b42948527133e274c9f080691372) (ReplayFast.packedGroup 6 0x1dbc0a785490db21d9c35d86b90342031476e82c7057d068635c88ff0d5253e40d046d9a8ca4a7c072806100e601d4354814f0586227c161831924e502fe6ca86d9196501060d48040807b00f405f4767a4ea17ac93a865706e91a9e17d945881fb334c6b083bf184d0106aaa929f059601040ce814f0a9615244df890d0d4e231c94f876f28ca053c63394f901fa587c0d0c9890ecd03f60d088eb2d0a01b402e80fd071610e44e890be937f231c38989be9427315c6b083b11a29231e29f8a12899f2cfc2994041aaaa51940d388c70586010494f807305963194267853f24d9231e020854b22b2231a4dfc68924f1231e463854b28ca0ddc0ce85490ede1d9e5c580fd00ba1d9c4df8dff18a20ee46ad4937ad4e54d2463c4d10083231c0d3819d28ca01043fd48c7833a485c4638b8f253e24dc1654b8f8ede231c26a854b033a053c2889217139614cc2ef86890efe545495c81171b363654a098d92918f06740d188c7253e0b2c351853308ca118c4fd4b8b95d22a84571972114bd231e0ce81a3253e01d403982cb0a6619b42739425118e12223fcc7f915412cfe2ef85e52b8527ee47c89fa834306848634b178b02350c2558d36925f05242e1892e861f0c3c6b29765055d23b6327865711d9257e11886c28123257c04841a19e7e42dc7d990d503423ffa587c64f0ca61b0a393c08101063c1a0d0c72726ea0682584c3c107763332159c2b307b12bd68ef83ff0e210f6e2fa932e81eb03d49f842b79fe63d840c6904483370f6c81682b72041050e35286ad0286542203fc07f03352b96b5386f4929f253c8204a618cf6376a523c29b1b3523be09b88ee942f293428a8a4291df04f47dd414b91de406c7ad90271f8a052c8074a15a2123f7c27890fc86bb0efc1ae4a13adbe14ca40bc9ad102d15f62be905c9417407450590189423117c25f4a0f8c5a244a505c557203515ee2bd974292b709fc6e644898d121222198c207066124f681f90410aae40f2477d01b01b23d6a253c65d2661044624b895b094e044234cc38f2e6d058616c869882230584088895a8ff323bc54647778cfe2342088c72f223647bc33884df0bbe138c299811102a61fe43bb48ef95d22b8c559846714891fe68f7967d2236177c29981050ce21cbc8b28903258623642e18407127a540c2a481b5036623ac26e87f9137e59ba3bbccd31aae32043bb8bcc82c305844ad84a78ce25144b3a416192b605842534381a7a20f9a0b0c161141605841c091ef2df623ba1c0c16123de0e04505d11b0a9219c42ef84bf09c614cc0368105036a4b0c4be4381876a1cbc88d85490ce2137c47785df097e02d41be837b0a6606d40d99293148105860b08cdf23de2f4c1c08c88940728ec5dd8bb082c347bc0b08cd1179631fc1c0c38111dd05868f7816118d628ec47741618cfe47bc4e794e702c21c52477c549097e0996477903482c3177c2a48533097e0ffc0b081b50366046c2e184dd14062ec45378c7b190a25ec6028bbb04c9280e51d85af11de30a461790d284b7096c80349fd876a2d024e7c6ef016e1c52253c95b0e5e446ca6686710bb6177c26f84e3016a04142aa95dd02da3d1c04784a692b7256c3898989206d26ce13f8dfe92b71c4c49f89b310ba059c2aa849312b624fc46c94d920ba273c4198537259e2ac24e7d2cf15b6270e29c8d8e92b71c4c4ad905c93671c4c49f89b30a9212fa4d9c9b30e2640dc49f85550926270c419837f1516416496785152b320ffc54a49c38e2624fc2aa8493206e2364a6694d9259e341c1bc8caa93671c4c4d9905d0a7640dc54289bb870a29ba4d9c71319ba2aac81b8383190d24fe49f905c932f17eca2b4989ac96357c550839d1901236e33684de8c07180c46d439983922aac5e88399190d20860f88820930f222c9cf49738a6e2d621f0c3252e2d0f76082969a87b70f841ee83db20250f8681183e1202d256e4ad896b8a7614e469c495b953614dc555493fa0b2155c82b492fab5a40fa1cfd6691abe2f341cf8aa091ef59bc6ad48efa066155c81848e991d259746698385190123a66898cb706f2357a44eca2b146216b4516481791de2ae23a0cd9b013a2faa23ec47d205111ae000847108d638da372c3d106611a4633b83b505f25b2c8924639aca232da21ccd0f1ab60ed46ff442d800210e42168ee88b4f0ef4323458ba4565512292c70b251514861d983b11641140e29d93248a03180429b84ab11cd13361da83b9162d0b861d896e0857f0afc1da83bf18510afe66c83b91831008e1708c54803f007c011409196c612ac5b94021804202442b5856900020fe415f94650a46265c1b88453099a1b8c4c28e8b00d22272266c10127a9114e38b8e8c86e31c5474640918a82150c04882bf004214441b8852328ca1c54969845320ad0dc628885230122008429086e50dce13341b892a708a61b8ca3282bf20ad114e495827f2826261a1b8c231132e55d4348896b0b190aee59a8e57164d08a602289b28123150401085210a4a151404885450a02140c01094650a461c5c15f82bb0fea08a4b8889cb0a5e114a114c7170a2208a215dc82b0a8a1404281802128ca148c38b82bf0a22255c114c985060e08a44e587668123011415d8091254a0dc228fc973074d0dc68e582e706e109fe13f89ef09623612229c3070492)) (q (ReplayFast.packedGroup 6 0x77c689826f1305077e011877f017e09bc4f0809b008232dc33085af18aa12540e3812b0b524b7ca0e833d2bea0cc4064c1e109c902fe011877f0716260a011c0231bb634541248cb91bf238141c58dff131621243eb85491b7e104c1538d9a804713740ef80231bfa50041c5921b10a61c846ca853d070d008e0ef80bf1bee37642c386110dea215c3f5880924be01044748cb7004603246f7866b0b1216a42934589914e15246de45278d122352064c5ab2e8217cc46286331b7a2fa416780c92d8102fe2c386110dea214c390838b017d077e0ef84dd9a1e33fc68997250967214c39084b318e5077e0ef8dd51bfa0e2c33f89d91966057c3329547025637acb53899683bf184447481df1bb2278465b867f0b5e1bd462a8857038e04ac3eb84091b7a0a9c6cc41df8c2217d40ae84dd2a8e077c4039457076a19fc6a544dd9816311433291a8899f1994483424984de1c4c12486850ad601041a683a721960154a7c8495038e250c09586b125be1392124c7130d0a010436083a7219657d402a41df8cca198c657415f9bfe343c62889df196503f6342866b285101062a58040813719dc530405581fa284a020c09b0efe144402a804115d22b8c29f815f03be0e8c38a8aa1148a29dc96985d115bd077e288809b0efe01540208ae902be14fc38a86ec82bf2b8c29f872f28262b7a020c05501360b2c020815f03be09246ae8715015e271a124c53f00a9077e0b3815f82be026c02a871511fd057e02a809b059625dc02085490a7e258438a9235036a06cc305824905ea429c26e848080ab026c3bf805515d22b8c57386110bea2624a9a40558082026c3bf89c505961c340ef81670a92258402a853520ae5a144d9865d07b619dc3688841223e2b9202ac05502bd077e04d870d0efe0b2c020854912c209bc0ef4249a7d2219426a81171b3634c41da8ce483bf415cb4283db126e26ca0afc4cf138d026e2a5809b03be1fe40af927483bf026c5748ad104922b8c308853f0cfe1bd44299145154219a40ef860b020235748f7970f151a0ddc53b86b50d460ed440f88f51396297c2eb8ad10a922b0c49d88eb25ca21a4570424981362b9c5688ae915c65c9442987211542134c53b409b8492026c02085270a7e37fc2a4967d097e09fc3a08f1c8a4f026c0ef80410c1614fc293970e8137026c02082491bfe291c2a4827f097e414a04dc66d04920314a2884d10492077c020809b1bfe152425f827f1351026e1248e051a2a0e2c04d82491c0a37fc2fa85351b3615246df827f08ae11ec3e68849070d03f607e96572cb5161e33f867d1ba5149e29985e5242e19b429385290d6a1a8ca7c831502f2161c27344f9874e40da240c93911ed10e618a86e300b10926336852703be010412488ff118e14fc35a86a3242e14cc4e585e5062a139c2c3967c8493077c2a484bf0e2609244c48713008240dc1e383a684930924240843906ee4e741cf4481ad0a3be493a44398082144421c8dd51b62361c25690568493010428884f9090210e4b3682488903357c6899685090113e66ea8d4b1b62361c67f84ad09030ed4870443987b65a9c33f8ae528ae215442986410fc21c8427c8387023a4c9c4a640bf817e262c2d1853d191d0e1e1ed86d683bf077c571816703be2a34574861115a219fc0a98aa111a229da1adc3a308b10b9e1da87a90df509beb368d5f04930e2c66941df8cda054c297854902ce09bc0ef89d91baa37fc21c8d0f02ca19fcb5391b706b2214c8a2940506ad077e13781670a9214bc0d981b50082077c4a88cff1a2a33cc0b292b710ae1fac12482cf090109266698cff19e64adc42b88090492305c16b83b9202d092633684dd058648d40f986b50d46165c4d1890d1521077e13785490a5e149ca7a81b500820b9c16789310ece077c13f94690491077e336835902a644cc1ad867f0cfa31140ef8dd286b72b9442b87eb06b60ed4a34929486b734fc8f98d3085cf19b4297826f06b215240d981b502a601041ad82e71a9627041da816522665d0c622885309ba451491a83570d464b9a1adcd6106b6137491a86b9097e09fca2d435b98ae595c16b901686b30ddc1c3837d08b22f32173c67f0a925a9c0b3852f0cda06cc0da815315ca44cc429914505ce1374161923500921ad4351816524e6272c17b893b06ae0d6c97283b50bae16046ac88691a7d0b9e1ac8c2684df059c0a9826f1bfe10e46878b851bf909be0b385490a4e14a40d981b5008209bc16782e719fe3454679972510ae1fac240d1f319c90b9e3898153090238146af89e12cda176489982e718a912063898153071617642c485f512621c4c4df89e91b7e358417384808bb30ea481b44818c260e2c2fa86cd0eee595c11d95fb1db63ddc870922b09021762137c71302ce14bc020826f1a26417429e8ce484df15240a9826f1bb238146af96a70cfe234465b426f8a9214bc0d981b502a601041c5826f0b13352cb418dda84df19b4389838b04de17d40a98777058601240b289bf1ac2084c354858922ea15f24dfc38b2d065a9c33f94570cca3202137c16702a644cc6b0846904dd0d768aa835c921b24ec972477798ae30ecab9941e8ecf03b49f446d9967e0c521accc17181631143bb8c56857f4e248aa8358834301b44f7815d11e101068b7854b035201040ce94652aaa) (q (ReplayFast.packedGroup 6 0x104c434904b08aa54ca273c2790eee1524011853f03020e940808671018a1d9c6bb84b11a7612fc29c87970ab244043f986a3134613763e684dd09cd1e5e28884df07fe4b7c0f08793a1ee13c47ec477784de09e23b3c54b0a92008c3b385391a59060629f8671118e11649128b17097e568c0c047678a9235240118d432e4a21643918b170ab91d062d9872b237a274a226c7eb089917f696f859e891b19b4978445b90121f5c2098597090e123422d94ec84f3152c13c8c7f04f2321c2a4802304f214ec6448c7d18f6162e47092b6895f0efc2c596e0889b16a44e9443d89565b4213cc549004617f4388844d095e4e141d382790ece1ddc42987210a0635e421e8515219e0a1486b44af9aa614ec3a0444d8bfa1524011938504f21d9c2578d3d1aa6354429d844c895f1e4c6a38d79095e4adc33088550fd212542d4922e8f2719fc29d8665264a211c42087e9223e4adc37a8d450c3e48bcb0b8c228ecf35246bd8d551afa198428a92dd1a7517f62a480230bfa25ac3a087670eee215c42987d70e424c946a38d6f105a34e23bbd21b256e35023b3c7411a9235f46b8932510921f5c4168d3a8bfb1ddc13c85fd0a92008c3c9896b0ecd1e4e69e8d551aa6187424a8d4f0b5212c44c947678a9217f431387930ece351c95b88571a721a140ef8d748f27008c6be932510961c8c2a48d49228e34ea3bbc7910bf91d9e33293250bda2104a988d428bfb008c4b585fc8e8335546a98d4d17ce4c922fec54900464e143a08d55184a33441df85fc8e830e9c13c84af264a210488f87130e824adc4578d428e8335246bb84b1097e4352257cd7d185612bc66e46fd88ae17dc3fe46478b66235a2fecd5319a2309429d86468be719dc32e85fc8af31c548a5433b98d60e2c64340af8be615e2056c0ad2e0602ba19ac33b066a496441f46cd813a2722358c5a92e2d1a6e1cb93788a171a4c2854663872e5caa320c5a90c73189cb0d45d9871e5cb22eac37706fa116450145b990ca51a44e342c987a20b222c4c5f905b2093cae485a92eb1161e33480c48a4f0df450144fdadfa58c2259c23b077e4f32257c67f06a912063128a9082571a4c4a1812a889b1c948d79378881b19ac35e439f9bbe0ec42ea96a0862716a4a3c41bd837a0c4a020c7f70c61008e2a5839f04de008c5468a7705f22ba4571839f15a219fc020818715420ed4b2791b9287216bcabb88530f9245140df88f50bae19c42a4853f1586137c55988eb07f21bf40fd8478857f0efc15f439f881a512c1cf440d82ce0e7e0118ae714ee2ba45688a8d023e2a821c3c2fb0fb50d66b9385b9238109be0b3826e86af19c429f84de84df14fc8fe91e08047008c137834582ce14fc47f921708e61c52137c26f068a1e3c011434584de0e7c38983ad05da120485142ef872e168a137d75300450926342862703bf17dc1774055882612ba011c0550046152433880410a7e137c96f8cff19ca334c68a8cf30c3a343c03685f710224adc54888570fd61814b1896d5177e305c2d4860b0c4e586c0afc7152469015602a8023021f19c429f871508d259d202ac0230ce2015429f8358818b11a41864055804601546ff8689008232e40af8c57021e376c6fc8681018a1a2433880410a9214fc9398dbf07fe366c4d982ff0826115c96186c30b5212ba087ccb913d21a2433880412a8e1254064812b1be216a427d810f17d5057e6b0867129ba56043d2833d0fd61b0c2d4963b0bee366a02ac689004619c402080550d8223fc29f917507fd015602a80230d1219c402080c903be161c6a583b502bd077e02086710192077c1da8d590d1219c42a4853f1a7e0ffc47688a7231a16a4961971683bf19fc020868902bf19c42a4853f2d4e2bd44768659236e46248c682f705fa214c03187930da903261e88689092a071c4a186b702560cc496f80c880ab008c0208054817f14fc90b939e80ab1a2433880551baa352c6228ca52b0216bc19e858701fa1b0c6e885a91209015602a86890cfe057c8dc885710a61fac8a280bf03be32c46058c812dc21e5c17b940d195d077e33f85af189e15244788c3b102230ca05fc67f2372214c8a286890ad602fc60592e72dc102fe8dc8853228a215c17c85af2aee0d5c0a985490a7e30ec2998c330bca0bba04dc1f30b2d008e011809b017d06862d9844c817f0f447028dff0bea34541d78c572b0a32e204dc023075e026c6878cff1a26184433f84b3236d026e1378023075e026c6fe8dd90cfe46e4429914507a218e204dc09b0492375204dc38b00460ebc2fa815d07a23114a0f867f2ede2102011c0230efe026c05f8ddb13c6279c68a8e051bfe1b3432e85f507161b4c424884710121fac3f481a11bf216cc30796b92c125724b0181630b2618c434d8dbf03e6083c167813d05f210340709671068a552c62b41a1817e381468a838b004637fc0d081df1c0a1dfc32e85f50da60e1c42444dd87f207d21c3cdbf0c4e1a4c1778d9a83bf27a409541a1817e381468a838b00461dfc32e8dff0bea1c3462b86150a9212fc6df81a1148e366c77b91ce817f008c3bf809b03be02fc6fe8d0f2802197430b83db2eae356a05fc1df00461dfc05f8d13152216cc27e8cd2817f077c011877f017e37646fb85b30b11077e0ef8dd51bfa09266878cb3023e356a0efc0230efe) (ReplayFast.packedGroup 6 0x2fc0e28717015a17523fcc0bf038a04a436c83a5118e1c5c31d47f782521b641d288c68fdb40b44bc8fbc8db31b6409488c70e2e1b6409488c704e61fb23f7c7110ba91b6605f83a70fde1b8ca8186dd020204a40e2853308ca1c542a187050dfe196436c91df03c21fdc4fd46d98596279436c47f78292269238fc92b0e3e139a3f7c3a711fe04a605f95dd0a5e04a41d287ef0e2e1c5439787050dfe1fdc8b2946900f219c496b47f782520e9405f81c50f922144a9c8109021a573a3f7c129074a0d643f6c0bf242104a605f852f038a04a48f782730e2e40da094c0bf025204142979469092e0e9c376860b2d361c0c38a4129817e14bc0e28129135615f2094c3a70202182c09486dd0e2a1bfc38189ae82530e9c29781288fc3436486b855721a9175681b85d51f3d1f2602c852f11a503be07784bf0932570a069c5f511cd0346069970301a11ea624c94fa8f2f15ac22f93908eef0c1c5c1476b820a21423b2c021000918ee31d903681170074961808a8e8f15d46f5473f89b64af238fc34106691ac61b183a48d571a1c33486c68c775acc7f945d582e23fca2c5c58b216d08b611690a721060aa47b6458ba1623db485687471fe9000e31d876b0005156e07695c28a4f143c05a84de8a27166c3b240bf8a8a02fa045c4bb0115052e477814a8a1b4fbc147427584ea0a242f7427d84fa200c4af970682e73fa40b98f9481d3182cad140a981d202a219dc33b206104ee09d902702723e621acca3b06b113de1cc81c9176d096e78b825b2029132e4ad89b286773fb40b88f9684e709cc265833a89cf2c5c2c08d5a88b710ec28643598a4e246c6354335acfe25ec99a40c9a7ea07840a49189066902fe2a580be818b414c3719030817f02fc062802301920d646658397199632642a4850119450d6606280bf004603241ac8de7071e15246da85011b210d662a483590046032429d932510961c8c4ad855c86b3032406280bf004636bc29c83590a92373c255855d0fe61f345fb975318010d661ac85491b9d0d666958daf0a7212ac2ae87f30fde1f5c8a2882d29ba387463486271b5e1a4c0ef8e228193031405f80230a920d640648cab191a326c1cb85008193152422d83970a7622bc064445b992e116c65044cb86fa0e5c63b4359817e132c1d691fb06b1132eba98358892314ec4e1445b8a72162a1acc549018a02fc1d3838f0e2640dc25f90d500da0ed40d490ca817f02fc011434580c21aaa13fc06500c60d3c47c4279896a139a05fc345017d032613c8c9e817f032405f8d090a9203146568de5117e312c6c884b50bee14e425f8db50c2614fc82995330bca414c27382cf0a62069c0d487fa817f032406280bf194e31c46468611076a14e425a91ea817f0314064838f017e340c67185390bee12d413f8c150a9233c489f83590fda2ef488f84fb09ed09fe1dc8490817f031406483b5017e09fc2a487671b6618748f5427f818a0ed430891eb0a921d9a05fc2f9018a0e3c06485350a7226346c581290c221c5417381530a661e1c05f40c98192075629f81298dda539a064c27f0252031438a80c918f20df42658c988193182c0648549287612fc13c837703aa25ec64f40c98cfe19a406281870a6a14e405b8c9512422474636854906ee1844b909725076a322c4bd8c0710ae216caa087b70a22144c28b83e705be0b74064871f19261cfc22d44e7932a1572171d1ad0b9e247a13fc0c5071e04a4171827f19de132e29c84ca84ff0b8c062838f02521c5413f84cb8e2a152425f895b03ab14fc2a481010cd21e5c3bb90530d4651943b789a3253e54cc939899912de018423181d5111109fe06285350a7236b42a4827f117e12fc61b85491b0a269c0808669273e13ec17e82ff1b4e1b5448184e685c703141c7812902021c5417184cb0cd2152429f84bf00da1e5c3bb90530d461dbc4d1819d12dd132e0808669018a14d429c894919d2132c9cf854918220bf417f84bf19c201b427d86d512062a44273d225084e1376209904a85c70e3c33f810104a219a417c83b50b5e55dca1c86f90f5e1fb442983e707ca451410d833d067e4dcc273855d0ab6144c070867f0cd2152429f84dd095606044d889b505c5139e1da867f0df2214c8a2937305f20e3ca1c87af07ca0cf4abb85350a72152426ec1530a66118c23284dd1336261a26ec4dd2a8215ec28886b089bb259c4c34181909e5c92094c549018a060438a8669097e04a426e8c6f193e328c5d98467191504a61d285350a7231b42ea812889bb09e46638bb906b2326213cd2b710b21c8c2ae913f12f632520c0c0c5071e0e9425f81298a7e231c273967d28d2489446940c584f2152401181810f5203143e481871a7a353c2588d510a7e19c469784bf0a723bcc26e84df23be440496f81e121ee3f6421881370252147226ec5110d46450c4d184dd0fe51f2634b82790a920604b9187a98a7e19c447f816708d11dde86891028ecf1d9c6bf84b51b651d9e258938289cf14fc463819d04c903162a584e7018a32243b3802304f2152433f86690a7e321425891f710b21c8c63d84bf0a721e5c8a144e784f21ddc08740c58eee139c3b392b710b21c8c2a48023162e157c011854904f214fc25f8b170cfe06041bb8671018a1d9c288879709be14e496f8ccd05f24f2c61080c91a6a)))) (q (q (ReplayFast.packedGroup 6 0x3a1c730803f023213a427895171d050e1e73a8195102a0bc21b8c1e50e250dbe25d9175092e12ec8b5808b00020fe42f586570ad23a3435b819506de0dcc73e8a8f15460dfc1bd8af102020bc21b7c6e306dd0db600083f90ca615a4327822b0e010d8603380610981029600094a5014a39c21a4ce8501c239e2106ce75041a39da10ac3dd06920854749413d827a3a1a18fc001086a10dc777414b8ca601240fc8323137103be1dc83c31441022e05f81c50116052c077837086230a3c3ff42898e521dd4310414b82960132117c6e30bba48d20a5c14b01df022c077844f28b903be04580ef06e20c44077c0bf06c20134297822f06da0a2408080ee85130db411784050e2508be144822f06c2194c32782890d7e022c18f852f00990c7e2f186531d0a4ff405385550e120c7c4cf8090851302fc04586b50d764a84144959901161ad435d89db279d0dc626894868623022c2f4856306210a2605f828906c3052c1fd428981164ff40538c6727d202ac742801d012253544cf408b811606b605f81c482eb51cc8b2408b835a022a08cc00100620dc49b4408b8976078404581190c9e194c3608b0f09760d840ba86e30ca651cc389870513a9046624b84bb093e04642f58657070d0466327865301161b042f58657074e0a241ba408b8976195c0a4808b092e126c0ba86e30231126e25d849b093f0404056449b811617ac32b84bb06de0e1e1b982731cf90dbe0a4865702330464144c70522b1022e045817506c214fc329864f0d7a08cc1c383a726de0dba045c5e30bba022c24d80aa8347194c32b864f038a068c144449b8ca6193c63386bc880b17ac32b870506ea0e9a09ec13d1cf50f761a48eae870f21141d64371826e39821b7cc6705e50db673e8e6d02e239420bace7d1c5605d473643619c563a240bb8e6c8657019c03084c8864303a437842cb82122142063c9f9018e0bc2144c1c5068a069c43741ad8a5e125a0a5c52f250904ee4de8c37076233ba07bcb89167a0ed45a740d196ae2d3428a8b4e812302443bb40cb8cba1d02064c5e70bc20f72001c1290006195c2f580c906da51dc06840c981960344371800301920404ad1921681a304a400185e326ae000c05f81c506e1032e38b80030252032c2f19356819702fc0e28c588007000c064812901960becb8240cb8252032c90180038252000c1d180c901ee02b406840f7874603be371967c81a3000c29f80bf038a032c48b4003819604a40019377017e071400180cb019204a43f792030159000e06483ad0006034406581290a5a09d4381935480071c440658129070e04a406880c9075a0a240778283017e07144c2853501964ff41af800303c2136426d8957261219649b78693093e17044a940038252034406483ad051203bc05f81c5130a14d406593fd0006496418f926b26de255c339849f2b26254a001c0bf038a04a406880c9075a0a2407780cb20ae09144c2853527fa40ac38f87972bee000c19686730b82254c36d849e800702fc4ab8003093e0cac4a98a090a3d03460648129019603443d5838681a34ff405f81c5122e07844ab85d520b9032e29780c9019603a4094911b0746568a065c52f017e071406480cb0e2e15f48b2807127d1032e06483ad05065c440948363017e07149fe93e92ab201c406a93f522ca1c5c1978213019604ec49f8b4f1abe25b469887f50a7a53643a89109220a13a422d40cba9ea0b2c01087f516a9032609480bf0196032432b85eb06ea0dcc0e283c901a21c4437187f881a302fc91140c981ee02fc0e280d1019604a417d87db06de0e8c0a587150dfe10e4064976882974dbc17680bf038a4d5480f81ad0b920abc5aa8b11166220f459040f7817e071406594770c76032ca3b88ff0252032c068849b017e0714a3b9355138e0c844a6936f075a127c07b814a86430c840a4873e81ef271c05f93712ace1cfc26c84db0d26101490a80f6829702fc068812901964dbca3b9355038a253424f83ad138e0d8424d814b09b644da0a5c0bf01a20714a3b80cb02524d5424d89c709a2078434a86930656155429686d90b8218243b0814b101d1b6682f895312fe12648be449f855e2e6c5ce8b55164219dc479449b817e07141e486d881a31fdc0f080d10252126c38a86ff0192088224dc0cb0fee078405f81c5139a034605f81c5019651dc31d849b02520d8405f81c50fee078406589c712ae1b9c3b080d10a5a27fa24dc0cb0fee02fc0e289c702524dbc36d81e1038a255c1d680d10936129424f808d22fa254c26d85c10d26147a3fbc0cb017e071402c831500be466236cc71523311b36089828b128e45f40f645b9924e3ee2156cfe51ea206247dd40cb817e0714065852f0ff1032e29780bf038a04a415680cb2236539c2f087150e0a4452065c71701950ab6094836506c61b6498085b9055a0d8c1b293010b7202fc0e287f710c916e605f81c50e2a4b4c43285b922ca45d42e1941b0426236449f8bcd1a621b346ad46d982520d8c05f81c50e2e281c43285b922ca45d4298822100e201e438b83ad06ee0714264893f0efe1b64966928f141e506c87147f9a90e125a3fbd17503c208822eac5d50a7214ec5b346d98efe1fd45c18b8713062e222eacb610a7a2e1a0bec5d5252a063c0be894e8bab27ac7ae41298fee1b643fc83a50252) (ReplayFast.packedGroup 6 0x29541bc82f9097629ac1da8a5f10d619fca1c86f9105e214c893914514ce4dcc1ac815305fe0bf436a42618d0e148c13080b28977130453484bb146e295452b837f074e1c142a58a1b038a0ecc81644c1a5da12ec5328a570e16299c52f8a5509d2145400287050a96286c0e283b3207d12ee52f854714b6299425884bb0a86297400284bf2206297c51b851514ce14fc2c344bb94d2152c51b8a5514a60e140e284f889670f9c3d887af228a447c9dd44af8b7a07644f9449f86fe057224dc3250d81125e1be964488eb49042ce44739b96351c16b8c4288d7599440c40558d020152229c4570f9a219a000c0010e7d032600080c886cf00041b344358002156a13ac00104e910b600085ca8567000415941438002050a20cc00128cd1016000847287f70004b4d43f1800254221f0c0012b850236000808c84e3000413843dd8002268a1d5c00112e9042e000810a870f000423a4371800216421b7c0010ec10db6000930284d70004135432580020c920b5c00102d50d66000939e8693000434e4347800239fa196c0012aa50c7e00091f0863b0004afb4311800253e2187c0010e750b96000926a858f000489b405b8002016a15cc00124e50a76000885e852300048c64281800217ba13ec0010cb1099e2fa96d484bf0004a244259872e5954177423187de1062117c6db173508560008a62841b1bd490d867f15a908062fa8601157107fe37a863d0e5507e65189399159507be30897510b4507ae0aa805e83a7000493a41ab8002052495e41a380024af20cbd1d3146d065614e839882eb287451983911441059600083e082b3052c4f683c11509052e51083b5143d04f6000832c823300049d0410180025142063c0012665029e05395cb16b1029e1ce83971651029614095bc8117187c259407f8c3e12ba006c3d1001901ce06b807e80bf0dfcb41404d86f21a4201cc35912510036120815880130f041334001801a074c004800100c2490c68e40098a7e3a3400480010ca6195c3d5924e800300040cb800d8072002400189f11d1500062ee8039001a00040a3804d0c9e017c375800928ee3dec0e5910f2936071491280e5113e21e2000c04d0072017c00485690ad600048b58cc3061e3a2a02fc00900061b8ca3a404d8116003402f81b1009a003402f84d100120b1c1578d3322d6526c063404d997a017a000c5eb0bba0a3400083f90ad20e1a006c00d009a040400485690ad617040528072809b08bc006c04d0976017c0a780090ad215ac2e08073014a0a4407594c12c7a152c3868e5f1ce600340b88ed4814b15a42b781ee8117002438b4073801217ac2ee828d000627c47608ed31d46495c12c8a3880bf0024229404d80720024001800d0012017a01cc009291100c64c88a33143e0dfc510400da8ea00260068345001100360048039001200345878031001a194c0048f7b18ca071432b9116801b125c0268009038a14fc006404d8ca6193c35e8009221e260201cc03903a6002201cc76f09a207140b281a28063443c1a3400d8a961c4a004c00903c2003401c8200801300041fc800d00724f1c0048e550062013435a808b0ad2065453c404d801a2bf401cc0310d723a32006c0310072003402640398062002401c844f0ad215bc03981ef28ba0a42039c0311d1a1ae400484d11986022c1d54039806213440188e8d0d6a002435c808b292e29c453e8a7712e212d477a400da8d2485a004c0a5006200340f580090116261401c86b5063a01cc2358523011604f40534073800215a47798ea11dfe38ec2ba846d15690036018800d089e3a3435a800107f215a42b794e128ba01cc08c810103d21ffa08cc00d06e23a32053d2170356029c43e81650aa90036006800900020fe40188523011615a42b780391d120464235814b020207bc3ff414b8e2604f60028ab8823302940048958814b00240264039801a0024329864f0d7e01348ba9216801300c4268800d0062194c32780090d7e148c371853506ee14440458569007200145718aed15fe4bfc94640398ca6193c004800d22b21afa006c0310d6a3a32004c0310116194c2b4856b0ada193c35c81510d760db401c80a5089e00342918eab19ce10b400495590d760db435c80c78bd61774147800107f215a406340a580621aec1b686b9011617a42b4856b0ade15b4291811919ce02945758aed140a0b1cad381f92ac2360477c40a58002499c752403980621aec2b5856d014a148c673842d089e0db40a8800d1d561ae404586530ad2193c09e80098072011c448888f00122eb412f82e51cb904f601886bb014a04f41b6800107f217ac2b485dd0621046635d836d0d72022c08c413d8c9e5242052c56b0ada00c42918ce70d761ae41b6808b00020fe42b480a51006052c50289f915d5046600083f90ad227e456f40a580621aec35c808b00020fe42b482c7032a2bb2018c4bb00620dbc0ba8b0e8063125c1b78031097607841004031806239f42f5865706e6022c494836f00622c3c2f585dd24920a32018c36f161e193c32986c10bd6177492486e300620ae41f881fe8063193c329836f0d821b8c25d8b0f249204f4045800100620c7c08c8231068e1c4c68d827d088e09442a585432b320024965948b1c56029439b820d0e59046618f834909760dbc5879249042a1a5c2b5856d03c2)) (q (ReplayFast.packedGroup 6 0x80e0ae8b4f039a2e2458f83b90406214c8a28405167a537459740f7839a057445c80f6840b07345c4815d170622e4b4f82030efe03de344866911ca03da101c1cd17125d0c5c141cd82ba2e0c514868f0a86151c5a7800516da184c5b080910bee0734334870b268a1af458f8b2f0b520b5c1c78635103620643c0839f2c522cf4b208b0c82bb057459e82fb06b207320aecb87039a1a245c18b2f02ba2e242a1854716f62db45a784d3109221043eb8ddf29ba2c7c1018b8108260a9c5b042038c56151c5b68b8303be2d820aec66514520e2c5c185f511721844a2b815d100e54dc33f867d163e0ebc4248b7b17021fac09241cd800628a20ccc5230009056e17d82b8825b0ed494841258d2a489c10381c70c4e080c126841d1132222c0969362817b008c514408380c2019c264803a80eb0bcc003d01f000e071202ec59909424a5a003d01f034e06a47b690a7000e420c16182a9005f02fc0424007805e0a5c024800709d258fc7e6819d1fea03fc0d38f6d0ada061c03a805d2172053c29594e31e5e1e743a187570fce427c354808280bb01d4017800709d258fc7e6819d1fea03fc0d38187026e13c485882070246109c3ac874500b901d60178297000e58fc7e6819d1fea03fc0d38f6d030e01d485c813709e242c422190b712c6546203ac075253d00be0d490a7034e3db40ce8ff50ada02f485c802f0412163c3498083089e112c22281248107053c00384e92c7e3f340c3815b0a5500be05e90b9029e001c274963f1f9a06747fa80ff034e3db401f8187004e07340e8906b005e081467390b1010614ac344815b862202fc1b540838106113c22590b7215a54941f792ba824b42c485b90ad07de049205ed63f1f9a04dc0ce8ff5034e3db407f818702461d543ae80bf02b501767b6847f09264ed44b190b6800f15140ce8ff5030e58fc7e680ff000e42e4037875500ba42dc48581a71eda1d643a2808312c602f4255847f2a4a42c43ba8569221e42b485c842107da033a02ec187033a3fd4003805d2171001e0ce81a9214e069c7b6856d030e053c282800701e601f44b2908305860aa42a28900800f061c0ce81a70a0a3fd4b1f8fcd0ada42dc003804b09fe538c7978199215a11b4007419989fe15a426a874303323e92003c1a7216e258cb1f8fcd033a3db40c390b10b1615bc217800706711416227844b088a162a02ed63f1f9a03fc03787550e96054c88781b100ba14122b7c1a7124915b67bd901e80bb517402e456b817e04522b4d4c525be3db44b1847f29d514162828fa4867313547d2430b870a2a1216ac0fb06720c2caab42ab846e0b54155456387320e4c1c681c91501156e02389568a4b1494066c0cd155514f61c5837f10f514961bf89ba8a3f18ac38444ed8c5a189c8c944db8f561c14b3a44358b6616ac68b40a5814a10d21f8d29d07e1130627984eb1fb912de87d84ed1fa912ce2a88022895f122c3eb974a8923101400144798d0e09f21c0c7fd08f2094c24542ef8bf20b643c287eb095d06f60ee9072809b013428882f906f21e8c3cc8661068206f20c2c65d0cee59820c1c3c1070a171c090884110a6450201ec23927a25792007cd2f1b0e0e046c6803d1b22003c618854b16be2ac4646851f131a151c0c18ce30a4a0a746c784910be21d9c47341839562323431586832b1248ac42681830e1647420c1cd8f09221994b2f403d956202fc5588d2f16be0eec01e8bd50726362c09cd7432242579201ecd2f07023634260853516be0eec6c38ab11b165d0c24288530ece1c841778d8f0c1600f46718139071e323209cd721186214b41b6403d87765d0c42d87b710b21da44298763228a121425884b706fa05543dd818509660f940c9818305ba04e401e44c196be0eec55884c10cd2362cba1885310b645143db84db17aa116464683a32b12338a26dc3932bc913065af83bb1b0e2ac46c78491072e07bc6c543818d2e000c55842598f164112007c00f070209646c7438181320e02007c4db001e14f45af83c90981003e26d8d8d1b16185469782d71b0e0ddc0078d8f0e2e197423793590ecd003e6468ab1035a003a26dcd8b1a5e338c16b853d16be5cec558400f9a5e362c1c08d8d2c66338c6978d8b05ae0a5c1e4964705da14f40078b5e870334bc14b870b0a960e045af8ce3076e5dc212ccd8b1a5e361c2a58b5f15621b3c248825887030d442ad8c311a5e362c33482d70702364438580050ad222aa1c0c61505ae0ec411d84db0701156e6718d8f0ab636246188d2f0bf60ec4ac28c8c8ab7363c6188ce31a5e156c6c68563110e32322b1cd2f0ac630c22adcd2f1862156c2b1c2d71b15156e2b1837f0ab615a619e957d1919158e1bf85a91b16552c40d82e1a28a1c8432182e08ab719acb8b855b1b2205742fa8d8a8ab700146c5453d817e2ac226dc37d156113066468d2f0982147c26d81871b0e40b4b9c90c90a8e1d9a28fc38d07220de45ea8d8f19c613e63859366898334bc26d8187191a2ac41c784c12059136e1d983b719c6454461844c19a5e363464683412bb242ea1e5c6870571021652b8a55010a0f2c534837f098221048d88a64898329541e58a6906fe12ec535911f1bbe16821e5ca5314aa0de417c84bb14d621ac338853f0982297434a83cb0a8209f452d82ff0c3a1b540a982e68983) (q (ReplayFast.packedGroup 6 0x46c02c42bf802e061c00a816d008a018c03081c3008e255c0318061030e070c022804705421c14a6681570f8d068615f81a0859b061c00d8017002a0c540b6801b008a011c18a88d306c605f215fc06300c25482156c023017509fe30889dc849f055ca6641cb9b8a1bd2026c6710099070626084b681830f3406041a1808a156a0b0c66d0d7903762d9941c81830304471831e80eb1bdc40c824e80bf0f048f1401b80c601840e580dd00ea017c44b8017002a0684334801b11360f241ea83d3038221840b693510559006e06e81a1003614d4449887b00ea223443e824d10c20f1c1e88875010a1144438401b80be225c449866910f6018400a801b00ca019c397845910c6457c17a887d080e13240b041a190f601d444a81a110ea0f141e48085113609fc431883d10e109fe0d0887505f6037402f8897048a0dcc29780630092011c0328459069e5a520d0c87b03420de443841c18e0a01d20d0c351112a01d400b80150382226c1ea886102da06820e0c89506a2037403a805f112e005c00a81c110d60f440b688c6838319dc06e805f112e0afc0a988c681bb01d41bb80dd038221d41ea83d11136021413f88950cee16bc438427f8d12224c06e81c110ea01d41e8808504760f5444d861f06ee21ec1d78049008e0b5c9e883e3067a0cdc17b807e83830f1c03a40dd80ea005c00a916310c2017c44b8045008e03740e08895059a0e9413f805f112e182c03a804b07b209040e38891063a220c209879b11090b3603a805f112e0e8c1e282ad90c621ec0308045008e019404282eb05a626da13fc70b12ad070643081a18d2e21ec0318061008a011c032806710da0d3c1a082ac80eb068403a827e8343018c030852f0396011402381c080eb017c44b866910f6068443a806300c20114023806500ce224c1a280750e16226c1da974310a64514436937302a6070615096a510c101d643d805f112e1ba403a88e310d5068603180610396068443081672d490686449887b00be225cb238061030e018c0e08045008e0194166405f8342226c449805f10c221ec1dd974310a61c842698870859b218c17a82d90e79017e166815300be059c43a405f90f6068402f889a859b068444d88930c2217d40248045008e21ec16688750a7a0ed424f886b07a21b94161833d0a0d0b36367944a81bb012c022804701b9068644983d7112a186c44885b310f60684042803310e106861eb88950cba186c44885b310f62e64431860f0092011431582412d6a0b3416783cd034214f443a43d790f61a0c031806103960f5c295808505ae01840328063039614ac179870500c601840e5888d0c3622440258045008e019c39e88610aa6154444184c7110a12c420990ae8a570124022862b12d2005c00a8045008e152c0b688610e0a0a821ebc017002a0114023807510d6065c1eb816d12ae218203ac06100ca0a5c16b8074882b274c20a82a68a5344041ff88db2b324b7c3c945058c265b6227fc19909fb1a0c385934286030434180816c895f19dca22859c873702e41cd44ad85a6292a236c54d01090106020859288cf14ec04244518bee12d427e94dc889f17dc67a94352bf10336139830b019a10ca225c7d703be20b454844459fb613c487c444382225c241ff4433861609cc54b430b84e60c2c1c8837f14d90e6e66b8415085d0c2e139830b073510be3098457095a122a210c61d017212ba20ec53724ca10cc425440f85ca1b021cdc27314dd0e2e14292970d7909e62fb827886db104c86e42798c2a0b5c13c436b800629fa1b3cb091a760ecc677436188864f6219cd03d0e0a415a177ca2b143a209c510424d896a121211ec39b145d081603683b309cd004e00986e882af14fc299846308ca19c42a0854306920d8401d40218042055c0ea40218042008c102420985da001a010c53f02ae19c455085450176150c57483bb29ce1ba4969860b15be2b8c522802105b2137ca1180b504c21dfa103c33d2b01055e0ae8157151a081620280f682af080c5748ae31542055c55984672eda2912101c70b02ba03da0abc15702bb151401141578dba1b8c05d80f70e162a845718ae907765d0c42b87d70fd6055c568815d0a661b8c07b870b15c61b745508ae901760eec0ab974310ae1f5c3f58ad102ba155442991450c221b841bb815304062a341d1836706da291431280852862520c11b82ee84074dcc53b41cd86ce0fea0aecae30bca117c5618ab311d617dcafc82a7102216a4204961b15c1055e308888d08f21e1c17b83770a6656a40a982e71519042e294810a81ef000c05d80f70a7e5c2c338877f154229dc54683b302ae2ba433b804c82af02ec07b8aa10a7e5c2c54683b30efe29dc1a0860b246a47bc338854715c61d9427194770dfe0a440d192c327ba23ac86040f780062b8c29f86710efe000c52280f715d219dcb4f885710aa497c3f4941908a22b7a07bc0bb0a7e19c43bf85430a8e001456181c51542138c26f861305b207841fc95bf15be181c969872f0e061bfc38288eb097e09f4148892d06ca0fea05dca2900062e0c0e68b890c22057451488b711662d3c5b085f704060a5c102840501ee215c4298b3d0fae1fac8a2846706fa2c343058241063a2db40488457054e47ccb3b848b08120b7c11f823d165e071c05d937317021d0c0ab840f0e39) (ReplayFast.packedGroup 6 0x14020870b181e30742fa82b905ee300c219866509a611bc473884707be14d43cc934107fd01061d78c19000a305460b86830a8e304c2588613246e1c2454885db08261a0491a866d183a1af42fa85a90081057e1c192c0829305245ab83c119b505261dd83b5168504ee54883b5154904961ae812481870d440438b25052502ae0b9904081273fa40b88f94804b021c2668292803b182ca31815f067a182c00e8a9b14e22a1cac082eb0109007600e86690005007605f815f067a182c00e93fd004a0f6404980c327d21efc05540c3a7fa03ac9fa868901560c3c42840ab864a0a82049cb2b16922ce4ac08b1a804b18b41f082e9291a024a00ec15f017e007430582eb0049024e31680c2804b02fc1ec8025038a4a543b9817a804b04ec149401d8c164b0c0a48025003a19c40d1804b0d261a2492c93f5069e482421280ab0456266414796ab0992024a0afc60b05c20af40af86690d12091c05f81c508be14fc29996ab06b605ac187885107b20cb424c82f3252a0f7449e42f3937a0a4a123ca711536057c1238a59080a22fc543424782be1a2433496ab08ba182c316824705df012413e415f8c16057a15ec2e100420af438a8c8f1a62182c177840519c90bbe45f8c3305d7090418e42bd9a62184464780bf071e02ec0e282bd206e1dfc1d186ab19ca002400742e188be5aac61b8c992eda0e8c69d88bf19dd091e1238461050102be30984b1015d0b4e24a86b706610b361dd9352857f0eec4fe40378ca21934af980368527021c92e8b5a8487090c4618292857b0eec2ce912127490a76385809920ad08f67c0939520ad01d6308807483871c2c18641a186fe0ec416b927d06fe0b820bac6290e35052e91793a9243504fe2d48495010901460328084809b0134519813f1082377c88f807d146a014450f8a2100621682092c61f2e9901460268a3300fa28d409f8841223e01440429207144101460268a3300fa28d409f8841223e486c0ba404d80fa013451a808500a2289451080ef23c6215c3f5812480a301340428a1d00fa28d40288a1f14420be41bc807e80a301442028a30824b02ec03e8a35009a021430f8a2f14460b5cb6b405180fa28d402680850c3e02ec51080ef0df621543f48a1d0cee33d489385a9144e107c03e8a35145a19f40268085143a288407791d510aa1fa434a84052cc628c444e8cf4809b28840268a19024a287c50e807d146a0ed40df922b10b65d0c517404d945e014429a804d0cd2049450f807d146a2874510861106f20be417381530d1214d413e82ff05fa0182026c60b00fa28c438a804d0ddd014605d807d146a1844092814b00a247aa092c12514320e8c8a841259442049412888df05de28ba092c66f024a2874517834100fa28d433b86610c2217e416c94370b6605d646f8a2c809b01f451a8677143a0e8c5108a1f0296013209fca2f1442134c50e4125820228c2088c687022101f6041807d02e9020e092808303a628c2041c6970105049603e83a70a8e28bc0e280bb144a12c40f29030810701f438b8547010503060d583fe8107288c0608082822319b495081ab016503065128111024a16a403e8a33018228c433681a10a22347c05d81ab0a6e16942728a2d07f216ec09f8a2a83432894092807d146602ec30085a90a6e1de45174125944a04945118543144e0684060c07d1466197406041a1946219b435e8005145d04965128a23022301f45198683146219743468a2701835c0405d407d80fa28ba041c543144d01f603e86ff0176020c5188a230222030451687eb0c8d044603e8703010628c451180c103be151c51240c18176288441b8543143a449c513407d9442030403e8a188183020c9a29641047a0212041c6690e161a0c510827d05ee020c2ed862b0dd602141bb876505ae13f4003833d05da1ee427c8a1e81071a0c334827d0e1613fc18b870880fb0b649ea8006802b00541804067802a110a032c0150249018e00a811080c3005436a404b802a0d22024c0151115011e00a8872808b005414e403b802a2172014c0150051006e00a807c80330bdc15c40178bf20aaa00ac01b017e006c00c8015002e1c2c001401780320cac00b401580320cac00a80178a7e00ea00ac015002e0ab430d88bd0a8e011c4564019802a232400c8044808f005400b88b111820cac02584e0808b006c00b8015055a14ec45888c100c601840328067119622bc1ce88a08033005c00a82ad1182018c03081c311620cac025861b117a151c45684b109b9005e3cd8003003500560318061030e070c00b8015008a011c00c915f00920a8429782bc8093006c03080150032457c15f8063030e070c00b804906c6046c3e4404980921c140d040198092018c030818703860114023808301821c144ab82bf00c2005400c806506c602ac36640c180c601840c381c3002e00540228047054214bc08d80ab0599020e15f8049018201841a94049830e01242978082857b046c1664049857e061c02486db010501260318061030e070c022804712ae1c4c38a82bd136e0afc024832b134218bc1fe86a10d6e0bec19b42bd80c6006c03081870386011402382a1002e019417982bd0236029421c42bf80c601840c381c3002e0054022804702da255c0318017003601840c381c3002a05b4022804705421c1415f91590156))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac1d68a810ac62bc48a8803c8217094408594e505c104e617d8689066e1a9c0f983c510260212095c6cf07760b6430882632e86579442b838d0fd65b5c538403d8ee20212010c0750b5204ec16c86f30a8a01341dd80210b1e16ac8ea885b0f6e04b401e812b027220a454a866f023104e637982d9027601d42d48545009a0eec01085ab23aa216c3db803d02561a1c33483e9067a148c361412b96062bc4335812b067a0fa201ec545009a0eec01091d510b61edc03a81730b5204ec2fc82d90de61b3c1ca91d707c6196c19e812b0a822b2a010c545009a05cc03a85a9004207641ca83bb0271008603a85a9007a107c2a2804d07760b6430880212e86215c3f596d7156d00f601e817305e62a2201ec545009a0eec308837b00790bce09d80750b5205cc12f8acb083e2bda0eccacd083e2be20b9c1d9010a0bcc12881730de6008438942f38bf20b6428291bb240d07660ec8545009907660ec80750b5212542fc82d90de60eec9cc885710a6216c3f587210f6e1414010820d0256196c33592f715e216ac57c420d84a20cf42b183e283b301d42d484950276184441481d91606180c4a28a9483b301d42d4849502762bdc33e85f905b209fc258802082571a1c68840758bf20b6421f8819223e01d49cc804d0a8a4adc18a407583b217e416c843f1032447c03a82f3077601342a2812b0f222a22095c3bb009a1844095820c85e717e416c843f10320bae88f974284c7008457341d98bf20b6421f8819223e481c042413b85d61a5c12885a905e604ec1bb832b22b612e40b9413b8d2e0944379813b0e2a05ca09dc5a90d2e12e417985b30b5219dc2fc82d90c2246cc0ec833b027646dc42b87850fd6098c11c8588867716a42d982d90496125453d834108ea0eecb11804c86571a5cb56431f892a2be209dc49502750bce128856304a21bcc34b870f02e616cc2d485f90c221254a9a8af885d717e416c843f0aee2062103c60f286d07ee0c383b3038a40b43829036802f2b5c00b81fa80fb152c03e41fb85e62a7a00bc1fb15ba005c56c870b15ae4d1454f808505ae081c104401783f62b745458a9f15ae1a5c00b8a4306561eb418f845f158213ec0078ad50cf20bac56b41fb862a2b5a0e7c1fb039d0cc61868adc840f2a7c14b820706550cb605c82d70c2612c428288190f121f448d2960c840f081c53a432b95b2021453a86f3065658ccb208a8a840f001427c84fd040e2a2a179cadb05e6212c391800f065a4834568432d801e2b6c29b8ad086572b741958a8b065a1a5cbbb8adc86572b6c17988470fd2197434b83c914ea0d04b018ad50e2e48da00bc32b002d0cb6042963314e9005e3478085076209441bd81730e060cb456a801718a50cb61bd85f905ae58dcae4432b863e0cb4a18832b104a19e43db8ad50a162a2c1bd93c90a96020a196c6130a8e2b02195c31f286220743f48cf514e90c7e2d485b3092a2b5218acad1061b0034429872110ae0c3404281fb15b60bcc54f430d953e003442b87eb0c220b5cb6b800e801b5d0c006808507722a7a006c2f50c220834006812b092a071c56d8ac10b52102420a800e839f0bd43088857039e0214006820c839f215c9038a9e801b0034095849514862b042d4872515b21014aa38a7515162a7c0e78ad283f72a7c00787eb05ea18442fb84b52cce290c12094271486182c3f584b50bee1f5c3e6829705ea061c3088ad52e7e2b4c33785491582115c21781fb13e90bd637982f5061a215c3f5800f0bee12d454f9631010a0c5418f42f595b6013454f83bb2e860bd4429431f95ba184410688570fd62a7c18f8a430c16090418e8554863f599c25a800e862b2b7418688570fd612542d4942f001d0c360268611041a5d0c9a583c10776021446f8a84860314dc25a921e85eb1c84179c4d314e90bae2278a7485d31024b0d42e1a6de05ca15ec71522b5080e048833a83e312c433e97348253150c2a3812919ee080c9a281f102520af466c8d0305c21fc43f4912718e90b869a281f102520af410185150f3d0af6157870b1a4904a69a286ff040607c431584b50a86151c0948d0719f6112c3f9855d0a722a5a094c547268a1bfc2a18129040612d4315870b1a0a33e422587f30aba14e454a41298a8e12fc2a180050a9604a410184b519a20714150c51520a104a61508697025229b2150c69702520a842a18a8a8543080c25a867b0a2a0102101d34503e2080c68942478e1603da0f8c22b03e2150c67f422b83e208ac2a18cd08457151c2a181f119e208ac0f8c601048e0a8429b81f1072e239c2a3806c83e32a4c12382a10d9e0b8454485370c0218ac25a88e72eb607c415e8a8e85c30a8436780cd0a010af622f89128543091c367854b038a59741d3854703ca01b4818424799a6152c274824719b2001425a8cdb0a6e1b3c31581e50a8e2a146678529247614042968cd512262082123ccd3263e14dc425872325e908ae280839715150606255882d098a15620bdc65d2e01010689293110abd00be017869700060212017c02f008105ce16c82088083306c0208c1f004a05cc60991e310b21c8c60b8c19096215740428539182105ce2a08c150082307c60b8c191822060429c80848083152c60b85471826010460c84b102e3071425f83388083150c60b86830a8e304c60c84b10c26) (ReplayFast.packedGroup 6 0xf44d684bf016a229457740b59552184c2fb8571016a1fac31896310b5220a424a84ba816b1b3c1318aa90ce202d429a94e723de231c2a18a4d09b6489400282d912fa482c50540b58fe644fa045c04500a2022c5548b0500421c548a68a4c813f0084526408b808a014415e803d00a2011404586cf04c6027c01e86cf04c617dc4d6861304d20fe42db87790a220d5a04fc91515e5022e29a9774808b19c429f804480eb008c126813f10ad011602886cf007a184c4d6808b097e098c05a80750eca011404f835b0a86005c28a854b28bd027e03a87650d9e098c271835707f209a40b894770dfe150c2a58291142e0714497811a808b184c03a87650d9e098c04f86e10d9e098cb9388250f6e0b64128876503fa282c17680450a9604a49e4804c813f0b6412886e9127e42dc2ed85e1013d01d609c87150dd24b4c3058af314a209a416c83f900e904e6379802100461c5442b91052b2e05c205ac08b00a202d4582871500421ba43058a4c816b022c25f8051007a26b405a89ad027102d63b286cf04c60ddc22b8613152a0d6c1b58a4d05b25c9c40d88190f021f4405a92a915de4b4c2a5804d038a138c0f083ab0fba122a05aca4d05b208d411b84bb0c5602d43708045152902d605a893e82e31ba4969860b05e1041eb5f84de811726b401e805106ee022c55486cf097e098c3b2854b0a8607141508a9e81172aa4556867708ae17dc392827f10ae022c3f596d50b5216cc24a8aa480a31b3c01e8613135a19a4028853f0dd21bc4385837704c6041c5568173289e10240b8417388ae17dc3eb87d110ae206490d942f0a0a2a942d48495011505c636586130bee05c42d496e903e215ec40c8aa5223e1f448fb92a30c8a1df40e3808482e30ddc33484570bee05c454f867f102209fc04586391549022e236808506b6022c54241718d0e148c096c12d1a01041e01e853f0cd20144374870b0d9e098c30989ad0bee041c010802310ae1f5c3f592a3289e335ca1785050162102404285a9059e09840e7867f102218e4524835b048229ec54888d102a614cc2aa85e5059104b6192850e820f00f429f866900a21bc4374870b0d9e098c2fb812d009a0cb404285550a4611e4059826102ae0d5c083836509da0fea096c545007a14fc33480510dd21c2c36782630c2626b42fb8add025a1f5c3f5944f105a335c318840915f61904042412d825a0144334853f0dd21c2c4d6803d0d9e098c25f81d906ae0ffc96f81711dda3bc40b941d98fe626b48d0417395ba19a41ab83ff25be05c487a841315f61a140f082b905223f5c17b84f509e6192c54192c30cce03f4579417195ba412c27881e11f8504fe22b86130bee1f343eb87eb0ffa11ec95182530a0904b629f922502571a24095806105fe0ae2095c2fd057101a65fe808480a301a43058a3d007a181c551856502562ab40288239080a2a12028c6cb08ae184c2fb8783225a215c40d92b72e86486cba78a9f075e0144552412b8e16182c09582db08da001a095c70b27a901a64d68069097e0a72034c0690dce1b7c303860b0bb600f422b8613135a17dc25f8efb1dee435409582d92e4e001c40d95bd225a095c79f412b8c26294401188570fae1fac24396d5081216a4b0d81e6816b42dc04fd5b305da5ccc111949e80eb045cade90b680d300f44d684bf00ea027c37086cf04c601ac303860b0bee04ac03186872cfa01a405a850f03c22bd2095c5110d72157c21595c6813f177c5fd40758bbe2fec03a406b8e1602640e18765127d00f60358acb025a2b3401e8acf01321c2c03ac9ad1a1900f654e89ad0bee184401188570fd601d401e8ac680eb26b42fb8611025a2b340358acb153a008c42b87eb0c6216a431b82cf2c6202143e680211482182c334973f158a16141fc807507462a241da812d159a01ac5658a9d004229044d6802310ae1f342fb87eb2c6202143088637059e18c42d486690c165cfc562858507f201d41d18a8906ee29cc2da82df05ba216c3db8853228a220443f88f50bae08fc4fa809f0e6e1cb419f83e480eb182c05b933d0a6a11da035c9ad0bee01ac5678075151204ac04283bf0b3a215c3f59631153904ae0358acf135a17dc09f812b2da901d60358acf00ea01ac0968acd0746182c34b857880d7152c0968acd153a26b40b981710792591c5208605103a46b4026806b010a0edc0ec406b80d6237c0f99609158d076616c89ad05da12fc852417180fa2a2454e83b3030e26b40b84173935a184430a8739159e12ec54e850b151204e625f854b009a07141d98338825b04e456589ad15864c7c29b884b0e465af4096413f8b5216cc24a8ac6825704ac40c413982722b0c29b89ad025a13a425f80050a9614a4297804d153a071413c833909760ecc9b7822a827304b4567972510a61c8454e84d314e504b656085430a8a2b0c567804d0602447cba1921b26960f04563808511be2a22095d11f00462a72085c4d3235e008a03aca4102762a7201ec6312c6204fa011c0230c2201341dd86fa80475c940c38545001a02f2010c021007a01340118021061a00f42fc82d90cfe09fc0268549135900f61dd803d05d61eba01ec021062a0eec3089779007a0eec16c839507cd00f642b878d0f0a04ac1dd8187004201d42d4813b05b20944581812d041a2a5c09c810b2e2e)) (q (ReplayFast.packedGroup 6 0x4e47e8806f1f5603ec099803f030e06240c58f73219652a40d2841b0f7a3ccc4a084a3000e42fc06f90cf04360d2a067c297206e033c09c8fd100de3eac07d813301d63dcc0e28187033a3fdca5f87430e9a15aa075c1a72a1d033e067903681cb000ca5540cf8146435406a80db2c7a069c7b940a3aaaa40da050c06f1f5604e415a8fd080df40dc09f806f206e04e47e880811fee033c06a80f101ca03ac0038f731e66062407e90d7026e10ec07f847f0906433c96f90cd01f21d543ac87350e8a028405182d1297d03e60408ff7019e40dc0728f7301fa435c09c8fd1026e03e207fc13907ee3f4207ec0811fee40dc06780e501d61c9c7998f73095201bc09c8fd109aa1344866811721b24f940bb847f09060a5486783ed2a0d03e607f81890245033ea5090368103489481b406fa06e5c247fb806f219e033c09c8fd101fe020486680f921ae10dc2749037028a146c0d887e0819f142481b8147000101be7fb8081219a0fbc09c8fd101fe03e486b8437026e13a481b814500de146c07e87550eb21d6c3ba87c30fbe033c20082250a3a16b423f84ab21b6435407996a281f3135c216408189aa03e479990d709d240dc0a1817302e202040f18ff6810340dc09c8fd1028e03fc040806f0eb21d149259037028e069c0d48f732196035c3ce94f30546421c85180f1044625942208449219e53c486a4173a06e02ec26c819d21b23fdc0bb8042828704e47e8818702e63fdc0c481431ee505ceb84903682e313643f04145a06e04e47e8818703124f7c0728f72828735cc81b40f9a1ae050c0b8814509d240dc0a381391fa203e47fb819d22c105c681b84d9028e1f84925854f0589051681b80eb030e4f7a0a1c43b0ae6435209fc1b121a904e6b1f9036825b42fc10b812d20e904be34b8002825b42fc108821f210e5b3c86d410784f615fc6f640fda9ae1e54278812e81973e540bf902c817b1b6c68740b58cd21b8c24d407582aa01b2022cdb905ae34fa021cae300862acc2a3800c8087098c53b8ae300ea2ba201ec46d154d0036022807d001a00f430989ad0bee010c5838b031556008c42b87eb0c62335c04285a90b660c7a021c043001a02d41b5810b155102d601e865d083a29dc01e80430cba107403ac10b1541010e006807d160a1974022803d0c2626b4556954f14a20a6c32e86130bee1cac42487cd0fd655443e2863107f20c4c579400d80fa011401e84570c2626b403a800d0a22148c021806915a202f495b88110842215c5708249010901a629b81cb0c7a4b72021c6c908ae184c2fb8ae905362b740c080b525ba15643bc8afb081218fc3f985a90d0a4b943fe87d70fd601a2006c07500fa011401e89ad001a0a6c574866d016a10240218add0d0e143c14d85f7150607843b684e508a6212205ac4570c2617dc24384150fa61f442d487cb0e4220640fa847b07121b5c31b83f915e6097449a8a5080870a6c2098afb008621243b68a8280871a1433686130bee1fac31885a911a9003603a803d08ae184c4d6800d09d24adc40888570fae1fac2438267081216a402180bd15c2108434292e50109010e2fb867f04fe4adc42b87eb04ce087422b86130fae122c06c84870816010c3e688a910a61c8429b81cb071207d428b8288801b01d405a8ad1001a447c18040b580ea19b401e8457135a032c29a80b18c2602c4424885703fd02c634386130fae1fac2438267081216a40964075816226b401e804500fa12fc03a83ff11b602d40658adb25be0784389844481970f2c34383ff0cda032a05ac9ad007a011403e84bf00ea02c446d83f907fe2c1c3368eed016a2b6c34383cb01970784293810713ee03f205ac6cb08ae184c2fb84e90cfe5c942aa827f10ae061c3e687d7070102c64d6803d008a01f425f8075160e1b2c22b86130bee148c56d867f2e4a204413f885710a62be43eb87eb0d0a077c24585e50c4e14cc042855517fa0a8c0da8ed9225901d658387130a6a098c3658ef700ea2aaa03ec051033219b4341803d08ae184c4d685f7097e150c03e86bd0b5257e440c87d1091602c4341866d1a3e152c0d5804d07e20ffc297814480fb26b401e8051097e150c0cc866d0d06184c2fb87050a9601340e2807d07fe139429a852f07f207d449687cf0286208c324407d83c22574496928f00e2068a028c051008a2c0c01e89ad00fa12ec2a18ad9016a1f5c3f981f70efd02d622b8613090e102420981c715ed01f603e854315b101f636484570c2617dc03e8af7119e104c24387d50fa246b440c8597053218da03ec68b0c46077c424877f0a6e1db41b54051808a00f44d68051097601f422b80b515f2130c2a18ada816b18ac34581df04c61fcc2a18adb0a2a157a03ec03d08ae184c4d685f70cba01f40bd8537263e4b7406588490a321f343eb87eb2aa2121caf7823129be188203ec9ad007a1974315804508ae150c0028ad109862b8434581df109244a492a83770a6a071c96f8909229e23a2028c03d00a201f401e8613135a17dc259804d017210bc3e888190f8a18c4ba78adf0b5216cc522854328f217f4570407d914601f2028c07d008a00f41cd8aaa808b02d401e89ad00a2011404584bf0272184c13483f906ae150c00241398ce250ec29f96c7118e181c26d8543244a2a8c4be800503b502d60458051008a) (q (ReplayFast.packedGroup 6 0x5d84680413b8cd204040ea410382060104028870b03a904be4d493fd1341040e081810f8d061c2c15c88ff06ca5b1a081c04100a3000c554404180a2152c0204051808209bc08740418d2e03dc0a6814b029e04bc081800500a205cc09d85150cf6449c020883b096a1edc0bf8a3f038a41643829641207e0ecc543413b825e005c0819641027619e433a814f02e601440a5812f0206290c56a85f902fe237c31187b5010a0edc155413b82e601440a5812f020659043308a4305b217e42e8817f02762b4c3d98ad50fd2188c34591312ca505fe1c682d907d505ce0978a9f00a2052c09786610a2a19ec34f88390e46275c2af40518682052c0818697025e2a6c2a380508297052c0a6c5430205052e0a5812f0206151c56b85150cf603e4020414b825e2a9a081c6970006052c0818377155a0534bb68a50820705fc0a58697038a2ab41a081730d2e07141a3810315ba145482c90330dc653348ba8af482ff052c34b817f00062a620bfc14b02fe0e0c1bc8aac82ff053c0a5812f155a0d040b8817782a6048a0b9c715205505c61d987e28297052c087c697021d052e34b80030295056e429914502b314fc09181352de5052e330867102b20d0417d811904fa2a7c3498aa5029616cc55341598cee19840b886f510aa1fa434f851502b219c434b815b06ee14fcb3a41718c22187c04295db154e056e9b5814e82b30d1c54f414f825e013201cc3a50072006a0a6c393071a028a0a3c61108d618c20a2c00d027d050e0068a9a827f2afc54d8021147d04ee2d982068273003455d4137876a0eec593413586ee47bc01c413385f647fa096c689081d01f603e8aba825304a40174127817e2a9a092c5e704324fdc147411582a21aeca8a411186361062045c08b1591041e2d484352eb103e640b804281a314ec97a88430d3502c61d380f880c3078448b403f80d202c403080d10cda1a0c15c803f0e16070c1b28468807f01a40688b55033202ec05883ff0d0619b4030854716962d64026803f22ea14ec2d186c3089a2122068c0690a8601a45aa80050162151c5a580bb01a212c45a484bf220214e4026406196aa01a40588547169614cc2a1845514222d2404880bb169a00140838b5701a205ec261910316b22d4c37f867123be0fd413e829103ae0182083c06916aa02c42a18005169a02ec2a38091169214cc508806b12e614a2058cb550162151c03440b181762d2429f8b5900d22d2c0588b5702f6150c5a640b196962d2429a80bb0a7e2d6408882a70c2612d430080690d06150c15c8b4d05ee041c2d480b11175044625a87d70fe61572083c4090826167c5a940b18b52169420a8b5309de13ac2dd830316a101a65ad8b550c22041c5a5811516b2044429a80bb16920c1c09385b108ae01a45a68b570a2219b40584111822a2d545ad80bb0e262d64026853b024e17cc5a6811116ad045608a81238a7e093a08ac1150ce214fc08385550a4602cc1ab917504c2045e2118d00822b2d2429f804d0e2a0272083c117020e074c59b4107822a2d545ad81230a822d34b928853228a117c299815316520be40928b192d56041a08ac541169a2d5405d8b5b16b20454093cb59115e00fe01f804c82472d545ad85350a7e01345ac8541169a00fc457411796ae045c5ac865d01762d545ad8541169a17b429b8b48822f1c545ab8b5516b614fc2a092d301a2504c5a841158a760132083d3071615030e001804c810f021c0618b4681ff0edc1e18d7681f7462c0ad40a381e6117c07d8a8301462a045378a7d00460084308885714721facb55808500860b5cb6b801c814703cc2a4804d14fa010c538853701f62a0c30884b5014629ba07ec6cf0e260e9c02e801a81f729f42a3800d14e103e6292801a81e729c40068a7c81d71a3c0cb40e5a07e3efc278903a81bf2af40068afe81b31a0c206409d813a182c8cf40d787b24a5206ac29307b202aa056c93f0175027606a809d035a02b4b3d8916815b02b479140d5835a23fc06a853901ae45d48b294e70dda0d8c2e182131799035e47f95a310c903560d6905c807b0bb401e8006819f2aec54d8ab9147e04ec55f403d810a11b4256803c819714e46d640a79186090c076828c81470eec8f540a1826a0b52049c6f302b10206049902c80df032c82040258de6009202ec6cf061500fe05f80a6805b1a1c363401ba06e006c06a81b71ee6036c06b80d921aa3ccc8518371221e1ea200dd03702723f440378fab01f604cc00d81ad0229006e04090d702723f4405184f1219e13a400d90d5087601bc7d58133005a00fc3a79201014242fc16a82110436087c83a90872146436c0e8859b0a260174083849d05620a02050c1391fa200fc0378fab005a04cc04090d70036435421d874f24021d243a980a309e2433c274903717f2001c10e90db014252ba051c1391fa201bc7d5822702723f440378fab026603ec04090d70036435421d811500061a5c051851c803712fc09c808121ae3f4424990cf09e211fc0378fab019e40dc07980fb026600fc06f801b219a08943e087a10e961f9408a812f0a39037e01693690d2e0392067c08121ae10c424990ce80371124105812d029a006a051c1270fc9028609c8fd1088e0ccc7b9818f2a7a432a040c081206e3fdc06780a321aa01bc7d5814f01be02843b7894081bf) (ReplayFast.packedGroup 6 0x94009801d0aaa1c54334847901f212fc81e835f06d200ec29a86db001a121455f4063805a071400e80f91a19012e09c82ae8093075401680a300820074024804b00a301f4157404b805a028c0208049152a0be400e8013160a056c0fc40498a7e0074334870b0aaa1a1c0ab80b304c2148c26f917508461b0a016c01d000600b42aa870b03aa0074001802d021e1552016c1c5002600b4024801d0095012601680030d0e19a423c80130a4601240e281e1016a4a544ce80aa8093000c291802d0d0e19a423c8029038a0094009801d0a1e012429786e31399012649e93dd06c202a48c4817c805b000c343866908f2150c00e8051027a0b9417f80630a460e9401686e32a060124232814a80c7000c3348029038a007425f806307ba14fc09a826480c7007425f81c5004a1f24428812f092e01b2028c0030cd211e41b48156805300a40918029048e23fa014c051005203dc334801d0aaa091c341852f018e161a028c029003a155412396c68053007402181c50026150c014804b024603dc343866908f2010c0e2810d064e0da442887c90a5e0f743978526809712fc816903d071e0cd2014c0f70cd2046402586e301ee148c33481c5004a004c0968028809703dc334854300a214cc23284630095014629183770cd211e417b8687003a12fc0e2801302a60434063816d074a540c232860b039a052c306903d00da0b9c2654029803a14bc25f8fe9207a01d407c4025804a030c00e808e804b00740148025009a071425f809120620e3c59a4029804a01340e2801d097e0244818838f003a024405d801311f62cac29c91ea804b02ec012804d005214e459580410ce204045b2402986ee0714009825906c6048a012c37700260074012802916622dcc5ce82f90c3a05dc1734029803a004c012804d038a02ec01484bf0122024c5ae4029809a071400e8099017612c4309801323d61bec42991450176013429c801316560be40ac4025809a02ec5a38b3b1682187425891eb0a722ce2009c01d00520ddc04380130aaa009434a805100fe19a400a8063012a02ec0e2804d074a243c04c83b516762a4490d8b3911ba216204cc0bb173a2de425884bf01262da204ac01d010e004c014807f002a0ecc1dd8d1519fa0ddc0e289ed1a4e12c425f83670127415c29c80c4811b000c04440138a86021c1d7801d011a19a4385868301320fc4009852f011e12fc1d782051259023e25f8091053902360018087003a01340798041002a0ecc54a40878052101400180a3009a010400a83bb010e2c1410a86dd26890146028807e8053231c00e852f0e5e00a400181c50cd2070c19085550f921a1c0f083dd0a4d00a60148015014500a6297872f0a620ebc00e8089009a0ecc1dd80a3005219a40e180b708b2132c2ed85e1097e46042028bc71a320e340de402980820ecc00e877f22a200a43d682af1a2e33e45e181070cce07740574089809a021e1db808480ff0aec0478093009d018e232846305dd013e00a8c88808f03bc556401d8a7e151c2a0801d008e028c6408c8918fe3214b9288590e465b3463d40478a92151c091801d0146011c00e854700ce161c2a481c50a82117c0478063074a1b84b5583d900fe128425284991eaa40f406d804f03c251a4072893d1949013e0e2804f0b0e4a547ca82cb10a20a0c7df838720120284811407f850209d4064929480cf000c0514047803a1244051401d8a8e007402082af080a14fc2a48067003a011c5ce8d2702aa00541d9815f1bbe1ebc6ff838f00820abc0e2845f00c60e940b883e72d560cf416783d9019611f2023c5490246007400a854900fe0afc0338041055e19a40e2845f0a5e007c2c380630dc20e94b5583d90d1205ac18780950112011c94a81e1023645d403b848880ff007403f4067803a2c04033807f808210141574067802a152402683bb003a117c549837905f201fc04296ab149606fc2a0922b002e216c9b2401d8a92151c00a845f038a019c1c780d5013e5aac1ec8025010e41042a080d70c22023445f801d0a720ab40048c44811b40b401782d7202e316c240808c81af035c45f8d150a7233ba06bd6ff18ad021e00a838f27e500960128086813f0354033809f038a151c1d2853f00c719a42a08587139e018c35183dd11a603a40bc40678a8e027c00a81c508be1504091853f01aa04d4aee80672d56021445f97211531019e29f81352cfa0e9409f8f1700ce1cbc81a8471037640ba06ac405013f00542a380410e2a000c5828f65013d024e1e08c6a811f04dc59a83b318f10146020801502922e84014c3bb076634a200cc7f5257e273200ac04100a2005455381430d1200642a48015154e040c5568541153e5c9442991450cd20404542809302b1005629f8015080a04ec0818689017e0714334855508be00a4148811b07ba048c42892c30582018c26f801f01925c5c370850d074900a622f80bf038a00a40bc83a52d560352014d503038a007c187802910a2025446986e1063a0a4c06b40158cd21a1c29f8541002a0784148842d0a1e4b0c08b84de802b14fc2a080bf038a005427384bf050d00560818669080a1a1c23c853f0a8202fca81803f038a0c3c00a885108ca023c46983a50a46052c94a817d05260c941948165058609dc07a84e7131d052e343866907b204f418b890f0a1e)))) (q (q (ReplayFast.packedGroup 6 0x2bda084c109026214bc9ee893e827b1a0c68f411780fe01f41dc8086821b353c2098d4281530394054410182e2006a07ac35500990396072803f021a03d43f5809501b6185405d96d7009d03d605d809501ea12c405240f5809a1fcc09e855c81cb4d1407c803f012a013c05d84b507a617dc02681c50a7215743f98547005a07943f5800b28b60b3c28240a58a8e002a041c3b5007d002e005866d0202020a005c00b01ea00fa005c54301ca020c5b98b790c2202945ba894516de002c01f40a581ca2dcc2fa80a501761a1c336852302b2051c5ae40f596ea03940b88b6b01ea02ea052c0e50cca2cb2041c03f01ca05c405d80a516d6020c5ba80f5965a449c418872122522d72041cb3b01ca020c58e81a116e5020e0418b79014a2cec336868301ca0f4c9a28b73057200b42fa81990caa2cb4a0485a910921fac07a8b712bbe071c16983f32b32139207ac0bb11ae2d72052c0830a862de2041c15f01c90186300853702dd0006041800117d60eec0b8803b17ca006c0f785350086071497986b100c1020e04180011625020e3798171007605d2032c6890cda0b1c01c40018a96020c03281c5007203d406288330dfe1c143818003005a066c05285c300021f22041c065038a00a4041817100361c1481683b726ee454429788330109020e03281710052071404188330a5e4dda032c117029a0bec1e48547174e02ec0e28bdb00ca4e2a0a6c171022e03145d380bb177e0a940aa87a70ed2151c8ae8bda822f02ec0e283d3029a2efc07a811682ef02fc06241758052006a0b9c5bf080624ca0b8c391072e028a00bc171002d01864e38061271e255a0a3c5a9028d046e08d8abe82e305c4042800d018a02dc0b58aad0cfe233442991450cbe028a0b8c0c502d62ab405b804300762a9c0b880392e4a18b422f891310a62a6c5518721071105c60628aa702d62ab405b800d153a4adc42987212a6e028a0b5c0c5154e03142a3814282cb02dc062c0c50076058c2a380de82c7010c0b1800d02ca0684042416581fa00341bf854b009a07141d9804107a640b20b1c00d01fa080455c85370e32212c391913f0a8e2b22062c0b1001b031454c8547150e003454940c5818a057e37980fc828f158493240e18bea1b2433c85b30c1e19842ce87d9033e1dec0a38411095e2154107855701c20d0c182816308b505761e382fb02ce04aa090c12110a60e149dd92292281056e33681990d0605642d4802d017614d40f2809128b6157416785cd0fe5053e1db83bd19b101960a792bf06e9015e01480130035012e6748a87017e2ce4543804b18da0e740ad8cef009631b433286110bea1b4c8d49457100e2124007867d075e015c3f5806482b73334025815b19d6150c0078ce501a22a1a0adcce9009631b40ad85a90d06150c002866d02b103c607893c482b7333467284d310921fac4e9854719c10566361802d0d7901960328a9082af14ec82e4107820e08220a7c24b25f1004e00981948163004c058414d80261e3a06fc01301bd052e0098174819b004c0664149802625aa0a2c01308e504fe009822e8063004c018413d8026175209dc01309ed04de009843c826b004c139412f80260e62096c013141904ae00987da8247004c415411b80260a6a08bc0130979043e00996f4821b004cae6410780262eaa081c0130e2103e6009871681ef004c6f740f580260ea2079c01318b903be0098b7e81d3004c62440e580262dda06dc0131645035e0098b0281ab004c5cf40cf802637f2065c013149d03160098a96816f004c55540b580262be2059c01315fd02be0098cc48157004c6fb40a980262e8a050c013160d027e0098b44813b004c5cb4099802636f204ac0131735024e0098c42811f004c6f1408b8026372a043c01318c501fe0098e2280fb004c6ba407580263492035c0131c29019e0098b3280c7004c6d54051802630d2027c01316cd012e0098cec8093004c5f4402d8d5a040400983a70059010600983a6805b004c01d802d019a1ab435c804109c607940fe86ad0a5e1c142a3854b064a1fb4101804c80831a9435681aa8077004c389402d8d5a0402014c013075900961dc803e803b115c2104015aace23f2009c013017e007400a802d00520c342a28012803b004c05f80150026151456b4015802602fc00a8a7d0052007400a8aa7004a2a4c30e803b0cfe23440a9853f02550096202803a803b007400a8013017e2b2200ac049002a00a4016867f23ee216439186f3002600740208025028a57045434041a28e003200ac015003a00940068029005a012425883b506a219fc8fb8853228a215c3f587d70c2200ec29f80f3008204d417c88f502a655dc2eb85330a0a5ba42ff84870bca16a41748ab68093004c05f80290de600740458aae808300a4308867f0026007405f80f311a2005201dc0290de61c547b280290de61c5400e803b0a7e02740338041009500ee01486f30006033a00ac0150026007405f80f2805b05740094029804a00a455f8025005200740068b008053152c0094025817e004e0128029009e009400e84e7005a00540098c7b190a5d0c42c87232d76050a016c025002a3202014c029004a005400e853f1902005425f806b190900a60128015000629ba012c01d005a028c0208063004a1c2c028402580c601240168029038a) (ReplayFast.packedGroup 6 0x1fc30c8009015d00ce03e83b3011e009c0a9934507a603e401680af26e61e943d388090ed2064408e82d30b8a026c0354027804e033a017c37d2c9900ae98680b2804f009c03f854b012a00ac2a380cd00c612fc0e28041011612ac818402b87921b6c0994027804e117c01580950de600ec05981c51fe60554299813f00e900ae2a4802781161874047867f004e46dc42c8723019e02cc8a38062804f1bcc03e83b5022d0066379803f02e202a200ac02d0441004600885430d061c24314860d0a3e48dc00a80072ace4dc41768583084e009c9e280f1012603b40178019184a34f47b0854b017200fa00cc2510032061c7918f6125aa02fc0394019805600649af82b6805702ec077800b015a12c40b88535005500be28f8c471a9e41142a583b716f9009e341851f002a001c9b880110a861c2431480050cda152c1f88b7d2466006200ac0110a861a0c38486290a3e00bc00a8005004d00be4918d3c802b00442a186830a3e1c243148015004f311c6a7854b16fa0edc05c904500a23dda00ac0110a861a0c28f8015188a12c42a180110d06147c0748c2502e217d4622846711cd005600885430d061c24314851f05ae352c258854b007e005405c823c802b1c2431493dd0a3e00fc928924b0032042415b40118d06004400a803300b60154341851f0e1218a42a1802f004e00cc02d80150d02159c2f385db246e01941a880390132018410c80ab278a088c02080a6815700e4020828c8133024c00382d7028a31f42fa875f099e002c0dc81c080cb016c019802f0d061c24314851f00ca01ec9aa8ccf05ae001c049c0e7278901ee0d992be80cb1a0c28f87090c52150c01780270066016c0308065021e0c8c68f406580ca3e0c151800701e24162032c2190c52179c2ed868300ca03c4003894b051e59ac68f406583e604f4049904e80c300cc01786830a3e08b40788f61208a0aa4808405b802a150c34187090c52016c209810d011605c415c801b05f6010202dc6830a3e1c243148543005e009c86e8033005e150c34187090c52147c91b802700b6001c078904e804f48dca688429084e009c03d95670d5e08b2019c54b0066006c066814d0067150c34187090c52001428880110066018400580e51662199496e8b6280c3150c34180050e12179436d95a9057100ce91b85430d061c243148285000a0054017803300c200fc00583b106d901860178543000a053c979403399ee2d04209814f21b9005691b8543002a00140358d6b02e2144400880611b45005601786830a3e00cc3368d1f0d7a08cc1a68065000e03c400a90451ec20264154908d0126424a04cc68306320ae2049c4f11f960c8c808406580661a0c3368d1f005e147c3848325021e0a8c0328629012613c47a580511f95024e3148f8300a24b3a032c6830a3e1c2491b805b81260192028c1a7272900ce01785430d061c24314851f246e53442148427252e009c36295a72ace08b2008d237002237cc2a180050d061234008802f246e37cc0558cb100663562008c02f0a861a0c38486290c1a147c91b86f300a2033c04c80050826004486e805b0b5220d440591ad245a207445a8049012618cc2e7848f017202f62a580a8812718a42ed829f054642347be80e30249016e87f80d90b5603da008c543019e001434187090c52176c28f923729a210a42139297004e05cc36295a701ee16ac00840518a861a0c3848629246e014494b80bc80a3024c29a8051027a1a0c33680c080a3014404985350a861a0c38486290bca00146dc841321fe0454923953f0741014601785430d061c2431492370b52014420980bd21ba03cc93c80050d0618a42d480bd0bb61acc0a892710282423418c821900b6163483d874721d5050614f82a9000e08a47be40f38b521a0c0b040bda4e2109a049c02f0a861a0c38486290c1a147c91b809321ca02f42d48051082643f4a688429050a3e1401386c50552569c84a40bd8d02442c94b90fd082636e40798595053e1ccc3328c9c812700bc2a186830e1218a491b83db012619b41c580bd1b7234fc0198c9c81e72014390876d193902f625f8413106a43e440287210dae05c4273409387b6150c34187090c5216a40288413012600142d580d90d7a364c32d9447054d024e34187090c52150c02885a9005e05842099237050a43742a580bb077a02f2028c5a91b7200142d580d91b6d00be2a186830e1218a428f9237028200140178c4f1876104c0288835101648b41538c3280a316a42d580d9189900be2a18141000a1a0c384860d0a3e48dc028802f012603cc02ac48d00a903ce25880f3181a0e14246899280ab12c402a82e31069024e341851f00a200bc2a181410e1218a43069237187e024c604410f9fa64372049c005021e1a042b380930bea1a0ca9b84cf109220242c9854b0cda0fc4260410f8b5216ac06c8c3c80a305042a186830e1218a428f923702be043c04984b126aa14bc04281590a7201420afc1410d061c24314851f02be23c40a086830a86001438486290bca48dc9bf910527ba55b4a9f8a1482bf14ec0754159a1fa55b488241418a861a0c38486290a3e3144043854b02b22c8401786db02664afc042853b20ba050450041598d06147c2a58c290a424bca0a6c6830e12179c88a4117822e4dbc03a41478cca54d4a2b867d11be)) (q (ReplayFast.packedGroup 6 0x4297876b003e00ec2be401f801a04d402080248003010400687c90002006c46c91648003006400d8105001a04d40f080410a5e05b404b917522ca01dca3480c92bba007c132802103d2170c00681350082006412d8000804301dc03c8021004e00d44889371080e00dc26f402784f609ac38382b28043044c145891103d9006e020801b0042033400680190016009c3f681e100b202047f3818d27fa3d4a013c7050075006e066801a804b1c1400d402180320712006c0c5016e03140518019001600340c1816b155900662a580bf001a00ec0584013802605d200ac0cb004202da005c0090186074c00a803f02e2006400580250252012a012c00b007e005459384d310921fac05d82d70bea1414052400b807e0d4400a81710072002c1d7803f076a00942a381c5017601341a880150082000c419815b0011002e00586f30075002e0138029001500960128b348053151c01d4027807e0714012804d06a200540b88041166a2cac81686010cc60f4c420839f162900961a8801501fa013401f81c506a2010400a80bb106600940b8801b00120f4c07c854702b5009600a803f02e2013405d853b0a0621046ef94dd001217d458d801d896a239a00ac0a90052005406a86770dea002400e809f004a237c01340258152036c01280db10b61edc00a80d5007e0b5c03385d90099007642b8029002a02a4365802b0b5200b400e800b001204b424a80db009e08ec37e401d802a00ac2d4801d083e04b2016c067015200ac2d48567013a125406d801501aa19dc07a402b90aa1fa400a80d50152019c2e9803e80530074054861f0c3a185c06d800b23ca0272013c03f10aa1fa4054801501aa19dc0968cf500cd007600e88550fd203bc00a80d500ce00fc89380ba803b02a400a80d50cee007404f921b0dea027430f88df01b50076054801501aa19dc04186f8802b039400a835100620066020803b003500560e9809e80230fa418483e6800b0f2400e8005002203e400180ea80230044336868f018d0006024800117990046ac7800f83a603e2002c00f052e0bb4968854b001e0a5c002937101f203ec00a400f83fa0f240088009001e0a5c2a5801902d2150c0989599225e55fc038846d2a721f2200cc54b00120b5c01f829706ee151c2a1880d03ca16040a18019008a05140a480d2803302e47ac4011800a03e401686a6801f001414b800f030e0044382951f0e7a16e42a392be802300143828703001e061c0e2801102220064abf819b025e405200cc2fb025614c40f080190052028c297827504d9006617d81e1025600a429882710e61004607c8004801f0014007854b0012185434780f90cda02ec026853b001203e400c803f038a00443b29014802305c40138417109a16a43db91ed0d85003e37980bc800b00141e48010800b00ac122800523c200141e7829726b206bc03d819d1ec24114151800726e248241104005801e4d640048543000a4d5429781c5097e24fa015c297020e07240ba40138276004a013c1710b45003e00180428013003c0178543004e03f400440278056002412f894502320abc32d8027190a331c65d81710a820eec33b85fb11f64ba2013c009004e05c41ce8aa6804f046432d825f055e251400480331aee359433b85fb28ae5a4430e8617004e35aa019c25f055e00ac1a0800326d62c02015c009007e2cc40b88543173a00ac12f8945055e2e342fd95350a825ac2015c00916820afc090401d85f604aa007c009003a353c0b8803316fa00ac0078dd50a6e4d84420884b0e4644fc6d9845f0a8e14cc6f286db0b8e340a015c0091a9e3754019802b15ae071401d852f02ad00ce6a7815d02ed007600e802f82ba05dc093401d805e00cc004801d00a22e7469380c51b5a198c4208ddf2b12331a028c00902c6002402891f510a61c8433181eb19d101460048b41023e2cc2019c009003a0bec1ac82af0066013406880ba80670bec1ac8009003a05c415780331002214c3909129192a1a6455c403385f60d641578009160203446ff401d80d234dc6ad8d770012180429b803305f60d64157865d094e05ec00e80ff1a86500412a8c288067002466c82cd02423212017c0090056356c01f802f01f20d6417d805d1a6e151c2808d42805f32146ad8547268a350c6148d37001214dc0bd85a7055e074c66c402b838a00240b8802b0082006c07c802d0e0a00240b88547205a12fc4be806d07660242015c2fb07920d6407c9345011a4bca013c54111be310200ec00917ce1b42004c02f012a0024013807f0a82022c00e8153015e01f401d83bb2732214c42c91450ed24dcc0c980750172021c1e292f2803b00242a0808b019e009c01780950056018c09b807f26de0074043402b801202bc0178095004e01fc03a83c10a82022c0198853228a00aa019c05f00fd009e2a18009806601d4004807d01660df4013807f0aa6025402081fa804f02cc05f803300ea01f41da86f301660df4013803b25e6048c00d40398082006a019c02700fa059c059809500660f2403f81d3055e1a64057403380fa009c0b380950066021c1db82fb06b203e49794033804e059c04a800900fa0f140e980f9029601fc1dd92f28013002417d80b306b2000a004c009005f02fc059400980ea022c013807d011e025405995dd005e021cac5803300d6) (q (ReplayFast.packedGroup 4 0x216c3db83bb00223e7a00cc01305f6005a00ac013002e0014021801505ea2b7200ac0152e4a214c39080190eda028a00cc043002a006c29b8a9a802b005402185f50026005c002800f155a05c40808363299a14d400e8abe802b004c00b8005001e005455692f301124dbc297811b2425005600980172e4a214c39080150146262c1bb958c802b003c02b401380260064050801f001b02dc00a800d0189007e009825f02c9004e009801b0a82050a009c0130a862ab2009c00f018a097c009400f801e0002009c0130001006e08580a2802700340094019800a0002006c0090006006400683c5075e028c04280df027249dc0a14019848a00242a08005020600341e283af0006028c04280430662007cba1801910aa18243f4836f0f2e0cbc00d80b7155221dc55280e10309007e5828aad24ee028200cd74310aa1fa400c801b8216449c06b4019816e2aa40298aa2801b000c0028245222a0ddcba9800d0036021400c92f28037028c46f800900362c1455680a115f625543308341131619e448c401b803602dc06b80b50cc20d0406e401b8c2217d40a34019852e0224023400d800a040a000c019038a0064006801b0082000409a800b003e40b40f081051f7a3484a2a401f8a5e002c3e4806f05964ff4a2a8fbc8003006c00c800d0082) (ReplayFast.packedGroup 2 0x50006074c00040058012004c00b8005078e00640028013002e003c00395a50079001e0098017003209148cd80058026005c002800f0016005405080b707764bcc00a8013002e0014050800d016e008c00580a30d120f14007808505ae001c9b883112b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35021 : (runProg 6 (evenMask 217) (s35021,get4 s35021 0) p35021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h91 h96 h102 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s35021 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R Z7397 u64 64),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),Z4708,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1736 u42 42),Z5192,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2761 53),(R Z5850 u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4007 u78 78),Z7576,(R u1 Z180 1)⟩,⟨Z1118,(R (R Z4797 u78 78) u90 90),Z1118,Z1118⟩,⟨Z1981,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1981,Z1981⟩,⟨(R u57 Z3013 57),(R Z6318 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4220,Z7833,(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R Z4900 u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),Z5554,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3244,(R Z6710 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z672,(R Z4465 u96 96),Z672,Z672⟩,⟨Z1505,(R Z5037 u112 112),Z1505,Z1505⟩,⟨Z2602,(R Z5657 u102 102),Z2602,Z2602⟩,⟨Z3528,(R Z7026 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7434 u16 16),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4738 u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,(R (R Z5235 u96 96) u102 102),Z1813,Z1813⟩,⟨(R u53 Z2822 53),(R Z5870 u120 120),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R Z4060 u90 90),Z7643,Z250⟩,⟨Z1135,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1135,Z1135⟩,⟨(R u111 Z2020 111),(R Z5371 u90 90),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3083,Z6386,Z3083,Z3083⟩⟩,⟨⟨Z506,(R (R Z4267 u90 90) u102 102),Z506,Z506⟩,⟨(R u91 Z1374 91),(R Z4933 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2270 106),Z5580,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,(R Z6791 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z737,(R Z4506 u102 102),Z737,Z737⟩,⟨Z1521,Z5055,Z1521,Z1521⟩,⟨Z2661,(R Z5697 u102 102),Z2661,Z2661⟩,⟨Z3591,Z7089,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R Z7457 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4757 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z5264 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2917 57),Z6034,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z306,(R Z4108 u120 120),Z7699,Z306⟩,⟨Z1175,(R Z4850 u78 78),Z1175,Z1175⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5411 u90 90),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3101,Z6486,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z577 68),(R Z4308 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1407,(R Z4975 u120 120),Z1407,Z1407⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5603 u96 96),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3384,(R Z6880 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4596 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1569,Z5109,Z1569,Z1569⟩,⟨(R Z2713 u120 120),(R Z5739 u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3644,(R Z7195 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3976 u78 78),Z7495,(R u68 Z160 68)⟩,⟨Z1097,(R Z4778 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1913 117),(R Z5307 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2950 57),(R Z6174 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4167,(R Z7786 u64 64),(R u4 Z353 4)⟩,⟨Z1203,(R (R Z4884 u78 78) u112 112),Z1203,Z1203⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5521 u102 102),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3199,Z6606,Z3199,Z3199⟩⟩,⟨⟨(R u109 Z638 109),Z4420,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1475,(R (R Z4995 u102 102) u112 112),Z1475,Z1475⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5637 u96 96) u112 112),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3446,(R (R Z6945 u16 16) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z887,(R Z4668 u112 112),Z887,Z887⟩,⟨Z1617,Z5159,Z1617,Z1617⟩,⟨(R u117 Z2741 117),(R Z5811 u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3719,(R Z7292 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7402 u16 16),(R u1 Z15 1)⟩,⟨Z966,(R Z4714 u120 120),Z966,Z966⟩,⟨Z1765,(R Z5197 u90 90),Z1765,Z1765⟩,⟨(R u117 Z2786 117),Z5856,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4022 u78 78) u112 112),(R Z7604 u64 64),(R u65 Z206 65)⟩,⟨Z1122,(R Z4815 u78 78),Z1122,Z1122⟩,⟨Z2000,(R (R Z5351 u90 90) u96 96),Z2000,Z2000⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6334 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R Z7845 u64 64),(R u65 Z424 65)⟩,⟨Z1300,Z4904,Z1300,Z1300⟩,⟨(R u111 Z2232 111),Z5558,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3259 u125 125),(R Z6733 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z716,(R Z4472 u102 102),Z716,Z716⟩,⟨Z1509,(R Z5041 u112 112),Z1509,Z1509⟩,⟨Z2609,(R Z5674 u102 102),Z2609,Z2609⟩,⟨Z3536,(R Z7038 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7440 u16 16),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z4744 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,(R (R Z5243 u96 96) u120 120),Z1817,Z1817⟩,⟨(R u117 Z2846 117),Z5962,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4076 u102 102),Z7661,(R Z275 u78 78)⟩,⟨Z1146,(R (R Z4835 u78 78) u96 96),Z1146,Z1146⟩,⟨Z2030,(R Z5387 u90 90),Z2030,Z2030⟩,⟨Z3088,Z6425,Z3088,Z3088⟩⟩,⟨⟨(R Z518 u27 27),(R Z4278 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1381 91),(R (R Z4939 u90 90) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z5585,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩,⟨⟨(R u111 Z741 111),Z4520,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5067,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2666,(R (R Z5702 u102 102) u120 120),Z2666,Z2666⟩,⟨Z3596,Z7131,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R Z7464 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4763 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),Z5283,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2927 57),Z6077,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z327,Z4116,Z7735,Z327⟩,⟨Z1179,(R (R Z4855 u78 78) u120 120),Z1179,Z1179⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5416 u90 90),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6502,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4376 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u27 27),(R (R Z4979 u96 96) u102 102),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z5607 u96 96),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3412,(R Z6902 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4606 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5116 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2717 u120 120),(R Z5747 u120 120),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3671,(R Z7200 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3983 u78 78),Z7510,(R u68 Z164 68)⟩,⟨Z1102,(R Z4782 u78 78),Z1102,Z1102⟩,⟨Z1931,Z5312,Z1931,Z1931⟩,⟨(R u121 Z2973 121),Z6210,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4176 u120 120),Z7797,(R u68 Z367 68)⟩,⟨Z1211,(R (R Z4888 u78 78) u112 112),Z1211,Z1211⟩,⟨Z2189,(R (R Z5528 u102 102) u120 120),Z2189,Z2189⟩,⟨(R Z3205 u125 125),Z6646,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4428 u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1485,(R Z5001 u102 102),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5642 u96 96),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3465,(R Z6970 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z911 u90 90),(R Z4672 u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5176 u112 112),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u117 Z2747 117),(R Z5838 u112 112),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7298 u16 16),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R (R Z7422 u16 16) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4722,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1779,(R Z5223 u102 102),Z1779,Z1779⟩,⟨(R u53 Z2808 53),Z5861,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4032 u78 78),(R Z7622 u64 64),(R u65 Z213 65)⟩,⟨Z1126,(R Z4821 u78 78),Z1126,Z1126⟩,⟨Z2004,(R (R Z5357 u90 90) u102 102),Z2004,Z2004⟩,⟨(R u121 Z3039 121),Z6354,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z440,Z4246,Z440,Z440⟩,⟨Z1310,(R Z4917 u120 120),Z1310,Z1310⟩,⟨Z2242,(R Z5569 u112 112),Z2242,Z2242⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6764 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4488 u102 102) u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1513,Z5045,Z1513,Z1513⟩,⟨Z2623,(R Z5679 u102 102),Z2623,Z2623⟩,⟨Z3543,(R Z7071 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,(R Z7447 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4748 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R Z5249 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2880 u64 64),Z5986,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,Z4088,(R Z7672 u64 64),Z281⟩,⟨Z1156,(R (R Z4840 u78 78) u102 102),Z1156,Z1156⟩,⟨Z2038,(R (R Z5398 u90 90) u112 112),Z2038,Z2038⟩,⟨Z3093,Z6454,Z3093,Z3093⟩⟩,⟨⟨Z541,(R Z4291 u90 90),Z541,Z541⟩,⟨(R u91 Z1388 91),(R (R Z4948 u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R (R Z5591 u96 96) u102 102) u112 112),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3357,Z6833,Z3357,Z3357⟩⟩,⟨⟨Z745,(R Z4537 u120 120),Z745,Z745⟩,⟨Z1555,(R (R Z5075 u90 90) u96 96),Z1555,Z1555⟩,⟨Z2670,(R Z5718 u112 112),Z2670,Z2670⟩,⟨Z3615,Z7159,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3881,(R Z7474 u16 16),(R u4 Z151 4)⟩,⟨Z1076,(R Z4767 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R (R Z5294 u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2934 121),(R Z6110 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z332,(R Z4126 u90 90),Z7754,Z332⟩,⟨Z1183,(R (R Z4869 u78 78) u112 112),Z1183,Z1183⟩,⟨(R u106 Z2175 106),(R Z5512 u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3179 u64 64),Z6538,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4396 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z4985 u96 96),Z1447,Z1447⟩,⟨(R u111 Z2446 111),(R Z5622 u96 96),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3418,(R Z6935 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),(R Z4652 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1596 91),(R Z5125 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2725 53),(R Z5796 u112 112),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,(R Z7256 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3988 u78 78) u90 90),Z7520,(R u68 Z168 68)⟩,⟨Z1107,(R (R (R Z4787 u78 78) u90 90) u102 102),Z1107,Z1107⟩,⟨Z1942,(R Z5331 u90 90),Z1942,Z1942⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6270,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4190 u90 90),(R Z7814 u64 64),(R u68 Z377 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4892 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,Z5533,Z2198,Z2198⟩,⟨(R Z3209 u125 125),Z6655,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z658,(R (R Z4443 u96 96) u112 112),Z658,Z658⟩,⟨(R Z1497 u125 125),Z5007,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2560,(R Z5646 u96 96),Z2560,Z2560⟩,⟨Z3493,(R Z6991 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z916 u90 90),Z4683,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u1 Z1668 1),Z5180,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2753,(R Z5842 u112 112),Z2753,Z2753⟩,⟨Z3760,(R Z7305 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7428 u16 16),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4733 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R Z5231 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2818 53),Z5866,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z225,(R Z4046 u78 78),Z7637,Z225⟩,⟨Z1130,(R Z4825 u78 78),Z1130,Z1130⟩,⟨(R u111 Z2011 111),(R (R Z5362 u90 90) u102 102),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z3072,Z6374,Z3072,Z3072⟩⟩,⟨⟨(R Z466 u42 42),(R Z4260 u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1369 91),(R Z4924 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2259,Z5576,Z2259,Z2259⟩,⟨Z3317,(R Z6784 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z733,(R (R Z4498 u102 102) u120 120),Z733,Z733⟩,⟨Z1517,(R Z5051 u120 120),Z1517,Z1517⟩,⟨Z2645,(R (R Z5691 u102 102) u112 112),Z2645,Z2645⟩,⟨Z3566,(R Z7077 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3863,(R Z7453 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4752 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),Z5259,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2884 u64 64),Z6010,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z301,(R Z4096 u112 112),(R Z7681 u64 64),Z301⟩,⟨Z1161,(R (R (R Z4845 u78 78) u102 102) u120 120),Z1161,Z1161⟩,⟨Z2050,(R (R Z5402 u90 90) u112 112),Z2050,Z2050⟩,⟨Z3097,Z6470,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z560 4),(R Z4302 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R Z4967 u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2363,(R (R Z5596 u96 96) u102 102),Z2363,Z2363⟩,⟨Z3376,(R Z6855 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u111 Z749 111),Z4546,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1562,(R Z5087 u90 90),Z1562,Z1562⟩,⟨Z2690,(R (R Z5734 u112 112) u120 120),Z2690,Z2690⟩,⟨Z3620,(R Z7190 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3885,(R (R Z7482 u16 16) u64 64),(R u4 Z155 4)⟩,⟨Z1087,(R (R Z4772 u78 78) u102 102),Z1087,Z1087⟩,⟨(R u53 Z1883 53),Z5302,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6138,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4162 u112 112),(R Z7765 u64 64),(R u4 Z340 4)⟩,⟨Z1197,(R Z4873 u78 78),Z1197,Z1197⟩,⟨(R u106 Z2180 106),(R (R Z5517 u96 96) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3183,Z6577,Z3183,Z3183⟩⟩,⟨⟨Z607,(R Z4408 u120 120),Z607,Z607⟩,⟨Z1471,(R Z4989 u96 96),Z1471,Z1471⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z5633 u96 96) u112 112),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3427,(R Z6940 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z4660 u112 112) u120 120),Z864,Z864⟩,⟨(R Z1603 u96 96),(R Z5137 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2736 53),(R Z5800 u112 112),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3686,Z7279,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3998 u78 78) u96 96),Z7540,(R u68 Z172 68)⟩,⟨Z1114,(R (R Z4793 u78 78) u90 90),Z1114,Z1114⟩,⟨Z1947,(R Z5339 u90 90),Z1947,Z1947⟩,⟨(R u57 Z3001 57),(R Z6302 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z387,(R Z4208 u102 102),(R Z7822 u64 64),Z387⟩,⟨(R u57 Z1242 57),(R Z4896 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u47 47),Z5539,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6670 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z662,(R (R Z4454 u96 96) u120 120),Z662,Z662⟩,⟨Z1501,Z5011,Z1501,Z1501⟩,⟨Z2582,(R Z5650 u96 96),Z2582,Z2582⟩,⟨Z3501,Z7010,Z3501,Z3501⟩⟩,⟨⟨(R Z938 u27 27),Z4692,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u53 Z2757 53),(R Z5846 u112 112),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,Z7364,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R Z7399 u16 16),(R u1 Z12 1)⟩,⟨Z956,(R Z4709 u120 120),Z956,Z956⟩,⟨Z1741,(R Z5194 u90 90),Z1741,Z1741⟩,⟨(R u53 Z2762 53),(R Z5851 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4008 u78 78),(R Z7577 u64 64),(R u1 Z186 1)⟩,⟨Z1119,(R (R Z4798 u78 78) u90 90),Z1119,Z1119⟩,⟨Z1984,(R (R Z5347 u90 90) u96 96),Z1984,Z1984⟩,⟨(R u121 Z3026 121),(R Z6322 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4226 u112 112),(R Z7836 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z4901 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),(R Z5555 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3245 111),(R Z6716 u16 16),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4466 u96 96),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1506,(R (R Z5038 u112 112) u120 120),Z1506,Z1506⟩,⟨Z2605,(R Z5660 u102 102),Z2605,Z2605⟩,⟨Z3530,(R Z7030 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R Z7435 u16 16),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z4739 u78 78) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R Z5236 u96 96),Z1814,Z1814⟩,⟨(R u117 Z2843 117),(R Z5871 u120 120),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R Z4070 u96 96),(R Z7651 u64 64),Z251⟩,⟨Z1137,(R (R Z4832 u78 78) u96 96),Z1137,Z1137⟩,⟨(R u111 Z2021 111),(R Z5372 u90 90),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3084,Z6394,Z3084,Z3084⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4268 u90 90) u102 102),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1375 91),Z4935,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2271 106),(R Z5581 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3337,(R (R Z6792 u16 16) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u111 Z738 111),(R Z4508 u102 102),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1535,Z5056,Z1535,Z1535⟩,⟨Z2662,(R (R Z5698 u102 102) u120 120),Z2662,Z2662⟩,⟨Z3593,Z7112,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R Z7459 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4759 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z5266,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2918 57),(R Z6042 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z317,Z4110,Z7706,Z317⟩,⟨Z1176,(R (R Z4852 u78 78) u112 112),Z1176,Z1176⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5412 u90 90) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3102,(R Z6489 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z580 68),(R Z4310 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1410,Z4976,Z1410,Z1410⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z5604 u96 96) u120 120),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3385,(R Z6883 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4598,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1573,Z5112,Z1573,Z1573⟩,⟨(R Z2714 u120 120),Z5742,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3647,(R Z7196 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3980 u78 78),Z7501,(R u68 Z161 68)⟩,⟨Z1098,(R Z4779 u78 78),Z1098,Z1098⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5308 u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2951 57),Z6182,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4168,(R Z7790 u64 64),(R u68 Z361 68)⟩,⟨Z1205,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1205,Z1205⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5523 u102 102),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3200,Z6610,Z3200,Z3200⟩⟩,⟨⟨Z639,(R (R Z4422 u96 96) u102 102),Z639,Z639⟩,⟨Z1476,(R (R Z4998 u102 102) u120 120),Z1476,Z1476⟩,⟨Z2507,(R Z5638 u96 96),Z2507,Z2507⟩,⟨Z3452,Z6953,Z3452,Z3452⟩⟩,⟨⟨Z888,(R Z4669 u112 112),Z888,Z888⟩,⟨(R Z1628 u64 64),(R Z5172 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u117 Z2742 117),(R Z5812 u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3721,(R Z7295 u16 16),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R Z7405 u16 16),(R u1 Z18 1)⟩,⟨Z970,(R Z4716 u120 120),Z970,Z970⟩,⟨Z1770,(R (R Z5201 u90 90) u112 112),Z1770,Z1770⟩,⟨(R u117 Z2788 117),(R Z5857 u120 120),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4023 u78 78) u112 112),Z7606,(R u65 Z207 65)⟩,⟨Z1123,(R Z4817 u78 78),Z1123,Z1123⟩,⟨(R Z2001 u47 47),(R (R Z5352 u90 90) u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6342 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R Z7851 u64 64),(R u65 Z427 65)⟩,⟨Z1302,(R Z4908 u96 96),Z1302,Z1302⟩,⟨(R u111 Z2233 111),(R Z5566 u112 112),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3291,Z6740,Z3291,Z3291⟩⟩,⟨⟨Z717,(R Z4478 u102 102),Z717,Z717⟩,⟨Z1510,Z5042,Z1510,Z1510⟩,⟨Z2610,(R (R Z5676 u102 102) u120 120),Z2610,Z2610⟩,⟨Z3539,(R Z7053 u16 16),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,(R (R Z7443 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4745 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R Z5245 u96 96),Z1818,Z1818⟩,⟨(R u117 Z2847 117),(R Z5970 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4078,Z7663,(R (R Z276 u78 78) u102 102)⟩,⟨Z1151,(R (R Z4836 u78 78) u96 96),Z1151,Z1151⟩,⟨Z2032,(R Z5388 u90 90),Z2032,Z2032⟩,⟨Z3090,Z6442,Z3090,Z3090⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4286 u90 90) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1385 91),(R (R Z4940 u90 90) u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2293 u112 112),Z5586,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨Z742,(R Z4526 u112 112),Z742,Z742⟩,⟨(R (R Z1551 u78 78) u90 90),Z5071,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2667,(R (R Z5703 u102 102) u120 120),Z2667,Z2667⟩,⟨Z3603,(R Z7136 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R Z7468 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4764 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z5284,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2929 57),Z6078,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,Z4118,(R Z7740 u64 64),Z328⟩,⟨Z1180,(R Z4856 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2099 57),(R Z5417 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6509,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4380,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),(R Z4980 u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R (R Z5618 u96 96) u112 112),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3413,(R Z6916 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4614,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1593,(R Z5118 u96 96),Z1593,Z1593⟩,⟨(R Z2718 u120 120),(R Z5748 u120 120),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3672,(R (R Z7201 u16 16) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3984 u78 78),(R Z7511 u64 64),(R u68 Z165 68)⟩,⟨Z1103,(R Z4783 u78 78),Z1103,Z1103⟩,⟨Z1935,(R (R Z5327 u90 90) u96 96),Z1935,Z1935⟩,⟨(R u121 Z2974 121),Z6226,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4178,(R Z7802 u64 64),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z4889 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,(R Z5529 u102 102),Z2191,Z2191⟩,⟨(R Z3206 u125 125),(R Z6650 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4434 u96 96),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1487,Z5003,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5643 u96 96) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z6976,Z3488,Z3488⟩⟩,⟨⟨Z913,Z4674,Z913,Z913⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5177 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u117 Z2748 117),(R (R Z5839 u112 112) u120 120),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R Z7300 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R Z7423 u16 16),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4724,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨(R u53 Z2809 53),(R Z5863 u120 120),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4036 u78 78) u120 120),(R Z7626 u64 64),(R u65 Z214 65)⟩,⟨Z1127,(R (R Z4822 u78 78) u120 120),Z1127,Z1127⟩,⟨(R u111 Z2008 111),(R (R Z5358 u90 90) u102 102),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6358,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z461,Z4250,Z461,Z461⟩,⟨Z1311,Z4920,Z1311,Z1311⟩,⟨Z2247,(R Z5570 u112 112),Z2247,Z2247⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6781 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4490 u102 102),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1514,(R Z5047 u120 120),Z1514,Z1514⟩,⟨Z2634,(R (R Z5687 u102 102) u112 112),Z2634,Z2634⟩,⟨Z3546,(R Z7072 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,(R Z7448 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4749 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R (R Z5251 u102 102) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2881 u64 64),Z5998,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z289,(R Z4093 u112 112),Z7674,Z289⟩,⟨Z1157,(R (R (R Z4842 u78 78) u102 102) u112 112),Z1157,Z1157⟩,⟨Z2039,(R (R (R Z5399 u90 90) u112 112) u120 120),Z2039,Z2039⟩,⟨Z3094,Z6462,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z548 4),(R Z4294 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),(R Z4950 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z5592 u96 96) u102 102),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3372,(R Z6847 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u111 Z746 111),(R Z4538 u120 120),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1556,(R Z5077 u90 90),Z1556,Z1556⟩,⟨Z2671,(R Z5721 u120 120),Z2671,Z2671⟩,⟨Z3616,(R Z7162 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R Z7475 u16 16),(R u4 Z152 4)⟩,⟨Z1079,(R (R Z4768 u78 78) u90 90),Z1079,Z1079⟩,⟨(R u68 Z1864 68),(R Z5295 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2936 121),Z6114,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z333,(R Z4142 u102 102),Z7755,Z333⟩,⟨Z1184,(R Z4870 u78 78),Z1184,Z1184⟩,⟨(R u106 Z2176 106),(R (R Z5514 u96 96) u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3180 u64 64),Z6562,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨Z1450,(R Z4986 u96 96),Z1450,Z1450⟩,⟨(R u111 Z2447 111),(R Z5623 u96 96),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3422,(R Z6936 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4654 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),(R Z5126 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2729 53),(R Z5797 u112 112),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3682,(R Z7264 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3994 u78 78),Z7525,(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4788 u78 78) u90 90),Z1108,Z1108⟩,⟨Z1943,(R (R Z5333 u90 90) u112 112),Z1943,Z1943⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6290 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4200,(R Z7817 u64 64),(R u68 Z378 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4893 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2204,(R Z5535 u112 112),Z2204,Z2204⟩,⟨Z3211,Z6658,Z3211,Z3211⟩⟩,⟨⟨Z659,(R (R Z4444 u96 96) u112 112),Z659,Z659⟩,⟨(R Z1498 u125 125),(R Z5008 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2575,(R (R Z5647 u96 96) u120 120),Z2575,Z2575⟩,⟨Z3495,(R Z7000 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4684,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5181,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2754 53),(R (R Z5843 u112 112) u120 120),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3761,(R (R Z7306 u16 16) u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7429 u16 16),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4734 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,Z5232,Z1803,Z1803⟩,⟨(R u53 Z2819 53),Z5867,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,(R Z4048 u78 78),Z7639,Z228⟩,⟨Z1131,(R (R (R Z4826 u78 78) u96 96) u102 102),Z1131,Z1131⟩,⟨(R u111 Z2012 111),(R Z5364 u90 90),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z3073 u64 64),Z6377,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4262 u90 90) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1370 91),(R Z4925 u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2264 u42 42),(R Z5577 u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3319,(R Z6785 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z734,(R (R Z4500 u102 102) u120 120),Z734,Z734⟩,⟨Z1518,(R Z5052 u120 120),Z1518,Z1518⟩,⟨Z2649,(R (R Z5692 u102 102) u112 112),Z2649,Z2649⟩,⟨Z3568,(R Z7078 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7454 u16 16),Z88⟩,⟨(R u53 Z1038 53),(R Z4754 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z5261 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2885 u64 64),Z6014,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z302,Z4098,Z7688,Z302⟩,⟨Z1163,(R (R Z4846 u78 78) u102 102),Z1163,Z1163⟩,⟨Z2052,(R (R Z5404 u90 90) u120 120),Z2052,Z2052⟩,⟨Z3098,Z6471,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),(R Z4303 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),Z4968,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2364,(R (R Z5597 u96 96) u102 102),Z2364,Z2364⟩,⟨Z3378,(R Z6862 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u111 Z750 111),Z4548,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1563,(R Z5102 u96 96),Z1563,Z1563⟩,⟨Z2694,(R Z5735 u112 112),Z2694,Z2694⟩,⟨Z3633,(R Z7191 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R Z7484 u16 16),(R u4 Z156 4)⟩,⟨Z1088,(R Z4773 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1887 53),(R Z5303 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2946,Z6145,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4164 u112 112),(R Z7768 u64 64),(R u4 Z341 4)⟩,⟨Z1198,(R Z4874 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2181 106),(R Z5518 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3196,(R Z6597 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z621 u45 45),Z4412,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1472,(R Z4990 u96 96),Z1472,Z1472⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z5634 u96 96) u112 112) u120 120),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3430,(R Z6941 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z873,(R Z4662 u112 112),Z873,Z873⟩,⟨Z1607,(R Z5141 u112 112),Z1607,Z1607⟩,⟨(R u117 Z2737 117),(R Z5801 u112 112),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3688,(R Z7282 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4000 u78 78) u96 96),(R Z7551 u64 64),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z4794 u78 78) u90 90),Z1115,Z1115⟩,⟨Z1948,(R (R (R Z5340 u90 90) u96 96) u102 102),Z1948,Z1948⟩,⟨(R u57 Z3002 57),(R Z6306 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4210,(R Z7826 u64 64),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4897 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2214 u47 47),Z5540,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6671 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z669,(R (R Z4456 u96 96) u120 120),Z669,Z669⟩,⟨Z1502,(R Z5022 u112 112),Z1502,Z1502⟩,⟨Z2585,(R Z5651 u96 96),Z2585,Z2585⟩,⟨Z3503,(R Z7015 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z940,(R Z4694 u120 120),Z940,Z940⟩,⟨Z1715,(R Z5187 u120 120),Z1715,Z1715⟩,⟨(R u53 Z2758 53),(R (R Z5847 u112 112) u120 120),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R Z7369 u64 64),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R Z7400 u16 16),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R Z4711 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1746 106),(R (R Z5195 u90 90) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2763 53),(R Z5852 u112 112),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4016 u78 78),Z7586,(R u1 Z192 1)⟩,⟨Z1120,(R (R Z4813 u78 78) u96 96),Z1120,Z1120⟩,⟨Z1990,(R (R (R Z5348 u90 90) u96 96) u120 120),Z1990,Z1990⟩,⟨(R u121 Z3027 121),(R Z6326 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4228 u112 112),(R Z7839 u64 64),(R u65 Z418 65)⟩,⟨Z1289,(R Z4902 u78 78),Z1289,Z1289⟩,⟨Z2223,Z5556,Z2223,Z2223⟩,⟨(R u111 Z3247 111),Z6725,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4467 u96 96),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1507,(R Z5039 u112 112),Z1507,Z1507⟩,⟨Z2607,(R Z5662 u102 102),Z2607,Z2607⟩,⟨Z3531,(R Z7033 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R Z7438 u16 16),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4740 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R Z5238 u96 96),Z1815,Z1815⟩,⟨(R u117 Z2844 117),Z5954,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z254,(R Z4072 u96 96),Z7654,Z254⟩,⟨Z1141,(R (R Z4833 u78 78) u96 96),Z1141,Z1141⟩,⟨(R u111 Z2023 111),(R (R Z5383 u90 90) u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3085,(R Z6398 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z515,(R Z4270 u90 90),Z515,Z515⟩,⟨(R u91 Z1377 91),Z4936,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2272 106),(R Z5582 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3339,Z6800,Z3339,Z3339⟩⟩,⟨⟨Z739,(R Z4510 u102 102),Z739,Z739⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5062,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2663,(R Z5699 u102 102),Z2663,Z2663⟩,⟨Z3594,(R Z7117 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R (R Z7460 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4761 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z5278 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2920 57),Z6054,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z321,Z4112,Z7721,Z321⟩,⟨Z1177,(R Z4853 u78 78),Z1177,Z1177⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5413 u90 90) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3103,(R Z6490 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u68 Z581 68),(R Z4372 u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u27 27),Z4977,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u111 (R u109 Z2440 109) 111),(R Z5605 u96 96),(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3386,(R Z6886 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4602,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1590 91),Z5113,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2715 u120 120),(R Z5743 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3649,(R Z7197 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3981 u78 78),Z7506,(R u68 Z162 68)⟩,⟨Z1100,(R (R Z4780 u78 78) u120 120),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5309 u120 120),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2953 57),Z6202,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4174 u120 120),(R Z7793 u64 64),(R u68 Z365 68)⟩,⟨Z1208,(R (R Z4886 u78 78) u112 112),Z1208,Z1208⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5525 u102 102) u112 112),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3203,Z6622,Z3203,Z3203⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4424 u96 96) u102 102),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1479,(R Z4999 u102 102),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5639 u96 96) u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3460,(R Z6958 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z897,(R Z4670 u112 112),Z897,Z897⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5174 u112 112) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u117 Z2744 117),(R Z5813 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3725,(R Z7296 u16 16),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R Z7414 u16 16),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4718 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1773,(R Z5203 u90 90),Z1773,Z1773⟩,⟨Z2806,(R Z5859 u120 120),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u78 78) u112 112),(R Z7617 u64 64),(R u65 Z208 65)⟩,⟨Z1124,(R (R Z4819 u78 78) u112 112),Z1124,Z1124⟩,⟨(R Z2002 u47 47),(R (R Z5354 u90 90) u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z6346 u16 16) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4238 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z4914 u112 112),Z1305,Z1305⟩,⟨Z2235,(R Z5567 u112 112),Z2235,Z2235⟩,⟨(R (R Z3311 u112 112) u120 120),Z6742,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z719,(R Z4480 u102 102),Z719,Z719⟩,⟨Z1511,(R Z5043 u120 120),Z1511,Z1511⟩,⟨Z2611,(R Z5677 u102 102),Z2611,Z2611⟩,⟨Z3540,(R Z7068 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R Z7444 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4746 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z5246 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2848 117),Z5974,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4080,(R Z7666 u64 64),(R (R Z279 u78 78) u102 102)⟩,⟨Z1153,(R (R Z4837 u78 78) u96 96),Z1153,Z1153⟩,⟨Z2033,(R Z5389 u90 90),Z2033,Z2033⟩,⟨Z3091,(R Z6446 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4288 u90 90) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),(R Z4941 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z5587 u96 96) u102 102),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3353,Z6825,Z3353,Z3353⟩⟩,⟨⟨Z743,(R Z4528 u112 112),Z743,Z743⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5072,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2668,(R (R Z5704 u102 102) u120 120),Z2668,Z2668⟩,⟨Z3613,(R Z7144 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,(R Z7470 u16 16),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R Z4765 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5292 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2930 121),Z6094,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z329,Z4120,(R Z7747 u64 64),Z329⟩,⟨Z1181,(R Z4857 u78 78),Z1181,Z1181⟩,⟨(R u106 Z2173 106),(R (R Z5509 u96 96) u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),(R Z4982 u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 Z2444 111),(R Z5620 u96 96),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3415,(R Z6917 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨Z1594,(R (R Z5120 u96 96) u112 112),Z1594,Z1594⟩,⟨(R u53 Z2721 53),(R Z5749 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7237 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3986 u78 78) u90 90),Z7516,(R u68 Z166 68)⟩,⟨Z1104,(R (R Z4785 u78 78) u90 90),Z1104,Z1104⟩,⟨Z1937,(R (R Z5328 u90 90) u102 102),Z1937,Z1937⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6234 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4180,Z7806,(R u68 Z372 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4890 u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2193,(R Z5530 u102 102),Z2193,Z2193⟩,⟨(R Z3207 u125 125),Z6653,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4441 u96 96) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1495 u125 125),(R Z5005 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5644 u96 96),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z6981 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z914 u90 90),(R Z4678 u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u117 Z2751 117),(R Z5840 u112 112),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3758,(R Z7301 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R Z7424 u16 16),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4726,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z5226,Z1787,Z1787⟩,⟨(R u53 Z2810 53),(R Z5864 u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4040 u78 78),(R Z7629 u64 64),(R u65 Z218 65)⟩,⟨Z1128,(R Z4823 u78 78),Z1128,Z1128⟩,⟨Z2009,(R (R (R Z5359 u90 90) u102 102) u120 120),Z2009,Z2009⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6362,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4252,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1313,(R Z4921 u90 90),Z1313,Z1313⟩,⟨Z2248,(R Z5571 u112 112),Z2248,Z2248⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6782 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4494 u102 102),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1515,Z5048,Z1515,Z1515⟩,⟨Z2635,(R (R (R Z5689 u102 102) u112 112) u120 120),Z2635,Z2635⟩,⟨Z3550,(R Z7073 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R Z7449 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z4750 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5256 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2882,Z6002,Z2882,Z2882⟩⟩,⟨⟨Z291,(R Z4094 u112 112),Z7676,Z291⟩,⟨Z1158,(R (R Z4843 u78 78) u102 102),Z1158,Z1158⟩,⟨Z2044,(R (R Z5400 u90 90) u112 112),Z2044,Z2044⟩,⟨Z3095,Z6466,Z3095,Z3095⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4298 u90 90) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),(R Z4951 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R (R Z5593 u96 96) u102 102),Z2348,Z2348⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨(R u111 Z747 111),(R Z4539 u120 120),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1557,(R Z5082 u90 90),Z1557,Z1557⟩,⟨Z2672,Z5724,Z2672,Z2672⟩,⟨Z3617,(R Z7172 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R Z7477 u16 16),(R u4 Z153 4)⟩,⟨Z1082,(R Z4770 u78 78),Z1082,Z1082⟩,⟨Z1871,(R Z5296 u112 112),Z1871,Z1871⟩,⟨(R u121 Z2938 121),Z6126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,Z4148,(R Z7758 u64 64),Z334⟩,⟨Z1186,(R Z4871 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2177 106),(R Z5515 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3181 u64 64),(R Z6566 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z602,Z4400,Z602,Z602⟩,⟨Z1469,(R (R Z4987 u96 96) u120 120),Z1469,Z1469⟩,⟨(R (R u111 Z2452 111) u112 112),(R Z5624 u96 96),(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨Z3424,(R Z6937 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4656 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1598 91),(R Z5129 u102 102),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2732 53),(R (R Z5798 u112 112) u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,(R Z7277 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3996 u78 78),(R Z7530 u64 64),(R u68 Z170 68)⟩,⟨Z1110,(R (R Z4790 u78 78) u90 90),Z1110,Z1110⟩,⟨Z1945,(R (R Z5336 u90 90) u120 120),Z1945,Z1945⟩,⟨Z2999,(R Z6294 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z379 68),(R Z4202 u96 96),Z7818,(R u68 Z379 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4894 u78 78) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R (R Z3232 u47 47) u64 64),Z6666,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z660,(R Z4446 u96 96),Z660,Z660⟩,⟨(R Z1499 u125 125),Z5009,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R (R Z5648 u96 96) u120 120),Z2576,Z2576⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩,⟨⟨Z924,Z4686,Z924,Z924⟩,⟨(R u65 Z1698 65),Z5182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2755 53),(R Z5844 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,(R Z7342 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7430 u16 16),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4735 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z5233,Z1805,Z1805⟩,⟨(R u53 Z2820 53),Z5868,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z248,Z4056,Z7641,Z248⟩,⟨Z1132,(R (R Z4827 u78 78) u96 96),Z1132,Z1132⟩,⟨(R u111 Z2014 111),(R (R Z5366 u90 90) u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z3074 u64 64),Z6379,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4265 u90 90) u102 102),Z493,Z493⟩,⟨(R u91 Z1372 91),Z4926,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2266 u42 42),Z5578,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3321,(R Z6787 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u111 Z735 111),(R Z4502 u102 102),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1519,(R Z5053 u120 120),Z1519,Z1519⟩,⟨Z2659,(R Z5693 u102 102),Z2659,Z2659⟩,⟨Z3585,(R Z7080 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R Z7455 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4755 u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),Z5262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2914 57),Z6022,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z303,Z4104,Z7691,Z303⟩,⟨Z1164,(R (R Z4847 u78 78) u102 102),Z1164,Z1164⟩,⟨Z2056,(R Z5407 u90 90),Z2056,Z2056⟩,⟨Z3099,Z6474,Z3099,Z3099⟩⟩,⟨⟨(R u4 Z566 4),(R Z4304 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R Z4972 u112 112),Z1394,Z1394⟩,⟨Z2368,(R Z5599 u96 96),Z2368,Z2368⟩,⟨Z3380,Z6870,Z3380,Z3380⟩⟩,⟨⟨(R u111 Z751 111),Z4552,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1567,Z5106,Z1567,Z1567⟩,⟨Z2695,(R Z5736 u112 112),Z2695,Z2695⟩,⟨Z3641,(R Z7192 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3970,(R (R Z7485 u16 16) u64 64),(R u4 Z157 4)⟩,⟨Z1090,(R Z4775 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z5305,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2947 57),Z6162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4165,(R Z7781 u64 64),(R u4 Z346 4)⟩,⟨Z1200,(R Z4875 u78 78),Z1200,Z1200⟩,⟨(R u106 Z2182 106),(R Z5519 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3197,(R Z6598 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z625 u45 45),Z4414,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1473,(R Z4991 u102 102),Z1473,Z1473⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R Z5635 u96 96) u112 112),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3443,(R Z6942 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z882,(R Z4664 u112 112),Z882,Z882⟩,⟨Z1608,Z5142,Z1608,Z1608⟩,⟨(R u117 Z2738 117),Z5806,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3691,(R Z7286 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4004 u78 78) u102 102),(R Z7556 u64 64),(R u68 Z174 68)⟩,⟨Z1116,(R (R (R Z4795 u78 78) u90 90) u120 120),Z1116,Z1116⟩,⟨Z1950,(R (R Z5341 u90 90) u96 96),Z1950,Z1950⟩,⟨(R u57 Z3010 57),(R Z6310 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4212,(R Z7829 u64 64),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4898 u78 78) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2215 u47 47),Z5541,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3237 u47 47),(R Z6686 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z670,(R Z4462 u96 96),Z670,Z670⟩,⟨Z1503,(R Z5025 u120 120),Z1503,Z1503⟩,⟨Z2598,(R Z5652 u96 96),Z2598,Z2598⟩,⟨Z3505,(R Z7021 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z941 u27 27),Z4700,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1724,(R Z5188 u120 120),Z1724,Z1724⟩,⟨(R u53 Z2759 53),(R (R Z5848 u112 112) u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3778,Z7384,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R Z7401 u16 16),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R Z4712 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1761 u102 102),(R (R Z5196 u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2784 117),Z5855,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4021 u78 78) u112 112),(R Z7596 u64 64),(R u65 Z202 65)⟩,⟨Z1121,(R (R Z4814 u78 78) u102 102),Z1121,Z1121⟩,⟨(R Z1998 u47 47),(R (R Z5350 u90 90) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z3028 121),(R Z6330 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R Z7842 u64 64),(R u65 Z421 65)⟩,⟨Z1299,(R Z4903 u78 78),Z1299,Z1299⟩,⟨Z2224,Z5557,Z2224,Z2224⟩,⟨(R u111 Z3257 111),(R Z6730 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z705,(R Z4470 u102 102),Z705,Z705⟩,⟨Z1508,(R Z5040 u112 112),Z1508,Z1508⟩,⟨Z2608,(R (R Z5673 u102 102) u112 112),Z2608,Z2608⟩,⟨Z3534,(R Z7036 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7439 u16 16),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4742 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R (R Z5240 u96 96) u112 112),Z1816,Z1816⟩,⟨(R u117 Z2845 117),Z5958,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z257,(R Z4074 u102 102),(R Z7659 u64 64),Z257⟩,⟨Z1143,(R (R (R Z4834 u78 78) u96 96) u120 120),Z1143,Z1143⟩,⟨Z2026,(R (R Z5386 u90 90) u120 120),Z2026,Z2026⟩,⟨Z3086,Z6418,Z3086,Z3086⟩⟩,⟨⟨(R Z517 u27 27),(R Z4272 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1379 91),(R Z4938 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),(R Z5583 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3341,Z6812,Z3341,Z3341⟩⟩,⟨⟨(R u111 Z740 111),(R Z4512 u102 102),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5066 u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2665,(R Z5701 u102 102),Z2665,Z2665⟩,⟨Z3595,Z7122,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R Z7462 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4762 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z5281 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2922 57),Z6070,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z323,Z4114,(R Z7722 u64 64),Z323⟩,⟨Z1178,(R Z4854 u78 78),Z1178,Z1178⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5414 u90 90) u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3104,Z6494,Z3104,Z3104⟩⟩,⟨⟨(R u68 Z583 68),(R Z4374 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1418 u27 27),Z4978,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5606 u96 96),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3390,(R Z6900 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4604,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1591 91),Z5114,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2716,Z5746,Z2716,Z2716⟩,⟨Z3651,(R Z7198 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3982 u78 78),Z7508,(R u68 Z163 68)⟩,⟨Z1101,(R Z4781 u78 78),Z1101,Z1101⟩,⟨Z1928,Z5311,Z1928,Z1928⟩,⟨(R u57 Z2955 57),Z6206,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4175 u120 120),(R Z7796 u64 64),(R u68 Z366 68)⟩,⟨Z1209,(R (R Z4887 u78 78) u112 112),Z1209,Z1209⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5527 u102 102),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3204,(R Z6626 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u109 Z641 109),(R Z4426 u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1481,(R Z5000 u102 102),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5640 u96 96),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z6965,Z3462,Z3462⟩⟩,⟨⟨Z903,(R Z4671 u112 112),Z903,Z903⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5175 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u117 Z2745 117),Z5816,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R Z7297 u16 16),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R Z7418 u16 16),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4720 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1777,(R Z5222 u96 96),Z1777,Z1777⟩,⟨(R u53 Z2807 53),Z5860,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4028 u78 78),Z7619,(R u65 Z212 65)⟩,⟨Z1125,(R Z4820 u78 78),Z1125,Z1125⟩,⟨(R Z2003 u47 47),(R (R (R Z5356 u90 90) u102 102) u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6350,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4240 u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1308,Z4915,Z1308,Z1308⟩,⟨(R Z2239 u105 105),(R (R Z5568 u112 112) u120 120),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6749 u16 16),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z722,(R (R Z4486 u102 102) u112 112),Z722,Z722⟩,⟨Z1512,Z5044,Z1512,Z1512⟩,⟨Z2613,(R Z5678 u102 102),Z2613,Z2613⟩,⟨Z3542,(R Z7070 u16 16),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,(R Z7445 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4747 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R Z5247 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,Z5982,Z2878,Z2878⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4086,Z7667,(R (R Z280 u78 78) u102 102)⟩,⟨Z1155,(R (R Z4838 u78 78) u102 102),Z1155,Z1155⟩,⟨Z2035,(R (R Z5397 u90 90) u112 112),Z2035,Z2035⟩,⟨Z3092,Z6450,Z3092,Z3092⟩⟩,⟨⟨(R u91 Z538 91),(R Z4290 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1387 91),(R (R Z4945 u90 90) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z5589 u96 96) u102 102),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3355,(R Z6828 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u111 Z744 111),Z4536,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1553,(R Z5074 u90 90),Z1553,Z1553⟩,⟨Z2669,(R Z5707 u102 102),Z2669,Z2669⟩,⟨Z3614,Z7146,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R (R Z7473 u16 16) u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R Z4766 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5293 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2932 121),(R Z6098 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,Z4122,(R Z7753 u64 64),Z330⟩,⟨Z1182,(R Z4858 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2174 106),(R Z5510 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3158,Z6534,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),(R Z4394 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z4984 u96 96) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 Z2445 111),(R (R Z5621 u96 96) u120 120),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3417,(R Z6934 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z4650 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R Z5121 u96 96),Z1595,Z1595⟩,⟨(R u53 Z2724 53),Z5752,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,Z7242,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3987 u78 78) u90 90),Z7518,(R u68 Z167 68)⟩,⟨Z1105,(R (R (R Z4786 u78 78) u90 90) u96 96),Z1105,Z1105⟩,⟨Z1939,(R Z5329 u90 90),Z1939,Z1939⟩,⟨(R u121 Z2977 121),Z6262,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4182,(R Z7807 u64 64),(R u68 Z373 68)⟩,⟨(R Z1231 u120 120),(R Z4891 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2197,(R Z5531 u102 102),Z2197,Z2197⟩,⟨(R Z3208 u125 125),Z6654,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z657,(R (R Z4442 u96 96) u112 112),Z657,Z657⟩,⟨(R Z1496 u125 125),Z5006,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5645 u96 96),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z6986,Z3491,Z3491⟩⟩,⟨⟨(R Z915 u90 90),Z4682,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5179 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z5841 u112 112),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3759,(R Z7303 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7425 u16 16),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5228 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2817 53),(R Z5865 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4044 u78 78),(R Z7632 u64 64),(R u65 Z219 65)⟩,⟨Z1129,(R Z4824 u78 78),Z1129,Z1129⟩,⟨Z2010,(R (R Z5361 u90 90) u102 102),Z2010,Z2010⟩,⟨Z3052,Z6370,Z3052,Z3052⟩⟩,⟨⟨(R Z464 u42 42),(R Z4258 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1368 91),Z4923,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2249,Z5574,Z2249,Z2249⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6783 u16 16),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z732,(R Z4496 u102 102),Z732,Z732⟩,⟨Z1516,Z5049,Z1516,Z1516⟩,⟨Z2639,(R (R Z5690 u102 102) u112 112),Z2639,Z2639⟩,⟨Z3563,(R Z7076 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3862,(R (R Z7452 u16 16) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4751 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z5257 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2883 u64 64),Z6006,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z295,(R Z4095 u112 112),(R Z7677 u64 64),Z295⟩,⟨Z1160,(R (R Z4844 u78 78) u102 102),Z1160,Z1160⟩,⟨Z2047,(R (R Z5401 u90 90) u112 112),Z2047,Z2047⟩,⟨Z3096,Z6469,Z3096,Z3096⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4300 u90 90) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),(R Z4966 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,(R (R (R Z5594 u96 96) u102 102) u120 120),Z2362,Z2362⟩,⟨Z3375,Z6852,Z3375,Z3375⟩⟩,⟨⟨Z748,(R Z4540 u120 120),Z748,Z748⟩,⟨Z1561,(R Z5086 u90 90),Z1561,Z1561⟩,⟨Z2677,(R Z5732 u112 112),Z2677,Z2677⟩,⟨Z3619,(R Z7173 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R (R Z7478 u16 16) u64 64),(R u4 Z154 4)⟩,⟨Z1084,(R (R Z4771 u78 78) u96 96),Z1084,Z1084⟩,⟨(R u53 Z1874 53),(R Z5297 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2943 121),Z6130,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4154,(R Z7762 u64 64),(R u4 Z335 4)⟩,⟨Z1191,(R (R Z4872 u78 78) u120 120),Z1191,Z1191⟩,⟨(R u106 Z2178 106),(R Z5516 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3182 u64 64),Z6570,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z605,(R Z4406 u120 120),Z605,Z605⟩,⟨Z1470,(R Z4988 u96 96),Z1470,Z1470⟩,⟨Z2465,(R (R Z5632 u96 96) u112 112),Z2465,Z2465⟩,⟨Z3425,(R Z6939 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4658 u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1599,(R Z5132 u102 102),Z1599,Z1599⟩,⟨(R u53 Z2735 53),(R Z5799 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,Z7278,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3997 u78 78) u96 96),Z7533,(R u68 Z171 68)⟩,⟨Z1113,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1113,Z1113⟩,⟨Z1946,(R Z5338 u90 90),Z1946,Z1946⟩,⟨(R u57 Z3000 57),(R Z6298 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z384,(R Z4206 u102 102),Z7819,Z384⟩,⟨Z1235,(R Z4895 u78 78),Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R Z5538 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3233 u64 64),(R Z6669 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z661,(R Z4452 u96 96),Z661,Z661⟩,⟨Z1500,Z5010,Z1500,Z1500⟩,⟨Z2581,(R (R Z5649 u96 96) u120 120),Z2581,Z2581⟩,⟨Z3500,(R Z7008 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨(R Z1706 u105 105),(R Z5183 u120 120),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2756 53),(R Z5845 u112 112),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,(R Z7361 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7433 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4737 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,Z5234,Z1808,Z1808⟩,⟨(R u53 Z2821 53),(R Z5869 u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z249,(R Z4058 u90 90),(R Z7642 u64 64),Z249⟩,⟨Z1134,(R (R Z4829 u78 78) u96 96),Z1134,Z1134⟩,⟨(R u111 Z2018 111),(R (R Z5369 u90 90) u120 120),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z3075 u64 64),Z6382,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4266 u90 90) u102 102),Z500,Z500⟩,⟨(R u91 Z1373 91),(R Z4930 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u42 42),Z5579,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3327,(R Z6789 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z736,(R Z4504 u102 102),Z736,Z736⟩,⟨Z1520,Z5054,Z1520,Z1520⟩,⟨Z2660,(R Z5695 u102 102),Z2660,Z2660⟩,⟨Z3589,(R (R Z7081 u16 16) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R Z7456 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4756 u78 78) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),Z5263,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2916 57),(R Z6026 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z304,(R Z4106 u120 120),(R Z7696 u64 64),Z304⟩,⟨Z1172,(R (R Z4848 u78 78) u102 102),Z1172,Z1172⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z5408 u90 90) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3100,Z6478,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1406,Z4973,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2380 106) 109),(R (R Z5601 u96 96) u112 112),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3382,(R Z6873 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z752,(R Z4594 u112 112),Z752,Z752⟩,⟨Z1568,(R Z5108 u112 112),Z1568,Z1568⟩,⟨Z2706,(R Z5737 u112 112),Z2706,Z2706⟩,⟨Z3642,(R Z7193 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3974 u78 78),(R (R Z7488 u16 16) u64 64),(R u4 Z158 4)⟩,⟨Z1093,(R (R Z4777 u78 78) u112 112),Z1093,Z1093⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5306,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z2948 57),(R Z6166 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,Z7785,(R u4 Z347 4)⟩,⟨Z1202,(R (R Z4883 u78 78) u112 112),Z1202,Z1202⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5520 u96 96),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3198,Z6602,Z3198,Z3198⟩⟩,⟨⟨Z637,Z4416,Z637,Z637⟩,⟨Z1474,(R Z4993 u102 102),Z1474,Z1474⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z5636 u96 96) u112 112),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3445,(R Z6944 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z885,(R Z4666 u112 112),Z885,Z885⟩,⟨Z1611,Z5147,Z1611,Z1611⟩,⟨(R u117 Z2740 117),(R Z5807 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3696,(R Z7289 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4005 u78 78),Z7567,(R u1 Z176 1)⟩,⟨Z1117,(R (R Z4796 u78 78) u90 90),Z1117,Z1117⟩,⟨Z1977,(R (R Z5343 u90 90) u96 96),Z1977,Z1977⟩,⟨(R u57 Z3011 57),(R Z6314 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4218,(R Z7832 u64 64),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4899 u78 78) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2220 111),(R Z5552 u112 112),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u111 Z3243 111),Z6694,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z671,(R Z4464 u96 96),Z671,Z671⟩,⟨Z1504,Z5027,Z1504,Z1504⟩,⟨Z2599,(R Z5654 u102 102),Z2599,Z2599⟩,⟨Z3527,Z7023,Z3527,Z3527⟩⟩,⟨⟨(R Z942 u27 27),Z4702,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1734 u42 42),(R Z5189 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2760 53),(R (R Z5849 u112 112) u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,(R Z7387 u64 64),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35021 ok35021)
