import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s15715 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927843783054721082) (lf 155653) (lf 155653)) (node (lf 35737416622125) (lf 7969930296323065118788) (lf 35737416622125) (lf 35737416622125)) (lf 6241869901) (lf 3506559)) (node (node (lf 918828891447050372) (lf 9371909873022863589454) (lf 918828891447050372) (lf 918828891447050372)) (lf 12685099180) (lf 62129454243881) (lf 102263507681338)) (node (node (lf 102265185853586) (lf 81373255860236) (lf 102265185853586) (lf 102265185853586)) (lf 7047159881) (lf 8121147479) (lf 139647037456480)) (node (node (lf 7046766631) (lf 122055723565076) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125265038) (lf 3547567) (lf 86868935606302))) (node (node (node (lf 7158066364012550996100) (lf 1144016568389992506) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 8191345275000580702288) (lf 31339638464533) (lf 31339638464533)) (lf 53332689936415) (lf 86870479110174)) (node (node (lf 3288473613) (lf 1035945568885276758) (lf 3288473613) (lf 3288473613)) (lf 140200551866527) (lf 614443) (lf 927853682350473292)) (node (node (lf 2080595991) (lf 127552744914956) (lf 2080595991) (lf 2080595991)) (lf 13893198019) (lf 14020088513050138345532) (lf 1144040758115811430)) (node (node (lf 15637881001) (lf 96767358402586) (lf 15637881001) (lf 15637881001)) (lf 114912791167120) (lf 3277145) (lf 1144008871808335916))) (node (node (node (lf 1630343) (lf 6443188288) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665770) (lf 140202699514015) (lf 95666437521454)) (node (node (lf 84672462880915) (lf 7517012064) (lf 84672462880915) (lf 84672462880915)) (lf 1597507) (lf 8389500973) (lf 113258624122958)) (node (node (lf 122608365592731) (lf 7674728318260832927758) (lf 122608365592731) (lf 122608365592731)) (lf 121509793800333) (lf 3383707) (lf 837756398552432670)) (node (node (lf 97318390292621) (lf 103365099356196) (lf 97318390292621) (lf 97318390292621)) (lf 48934106587207) (lf 3408231) (lf 95663954804782))) (node (node (node (lf 7379454317793767374980) (lf 126451891093568) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 68723839311931) (lf 13134568226422340206660) (lf 95666572296238)) (node (node (lf 5973155865) (lf 126452159676518) (lf 5973155865) (lf 5973155865)) (lf 127007486173379) (lf 17114718415) (lf 9060515930)) (node (node (lf 55528894341157) (lf 7231862348601457147924) (lf 55528894341157) (lf 55528894341157)) (lf 114912858300559) (lf 3178789) (lf 9371873817837565493278)) (node (node (lf 34637904994347) (lf 122057602613296) (lf 34637904994347) (lf 34637904994347)) (lf 66526963769431) (lf 3449251) (lf 6711410740)))) (node (node (node (node (lf 1138821) (lf 1035930175722225722) (lf 1138821) (lf 1138821)) (node (lf 62126769446953) (lf 127556503011396) (lf 62126769446953) (lf 62126769446953)) (lf 8389402717) (lf 86870344499230)) (node (node (lf 81605370723245044590043142) (lf 1035941170838765646) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 35738356244511) (lf 15638249672) (lf 113258623778880)) (node (node (lf 221197) (lf 7674584201973245181964) (lf 221197) (lf 221197)) (lf 15638012103) (lf 66527500640313) (lf 9060614244)) (node (node (lf 3825606697) (lf 91269531746326) (lf 3825606697) (lf 3825606697)) (lf 62127843434573) (lf 3162439) (lf 9371981904228622581790))) (node (node (node (lf 565253) (lf 112158508154944) (lf 565253) (lf 565253)) (node (lf 12819308695) (lf 127557308317776) (lf 12819308695) (lf 12819308695)) (lf 52232909938719) (lf 86870345056286)) (node (node (lf 9731956877) (lf 1144031961552781398) (lf 9731956877) (lf 9731956877)) (lf 140200551768223) (lf 1941675) (lf 112159112331340)) (node (node (lf 4228112407) (lf 6936669404126758780942) (lf 4228112407) (lf 4228112407)) (lf 44535388872717) (lf 14093884496544902398014) (lf 8926494840)) (node (node (lf 11745468587) (lf 103364428267546) (lf 11745468587) (lf 11745468587)) (lf 14832836805) (lf 3490139) (lf 94566322274348))) (node (node (node (lf 1384583) (lf 139646433181760) (lf 1384583) (lf 1384583)) (lf 94905178124557991190806554) (lf 139652943691934) (lf 927837189676056622)) (node (node (lf 10256777027746147745798) (lf 126452159529056) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 13624729795) (lf 8523751535) (lf 117654187327493)) (node (node (lf 999886538786652302) (lf 8191327224318187470862) (lf 999886538786652302) (lf 999886538786652302)) (lf 8707800064226900869260) (lf 3326217) (lf 86867861569566)) (node (node (lf 103915728511117) (lf 127554355527716) (lf 103915728511117) (lf 103915728511117)) (lf 52232641372183) (lf 3457387) (lf 1144009971320225838))) (node (node (node (lf 10403029131) (lf 8322416704) (lf 10403029131) (lf 10403029131)) (lf 8389107771) (lf 108203214782563847118798918) (lf 8926003252)) (node (node (lf 12416393365) (lf 936838889090973732) (lf 12416393365) (lf 12416393365)) (lf 8486430125394151096454) (lf 62129454063665) (lf 8926462042)) (node (node (lf 92370051022980) (lf 7674638249566820237332) (lf 92370051022980) (lf 92370051022980)) (lf 131406606508239) (lf 3522861) (lf 86867861782558)) (node (node (lf 34637770743823) (lf 120958627840056) (lf 34637770743823) (lf 34637770743823)) (lf 119311374549144) (lf 3375485) (lf 139646432968756)))) (node (node (node (node (lf 1138823) (lf 963872580879171642) (lf 1138823) (lf 1138823)) (node (lf 797232803100295312) (lf 8191345269503022563398) (lf 797232803100295312) (lf 797232803100295312)) (lf 53332690034775) (lf 927828393583034398)) (node (node (lf 7600770206283894702214) (lf 1144027563506270286) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 69823216705583) (lf 15638003880) (lf 8926265408)) (node (node (lf 172045) (lf 101164465455116) (lf 172045) (lf 172045)) (lf 15638077641) (lf 1024123) (lf 8926494820)) (node (node (lf 11879653543) (lf 104463671476246) (lf 11879653543) (lf 11879653543)) (lf 101553310987325458780586000) (lf 3359055) (lf 783720901484331052))) (node (node (node (lf 1613957) (lf 113256140750912) (lf 1613957) (lf 1613957)) (node (lf 12752191638) (lf 122060555403356) (lf 12752191638) (lf 12752191638)) (lf 69825364418639) (lf 1144001175697211422)) (node (node (lf 14026940557) (lf 126450683084890) (lf 14026940557) (lf 14026940557)) (lf 35738356228145) (lf 130857723052202) (lf 963883579015348302)) (node (node (lf 6375858207) (lf 7674593210272011567118) (lf 6375858207) (lf 6375858207)) (lf 114912724082829) (lf 17114710238) (lf 774706001621647390)) (node (node (lf 12550791339) (lf 118757591285786) (lf 12550791339) (lf 12550791339)) (lf 14564237461) (lf 3375457) (lf 837765194645454894))) (node (node (node (lf 1384581) (lf 8053850176) (lf 1384581) (lf 1384581)) (lf 104466222637226) (lf 53332555800657) (lf 95666437881902)) (node (node (lf 7895918115861830975622) (lf 139646433362016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 918844288368394372) (lf 7449927759) (lf 117656670470230)) (node (node (lf 532511) (lf 120955809267726) (lf 532511) (lf 532511)) (lf 1695823) (lf 3162391) (lf 86869740617758)) (node (node (lf 130304812884109) (lf 7674674293757002055728) (lf 130304812884109) (lf 130304812884109)) (lf 122610110881943) (lf 3441009) (lf 102258876825652))) (node (node (node (lf 11476787339) (lf 139646433460288) (lf 11476787339) (lf 11476787339)) (lf 4362575917) (lf 130857454854342) (lf 8926265396)) (node (node (lf 3959676955) (lf 936849884207251512) (lf 3959676955) (lf 3959676955)) (lf 5436416071) (lf 13577312605488242360368) (lf 9060515936)) (node (node (lf 88859811084653856798556166) (lf 8117414150532183326740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122609439694991) (lf 3309881) (lf 1144001175227154462)) (node (node (lf 105015240155279) (lf 114361826410556) (lf 105015240155279) (lf 105015240155279)) (lf 104576584825608357357895706) (lf 3473789) (lf 8322236468)))) (node (node (node (node (lf 1335435) (lf 1035930175722487866) (lf 1335435) (lf 1335435)) (node (lf 97318323159184) (lf 127556637229126) (lf 97318323159184) (lf 97318323159184)) (lf 53332690001999) (lf 86870479028254)) (node (node (lf 1140973581) (lf 117654187360342) (lf 1140973581) (lf 1140973581)) (lf 12819325087) (lf 909387) (lf 8322023429)) (node (node (lf 761869) (lf 107761535320076) (lf 761869) (lf 761869)) (lf 6107553867) (lf 1711436586065690716) (lf 126452763656294)) (node (node (lf 12416524453) (lf 8560280124589605617686) (lf 12416524453) (lf 12416524453)) (lf 114912791199944) (lf 3260753) (lf 94566321913900))) (node (node (node (lf 581639) (lf 117654187327552) (lf 581639) (lf 581639)) (lf 66524279119913) (lf 105785658228184424395685918) (lf 927836090164428844)) (node (node (lf 3422740499) (lf 139646433230938) (lf 3422740499) (lf 3422740499)) (lf 4362575929) (lf 7584194605) (lf 113258758144078)) (node (node (lf 105014032031895) (lf 101164599672846) (lf 105014032031895) (lf 105014032031895)) (lf 114912724033677) (lf 140203706269886) (lf 783713204097630238)) (node (node (lf 1417261) (lf 7674593222366639472676) (lf 1417261) (lf 1417261)) (lf 1810581) (lf 3391845) (lf 95665833639982))) (node (node (node (lf 1646737) (lf 7517012032) (lf 1646737) (lf 1646737)) (lf 104466155389082) (lf 12986944728738600517712) (lf 1035923580733145134)) (node (node (lf 5972893719) (lf 126452159529060) (lf 5972893719) (lf 5972893719)) (lf 98530627489893313900199942) (lf 7449731119) (lf 8926265434)) (node (node (lf 10625756967207314849808) (lf 6936669407425293664276) (lf 10625756967207314849808) (lf 10625756967207314849808)) (lf 52232104501263) (lf 3326231) (lf 918821193724297246)) (node (node (lf 8707709974640019669132) (lf 107763951239216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122060287959190) (lf 3252619) (lf 113254932676660))) (node (node (node (lf 112711552835723) (lf 1144026463994642508) (lf 112711552835723) (lf 112711552835723)) (lf 68723570810925) (lf 1908841) (lf 139646903238708)) (node (node (lf 102815008776339) (lf 5682263784414951669772) (lf 102815008776339) (lf 102815008776339)) (lf 5973286981) (lf 679987) (lf 8926494816)) (node (node (lf 1384489) (lf 107762072190996) (lf 1384489) (lf 1384489)) (lf 131406606491791) (lf 3522875) (lf 86869472444446)) (node (node (lf 8781505959783715651726) (lf 127555966140476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53332555817037) (lf 3383707) (lf 139646433230900))))) (node (node (node (node (node (lf 548869) (lf 963872580610555962) (lf 548869) (lf 548869)) (node (lf 62125695688749) (lf 8560226106682844512324) (lf 62125695688749) (lf 62125695688749)) (lf 8389369947) (lf 3539327)) (node (node (lf 918828891648401540) (lf 113256140849230) (lf 918828891648401540) (lf 918828891648401540)) (lf 1548460) (lf 66527500754985) (lf 102263507779642)) (node (node (lf 102265185853578) (lf 6936669403027247153164) (lf 102265185853578) (lf 102265185853578)) (lf 13490512069) (lf 8523800679) (lf 126452763508836)) (node (node (lf 3288670245) (lf 127553281785876) (lf 3288670245) (lf 3288670245)) (lf 8781650092016033906830) (lf 3195205) (lf 86869472477214))) (node (node (node (lf 106501) (lf 1144016568390221882) (lf 106501) (lf 106501)) (node (lf 33538661720085) (lf 8560280156475442823248) (lf 33538661720085) (lf 33538661720085)) (lf 69825498701855) (lf 1035914784774340638)) (node (node (lf 401425) (lf 117655261151318) (lf 401425) (lf 401425)) (lf 12819226783) (lf 109412288176133264657432618) (lf 112159112249420)) (node (node (lf 2080595983) (lf 81373390077966) (lf 2080595983) (lf 2080595983)) (lf 13893197963) (lf 2089087) (lf 8926494832)) (node (node (lf 3154485291) (lf 101165404979226) (lf 3154485291) (lf 3154485291)) (lf 114912656949392) (lf 3359067) (lf 94564443177004))) (node (node (node (lf 79791760605869320014184452) (lf 7516930112) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 94905178124558541550665754) (lf 139652943757518) (lf 837765197128482862)) (node (node (lf 83572884127876) (lf 139646433263712) (lf 83572884127876) (lf 83572884127876)) (lf 4765294659) (lf 15906480301) (lf 113258624155726)) (node (node (lf 122608365592727) (lf 107761669537806) (lf 122608365592727) (lf 122608365592727)) (lf 130306960629901) (lf 3178761) (lf 927828389891932190)) (node (node (lf 103915460059277) (lf 7674701308757696561188) (lf 103915460059277) (lf 103915460059277)) (lf 52232775721031) (lf 3424615) (lf 95665028595758))) (node (node (node (lf 1006739467) (lf 126452159529024) (lf 1006739467) (lf 1006739467)) (lf 4094124085) (lf 13134568226422340206628) (lf 95666438111278)) (node (node (lf 10268893333) (lf 8322482288) (lf 10268893333) (lf 10268893333)) (lf 127008023044291) (lf 17114718383) (lf 126452897726554)) (node (node (lf 88253503491431971867082756) (lf 8117306064141126238228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122609573945543) (lf 3309861) (lf 963857187716382750)) (node (node (lf 26941189349391) (lf 103366441533496) (lf 26941189349391) (lf 26941189349391)) (lf 12691792317210438467608) (lf 3473785) (lf 7516717108)))) (node (node (node (node (lf 1204357) (lf 102262903406650) (lf 1204357) (lf 1204357)) (node (lf 91880723694654925561987088) (lf 8191291226307494019142) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8389369933) (lf 837756401035460638)) (node (node (lf 113810124955787) (lf 113257214640206) (lf 113810124955787) (lf 113810124955787)) (lf 69823350956091) (lf 15638249640) (lf 113258757996608)) (node (node (lf 499739) (lf 90169349013516) (lf 499739) (lf 499739)) (lf 14027399365) (lf 1693419988264484952) (lf 8926462052)) (node (node (lf 7046832169) (lf 96767089967126) (lf 7046832169) (lf 7046832169)) (lf 62127843434569) (lf 3211591) (lf 86869741010974))) (node (node (node (lf 1155205) (lf 1144026463994478656) (lf 1155205) (lf 1155205)) (node (lf 12416508055) (lf 120960775323736) (lf 12416508055) (lf 12416508055)) (lf 69825364451407) (lf 86870479274014)) (node (node (lf 11879456911) (lf 1035945568885309526) (lf 11879456911) (lf 11879456911)) (lf 35738356260921) (lf 1958091) (lf 112159112429644)) (node (node (lf 6375596055) (lf 84671925010446) (lf 6375596055) (lf 6375596055)) (lf 51132727140365) (lf 14093884496544365527102) (lf 9060712568)) (node (node (lf 11611234467) (lf 104463939911706) (lf 11611234467) (lf 11611234467)) (lf 1810649) (lf 3539291) (lf 1144008871808598060))) (node (node (node (lf 1646727) (lf 6711672896) (lf 1646727) (lf 1646727)) (lf 105016045559963) (lf 6510338141) (lf 963865986695086126)) (node (node (lf 10671546515) (lf 1144040757645852768) (lf 10671546515) (lf 10671546515)) (lf 111063963566275) (lf 7584211023) (lf 117656670437462)) (node (node (lf 999903581552459926) (lf 118756785979406) (lf 999903581552459926) (lf 999903581552459926)) (lf 8707854109071898132620) (lf 3162383) (lf 1035914782559436830)) (node (node (lf 130304812916909) (lf 103365233573926) (lf 130304812916909) (lf 130304812916909)) (lf 103367511432038939215151174) (lf 3285391) (lf 1035923579323858990))) (node (node (node (lf 11476770955) (lf 139646433361984) (lf 11476770955) (lf 11476770955)) (lf 35738221977645) (lf 108203214782563847118798886) (lf 112159112134708)) (node (node (lf 14563877013) (lf 936838890701586468) (lf 14563877013) (lf 14563877013)) (lf 8486466154191170060422) (lf 13577312605488510992464) (lf 9060679770)) (node (node (lf 94569275629700) (lf 96766955749396) (lf 94569275629700) (lf 94569275629700)) (lf 122609573945487) (lf 3260721) (lf 86868130218014)) (node (node (lf 97318524510351) (lf 104466221613116) (lf 97318524510351) (lf 97318524510351)) (lf 52233044189211) (lf 3391869) (lf 113256140750900)))) (node (node (node (node (lf 1204359) (lf 963872581281824826) (lf 1204359) (lf 1204359)) (node (lf 97318457409704) (lf 8560280150977884684358) (lf 97318457409704) (lf 97318457409704)) (lf 53332690034767) (lf 927828393717252126)) (node (node (lf 7600842263877932630150) (lf 1035941170838798414) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 69823216705567) (lf 909421) (lf 9060483136)) (node (node (lf 499733) (lf 103363488743436) (lf 499733) (lf 499733)) (lf 15638143177) (lf 1040507) (lf 9060712548)) (node (node (lf 12416524455) (lf 8191246163922941165590) (lf 12416524455) (lf 12416524455)) (lf 101553901283135817486237712) (lf 3457359) (lf 9371729710346070769708))) (node (node (node (lf 122887) (lf 113258019799104) (lf 122887) (lf 122887)) (node (lf 12752044182) (lf 127558113624156) (lf 12752044182) (lf 12752044182)) (lf 52232641437727) (lf 1144001175831429150)) (node (node (lf 14027202705) (lf 7516979290) (lf 14027202705) (lf 14027202705)) (lf 4362592313) (lf 7584194661) (lf 113258623877198)) (node (node (lf 17044242358287) (lf 91268994875406) (lf 17044242358287) (lf 17044242358287)) (lf 121509793849485) (lf 17114710206) (lf 774706003769131038)) (node (node (lf 11745452171) (lf 120956614574106) (lf 11745452171) (lf 11745452171)) (lf 1777813) (lf 3408225) (lf 963865983540789294))) (node (node (node (lf 1646725) (lf 8322285632) (lf 1646725) (lf 1646725)) (lf 104466222637210) (lf 6510321753) (lf 95666572099630)) (node (node (lf 1677910037) (lf 8322482272) (lf 1677910037) (lf 1677910037)) (lf 1630279) (lf 7449927727) (lf 117656670568534)) (node (node (lf 794655) (lf 122055320911886) (lf 794655) (lf 794655)) (lf 52232238784583) (lf 3227927) (lf 1144001175226941470)) (node (node (lf 6936768500368374268044) (lf 101166881374256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 119311441649815) (lf 3457393) (lf 102261024309300))) (node (node (node (lf 13624270987) (lf 112156629221452) (lf 13624270987) (lf 13624270987)) (lf 68723839311917) (lf 130857454854310) (lf 6711312391)) (node (node (lf 6107160603) (lf 936853182742134846) (lf 6107160603) (lf 6107160603)) (lf 5973286983) (lf 13577312604388730732592) (lf 126452897726560)) (node (node (lf 15503515811) (lf 103364025614356) (lf 15503515811) (lf 15503515811)) (lf 131406606491847) (lf 3359035) (lf 86868130267166)) (node (node (lf 131403519221903) (lf 118759872987196) (lf 131403519221903) (lf 131403519221903)) (lf 104576584816600607743361050) (lf 3506557) (lf 7516979252)))) (node (node (node (node (lf 1597579) (lf 102262098362426) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 8191327260602071187536) (lf 3959857203) (lf 3959857203)) (lf 69825498701911) (lf 86870344859678)) (node (node (lf 139279) (lf 117655261102166) (lf 139279) (lf 139279)) (lf 17114325179) (lf 909355) (lf 8926494784)) (node (node (lf 761917) (lf 114358605185036) (lf 761917) (lf 761917)) (lf 13893214411) (lf 1711436586065690684) (lf 126452897874022)) (node (node (lf 15637749925) (lf 120956346138646) (lf 15637749925) (lf 15637749925)) (lf 941365585509941392) (lf 3424599) (lf 963864884029161516))) (node (node (node (lf 1171591) (lf 117655261069376) (lf 1171591) (lf 1171591)) (lf 66524279119897) (lf 140202699579599) (lf 94566926254124)) (node (node (lf 10134659219) (lf 126450683117658) (lf 10134659219) (lf 10134659219)) (lf 4362575921) (lf 8389501029) (lf 113258623959118)) (node (node (lf 122606218076311) (lf 103363622961166) (lf 122606218076311) (lf 122606218076311)) (lf 130306960662733) (lf 3416479) (lf 86865713987614)) (node (node (lf 33538393350181) (lf 6789194542823244169252) (lf 33538393350181) (lf 33538393350181)) (lf 1613973) (lf 3424613) (lf 1144009971319963694))) (node (node (node (lf 1384601) (lf 8053882944) (lf 1384601) (lf 1384601)) (lf 1548349) (lf 827491) (lf 95666438012974)) (node (node (lf 204821) (lf 8322416740) (lf 204821) (lf 204821)) (lf 98531217785703672605851654) (lf 17114718439) (lf 6443188231)) (node (node (lf 2617548835) (lf 8117261028144852451348) (lf 2617548835) (lf 2617548835)) (lf 100949364644900102929465414) (lf 3211553) (lf 7896134291938117009438)) (node (node (lf 8707709976289488437388) (lf 114361021104176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 118761685827734) (lf 3375481) (lf 117653516058676))) (node (node (node (lf 774698310208405636) (lf 963883575995449422) (lf 774698310208405636) (lf 774698310208405636)) (lf 8389107765) (lf 62129454243941) (lf 102263507386426)) (node (node (lf 102815008776331) (lf 6051198665889813790732) (lf 102815008776331) (lf 102815008776331)) (lf 7047028805) (lf 13651140118577370775602) (lf 9060712544)) (node (node (lf 2751782949) (lf 114359142055956) (lf 2751782949) (lf 2751782949)) (lf 8781650092566125297862) (lf 3350935) (lf 86869740879902)) (node (node (lf 8781505959783715618958) (lf 120959030493246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 68725987057755) (lf 3408255) (lf 126450683117620))))) (node (node (node (node (node (lf 548875) (lf 102260621705274) (lf 548875) (lf 548875)) (node (lf 62126769446959) (lf 114362363281476) (lf 62126769446959) (lf 62126769446959)) (lf 68725987057741) (lf 783713205506916382)) (node (node (lf 43433863667727) (lf 113258019897422) (lf 43433863667727) (lf 43433863667727)) (lf 1564735) (lf 66528037642341) (lf 102263507845178)) (node (node (lf 102264984453258) (lf 8191048000041778364428) (lf 102264984453258) (lf 102264984453258)) (lf 14027399367) (lf 8523800663) (lf 126452897726564)) (node (node (lf 3825541157) (lf 6936669408524805292054) (lf 3825541157) (lf 3825541157)) (lf 1712209) (lf 3260741) (lf 86869740912670))) (node (node (node (lf 172037) (lf 963882476215304256) (lf 172037) (lf 172037)) (node (lf 11363464594523139899412) (lf 120960238452816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 52232909938767) (lf 86870344990750)) (node (node (lf 663569) (lf 117655798022230) (lf 663569) (lf 663569)) (lf 17114325167) (lf 1958125) (lf 112159112298572)) (node (node (lf 6375596059) (lf 8191029986742780477454) (lf 6375596059) (lf 6375596059)) (lf 1679437) (lf 14093884496544902529118) (lf 9060712560)) (node (node (lf 3959791659) (lf 8117414153830718210074) (lf 3959791659) (lf 3959791659)) (lf 6107619411) (lf 3391835) (lf 94565516967980))) (node (node (node (lf 1187975) (lf 8053801024) (lf 1187975) (lf 1187975)) (lf 94905178124558541550600218) (lf 122609909481630) (lf 95666437619758)) (node (node (lf 10256524826167014998022) (lf 126451354222688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 5033746499) (lf 1957999) (lf 1144027564110495822)) (node (node (lf 122608365592719) (lf 108861181181966) (lf 122608365592719) (lf 122608365592719)) (lf 8707854109071898132676) (lf 3227913) (lf 963857187447767070)) (node (node (lf 103915728511141) (lf 7674728330355460833316) (lf 103915728511141) (lf 103915728511141)) (lf 52232775720983) (lf 3457383) (lf 95665565466670))) (node (node (node (lf 1812062219) (lf 1144040757645852736) (lf 1812062219) (lf 1812062219)) (lf 68723570860085) (lf 1892455) (lf 95666572329006)) (node (node (lf 12416393367) (lf 936826794463068174) (lf 12416393367) (lf 12416393367)) (lf 127008023109831) (lf 16040714415) (lf 8926396506)) (node (node (lf 88255274378863047984037892) (lf 90169885884436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 131405666967751) (lf 3162407) (lf 963857188119035934)) (node (node (lf 26941189316623) (lf 104465953177656) (lf 26941189316623) (lf 26941189316623)) (lf 14564384969) (lf 3187075) (lf 8053588020)))) (node (node (node (node (lf 1335429) (lf 1144016568389730362) (lf 1335429) (lf 1335429)) (node (lf 97318524526761) (lf 114362497499206) (lf 97318524526761) (lf 97318524526761)) (lf 1810636) (lf 86870344597534)) (node (node (lf 113811198828687) (lf 113257751511118) (lf 113811198828687) (lf 113811198828687)) (lf 35738356146207) (lf 128108541313192) (lf 117656804573248)) (node (node (lf 761883) (lf 6936768482219049484300) (lf 761883) (lf 761883)) (lf 15638012101) (lf 1693419988264484920) (lf 8053882887)) (node (node (lf 7046897705) (lf 8117396137233185439766) (lf 7046897705) (lf 7046897705)) (lf 62128917192783) (lf 3260743) (lf 1144001175227334686))) (node (node (node (lf 1220741) (lf 963883575726948416) (lf 1220741) (lf 1220741)) (node (lf 12819161239) (lf 122060286967896) (lf 12819161239) (lf 12819161239)) (lf 52232909873183) (lf 86870345089054)) (node (node (lf 14026940559) (lf 1035945570093285462) (lf 14026940559) (lf 14026940559)) (lf 35738356260913) (lf 1958059) (lf 112159112495180)) (node (node (lf 4228112399) (lf 7674584203072756809742) (lf 4228112399) (lf 4228112399)) (lf 51132458639373) (lf 115457101795695841518534718) (lf 139646903238776)) (node (node (lf 12550774955) (lf 107762474844186) (lf 12550774955) (lf 12550774955)) (lf 14832836757) (lf 3162463) (lf 94566322405420))) (node (node (node (lf 1187973) (lf 126450683084864) (lf 1187973) (lf 1187973)) (lf 103916399583387) (lf 6510338137) (lf 95666437832750)) (node (node (lf 14429642899) (lf 8053981280) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 7584210991) (lf 117654187327495)) (node (node (lf 999903581552459918) (lf 8191345238716696985614) (lf 999903581552459918) (lf 999903581552459918)) (lf 8707854107422429315212) (lf 3244303) (lf 86868935311390)) (node (node (lf 130304007577741) (lf 8560280133385698639910) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038939215151126) (lf 3375473) (lf 95665834033198))) (node (node (node (lf 13624254603) (lf 8322482240) (lf 13624254603) (lf 13624254603)) (lf 4362575925) (lf 108203214782563297027211302) (lf 113258623778868)) (node (node (lf 14564139161) (lf 936839988602601510) (lf 14564139161) (lf 14564139161)) (lf 8486466157489772093574) (lf 13577312605488510992432) (lf 139647037456474)) (node (node (lf 1368103) (lf 7969822183543728963604) (lf 1368103) (lf 1368103)) (lf 131405666967695) (lf 3424565) (lf 86868935524382)) (node (node (lf 105015240155303) (lf 107764756545596) (lf 105015240155303) (lf 105015240155303)) (lf 104576584825608357357961290) (lf 3416479) (lf 117654187327540)))) (node (node (node (node (lf 1335431) (lf 102261024571450) (lf 1335431) (lf 1335431)) (node (lf 97318457409680) (lf 120959567364166) (lf 97318457409680) (lf 97318457409680)) (lf 69825498701915) (lf 963857190736281630)) (node (node (lf 7600842271574581174406) (lf 113257751543886) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 69823216607263) (lf 893003) (lf 8926298176)) (node (node (lf 761877) (lf 7674701295563557027852) (lf 761877) (lf 761877)) (lf 5302231115) (lf 1007707) (lf 139646903238756)) (node (node (lf 15637749927) (lf 8191291199919214952470) (lf 15637749927) (lf 15637749927)) (lf 101553901350691461298454544) (lf 3211601) (lf 94562295382060))) (node (node (node (lf 188423) (lf 1144027563506122816) (lf 188423) (lf 188423)) (node (lf 1515577) (lf 127558247841886) (lf 1515577) (lf 1515577)) (lf 69825364418591) (lf 783720902088310828)) (node (node (lf 1543675923) (lf 8053850202) (lf 1543675923) (lf 1543675923)) (lf 4362592305) (lf 8389533805) (lf 113258758094926)) (node (node (lf 52228882882575) (lf 7674638246268285353998) (lf 52228882882575) (lf 52228882882575)) (lf 121510062301381) (lf 17114579134) (lf 783713200876404766)) (node (node (lf 12550758563) (lf 122056126218266) (lf 12550758563) (lf 12550758563)) (lf 1810629) (lf 3490145) (lf 95663551938606))) (node (node (node (lf 1253521) (lf 139646433230912) (lf 1253521) (lf 1253521)) (lf 855787295844155546) (lf 6510321745) (lf 95666437914670)) (node (node (lf 204823) (lf 139646433427552) (lf 204823) (lf 204823)) (lf 56630687899719) (lf 8523735119) (lf 117656670634070)) (node (node (lf 6510092319) (lf 127552879132686) (lf 6510092319) (lf 6510092319)) (lf 44535523106831) (lf 3277079) (lf 918821191442595870)) (node (node (lf 8707655931444491223180) (lf 103365904662576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122609976533143) (lf 3482023) (lf 102262903357492))) (node (node (node (lf 13624369291) (lf 112158508269644) (lf 13624369291) (lf 13624369291)) (lf 8389140541) (lf 127558852591782) (lf 8926396468)) (node (node (lf 6107389979) (lf 7674485122781442850828) (lf 6107389979) (lf 6107389979)) (lf 7047028807) (lf 974931) (lf 8926396512)) (node (node (lf 15503581351) (lf 7674701299961603538964) (lf 15503581351) (lf 15503581351)) (lf 122609439662223) (lf 3391803) (lf 1035914782559698974)) (node (node (lf 7010555477762724118670) (lf 120958896275516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 104576584825607806998102042) (lf 3539325) (lf 8053850164)))) (node (node (node (node (lf 1335443) (lf 102262635233338) (lf 1335443) (lf 1335443)) (node (lf 33538930286629) (lf 8560262142076933308496) (lf 33538930286629) (lf 33538930286629)) (lf 53332690001951) (lf 86870479077406)) (node (node (lf 5435957263) (lf 117656066408534) (lf 5435957263) (lf 5435957263)) (lf 105015911243935) (lf 811083) (lf 8322023431)) (node (node (lf 4093812749) (lf 120955675049996) (lf 4093812749) (lf 4093812749)) (lf 13758980291) (lf 1711436586065559612) (lf 126452763689062)) (node (node (lf 12416589993) (lf 122055857782806) (lf 12416589993) (lf 12416589993)) (lf 941365585509941392) (lf 3178841) (lf 94564442964012))) (node (node (node (lf 1237127) (lf 117656066375744) (lf 1237127) (lf 1237127)) (lf 11511056563710483300376) (lf 122609976598687) (lf 94566926286892)) (node (node (lf 10403094675) (lf 139646433460314) (lf 10403094675) (lf 10403094675)) (lf 4362543153) (lf 7315693613) (lf 1035941172919189582)) (node (node (lf 105014032031887) (lf 7674701296663068655630) (lf 105014032031887) (lf 105014032031887)) (lf 121510062301325) (lf 3514795) (lf 86867861471262)) (node (node (lf 90673421238059478307651620) (lf 6936768495413189017636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120960776175764) (lf 3457381) (lf 927837187193028654))) (node (node (node (lf 1646745) (lf 139646433263680) (lf 1646745) (lf 1646745)) (lf 35738222026805) (lf 843875) (lf 95666572230702)) (node (node (lf 466969) (lf 8322482276) (lf 466969) (lf 466969)) (lf 98531217821735768226848774) (lf 16040911055) (lf 9060483162)) (node (node (lf 11208532131) (lf 8191048004439824875540) (lf 11208532131) (lf 11208532131)) (lf 100949364581849158054887438) (lf 3244321) (lf 927828390697353246)) (node (node (lf 1433647) (lf 118759067680816) (lf 1433647) (lf 1433647)) (lf 122060220711062) (lf 3408249) (lf 6040322100))) (node (node (node (lf 918813498284261508) (lf 963883576398102606) (lf 918813498284261508) (lf 918813498284261508)) (lf 8389107757) (lf 66527500755045) (lf 102263507599418)) (node (node (lf 837756402512576650) (lf 6936642381429482881036) (lf 837756402512576650) (lf 837756402512576650)) (lf 5973352521) (lf 8523817079) (lf 139646433230853)) (node (node (lf 3288670247) (lf 118757188632596) (lf 3288670247) (lf 3288670247)) (lf 8191291231262545068174) (lf 3375425) (lf 1144001175227203614)) (node (node (lf 8781505959233624260750) (lf 122058542137406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510321755) (lf 3441023) (lf 7517012020))))) (node (node (node (node (node (lf 548883) (lf 102261024358458) (lf 548883) (lf 548883)) (node (lf 62126769446957) (lf 8560262135479863541828) (lf 62126769446957) (lf 62126769446957)) (lf 6510321741) (lf 783713205641134110)) (node (node (lf 81605370651179753903570950) (lf 1144027563506221134) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 35738356244527) (lf 66527500738633) (lf 112159112134720)) (node (node (lf 221205) (lf 84671790792716) (lf 221205) (lf 221205)) (lf 14564270279) (lf 7986798679) (lf 8926396516)) (node (node (lf 7046766629) (lf 84672461881366) (lf 7046766629) (lf 7046766629)) (lf 53331750412365) (lf 3342661) (lf 1035914783767707678))) (node (node (node (lf 303109) (lf 112157702848576) (lf 303109) (lf 303109)) (node (lf 12819308711) (lf 122059750096976) (lf 12819308711) (lf 12819308711)) (lf 69825364451415) (lf 86870479208478)) (node (node (lf 5436219409) (lf 117656066457686) (lf 5436219409) (lf 5436219409)) (lf 17114325151) (lf 1941707) (lf 112159246516300)) (node (node (lf 2080563215) (lf 82472901722126) (lf 2080563215) (lf 2080563215)) (lf 51132727140421) (lf 14093884496544902529086) (lf 139646903238768)) (node (node (lf 3959808043) (lf 8191201130125690634266) (lf 3959808043) (lf 3959808043)) (lf 5839151171) (lf 3440987) (lf 94566053838892))) (node (node (node (lf 1253511) (lf 8322236480) (lf 1253511) (lf 1253511)) (lf 94905178115550791936065562) (lf 139652943757470) (lf 918829990421299246)) (node (node (lf 84023517438318590189256710) (lf 126451891093600) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 13356277955) (lf 7584211047) (lf 117656670388310)) (node (node (lf 855771350710796430) (lf 114358739402766) (lf 855771350710796430) (lf 855771350710796430)) (lf 8117504253868195217548) (lf 3260681) (lf 86867458916382)) (node (node (lf 97318390243469) (lf 114360215797796) (lf 97318390243469) (lf 97318390243469)) (lf 48934106488855) (lf 3359083) (lf 95665833902126))) (node (node (node (lf 9597722763) (lf 8053981248) (lf 9597722763) (lf 9597722763)) (lf 68723570860077) (lf 57731273252903) (lf 1144009971790233646)) (node (node (lf 14563877015) (lf 936830092997951508) (lf 14563877015) (lf 14563877015)) (lf 7896134315035445444742) (lf 1144045712428351662) (lf 9060614234)) (node (node (lf 774711505958748292) (lf 6936768486617095995412) (lf 774711505958748292) (lf 774711505958748292)) (lf 114912858267791) (lf 3457325) (lf 9371909846634584522782)) (node (node (lf 34637904994319) (lf 114361557975096) (lf 34637904994319) (lf 34637904994319)) (lf 14564384921) (lf 3219847) (lf 8322023476)))) (node (node (node (node (lf 1597573) (lf 927843784262795322) (lf 1597573) (lf 1597573)) (node (lf 97318524526737) (lf 8191327255104513048646) (lf 97318524526737) (lf 97318524526737)) (lf 1826911) (lf 86870478815262)) (node (node (lf 6420178585566483398790) (lf 113258019946574) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 69823350956079) (lf 128108541313192) (lf 9060433984)) (node (node (lf 1812111373) (lf 96766418878476) (lf 1812111373) (lf 1812111373)) (lf 14564335817) (lf 1693419988264353848) (lf 9060679780)) (node (node (lf 11342766245) (lf 103364159832086) (lf 11342766245) (lf 11342766245)) (lf 62128917192781) (lf 3342663) (lf 783720899605282860))) (node (node (node (lf 1351813) (lf 113255738097728) (lf 1351813) (lf 1351813)) (node (lf 12752191654) (lf 127557845188696) (lf 12752191654) (lf 12752191654)) (lf 69825364451359) (lf 86870479306782)) (node (node (lf 11879456909) (lf 6711672922) (lf 11879456909) (lf 11879456909)) (lf 4362592317) (lf 1663147) (lf 963883578881130574)) (node (node (lf 6375596047) (lf 90169483231246) (lf 6375596047) (lf 6375596047)) (lf 121510062301387) (lf 140203773386943) (lf 139646903238780)) (node (node (lf 11745452195) (lf 114359544709146) (lf 11745452195) (lf 11745452195)) (lf 1777861) (lf 3318163) (lf 1144008871808729132))) (node (node (node (lf 1253509) (lf 7516979264) (lf 1253509) (lf 1253509)) (lf 105015911211163) (lf 6510338129) (lf 95666572050478)) (node (node (lf 14429708439) (lf 8322416736) (lf 14429708439) (lf 14429708439)) (lf 11953832472922519257092) (lf 8523735143) (lf 117656804655190)) (node (node (lf 999903581552427150) (lf 8560280120191559106574) (lf 999903581552427150) (lf 999903581552427150)) (lf 8707854109071898083468) (lf 3260687) (lf 86869472182302)) (node (node (lf 103915460010125) (lf 6936804530807277813808) (lf 103915460010125) (lf 103915460010125)) (lf 122610110881991) (lf 3408241) (lf 1144009971320356910))) (node (node (node (lf 10403045515) (lf 139646433427520) (lf 10403045515) (lf 10403045515)) (lf 68723839311925) (lf 128108608413863) (lf 8926216244)) (node (node (lf 1269787) (lf 936845486160740400) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 13577312605488510795824) (lf 8926298208)) (node (node (lf 56628003282983) (lf 101165002326036) (lf 56628003282983) (lf 56628003282983)) (lf 113813078204559) (lf 3277113) (lf 86869740830750)) (node (node (lf 97318524477583) (lf 108864268189756) (lf 97318524477583) (lf 97318524477583)) (lf 104576584825608357357961242) (lf 3441021) (lf 6443188276)))) (node (node (node (node (lf 1204363) (lf 102262903619642) (lf 1204363) (lf 1204363)) (node (lf 97318457376912) (lf 122059079008326) (lf 97318457376912) (lf 97318457376912)) (lf 53332690034719) (lf 86870344810526)) (node (node (lf 7600842271574514024582) (lf 1035941172046774350) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12819325103) (lf 892971) (lf 8926396480)) (node (node (lf 499725) (lf 104463000387596) (lf 499725) (lf 499725)) (lf 6107537483) (lf 1007675) (lf 139647037456484)) (node (node (lf 11879653541) (lf 114359276273686) (lf 11879653541) (lf 11879653541)) (lf 101553901350691461164236816) (lf 3244369) (lf 94564442865708))) (node (node (node (lf 319495) (lf 117653784674368) (lf 319495) (lf 319495)) (lf 66524816023605) (lf 69825364353055) (lf 94566925991980)) (node (node (lf 1812127763) (lf 8322285658) (lf 1812127763) (lf 1812127763)) (lf 35738222010417) (lf 7584194637) (lf 113258623926350)) (node (node (lf 87421577519247) (lf 96766553096206) (lf 87421577519247) (lf 87421577519247)) (lf 130306155323589) (lf 140203706269886) (lf 783713203023888414)) (node (node (lf 12550758539) (lf 127553684439066) (lf 12550758539) (lf 12550758539)) (lf 14832672917) (lf 3375461) (lf 95663954591790))) (node (node (node (lf 1384593) (lf 126450683117632) (lf 1384593) (lf 1384593)) (lf 103366643761306) (lf 6510288977) (lf 95666572132398)) (node (node (lf 3825410071) (lf 139646433460320) (lf 3825410071) (lf 3825410071)) (lf 56630687948871) (lf 8523735087) (lf 117656670666838)) (node (node (lf 794689) (lf 6789077440436839301140) (lf 794689) (lf 794689)) (lf 52232238784527) (lf 3293463) (lf 918821191845249054)) (node (node (lf 8707709976289488486540) (lf 104465416306736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122060287959238) (lf 3424627) (lf 112155286831156))) (node (node (node (lf 5167751181) (lf 112158508318796) (lf 5167751181) (lf 5167751181)) (lf 4094074925) (lf 130857387475110) (lf 8053489671)) (node (node (lf 50031738740763) (lf 78074720927756) (lf 50031738740763) (lf 50031738740763)) (lf 5436416069) (lf 974899) (lf 9060614240)) (node (node (lf 8486285992611741450374) (lf 7674728321559367811092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 131405532684431) (lf 3506491) (lf 86868935573534)) (node (node (lf 8781505959783715651750) (lf 122058407919676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810525) (lf 3359103) (lf 8322285620)))) (node (node (node (node (lf 1597587) (lf 102262903668794) (lf 1597587) (lf 1597587)) (node (lf 33538930286613) (lf 118761215164496) (lf 33538930286613) (lf 33538930286613)) (lf 69825498701903) (lf 86870344892446)) (node (node (lf 139277) (lf 1144031961552732246) (lf 139277) (lf 139277)) (lf 140200551866543) (lf 811051) (lf 139646903238720)) (node (node (lf 1302559) (lf 122055186694156) (lf 1302559) (lf 1302559)) (lf 13758980235) (lf 14020088513050138345532) (lf 126452897906790)) (node (node (lf 15637815465) (lf 127553416003606) (lf 15637815465) (lf 15637815465)) (lf 114912791199888) (lf 3227993) (lf 94566322012204))) (node (node (node (lf 1368199) (lf 1144031961552699456) (lf 1368199) (lf 1368199)) (lf 12416516248) (lf 140202699579551) (lf 94566926385196)) (node (node (lf 10403111059) (lf 126450683117664) (lf 10403111059) (lf 10403111059)) (lf 11806208975238779568176) (lf 8389501005) (lf 113258624057422)) (node (node (lf 122606218076303) (lf 104463134605326) (lf 122606218076303) (lf 122606218076303)) (lf 130306155323533) (lf 3547567) (lf 837756396404949022)) (node (node (lf 103915728511147) (lf 96768029491236) (lf 103915728511147) (lf 103915728511147)) (lf 1761367) (lf 3359079) (lf 963865984212058158))) (node (node (node (lf 1646761) (lf 126451354222656) (lf 1646761) (lf 1646761)) (lf 4362575931) (lf 57731139018789) (lf 95666438078510)) (node (node (lf 729113) (lf 126452159610982) (lf 729113) (lf 729113)) (lf 118211393151171) (lf 16040911023) (lf 8926298202)) (node (node (lf 93469629776035) (lf 84672327663636) (lf 93469629776035) (lf 93469629776035)) (lf 122609573945547) (lf 3277089) (lf 927828391100006430)) (node (node (lf 26941189349415) (lf 120958090969136) (lf 26941189349415) (lf 26941189349415)) (lf 1777753) (lf 3424633) (lf 6442975284))) (node (node (node (lf 7527046280383705464964) (lf 963883578277150798) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1548474) (lf 66528037642343) (lf 102263507648570)) (node (node (lf 86871821664394) (lf 7674512144379207122956) (lf 86871821664394) (lf 86871821664394)) (lf 7047094345) (lf 8121147495) (lf 139646433230855)) (node (node (lf 3825541159) (lf 120956211920916) (lf 3825541159) (lf 3825541159)) (lf 8781587041621250719886) (lf 3522881) (lf 1035914782559731742)) (node (node (lf 1450033) (lf 108864805060676) (lf 1450033) (lf 1450033)) (lf 68725718605901) (lf 3473791) (lf 126451354222644))))))
set_option maxRecDepth 524288 in
private def p15715 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x145456645cb8a222b3a2dfc03d14e916e60348a5a848b145c122446188b61182234c45d08d10596013816482c7009c0b142cf80520b3a064c0350191031e01a80c6818b00d406240878066021a044c033011105c601b817085b700e416d42d980720b6216ec03905b914a6289852888d7117423545af8bda16e22ccc5f90b7d16162e585848ad7172c2b5454f8b96153a2c6c5cb0b3116062e5858c8aa717642a945698b0215a2251c5d5094516b62ea85d28b0f17842ef456d8bc215b22bdc57b0b0d163e2bd858e8ac716bc2b145838bce160a2b2c5e50b5915262f285648087152402145438a86010a527c29109ae144c07a81a7149d2a76263845d153916d628985b48483145c12042498a2e0922121c5170485091e28b82468a33144428c451f8a22147a296c5130a590fc628a83f087eb14541fa43ed8a2a0fb21f7c51507dd0fce28a83f288c7116c23142c980820b22563c03b158d01ee057807a94e7010453941f989ca07e254bc4d5152d29960168a6494cf00b45334177807e05da175c04105d50ba602082e885cf010417342ed80820bb2040c02b010101f6015807c818700b406140938076024a04bc03b012d034601e80d0812b00ec04a408f8076023a048c03b012101fe015807e810700ac0414167805e059a0b5c02f02d505a6017816885a300c41684a478a22291a25ec51109791f36047807100e701cc25847ad92aa048c4db47918f5a1e443dc82030f3d1e4610282070f211eb643487cd04021eb2575c9f108ae27ca574c9e3057a2752164c2c905d112f628a8517102d06f625e816103790c8e14c832289a7134c281852c934725bc08389a295cf2b9c3a8815310a52b9e0a881570ef515ce288857295cb2b242dbca390b6d17ae0d3829115c916ce2d985ea95cb135c293c5110a4d2b8e25d851b8a22146a2b3c5d50acd1476288851c948b069c52241bf837e12c253bc3a5084e0fba293c51b14ee149a2c9c5d50b252af621385249207041c08889028ae72af42b94aad8a222ab428d457d94a215f22d1c5a30bf216c422c45bd8baa16f2570c4cf08d115162ec85450085165e2cb80428b7716ec2f085ee95bf0f3c1e9814e95bb16742a8c5e50aa12b6e1fd8aa295b302d4063488195b21044209841511012b6656c8891084a22a256cc427085621f256bc8830862226244ec89f0832221a43dc41b083e21ea3ccc8551082109c41c45d7807a00fc119427184da09c43cc44fb8bc2175c27d459f8bb2167a2a5c5e50a9521fe56b887f11392b5e20d8431111d1b8637086df00c11bc637786f100c1151e02185470b41165e2cb854495ab167c2cbc5d90b2d1c5e38a871700c12b4e0568060820703b403041018206005c0804a7f89ae141453f487f885621fa568c233045e02fc07280d0959f1304139851e954b138c5524a5789b614ca2cdc5e10b3517de05980608af316042bc45c58baa1712293c5f70ae6144c29384f7048128ee52885e883ef13b40ff81f68513145c14480f71476090c2508a56959b0e9420883ec9597017c10c4a3b851228ea2d9c5ed0b6516462f485f90b212b2628184cf0a492b1e055809095330b5c23445a58b4a2a62562c3d504652b0e2a380428ae316bc2b84ac1874a0f3255fc5410a491726264852489471724251453b8a7617aa53ec38909dd15062fb85410bd229f255ec5410bd2146a55dc1b109612ae628a85a51532168c2a085e90a312ade2fc85a2953314541f883ef09322a62295c5130a552ad61728a368b6b135429545a58a2217dc2fd85410a7617a42d28ab48a7b14f42da4ab587e2125428c4ab3817e03fa558c29904b11f963fa81570fc9085614c82528427085402b8212955f0a6c29c4323819e08ca190c32306420082556ca851557144c28184cf0a4d11b622e846c955313741728476954f0c6c5474aa5853e14ca152c2a50a65171e2a085c7094516a629e85a8954710ac28985190bd215042d185f70afd2a862f685a4863b0c7c18e8020873f0e7c2d24a9f803e03fa0f6c1ed042d2a7623d846a9537170c2fe4a9989ea149254bc5050862149254ac4ed152717ac2f685ce952328e42e64a8f898629b2546c5130bee15042f483ff0a312a2e2648a898a26149a0fcc08d03620a740fc4a87819e08c2542ca770bed170e2f085c2950702bc10b4a818532094253fc515034e0a4407a8a4f949e14b253ec51508061472292c5130a4929ee076823e94f3168c53bc5f90bd129d604b8095002e015406845478b96151a539c2c705d129c6017818f02ba05a203dc02b039201ea537c02d01d20182536c1ad096129ae26e831b096129a601f819300c1299e05e80c294cb02f407480c294c70c14530c3630741297e020830900c129760e78a5894b7092c07e4a59805601ea2c4c5e50b11148628885730aee150429e85e90b520fc424a852094af13e41f94a5586220182529c4e5070529462fc8572873f14ec2fd4399873201641cf4a4f8aea0912526c15710bd292e06783d89493154c2ec854c8aff144c26a83190a4a13d41f6453f8a7e15fa523c4c104f2146a2bac5fb0bda15d2522c21b0481290e0d882509483091424b851a947f0c342474a3d8a26168c2d285410a7617a42fd85190926149251dc51501ee091251cc5f90bed28de26f817508ed122e02a805b04311226244805f0915) (q (ReplayFast.packedGroup 6 0x7ec25681f490fb1d7c21f887c943701a452c4a0f896a2cca43fc87f11ad25264a48a1b06aa283a5fbca39152d05860b089bc87ab0f540684bf58aaa03225f9c02905ee2b0a5e9c2c305de0b3a254c33900f9076e0588bd283a7074c25481da8b0b16141f14bf1868201f25f7c33907352fb621d8ba081330684030406380c602640434beb827e163a5f4c067015201f2318c6330c6201825f3c30f07d12f96004801100c12ec609d8bb085cf0c3c1b183cf05cd01b601c82c3160101ae035806d09612ec61e88b42831f063c5d84065826601925f1c13d15fd2f860e582129687039c5a1436186c20db42584bd5861e0e8a2c5c2ef05860b6416785830b150dee1be831b06f62de42728bd48bc3097414385e097bf10ec52041f383d607cc2584bdd878e031a5edc30d0921000e2c08ac300060b62038c07103d6024a52ac0b314a923e601482f9158517962f288f9021623f25b4c09b16d12f6606980b50189215e23f885697af02a45eac067011d0766017802b03b12f4e19e807c97a302ac0f88216979f019c0494bcd8aaa031a5e5c05700aa08fa5e4c05d00be08fa548c4b315212b760638add07c52f1e23d88608fff1ff423e87fe976b038c5da4bc580fa005c0614bc388220e941f74bc1888210fc1878b8107412efe18580b106720e8a5bfc0b116fd2ef6058839a977710c43af4bb9886e21f256bc52311022b5a5dbc1510e812ece079881490230c641f8470d81660e8233bc4e1088214e2339c4c909fa2a222a3c427082a204a284c8110836205201bc035006e249a237c54707c50bae110822b8186248a01bc039128a00dc49982eb08de25541158a71127224bc284894b075e0ecc4a18bb312450bae01b893300722514115893905d60f4c4a58a710cee24bc284895485d724e401b893300722514175894314e224bc33b89550a12117c4a5867307662eda33bc19506121232284c70d0a12250c33b83bb176f08844914bb58176030a386c50908be1c322c2c5850b412ece110845f0ce52ec60ae8166975f02bc52c44758322067c23a45e3874a178a5d6c1b504a12ea628283a517512eae5868524974f0e945d34ba987f62c522f3c45d0bcd2e9e1fd8ba58a3229e453a4ba38a322bf42854ba189c214e255ec50515792e7e242850a88c7087423145af8b5e142a5cec50d0ba3161c2e84b9b94f20fba2bec57d057d2a4626484fd090a2a445444b99896a146a5cbcb8d0bfd2e465c88b93172b100c3e04b93896a14625c8c4b5081214622eecb670bf9118624284608b5f16bc2ee4b8f94722a225c6c5ad09d92cce132851a95232a442754a4d949a23122c7c0670152296403e8091011e156618d84e516650d3e25284ab06910d1e1a784a7068d05c623381708703163c2ac437d86fa0e025c5c4db0a712e262478b8780b60fa25c2c2a70a692e0e05983a2970301541f44b7f867a0e8a5bec0b107412dbe5b783a2969b016c5a64b7b89c614de154853696f31294255834a9667130c5994b7780be015c1d04a95896a2a525bac0b30742017c10b4b73896a09bc28d4b7189be05d42394b6f86620cfc2584b6d83420a4a2b0c06900f915262a4856096c32d842a6409180ce02a40484b6b951215d41204a95952a14625b4c12701aa019405b854d0aa6031a003cac3008615542c780c9000e0b625b3c5870a192c7e2138b1e8bc714041f084110795176e27e850d0bc6176c2de8a3908c2124c54445bb8b7611825b2c4f704812d8e074823e80cb01940434b618aa60312175c30305d52d7e2c385fc82c7056c0b14b5d835a09525adca850a3d2d66542851c96af13740b9847696ab01a407f4b5380de03fa5a8c0a901052cfe14d8b3f16812d3e14d8252969b015410b4b4b852e06c412c4b4989ae1f0a5a3c4fd0a512d160ba8232968702fc06843ed89ea12641f64b41853614ca59fc4ad04b12cc60a88b30965f13f459742498b5616a42bc860104912cf626e82e508e10a4e189849084930a4c2958529093613dc1244b39852a2ce259dc2650bc12ce626b852a854b138c1524b3789fe13ea59ac497048d2cce0d484b09663054c4274b2f8a322a142944b1989ba2c6224ec49d07d92cb626085188f97135c3e54b2b947a1692594c27b0a392c9e18d8444964b092c0804b2389ca12c2590c1ad04a1165e17f818d0727165c1c94b1f89fa2c5258ec4bb0a312c6e0358a5896330b941bd453189b614c258bc4c104e6146a58aca3d07da125424c8519150a1492589ca3907da12642924b1188f20b4c2384b0f8b520fba586ca850a352c2e16382e69613146c51d8242960f136c23b8471032a1242582caa107d92c0e13d851e96030b3c2bd80428b3316642ed4aff80de023a57ec53b0bb92bee23e850c95f303a40614af78436090a57ac06f012d2bce53c851e958f01bc5634af180de0242577c3f9062e174a576c4e30a612a361fc8a8c95c3101456cc4bf0a312b4653c851c953312fc1ff8a99159f29e428c4acd879e0fa254cc3a507fe2a3618b83ec94ef04a44934a7586320fb252dc3e10a1529160cf848e9483138429847cd815602521bec4ab06f90bae16382ea8bf300ec3e645d78bae2b422f6c5111481179e2838a988aff12d45464513885615fa269c51309a5179608989028bc3145c52245df806a2b622ecc45d15c117562898a768ba7) (ReplayFast.packedGroup 6 0x208a16dc8811139066e23b819b08e503161e58ac105b60e040624c51890a11f442f4a5b8a02296a4ecc51718a1221e4ec845f137d10862108886990313741728c59026e0e0a625c26105162c32158c4c909fa17c42f785e90b5a161c51c84ed0a1a0ac43394b9f89ae312a589cab716252d9627e8c4f16be2e7a5abc4d70a492c6620480f5082a1692584c2e518b22c645ab80cd0641126e295852909362d9227bc26901e22c3427b8b0898ff11ec3c34c7d899214aa63dc47b09a131e625d8ba486130e342be419b8612066c2484ba389fe12d423f8ba28adf2b0c2b7823c81cb0c6407245dd89fa17746274c778be216b45b04c7595262b8a46ec47f08f62372567c36909612a3625f83f909ea2b3c546409986220262639c953024e2672072c4d501c931c620d85050b9116ce1c684b508b216cc28c4c6f880631a2636c4fd0a492066067843d011a0a8c0a748099032055c4044c6b87520d3a4f2c1c918010ad615a89e4802f005c02a80c2964706c45914c69874a109453a4c6781ea31961fe84131021000656e800108dd137e14784de975310545d4446d8a0611b20a5c14b0156053a2d3c26304be1fa224fc5a70b5613ec2bc849f048d1ff623f847d0ff9318e2428c6094a7023452945d1896612145cf85d118c3132c1c684ea94fb12dc53e4a91899213aa228c6730bfa161c5488451173d2b7606c8adc82bb05745ed44a3897e128a62fc0f5108d31761f084588c0715e430185770b520e94213852d093312641fa4c5b88fe134218bc401062d316617283dc98af107c1c6845898ab125c5864b7981ea1da21a6c4a506992d4e09f8b52869b2de41a6830b0741314e26484d511152c4618a84eb16220d6a24ec5ef0bd213ec55b849c87370c441cd4c51834e171a2d7c4850b5e1182627c4fd0b910e7e2ea839f157915d62ba8672844b086c1124c4d852219ca625c295151125f6083897c96d70a4426b81a716d530662358c19184d171e26c83150b8d12b625681d688db133c2364c49884e1d925d6c7af175a05da605c5f3165122fe0d382468493121445f40e381c6302a0fac08d03e903de07b842f04920fba623c43511311e963d282010f85311613a826d0fed2eee1518c0c97732ee421a8bba97732ee43b24b8f971e17a23d8c28f0f6130f661e8c45086e10bc4414c45917210b44484c438992151a0a5c14f029601bc04947a9851e1f1a3cbc12f127509ce13987f704d61ea2139c26f04e61e5a620c4fd187f135c147827516b22a2261ec77d0ed210ac3af4c3b85160a1c3e442118322084255dc4e3157530e64bf8111123930de21f8534986b0a9c2994c2d985a0962619c24d096110ee43e875f08761d9243ec11f088221f2618c31b06911e3e10382050f1d30be154867688e3136c238453789c614da2bec205185d08de11b857c8a6f10fc29b4c2f899a13ba59bc0cd0181117622e8b36842b2ac410a8c2d835a0a0a12ac1b1053a0952251c315094530ae01f804108ed238e26388e2985317bc28e446b898e11fc27f846a984f11fc27f850c984b0a145f64251853609422f0c1ad0bc1141e22e8506968b0a8c5a24c23850e069c1224c21819e052260fc3f3183b12841224c1b82ea08ba283c50709f530660b68235045d305e017802b03a501fe057807e921b24340888966982b0c641fa4a7d899629f2471c47f09d9237e2708aae91b7238c46d847d11bd238624288e0862f0c5c1f94c13835a095a041c0af01052a7e25284ab06891ebe14b8a428f27006c54f45398f2614e43d742e380820b8c010416184d60582608c19302ed1f3e0588a1a8f27081c10087ce8a7308143c9425184a212b429c459989fe131c23f846b0b321432607c49507e52c160d8829d04b1039655e83a5084e2c142fd408180d20202068c0e501a130360ba8b71045e11e411a850c89bf081426f4c0b817603425b0c4cd16c12fe60b9815e973b130c1a64b97885e100c07985a49683177433944df899212cc3398485172d09065a084ad0bc107de26f8b7102ea11e40fb401d8bd2126c12040198032007407f4b33973a13b213cc2790346080c5238569837a15a42fa4b0d961a2a2251dcb3314762cea5b7c0b116dd001e01a80068b0b0be42c24b81825a2e02036c2ef00d9000e01c8002962f12d458b4b61896a2fe2099c13316c1151e27e8baa8a13151c2844b8986262e22604c30b07352f7606c8bdc82e306040b84afb89fe2bea0cbc0af032d2f6e0cd81688bcf066c5ed45df861a0b420b1c17b02c51186259846089a313442f345d981a6177a038c5030bb100de0558070806700cc01b4bcf81522f3a585c2a70ced0c0e1818b0a94e70c0c5394ac589ca02340fe457d84ba08142be45e1853609422bec2870afa178251bc5790bea1472120ca510481125e249849716d5067651b81751589040e0ce8102832f065c0e3821897eb04dc5784007800e000c0008bf4980f017c02c821682cb060422f815b02c901ce055809300e201ca602c13f15e1300e272837e980302bc50d4bff81562bfa5fec0b1067a15822b5cb070911157e2b5855e94ab067c52a44a9816212a22c2c585059d2fee27182a90a652bf6137823715c62bf457d45f9815617e258bc207162e2a4c2774bf9840a13b25c0c09b0aba15340ac828f01112d8603280b716c107ee02c8b8083eb))) (q (q (ReplayFast.packedGroup 6 0x88c11082c715c50f3605c872d09fe2dc439042c5809e01340288053090a1c5a062c45b09f502e646a80b9185e242a05cc5d111aa013c016803100a6184429b8b7b07d2103c1de83f7018a02e436a86c10e161ba425d8ba6818b1b2c36c86b70dde0e9463c40b98c222dec207853701721aec36883e10b661c1a05cc51108b62c742f785e90b36161c55b86170d5e1acc1f08501074a296c2f185d3079a13ec243847d058a035405c80c48c2f2c742f885ad0976318c4a686e48c2318a430b86110c36187c1fd84bb163a17c42d68c630c49174646a862d0df21b0c39485370dae0f8428087230ba21c424a6cba70da5245e25a8706921b0e9407a83ee921718340ab861a91fb12d428f48d582a21a460a9869091a723f40848958919b03744b6463d8976130431e46a38d4a1054351466f8cf219c420a866e8d6b00fc01d84af095607f2358c6b10c2a10c430946b1886a10dc358442b885610bc21b86b48857184c2158618918f02b4463420b84160562463c30506ce0e7245aca410a620bb2231c485099212ec27e85c90bfe151c2ee85bd08c5229600980c291370b0c16c489785ea2b0a42ec0ab10b9157e0558c0487230bf41c88ad507c5082e2af820a910b04844424895878e11ba442c0b715b921ee0d08a6e90ef0d4420f8c3c90eb225c3dd889490cb21944418403111d219620483fd1109218643d8ad68e3f01541d046e38dc61bcc1fd871e90bf100c1fe840110ed101e203840910e921760f88be2903b072410947bb88fa11ec27b453989da2a4c5cc42c98a720b244354599918611ec468438187022034134887086472f9452c42e389fe2bf20fbc31903ed0b263dd82030f410846435815711a1064e18783a081f30c8c14c8a870326084407c823e84d7043408c8906836f045408c890081f31fd414c8a870646033c07681b701f603e41714211853230dc164821104d60a641918a8703262eb412d82351092219443884030a3a17bc2c38afb10b90b26108826b05320c8c5438193019e21bc11f843f01da0f62135c2c906460a64543819302da033c53d83d907b6103c169826a88db0c3c56942c98422217c14c8323150e064c5d6825b042208d4067886110c613f426484b51732151c2f7840f0b0e143c1ef83d8858f2d9c2f742118fea0c8c14c8a87032608d40b680cf103a017407680e9036e03ec07c82e3175a226c12d824d058e0ef41ed83d905060fdc20682d3081e10f426182c9096213140ab821084d72b2454d846c8423084413588cb0b322342135c4fd0a4a17fc2fd85c50a7611b428e88c8836f0a6454380e901da1fd41918193019e09641358b37036e0b8e0b982e307b5226e21f83d8911b0a3c10289d690cf28942278a3090a328ac22b8a2484d72c14135817684a730b4129481d86460a645438193047d1ebe14187ae903300b4015802f12ca044448547f585320c8c5438193009e08fa3e2c45508a6287a3d3c201040e196a3bcc3a5163d19ce510894d06aa2842301c9470bab0d6450645cb944e285c1aa89528b57246c4d7810f12f50ac626a8c6c855b136c61542ab896a132427e82b10b560aac1568b328b570ac425a84c909fa19cc5a085ff056e2e32158c4b50562146a2b9c27b1731149e293841b084e22ca293c8a3082a226a168c03d00820f72163c3d907b629cc163828304fe0b441b98aa689ef06a40ab886689372cd4581449987fe2b62216c3a5182906a60d488b484cf0a2c2138505074a097c07a83f50c0630720d4c1a911a507de21683f08353100c1338779035207dc4528497887e2e12133c211103a214413084970b52100c51b8288848f15cc12341f7892e16a455141a9919a2354108881d096a13240d487a7034a099c428828b0a4d06a646a84b5042220743fa8a0f04ca17c42f485eb0b5a28e43e281a910a2132425a8211103a0a2c55584f703ee231a24bc8d30be62334108881d141e1fd20fbc1f705461de2239c5a90c0216ac2bc828b093509ae0da8258842308441358b4a8423206414c87c50baa1e9c42882010422275c108826b1356175412c8109036e2ebc48b426b84d622d221dc98f024e24ea135c85104d6235421d82a1155910ee469885104d6235407785d50f4e100c29a840f0b9617a455b83ef092e0fc41d28319087509ae135842f0ef2109c452842b111a103c10885d50f4e234c13e840308e627ec12589f488e7234c10885d5081a0c6c64088c7099e140c5c78b2d0f4d09ae135840311a509ae108826b0bf62a8407785a511a509ae2da852b0a522b2444684d70a0a231c3e28ab511490846560821084a328e455b83a5084e126455e421188e6214414285d50f4e0774146828f04021de446a87f504d62b041298251027608c41198bcb14ca084450d890c95831754141489d874a109c2828b148bab234c2ea88198ef2054442845d58fea09ec0d682991562214407788b5080614742f48ab714722b0446a85d50a262294446889d10321f1244ec8b5080614742f48ab7187e0a3c27a8c0f11392b065858535111a103c4084497880603cc24b83f107de0c641d2888d17da2292556c1510ef12a8e6348b0b1119227646988b508062a8c4468aad13f6231c20684c314d5208e51c8a8a892f103c2168ba1111911ce3d787c4879713e427a8261003b0a2c24b8c55003a146a1c0c25f04ea) (ReplayFast.packedGroup 6 0x18d431b863916e617c42d683090c7500ae05c800b0056196c324864509962c5c1c6865080570804015802d04f21a52016c201005613340058b1704f21aec1c686ee8057003c05c804d00a2085c100802f0d2e1c1c3d3828302c1003e05c804d00a2085c0d183d4801b31dc5b9400980160024344800b0172002432486bf099a1b0c25f820116e608142f885ad09de0e3c35b4009817200ac32d83890996198c25f8315009a014c0058325073a043c100800d005e0144004840f006200b42f885930b5a0d6c27582d308f2003c23881770cb2119c4dc403180622812016c4bf0a3614641968226801f02e422f8654801302e4015865b07120134029800b064a0e74087800f0a620ba400485d5144d002605c8009009a002c04989468057013c01583870de900ae0278723097e144426c804d00a6002c192839d021e002405c809300a200ac47281e315b217c42f484a313b2085c34189350536078449e402b809e1c8c25f8511009a014c0058325073a0214312802b03ce07a401685c70bd21264372402d81720134028821711dd00ae39184bf009a014c0058325073a043c100802d005628ec34182a1122a04444ba404f809a014c0058325073a043c00480b9012600bc1c481df009e23a4475892d010a18b411782a7138508be25b81e703d229f42e385cc809f013c05c804d005a014410b869b040a25a2027c201017201340288221009e085c34d820513a1013e0278051047d077e1c484b7009a014c0058325073a0804016802f006214440ef851b0a32089c19689c5044625da113c02d005600bc47f82231211078e015803112820cb447a41df871212dc26c8315009a014c0058325073a043c00480b90126080400680510be217a42c985ad09de13ac23c81e306ba239416985c708e2077c0bb893083c70e2425b802d005e079c0f181e50b8e23b447988e711d2089c11088f08017002c087c10f0d3e1c9c39780b90cce08045b985f10b5a2d8408787270d3e02e43338205009a014410b802f0062221c38a400b840202e4005822f16160a3433186050ca219141e6826f16e617a455b8a5109ae2fb4325864d07f62bbc14486470346190a26bc0b9051a08bc322800b03fe00ac01783cd03a60afe14d827e851b002c117820516161a44306422f89ae1a5a005c00b0d2e08bc1468201001602e432284b5050a28ec14d867a851b1384299422f8d36002e585800b0c5a055437c400b89c2080405c800d00a209bc26b84b516e617c42fa85ad0a7e0a3415f8235161608bc0aa865114762d84005867e845f2dcc2f885ad096a02e400680510c0a28ec5b0860b001711e4117800b08e205da146c2850cee055c05c8651051a186a26bc6f5161605543124201821e19e41008b0b0cea02e43208669040a0134028821700a619b433883a1071a276a100c2010c110b5e1c682d714190f5613f8c168017013c00583d488b70e941f943d585362abc1ea8230845f0a6c11743cd81721e9c10286348403054c338410f821e1ca434d810f0e46080426f8710858f086c5b542018172043c33141d984ca17aa0d1c0b9009a00ac0178051098606b410b81d4821f0f342f48a39156e068c26480b9021e194436c8abd172e1b2c30d87f50352313433f410f834612d40ec810f040219f413485ea84030f342f48a3903462adc20a8b19189e1a120ecc3cd0bd228e40d180b903b2193420a85c8821f0f342f48a390346043c27d8c4f0401043e0d1805100a6124422d82c7079a17c42d684b5001600243fa80ff07562064087845f145e115c548445b879a17a451c8ab70346013c026805100a61bc436f8c71172e2c64368861f0fea1a021e6c2c707ee2e4c0d142c78346013c026805100a60b1c19283a309220f3422d85690351116e202838f14490b1e16381a30d5a19ac35486a308c50b1e0d184c90a46013c026802b006201440298347070a0e8426b84910cde14dc163845b0ad312143784537896a00b401784eb130627242e782230a762e6226bc04d00a600c4015834707420d4401683bd07be013c02883e909220efc26b8a351412298c2c58a1889af068c027804d00a2014c163845b16ca1bc2100c1a309921b5455e86e8834719d405c865b09ae068c37a8ae10bd228e452885370d06080436985050b35080605c865b01f213dc31284fd173d076605c84fd0cbd068e0d186ab0cea18fc2618707097608040ec84fd09ed080605c865b051e1a5a0ecc0b90cb6135c51d8b0d0d06096c0d681d8834702e432d86750d2e068c1378a47040215a4383459b8836149229bc291167513fe2e48a85172513ee27d86cb082a1b1a27dc41b084e1b62087c02d005600c44bc8919021e26b2243c711090a1c8a1e6c02b006224845048329145106c60d88b4b156a05d456285d6817302e41628479058e0f34388847d16e21c721e6c0b9058a0b1c1e686ef090a1bd21e6c0b9058a0b1c22d83cd017211e424384bb08fa2b6c5b886bc890f02e435d891715b5116e1638479079a0fec3bc845b0da21c1c59e847f0e05116e23c848508fa1b4c59e8a4c879b1b9424286de858f11e40d4870b0e520b1c3dd8719167a1b545d486e8858f1ca438584bb03521b0456d86e8858b01440298491005a260c0158111124102e6016802f00a2014c05c872d0e4e0b1438a8491079a1cbc33c89831392)) (q (ReplayFast.packedGroup 6 0xa6c11844bf8ffa12143fd42cb859600820f1c2490966121423f84b5115622ec0f188928967237447088d882ab12641248155080912a61e781fb14c5124618984910ad6016c25144998932215c42d448b891607ec56583e8894f1cd41018730880b10143c1847f0efd128e1838acc893b1dcc3c287830ed61dfc1fd8ba287ff1d5c1ff8768880b121463f43ff87fe1dea1fcc3f9080a1dba24cc485178d123e39982070e9112360d487650a0206a42d7877288e7036c2394487926e049c4c5447d8242262a096c12d127e049c4c8447b81be2332124c24903510d8e01d836288ef251c093899688e7037406a8956849311fc124446d89e6124c278446788aa276a22fc4b50a7111762dd8ae2819307fc15d8ae8816b02d4064442b8f1e10aa117c035045d11464cf812712a900e601c889688571e7410187b6884702c41d14421860e0f4c07383e8883f00a45804417882e108203fc1c700fd107620e81170bc9107648188d2881704240838900880f048c0908125124900161ac8004870f0e1c4da43f587ea05440ab873c87eb1cec0a987de87e71ccc0ab873087db172c1ab835312890f5e0c28189137d06ee4ed89c713ce06ec4f8435b88260f842d18c6886330e34265831907f60d6c2c88b9287ab0e9421483ee879b02f45aa43c98e8a1d4c213874687830d042b0430b81620c2c5f7439b81660e6a068c0bf01a1007610d825d00390e3e13a8b130bd214721c4c42708e6099a1c3c44f135d0dd63df84270f810d8e055806086bb257c0848900869b0c845bc8740864303c45d94315862a0c843be88a9085222e21a2c31b09ba0dfa196c10713010c861908c470ed10c862178c48863b26844d784e9136d0c5618a8423083a105c44f4315862a1dc42088766862b106c20a876285c32ee4211841f08361d6a16dc88105b507f607a81fc83bf077c20a84230eb90b6e43082db1171091614d8534834f069c1488244858b14042e1858708ba11a41e0850a818b086c062417787c2296c23f817682eb106c21388b6819705d4065421d86c6110a0ddc1bb056e08743ca42b5899e13243e5428d90be21cc192840b058905de052850f0a1605dc2cb420189fa1414281828c83fb0ad420a8b0e836713d42018200835f105415a85290a5616a41f640cb89ba11dc170808d054607f40d981af0042032c5a242b5882a18045a38c7d09ed090e27c8242851b1e1c07c88ac82e729240314009967a2aa40ca817305ca137461582b507ae316406680e7051a00241c14027807602a443d40258046009c014802512c623ec1a08960862312d45ad8c70861309d4201851e81fb01a407e42f189a22a6c54b4225804e0094132822485a3100c28f8a7918d10b1642f81e1116d0026004846c856b002458441038012040a14ac00914a90a3600483208513002418e4279801229a211fc00914bd0086004802080c30024030422f81b22252113c24b04fd080656883ee83d307ec5ea41e780120c3c2fb412d825a29da0f1c411174d00b61fc802c83c30ff420341df8a4621da0d8c2ef1135068e14b81b082df12ac1a641618a2a127209ac31114c101b6014806c800b04d406980b5079200145e6410f821e27f40968952821f04c4097893e813b09f413a827b0f290076282801c800f00ec020810f06fa111c003809d02ae183a04ec153000f001c08781df0c3a1a9c37b86dd007601041be840f099205842728c030d6a0a1461586f30a06027429641618dba00fc329816115521bca0b0c29509a602762bf86fa800f043c18d8161008200ec1bf84dd098a068c1a282cd1806077c1be840f06a2001c31086270c4618ac5728460800f0efc003809d0cc2195c62785b708c102760258049091a2ce42ff85bd013a1c14230871a813b2ce42ff85ad0b8a00ec281816f013a1c3a0b7c4b308f62a7427681e5129d027623f8a32800f012c024848d008200fc01d803d0cba293438484f7052a11f4509894f144627344cc85db05e202740b780d7000d0586087804100760c6c1bf84dd03460d141668c0303be0df420781610c3a1bdc32986f3052a134c2ff85bd008e0114024804b0de211840d44161821e010401d831b06fe137460181df02c21b8c2818047008a012402581e307f61b9c32786e103c21baa0f1c6650e261c9439581e1852a11420efc63302a61c020d1c4a5094e0dfa0bbc0df01ba143a09cc3c71291043e22481390856043c30e86dd0d720c640bb85b50bf62a840d18041007a049c0edc99306aa26520d1c6dd0c3a00ec01e892502420fd41d282d10d9d05de01d803d025a04a449241618c320fec317410f821e18640aa868e821f10ac087868b02aa184a09cc4490e021bb43628413021f0ff4020803b0ce5031e1bc8371096102e61a88877187a104c3b8409980120262043c121018d00162a78581010e001416c40858952076c1de405986ea0242029c0bf027216e2028c3d707b6033c224404f80b2015c247404d874a10942018ba48063132c2d6859307122c42017c0a708dd00b61c78aef08222adc2d88c5c803f25cc08889128037006c00f810480570af415a400f93be020c48e400b8aee15e42d485f507e6125428f4009858a0024243872880130024007800b0d421aac34380b90c8e12d41008b730be216b42be838d0d49003e05c800b0402003c31e802b0c7e) (ReplayFast.packedGroup 6 0xf4c14a8b83066a0bb21f6c04f061e1c341e983d117060c6c5298213039206ac027830f17061c3418d83d307a2294c10981c901ce00f40f38475052a088e1d682230a210fae25a851f0be217cc2d6853d09de1164264877c873b13242638788870f0b941a24347889e0cb41c3431382222442146c1550aed013e1d5804e832b119c4b54087816e021a0b5cadf06f901ae0588b7d08460cfc18d836900d504fe21083d107ca096c1ef83bf16fa108c1a88b3d064a0e6409f83130b1e0a343d6413f893a101451a8a19136e28cc2c583eb073a1dba047c08f18e502061b58192809f0bd409f834707da05ac01e8195017e040404080690f26158412681cf00422fe40274195976a14520b5c1950a6e04fc5da816a87db04fc1a38bb508390d1e09f819505ea0d1c1cc83af976a0b2a1ccc0bf16a9065609f8195061e108c1b2cbb5053d065609f8421061e0bd41b28bbf16fa0654176c351064a0efc59e815505d90d9609f82f5176a0b2c144c03d017e006414483af173a0a0a09fc3b3027d0a4e2a880b4827f0bd409f82cb0202092c1cc8b6d046104fe1d9813e83bf2da44aa413f83be0c3c165829f06622df409f836506d20f720efc30f03bd0656244829316ee065455441df88460a7a05cc0b9187a077c3b041ed832207b21f4c0db08f50e7625d845c810f03540434199896a318205ac0d3016903660cc8166800303640004313946204944d941279312049c49941c3987a077c20b406b80d6070a17ac0f904fd0bb650c858b1411053621e837d07a605220a3c14707a205320d5c3b3053d05ce48e897f12a2266c0b985d8805700ac0d589d6832702b40c942cd8232247a0e1c1c314b10a9646484031161080e3d582030f91083e107820d00c109ae13582a5094e042c4ad42a5822609ae13584a712e109ae2538107134907ee06e80d5131907a625a8c42827f070c3e740c181820484092899c820b09ac48e81091365017e0348104800b0ecc1d582a5099600140738be707d1001602f800515da132a048c3131489023e097812b124d0016047813f03f600140f4805f059a290404842cd80be14c4244847683f7017c52081fa83d30cf40f441fb827e001417a808f0122017c29882ed0599001602f83e9061e22d402f8a4107d20c3c02f813f03f6023c2988091073a122419c82cb020200140dd824b0a690fa602f853117120e6629c81150a6d0b3615d82cc85eb0cf41cc42cd8e86055c3af42bb87da180c2e54005800a25fa0ddc1150915001651989df12a2266c5188a150376028c002413f811e017c2988489027d0a7e0db8c388443043c202413d827a2bd210cc117022624020ddc2fb05ea27fa0b7c4070183261c09589b4811f2e1402fc3b30182023c5f580c1011e01a402f816f088a07ec2b0810114b21384553416f8282295c5c4405f8756017a0b5c1150a71017e14f808f018205bc593805f061e2df427082cd0f9d017e15d852f053e05bc593805f03f603045d88445164a0dfc25180ed059a086429b816b044211dc0dd8455091d0b362618a6d02010aee0b7829f01822ec41ef8a570af20b340968405091a28cc22a8a28853f03040a08bc102de0ebc2bc416f818207ec2b0808e827f0554288408f818205bc09f806f03f6023c552810082df124406084d902de0404279830f07d203b42548b071762148c096824b053e132c15d849908a1148e2028511924204444c1416f89b22f0422081fb02de30d2274c569022214e226cc1e1081a30e223bc451090e13a423b448b823625ca15dcae90576121a233c111121d08864b5846704421f7c1398ae8883b078461c431d839214b2165c57d12fe04344af42b3820e044c4d441c38986070c25841e3863a14ac28841ab8566274a060c3b30a9e07ec29181e3088a0c6c27082cb061e12a41f480e7083a2efc19f80c10355107629181e3088a0c6c270841d09b20a0a165c52303c6111416583ab0a7d0b2e2658559091506ae5b7806b163606ac165457d820e04544d9434989860d2c1d483488af32a7c29941d78986075a0f1cbc10a46078c1d883ad153e30d21aec35d020e044448345779306041c4db41e3854e078a0b7cc6b02dd078e52b8b8908822fec5e0840f09960c745c483df03c6041c4c142b983e21f32064c0c915d20ae44e9456b93ea042c4d94569921e2484274891a8a470ecc291454f8096011c1f445398a7225aa29fc491063a043429b4539930613a44bd4537944a277c2748a32810707240414123824624ac093898687ff0a942df41238246048449343f987fe0fe43ac83fb0ea914b61098aa5050114ae083896b09d2260a23ec47d134114a64bd8107135d148e206851583c225fc08389b28a230c74083897a8a1f041c4b5450384b20a0227dc96b020e2682279c3ab068d129e08a811b021a2562183c307094d0fce5eb841c860f081c1f9428d849210242594223860e12620f0c1e1051908861108223043e26ea0dfc1cb037d13c613d826d04c6202a276c4b505a1137e26f8157176d137e39f8153100d017e02f8b8689b32a3c13f44d7833e0d8a269c26304f6202a268ca6704a609fa256c15102ae18720f1c4b303c6092420485b310e9041605e8104894b1294256430782ae0922176c30705d90d1e1d7834689972d3460383e88697130c1a54221937a273c1108966898b)))) (q (q (q (ReplayFast.packedGroup 6 0x14840b0849a850f0e942078b8b118a141c61441b789fa06da136c28704d9080e113813f04050b3610182cd114e097446742cd89fa147451e85e90b4a28e462788b2840722a446b88b90a3a0e945cd41f983fe07e41014287850e30ec3d8410792e6041c4d440f7885603da157c4c9169109462828abf04a2124c2f48308853b226420188a684bb1414264839f0a4a097445b4295922604644fa41bb90722154218883082e706ec0b989f4851b27dc0898980836b26a4159810d12e60eb44fa415f836a057a140c8a311a207c4140428985b6228c46888cf1166314c2828abe850f201c42a82910f6d0a0640d88b314fe1f0a139c403073d09b63e48855050e2082132c5991195097625a8b5a844f22e407a88208447126442c8c5109ed083e41d820f10d10886414884715de20f210ec05d0e3d083e4138a991085083641e880304ca1f6a094c9fd025226720fec77b08061da20f8c52711a107b61ba87c8810b01a404241eb85c222a43be84331121079e3df87c70ef21f0209fc13f11ad072e19b8ace836f1404454419f8436091a0c8ca2b13360f1c50a411b822e046c48e41738376044c4bf416b816215820a4c1490fc616a43008c70818b145c062415589920e7a0a4c7dd15de1f5a0a3c7c510a103ee622885304f61f7a063c09d0f3e09dc3f3401d803a031c4fa80fb0292051c13989f4829306b40a48a81088d05260d68149146103ee51589f5089a115c5188a25088e110c1b4856b022e03ec48e80b114b22a9c2b0414f84e6051e429827d0f3903de3d2884e818f046c07b801d03c202ac0a380c70806043408c87a3116626a4489820718022752063c1ad018e27dc0a4ca810629031e26181ad13e6037c19284470886031c1a88aa712760da41b9809b13e227bc1c883c7131e04ec12b41478156229c45b88d7084e27dc573810d135205044f58a430f5103de0a38409029a0ff413687f0803b05544fa814901ee00744058155029d03de00e814902aa27d407b825f108d03de07b825f107903de1c083a501ee053c62f875103fa0e7c14884cf09aa1ee443180cb106505560a4801d02aa0ff440b4155803a051c00e814904be05361fe88468293007420489f5081205240a6814f94560abc22b844d13f62894518821d088e110c50a8141028605141a8899b078e022a0a6c80d100a2ea44014149881209a44fa414788a627ca09fc4031171007600e80b313e9007605980ab003a04fc40f401d803a229c45b838911ad0076201801d0fdd04fe2018814820704344d4401d9132007445c40e78a122082059c0b304ea201c13287de8167207c3fb825d10a502ae420840310a5024e43c8401117101de43c80770f55020e041823081231cf43a4877b0ee60b8c3ba408381da2f2c5e48279046501ee01d804106f901ce2048b2880d714742f48ab71472144a027c31312dd00de027803707ca0f9c048803b00d60de41b8810300f501ae02783e707ca024401d807300d6040c5ff406b806e013c1f383e50122135c055803b012601cc035808306de0ddc03d81eb0291020e02780b306f6020c08240b387520bb42064091806e013c039806b01660f3c1d98091027e0a7a048c3a9081a0d1404882ec8167024c01b8bdf009e01cc1a8806b03fe0efc087837d07a60b94048839d0166077c1d989e515ce06dc54a40b386fa0b94110409380e62c941d983ab0595022e4a8899b16d226ca03dc1bf0425008616f802080e700dc035804f087a01cc0b580ab011a022c10b821300f606440cf8aa90126103405981e1049228ca049c31b069101ce0278037087a01ac0aa8073015621745e881ed033e2aa404983ad0209024e2d58347081609244db4073806e01ac113814c806f024c027803708920c741d983ab053d00de04983cf009e0f9c1f2843f01ce00dc0a2855f06c6140c1068475039601ca073c093023e0f3c1e8804f00d60efc0a7814709e610340f083b301cd053e027814f02ab072440e829d0501053e049814102a9024e1f383e5009e024c0b9803b057200dc563814e82e7024c027817313ca2c9429a810f0172247c166811113020eb45184173809e05540e4828282ab0eac082414b865a26d2049c04f07ce0f940b9803b0156024c42e8bf50296040e10782828127013c1f383e502e601ac0498083020501ce2738072812700dc055803b02aa140c0e48349041e0c7c0494155815607c4109881d02aa024a0b9c06b009e30844f2817307ce299c26c417393ca13ca0aac31f0691053e3e68149841e140a0a3c9e5028d04fe4f282ca8207103408240e792a22854512835502e502ce43384550896289a040c4b5157101ae073804f061e1c34059838504b604fc5f68149029e103c040812d02060fdc03583e7053e299c082414f8292013c187870d027e039c12d81e7061e1c345c1831b070a07fc1ef812d029e088424e846d18ea2b9a081c1ff07be0fac31781030461053e17284dd07050526027830f0e1a04fc073843d03ce053a09fc04f061e1c3405981ed1552039c1a883bf029204fc0488b2502aa077e4cf81df136d0526027830f0e1a02cc0f68aa901ce10f40a481e786ce0f720a4c04f012210f40a489e5044606aa09fc1f106da2f842fc40e7809e039c01e81e707a611d414a830f17060fb420383b3027e0a241464407809e0c3c38680e7007a) (ReplayFast.packedGroup 6 0x20f43d984c309921f6c07b84b503b22afc4018201035a29aa0bac0c70506040c423886902aa03bc0ba80f504aa202a0bac2130f222752081c4090622040c421415587fa05520b6c7d104d21f9a0b0c837107a209441d84150afe2a342e44149883605241078c710bf62a8429d8573044104263d0886b097210441fe87e904ee0a0c43888fd021217a40268ab7101a2f0c077825481f703ec438414f801a053c0d688710fd220fc424886b0ae617a455b8ab101de2f0a0a7c40907fa22f209fc23304622f2413c41098506084c16489d48207023441d40fb84f609d43f440f784f609d43ed406b8282040a018c40300d620d43f48031107d01ae035808d1059039e48981091351038625988da80e314142018427074a0e3a005c3cb0516002c2f68a7900e1024e13a806a80ef2d64158406b880601aa038c243183d003e07a8403009a12541f8400d801a003c45188cf11661fcc143840300630e94212809314e9003e0078077006223240d4800d114e0a84585888f18b617045508071018b03bc129403180ee06a4006800f096a0a8458580311726146c201825b04fa17843d140318be217bc2e28587183200c203bc00d001e0a8452b404d8a3617a455b80f508060fc41f784a109f2091a018c4b5037622840268888801f00340d480b3001e0aa4018816080e301c40734031816600345858aed081e01dc453881f0fee00c445b4077801a2bb42078b0b016612d45cc80c50bde01dc2c38bbb09ea140443e8899053a2e92007c1a9054e2c2c0b0800f114e207c3fb88b700e200c628083a5043603d40f680e6801f12d400780c500620382062c7ed0fde01343f54031973217a452885ef0ada17c42d685c5099a12d410d8225117e03d444c86db0376220c2808b8b09b6103c01880fb047608e407b845f09d6029c1c580430af622bc28085f10b7a17bc0628461074e0b3a07dcb990bde161c28680f7890a22ba03bc4b50ae617c42f485c5156e01dc070c81302da203a03bc40f00ee21f444c829d01ea204203bc4b500ee01344588c7b115d01de4418865121901c616f88a6801f1efc3e082d10f790036006800f115201c43fc8215027e22e446b87ab09822c0c2f48ab718d22244077845b0942234446b87ab098204fc58185f10ace09f40fc81bd1185003e00687f9001e01c400688a9117206b403b40938b52302a03bc85511ae09ec26188d116e60b842f8855914d616b43e4826516c1003e0068071012622e446888791152103407087ab00ee2154103800e81c3235c1d288d1096e06b442a83090bd22adc070831681cf229c45b842d111d03860778ab081973044119408d88062272006c00d011a1ebc038408d801a053c141821301ee2752017c9f3131e0f144fb400d81f631140388299001a228c453829d11fa12d42f885ef0b8a16b42c381a9036e00bc61f8c0d0f7d003603881ad156203bc14c8b2101f6311404681a9001a0fdc0ba80e10ab20b6c4328c4f0bfe17ec2e2853b18b62e6406582a481c30384073888c82eb233c29382511165039e5a681c909a20a7a070c0e10f8d00360d484c3188a003416681f105b629ac124400d988a00342ac82db04ba0a22006c2af073e22dc45987ef001a1f02046c50500e206b455880ef053203ec62281e1081a27ec14781a9059a079c0f8817505b602340d180e681f701c40d68ab101de03ec41c8799109e02ac12e4031896e00c20fac21b03db145c24f41bb913222c462d888282db013440a40cb91ae229c28286fb019621fc44782b116be2eea073c8b1054a2272070cb9503cd01c603880e10546235c46884b510420a143e48a3b0ff10386038828501c2206c409881f0992141454485fb0a7615cc3e940e180e20a1407088cf114e141454585fb1542214c13388b681c3038445181bb04d2038414486f701960a02070c26900e20a1425a85eb05461efc5c88505104617a2038c1a9036e01c445486fd0dfe208446b88d10a2e12d4134851b0be217bc2e285ad0b0e039c465847f098e316c23588e3184e0b1423484eb0a1622440b6817d03fe038410d82d5014e07d42b78b610f91039e03888d7104209a410180e700e20b6c38080ca81cf01c446b882104d2234425a851b0bd229443e4822718462152038c0e700e2228c467881b037729342678273116501c607381a900e2207c404847f0556201a046c4b509922e645d585f10bde17142c381ba80e3039c0d481b703da229c46480b308fe0bc44478175189e17fc2e285ad08d601c40b682d3046a1f1c272808d158a07d425781ff06fe0e1423641a7852215d40d341ed81ce06a40db84b504d2146c2f885ef0b8a16b42c381ed005f1b2436688a108fe309c23588e300e22a44285817f01c20bcc01741ed84d212d428d85ef0b0e17c42e284c91756312c42681bb88fe01c41e1850a81cf039c37b88cf103609a414080cb0511039e0d481bb103e02cc25a84c901ce151a0ddc1a9037602cc0f64235949e22da0f6c6fb036e1fdc16387c716e2032c23c887f0bba08d460d41bb835209a425a84c90a8e17ac0db8c4b0376137461580cb03d906ee25a84c90376151a139c0f504e50b8646b84ed1121058640d88b301ea058216fc2df116d020e5d8808285bf10944474161897a228c467881b116614040b087f2850f2c2c4454161874a100c134821b050e)) (q (ReplayFast.packedGroup 6 0xda454f81230762051c04b405780aa00b400c840f001e163c59f82830392003c12d82cb176a015c0918b6307f226cc4a889df133627a404d81fb15ce0af43a7875300ee04ca00cc02d0032090400c800f00aa01a45aa80bf005a1034199834307ee163c2248b2300ea04b4590806b013a0c1c60081b680eb093c25883ab00e9006602a802d001e01a42068b55017e00641998343049630cc04180751576136c04a40758892029c2234069801e015403483cd02e501a6007805500d200b42c7824b0106021403a81470352295c0488ab302590216041825b081e01d40a3800f012e06a40a887df01f2214a03ac055005a020c14181d100ea08745338084810700b41258082810b021402a4097812e06a202ac055020a0ee41ae406b89ee1e2c3c6874d18821ce202ac05500d60ee40b64095819608c203ac35f06d230ca035c02d04960154007840d00d601d404a800f005a0154206806b00ea0a0c26183b5186101d607683690892138c5ba406b8506015420684c3005a092c126825b001e00640ea807500d60256072844880d7015420684c301de00b45538c3109c201ac2f384e9018d01d6076836916ee05a202ac05500bb046c14a4055805a092c126800f06ca0a7c0d580bd14ce299402e84c500a9017603a80fe80ab015402e828304b6103c04a81470352031457f8af109ca06fc01583f515ce03e642a884b08c6213a076c33b065e30ca072c0e50a65039e593837e818f0fdc007840f16621db43c581af0f1903160d4812d012f1ddc3bd81e90ef900b6062800f012e09fc0638bb5005a163c4d48051036a0d34206833d15d5037622384491352263c1df83510b1e2da449d40c784fe025c02d40c5812e09fc02f4097801e040204ac3a10746072c5ce405b820e0acc0aa4017812e005c04a405780ae016c5e240a786e60f6a045c0370009017e02f80e680d712ac1a583b7069d0146091801b0ad500964d183d709f60b2c206833d0a52029c1fb8025064a0d042248351088e103c0198051070e0f4424483e903c6031c1c94051877e0d44091801b0116013e09183bf06a2103419e83870912077c20280e109ee1e343c084bb165d006e0fe83fd08121dba007c00f01f209fc00d814302e5006e1d5800f1496003c027806b14ca03e400d827f02d9006e007806b009e03e400d8bcb1792050409d8a65087a10fc09f80ed00a20ba40ce827f005a05cc4f58bfd15d609b2035c00f01f2050c13f80dc80bf042c08b8906809f040c00782f500be11cc035800f077e047c027816d032e02bc084817302da041c4c7897313822ff41e080350bb206144f889ed0aaa02945f9405f801e017c00780c5001e03ec0a1c00f0772017a07dc0f90285013e07d89a3009e27944f14143801e09fc016810702822a1a02fc0f904fe00b44fa8119021a244c02f89a881f7044c4b740dd805a041a035c00f092e003c17a800f01f2032407d80ef00d6047c01689e313aa062406e80a30286213c42a880710a606a43ef81a7096a067c0d2820a828727dc0b0844b089a27d40bb89f281f7003c17a806b001e042400789a9020e04345da80c513e901ae035813b028208c2035c0fb00d6068c03580fb020e2ed4118406b801e03ec1df8109028a00cc4f189d5020e06d4035818901ba028c0a189f313ea155447c83b713d9068e0168b5d013905de1d6817597fa05b20a1c1430282263c043c087135105b610c801e82c327dc22789f082ab042c4af414f88ae25f44d8414992d604544ef407b86520e42010c07b00420df2084c0f90059000601a800081f70bd400740c781f6031c50e82fb140103ee17e80fa8207033c00740fb85ee0bfc50340c785f20c04501409d818e0274138402d89e200b40b640f788260c62072c3b5069d03161d683d8811b0bf423740738ffe13da016c25f04ea1f52007c00d02ae003c01687da806311fc5c98a93033100b600787e7001a00b4204800f0fba31bc2d485f3163a1f82016c02d0fb2003e0168031001e20b4006883d081209ec28e85e9156e20dc6328c6701de200c1508252801f01cc006800f029a211c436835b071a21a2039c00f001a01cc2f48ab718de210c03985e9156e31bc2f9853d081210641c68c5d1089003e016883304f600b4006803100e617a455b808d100220bc208800e811b1024150882f018a2f0a018c0310fb600c43f38031001a1fa45d487dc806300340a6802d011a039441b883d01ee00c2072c0fb1066039442340fb965222742f48bf7105d023642480fb006221c2016cb0b0059013627e84fe805b0034016808d02ea0132046c83f02122122016c14f029200b40068161011a134c08188691016211c62f8154829f052401684c3063600341a881ad164629ac0a78161906e20ec20a81a2829f0ad41928505083614942fe86010b0e14f420d814d029e0f84046816108b102363ee808d0fcd05860a6850503661a7434c817710c5053e436808d10890526006814f107e21bc3f48849101a14041fe83a501ea169c0fa8bc2805b0034016814902c100b6006886f107e2124415802d10d506ce20d8505165217a45d48a3916ae1ed20d7c1b316550536204814c809b20ec3cd84b90fb609dc41b841507fa20f42a08ab9035e0134077828504a6200a0dbc28313a9068e18d84c303462c8c41e8803041a12d402641a3823e) (ReplayFast.packedGroup 6 0xbcc02480df008227dc22683e30b3a162416c82c1036227b416e85a100ea000c051809f01362754489803f127501d624185df13f100f61df8049009627cc17980df008227dc22683e30b3a162416e8465036227b42d0858d014a00f41ca8179090228fc4fc404b808227dc02589f1089e06d4030806780e2033c0054061826e2ed42c7816c80970ecc04540498092012c0068055976a010402a89f6809701245da8351008227dc0258055889e014604589f0809701044fb801b03d60ffc3cb404986a201044fb80cf009227cc226801b0f2e04c4092843713d626a415c813d04522bb4064885480930d4402089f707a627bc1a9835913e2064c49d40478146027c04d89d5122624ec5f48bcf06620cfc0f94045889611344fa83ad13e500e64f1818500722702020cbb500b605b409d8398807f2d440dc8067015201fc0e081cd13820d845e7839b03ba07bc4fc8c09118e272c4f689ef02b605942a481708073278c0bf818d139605744fc402587c60efc029402380361d1c1fd8750803b006429a829b057e003c00e81dd00360c840808019016600e403a812f176a0fcc494401d8046213c007801c8047003c00d8041001e008c55284de804700fc25a800f003603c40a88841004a1f7c58185e9156e29440fb8023184a20c2020c1510f6d00fe0078ae6807b02941a9800280771054217801a806f03cc20183d48047098c57b401d82a2006a00ac4bf0fc9001e003801c8027001c04c401180c2001e01d80410046004c1be8055007e004402a8053000e004401e8419002a001401b4007800e00f6008805500a6055c3464007800e004402a805300760104011801306fa00f2003c00f00760104011801306fa004402a8047008a012402586270c621ac454b860100a6001c29e803707ee0f7c62b403f801e184a01ec1570d1500de0098023008200ec01e838d00ee02e200ac055001e189a009c00f00aa00440298015055a188c01b861309c2004a01bc05500221854313802300820b5a00ac011088d004e02a862f00260044011807d0819004e008805500a6102431386150046001c002803e8023008c02a80410026004400a803b001e006401082bb0c25008e022804b074202440288055001e0a0c3138559006e008c3034091808e004c061808b812a05ca02ac11f095a054c3494053801a006a01bc0450092012c1d18037074100fe020803d0321008e01f803b007a008c029802b00aa183a03ec0410076039c22240778272282a029c04500920774102805280e31e5c4fb406982a2015e0ab801a8073269c089811712ba24145da858f02dd006e00c800b8e921da401c875f00161dec049877d155e136c00d40398016237c3be80390eca1da4038877a8073002400dc0910351002e00d877d0e82002c3bd401b8e822bb439b81a90eee08dc39e400b8036002c3b44023808e004c06189230046044c49d4023807e24cc00a8039004624e402b892f02f600f4493801315f2248c0698047009601240228323039200ac008807d064a01044a280a3022a25445f8806d128500e647b80231272004c0888af91245008e03489230046044447b4023804601a4491803d124e022c01f80b501ae24cc0bf85570ae208f42b18047008a0044024804b064606e40b1892f14ba071c01582b71275008e0238013002a012403b892f02ce008c0e7893b043e08aa011c049002a01dc4978167011600fc01e893302fe249c06b8041128a23dc0118069124602d410f85551276071401580a100722f6c4aa408b807a249c0208945078e252c1df854e80ef011c00982ea80a7085c01540378ab2085a015c053134200ac4ee800f018a01dc05d83ad12d60654089801917fa163c4ea89e113b624dc1ab844f0eee00dc0458b4301961df44c5824b13ae2e042a98bd880a702ec06c802b803201dc00789e1089a031c1df83c51316038c4b584fb032a044c06889d500a600ac3a440c780ee2784226800f0eca0f7c1ec80bb00ee003c0638bb5126e25ac27d8195022602fc5fe80fd13aa276c12589d7089a037c1ab82fd07c616742cf8565170210e206cc9dd075a143a065c00d020101961a880648177277c0a4810d02322684487800f079901de08f80bb131611f4243812b13c2163c03b8194818f2ed406340bb823e02ec5da84fb16aa065205dc0bb017e13ea063c58f0329031606f80db13ba0ecc4b540bd834208fa05cc1db124902ae0e180b8812f0f2404b8849086a20da053c9fd0256264204bc42f085220fa04ac17500b501d603a89a6810b2ed41ae4081810613dc0798080810710bc27e8a3d172d0206217808080ef02f45a9400b81ea002a03ac12502562612005c261001501ae179822e80d3011c4524057839e036202ac1e5024d014602580450745013e3a7874507c21d22012c14d0155006600c802d004a2d3c007802500320154016805b176a304c04e80dc804b009400c8b3f0059009600c802d04a6003c00c80550b1e0094028828508922ed41fb840f009e111a012c00f00a2015402b833d003214a4016858f0506072412d83f7081e2d2c01282290246025c03581e316da053a012c01900aa0a0c0e4800f050a163c0e7802480af1034028c05700320154007858f001e09ac5da805080af00b400c8b3f00320a0c02a802d001e163c02b825b081e11241658aa7176a))) (q (q (ReplayFast.packedGroup 5 0x41dd89ec8003001c4f880010066002c022802b0006263c06a8035002627cc07583ad079e0f944fa89ef08aa0c9c161800c800f00041df800b008a00ac001898f01aa00d4058802713da00a4009800713e603ac1e783e5002227bc0bc806d0a860c942a8816b010d009e00080330056002c1d883b7061627cc4fa843d08a6006a003c2f905de27cc1e789ee800300ac005800113e60ec41d689ed13ea001c22a89f10162009c17d82ef13f204d44f74027800227cc075802b075a27d4003845513e202c4187801102f20ec44f6802900160114001898f01aa00d42a280430a9a15ec013832517a60b3c4f782c105cd009e00089f3075a27d4003845513e20c3c00580450056000c4c78be902d62ef449d80651351001e0198052800300cc005804500560f7c00989ed076e27d40038453004e006c000844105fa0c2c4f840338056002c001898f024210ec5f589a88003000c4c7801b000211041e3830313dd009e0158033004e27e2019c18b030e060401f89d4804f004c4f68039076e27d4229802b00060c3401380258876014a009c3df001601140158003131e035417c803d13aa02bc012804113c603a401980bd002627bc57583c7058622142c289a9064a1582019c9f9030e06040194045814a026c4f8893b06d6011a020c02b030a05fc01fc9c11396071c0c7403d814600f4012c3df0056002c001898f01aa00d447c8555004a114c57589f517fa26a45bf80b702420c145ee89ee804b000c4c780d5006a23e42d082f9005201ac01289ef023e016421d403d830605f4019c9c114e2272a015c3b900b9003617b82cf083e160c0bc855b0b2a00440ac8397015e0824015400b93ee01141d98003131e27dc095800b07b20032001c00300aa00cc00680e280670154001804100b6018403880528007012c4f980df077e01044fb844d007a27b417c83e30b3e15742d0858d0b3a152c0148049007e000c4f880a507220e541928be9006624ec038808d011205640bc820903ba2a0c4ea4003807e000c4f78305084600fc025803d067a2ed41de403f808227dc02589f3089a037c1df803d13da0be41f1859d0a96000c4f780491226027c03d89f1007e0d9c0568bf500bd00fe0248041127601c4031403d808227dc02589f3089a0efc024803d064a019c01f89f080cf037c0528390807b012c4f980df008227dc22683bf0092019c4f880a5072200f45f48913065627d41db816c80cf000c4f788c7007b01044fb804b13e611340334003809627cc06f804113ee11341df804905e60f8c2ce8589036227b401e89f1007e000c0d4403f86720cd402e4003807a27c41df804b13e6) (ReplayFast.packedGroup 4 0x3c00481ad04b2006400580090032043a00dc33d0819000e04e8002802b00641224013801e0fd2003c0070422007c0a980130036100c011801f002a007428f88a30bd22adc01b4023802609ec13a87e2800f006c009801f000e13da00fc00f0011006e42181571165005600984bb1181004e467815710d1000642e8000801701bc07f80bf0016029a001c283000500462018080800b01a400281531081003620180f315e60f52005c1310251002602b80058e9a00343a1800b07be1d44008840f000a00243a7802317461d2a002c005012d00463a88747080600343a1875100161d3c026875317be0012006c00b07be1d1c00d84130ea2008c2d9400b8e9e1d4400985f10bd216b4008801b004600343a18bdf0e8a013c0058019145900363a380f7033200c416984790019004e3a884b50e8e100c28c40118ea61d1c51c803b189d0036238874a8017006c20887468003002c0d681d70002103408d400b894a074c538819b09120044070800b001a088a008c003124204744c1400d84de000a005c01500e5001e20180828007000c005800715d5000e0058001000600340178011003e2fac02d4011801a0efc0018024801b003400589f30006263c000897301a60f8c149859c801b002c4f9800105fa0142005c001075605ca003c08b0003)) (q (ReplayFast.packedGroup 2 0x2ac00380170009001e0048005176a023a002c14b164a0a32000c015001e00240008ae70026001c25a800502a609ec008800d1151000600c800f001600240d6800104ae030411680cd075e021420681cf0b1e01e400d815f00410006007800b001200040478bb50732002c125816c8003092c2c780008017) (ReplayFast.packedGroup 0 0xb4001800f002a002c14b80010892)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15715 : (runProg 6 (evenMask 217) (s15715,get4 s15715 0) p15715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s15715 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5510 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z7803,Z1184,Z1184⟩,(R u14 Z2357 14),Z3885⟩,⟨⟨(R Z279 u78 78),Z5724,(R Z279 u78 78),(R Z279 u78 78)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),Z2673,(R Z4398 u114 114)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z6747 u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u4 Z1838 4),(R u57 Z3002 57),(R Z4672 u112 112)⟩,⟨⟨(R u4 Z980 4),(R (R Z7171 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2028,Z3620,(R (R Z5043 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5571 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,Z7837,Z1302,Z1302⟩,Z2410,(R Z4100 u114 114)⟩,⟨⟨(R u4 Z346 4),(R Z5797 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1595,(R u53 Z2735 53),Z4470⟩,⟨⟨(R u16 Z706 16),(R (R Z6883 u64 64) u128 128),(R u16 Z706 16),(R u16 Z706 16)⟩,(R u117 Z1909 117),(R Z3183 u58 58),Z4706⟩,⟨⟨(R u68 Z1016 68),(R (R Z7342 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2081 u112 112) u120 120),Z3729,(R Z5126 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1469,Z2447,(R Z4190 u90 90)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5839 u112 112) u114 114) u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1659,(R u53 Z2762 53),(R Z4542 u124 124)⟩,⟨⟨Z747,Z7010,Z747,Z747⟩,Z1968,Z3341,(R Z4972 u112 112)⟩,⟨⟨Z1105,(R (R Z7530 u64 64) u128 128),Z1105,Z1105⟩,Z2191,Z3786,(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5644 u96 96) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1504,(R Z2581 u58 58),(R Z4244 u124 124)⟩,⟨⟨(R u4 Z566 4),(R (R Z5866 u124 124) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1803,(R u117 Z2846 117),(R (R Z4628 u109 109) u114 114)⟩,⟨⟨Z882,Z7087,Z882,Z882⟩,Z2007,Z3488,Z5011⟩,⟨⟨Z1131,(R (R Z7686 u64 64) u128 128),Z1131,Z1131⟩,Z2248,Z3861,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5516 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1200,(R (R Z7817 u64 64) u128 128),Z1200,Z1200⟩,(R u14 Z2364 14),(R Z4058 u90 90)⟩,⟨⟨Z306,(R Z5733 u112 112),Z306,Z306⟩,Z1556,(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z4426 u96 96)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z6800,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,(R u68 Z1854 68),Z3072,(R (R Z4680 u114 114) u120 120)⟩,⟨⟨(R u4 Z987 4),(R (R Z7226 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2033,Z3642,Z5050⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5596 u96 96) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z1373 91),(R (R Z7842 u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2414,(R Z4110 u124 124)⟩,⟨⟨(R u68 Z361 68),(R Z5801 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1599,(R u117 Z2741 117),(R Z4490 u114 114)⟩,⟨⟨(R u16 Z711 16),Z6922,(R u16 Z711 16),(R u16 Z711 16)⟩,Z1937,(R Z3234 u64 64),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7361 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2173 106),Z3739,(R (R Z5176 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5631 u96 96) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1473,(R (R Z2451 u109 109) u112 112),Z4210⟩,⟨⟨(R Z517 u27 27),(R (R Z5845 u112 112) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u65 Z1698 65),(R u53 Z2808 53),(R Z4593 u112 112)⟩,⟨⟨(R Z753 u80 80),Z7028,(R Z753 u80 80),(R Z753 u80 80)⟩,Z1973,Z3359,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨Z1116,(R (R Z7566 u64 64) u128 128),Z1116,Z1116⟩,Z2207,Z3806,(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5648 u96 96) u120 120) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u14 Z1510 14),Z2634,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u68 Z586 68),Z6377,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1814,Z2878,(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7112,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2011,Z3534,(R (R Z5029 u109 109) u112 112)⟩,⟨⟨Z1143,(R (R Z7729 u64 64) u128 128),Z1143,Z1143⟩,(R (R Z2293 u112 112) u124 124),Z3873,(R (R Z5351 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5551 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1229 u96 96),Z7827,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2402,Z4078⟩,⟨⟨Z329,(R Z5737 u112 112),Z329,Z329⟩,Z1568,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z6838 u64 64) u128 128),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,(R u68 Z1863 68),(R u57 (R u53 Z3110 53) 57),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7264 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2052,Z3680,(R Z5071 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5601 u96 96) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z7850 u64 64) u128 128),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,Z2418,Z4118⟩,⟨⟨(R u68 Z373 68),(R (R Z5818 u109 109) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1611,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4520⟩,⟨⟨(R u16 Z715 16),Z6965,(R u16 Z715 16),(R u16 Z715 16)⟩,Z1954,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4908 u96 96)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7391 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u106 Z2177 106),Z3758,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5635 u96 96) u112 112) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1495 u89 89) u125 125),Z2465,(R Z4226 u112 112)⟩,⟨⟨Z541,(R (R Z5849 u112 112) u120 120),Z541,Z541⟩,(R Z1761 u114 114),(R u53 Z2818 53),(R Z4598 u114 114)⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z7033 u64 64) u128 128),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,Z1977,Z3422,(R (R Z4989 u96 96) u126 126)⟩,⟨⟨Z1122,Z7637,Z1122,Z1122⟩,Z2222,Z3828,(R (R Z5327 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5652 u96 96) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u14 Z1514 14),(R (R Z2660 u113 113) u123 123),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u14 Z602 14),Z6509,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u4 Z1825 4),(R Z2884 u64 64),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨Z940,Z7133,Z940,Z940⟩,Z2018,Z3586,(R Z5035 u109 109)⟩,⟨⟨Z1163,(R (R Z7758 u64 64) u128 128),Z1163,Z1163⟩,Z2319,Z3877,(R (R (R Z5395 u90 90) u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5567 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z7832 u64 64) u128 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2406,(R Z4092 u109 109)⟩,⟨⟨(R u4 Z335 4),(R (R Z5789 u109 109) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u91 Z1591 91),(R u53 Z2728 53),(R (R Z4461 u96 96) u126 126)⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z6862 u64 64) u128 128),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,(R u53 Z1885 53),(R (R Z3179 u58 58) u64 64),(R Z4698 u124 124)⟩,⟨⟨(R u68 Z1010 68),Z7288,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2077 u112 112) u120 120),Z3692,(R (R Z5086 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5618 u96 96) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1409,Z2426,Z4146⟩,⟨⟨(R u1 Z401 1),(R (R Z5822 u109 109) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u16 Z1618 16),(R u53 Z2757 53),(R Z4528 u112 112)⟩,⟨⟨Z743,(R (R Z6991 u64 64) u128 128),Z743,Z743⟩,Z1963,(R (R Z3263 u123 123) u125 125),(R Z4933 u120 120)⟩,⟨⟨Z1076,Z7495,Z1076,Z1076⟩,(R u122 (R u106 Z2181 106) 122),Z3776,(R (R Z5245 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5639 u96 96) u114 114) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R Z1499 u89 89) u125 125),(R Z2475 u64 64),Z4234⟩,⟨⟨(R u4 Z555 4),(R (R Z5855 u114 114) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1787,(R u53 Z2822 53),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R u16 Z783 16),Z7058,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1995,Z3430,(R Z5000 u126 126)⟩,⟨⟨Z1127,(R (R Z7666 u64 64) u128 128),Z1127,Z1127⟩,(R (R Z2238 u105 105) u123 123),Z3854,(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨Z264,(R Z5692 u112 112),Z264,Z264⟩,Z1518,Z2666,(R Z4310 u90 90)⟩,⟨⟨Z637,Z6732,Z637,Z637⟩,(R u4 Z1833 4),(R u57 Z2928 57),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨Z970,(R (R Z7151 u64 64) u128 128),Z970,Z970⟩,Z2023,Z3596,(R (R Z5039 u112 112) u124 124)⟩,⟨⟨Z1179,(R (R Z7768 u64 64) u128 128),Z1179,Z1179⟩,Z2350,Z3881,(R (R Z5402 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5512 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1186,Z7806,Z1186,Z1186⟩,(R u14 Z2358 14),Z3886⟩,⟨⟨(R Z280 u78 78),(R (R Z5725 u109 109) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z2675,(R Z4406 u120 120)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6769,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u68 Z1848 68),(R u57 Z3010 57),(R Z4674 u114 114)⟩,⟨⟨(R u4 Z982 4),(R (R Z7172 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2029,Z3633,(R (R Z5044 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5586 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1305,Z7838,Z1305,Z1305⟩,Z2411,Z4104⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z5798 u112 112) u120 120),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R u91 Z1596 91),(R u53 Z2736 53),(R Z4482 u109 109)⟩,⟨⟨(R u16 Z707 16),(R (R Z6900 u64 64) u128 128),(R u16 Z707 16),(R u16 Z707 16)⟩,(R u117 Z1913 117),Z3211,(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7352 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2082 u112 112) u120 120),Z3733,(R (R Z5165 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1470,(R (R Z2448 u109 109) u112 112),Z4198⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5842 u112 112) u114 114),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u1 Z1663 1),(R u117 Z2789 117),(R Z4546 u126 126)⟩,⟨⟨Z750,(R (R Z7015 u64 64) u128 128),Z750,Z750⟩,Z1970,Z3351,(R Z4980 u96 96)⟩,⟨⟨Z1110,Z7533,Z1110,Z1110⟩,Z2194,Z3787,(R (R Z5294 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5645 u96 96) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u14 Z1506 14),(R Z2582 u58 58),(R Z4246 u126 126)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1805,(R u117 Z2847 117),(R Z4632 u109 109)⟩,⟨⟨Z885,Z7091,Z885,Z885⟩,Z2008,Z3495,(R Z5021 u109 109)⟩,⟨⟨Z1132,(R (R Z7696 u64 64) u128 128),Z1132,Z1132⟩,(R Z2264 u42 42),Z3862,(R (R (R Z5348 u90 90) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5519 u96 96) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1203,Z7820,Z1203,Z1203⟩,(R u14 Z2368 14),Z4066⟩,⟨⟨Z322,(R (R Z5734 u112 112) u120 120),Z322,Z322⟩,Z1557,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4428 u96 96)⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z6805 u64 64) u128 128),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,(R u68 Z1857 68),(R (R Z3073 u58 58) u64 64),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z7237 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2036,Z3644,(R (R Z5052 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5597 u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z1375 91),(R (R Z7845 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2415,(R Z4112 u124 124)⟩,⟨⟨(R u68 Z366 68),(R Z5802 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1607,(R u117 Z2744 117),(R Z4498 u120 120)⟩,⟨⟨(R u16 Z712 16),(R (R Z6931 u64 64) u128 128),(R u16 Z712 16),(R u16 Z712 16)⟩,Z1939,(R Z3235 u64 64),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7369 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u122 (R u106 Z2174 106) 122),Z3741,(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5632 u96 96) u112 112) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1476,(R u16 Z2458 16),Z4218⟩,⟨⟨(R u91 Z531 91),(R Z5846 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R Z1706 u105 105) u113 113),(R u53 Z2809 53),(R Z4594 u112 112)⟩,⟨⟨(R Z754 u80 80),(R (R Z7030 u64 64) u128 128),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1974,Z3382,(R Z4986 u96 96)⟩,⟨⟨Z1117,(R (R Z7596 u64 64) u128 128),Z1117,Z1117⟩,Z2210,Z3823,(R Z5303 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5649 u96 96) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1511,Z2635,(R Z4266 u90 90)⟩,⟨⟨(R u68 Z587 68),Z6379,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1815,(R Z2880 u64 64),(R (R Z4640 u109 109) u124 124)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z7117 u64 64) u128 128),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z2012,Z3548,(R (R Z5030 u109 109) u114 114)⟩,⟨⟨Z1158,(R (R Z7740 u64 64) u128 128),Z1158,Z1158⟩,Z2299,Z3874,(R (R Z5366 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5552 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7828,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2403,Z4080⟩,⟨⟨Z330,(R Z5738 u114 114),Z330,Z330⟩,Z1569,(R u53 Z2721 53),(R (R Z4444 u96 96) u112 112)⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R Z6847 u64 64) u128 128),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,(R u68 Z1864 68),(R u57 (R u53 Z3116 53) 57),(R (R Z4688 u114 114) u126 126)⟩,⟨⟨(R u68 Z1004 68),Z7275,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2053,Z3684,Z5072⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5606 u96 96) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7851 u64 64) u128 128),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2419,Z4120⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u16 Z1612 16),(R u53 Z2754 53),(R Z4522 u109 109)⟩,⟨⟨Z716,(R (R Z6970 u64 64) u128 128),Z716,Z716⟩,Z1959,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4914 u112 112)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7394 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u122 (R u106 Z2178 106) 122),Z3759,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5636 u96 96) u112 112) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1496 u89 89) u125 125),(R u16 Z2467 16),(R Z4228 u112 112)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1765,(R u53 Z2819 53),(R Z4606 u120 120)⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R Z7035 u64 64) u128 128),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,Z1982,Z3425,(R Z4990 u96 96)⟩,⟨⟨Z1123,(R (R Z7642 u64 64) u128 128),Z1123,Z1123⟩,Z2224,Z3829,(R (R Z5333 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5680 u109 109) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1515,(R (R Z2661 u113 113) u123 123),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u14 Z603 14),Z6577,(R u14 Z603 14),(R u14 Z603 14)⟩,(R u4 Z1827 4),(R Z2885 u64 64),(R Z4656 u112 112)⟩,⟨⟨(R u91 Z958 91),(R (R Z7136 u64 64) u128 128),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2020,Z3589,(R (R Z5036 u112 112) u114 114)⟩,⟨⟨Z1165,(R (R Z7762 u64 64) u128 128),Z1165,Z1165⟩,Z2320,Z3878,(R (R (R Z5399 u90 90) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5568 u112 112) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z7834,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2407,(R Z4094 u112 112)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z5792 u109 109) u120 120),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,(R u91 Z1592 91),(R u53 Z2729 53),(R (R Z4462 u96 96) u126 126)⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R (R Z6873 u64 64) u128 128),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,(R u117 Z1900 117),(R (R Z3180 u58 58) u64 64),(R Z4700 u124 124)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7289 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2078 u112 112),Z3719,(R Z5118 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5621 u96 96) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1410,Z2444,(R Z4162 u112 112)⟩,⟨⟨(R u65 Z415 65),(R (R Z5823 u109 109) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u16 Z1620 16),(R u53 Z2758 53),(R Z4530 u114 114)⟩,⟨⟨Z744,(R (R Z7000 u64 64) u128 128),Z744,Z744⟩,Z1964,Z3331,(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z1087,Z7501,Z1087,Z1087⟩,(R u122 (R u106 Z2182 106) 122),Z3778,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5640 u96 96) u114 114) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1500,(R u57 (R u53 Z2512 53) 57),(R Z4238 u120 120)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,Z1788,(R u117 Z2843 117),(R (R Z4623 u109 109) u112 112)⟩,⟨⟨(R u1 Z814 1),Z7064,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1998,Z3470,Z5003⟩,⟨⟨Z1128,(R (R Z7677 u64 64) u128 128),Z1128,Z1128⟩,(R (R Z2239 u105 105) u123 123),Z3858,(R (R Z5343 u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5717 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,(R u14 Z1519 14),Z2667,(R Z4370 u96 96)⟩,⟨⟨Z639,Z6734,Z639,Z639⟩,(R u4 Z1834 4),(R (R u57 Z2929 57) u58 58),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R u4 Z973 4),(R (R Z7162 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2024,Z3613,(R (R Z5040 u112 112) u126 126)⟩,⟨⟨Z1180,(R (R Z7793 u64 64) u128 128),Z1180,Z1180⟩,Z2351,Z3882,(R (R Z5403 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5513 u96 96) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1191,(R (R Z7807 u64 64) u128 128),Z1191,Z1191⟩,Z2362,Z4054⟩,⟨⟨Z301,(R (R Z5730 u109 109) u126 126),Z301,Z301⟩,Z1553,Z2677,(R Z4410 u124 124)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6776,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1851 68),(R u57 Z3011 57),(R Z4676 u114 114)⟩,⟨⟨(R u4 Z984 4),Z7178,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2030,Z3637,(R (R Z5045 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5589 u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1313 u58 58),(R (R Z7839 u64 64) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2412,(R Z4106 u120 120)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z5799 u112 112) u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R u91 Z1597 91),(R u117 Z2737 117),(R Z4486 u112 112)⟩,⟨⟨(R u16 Z709 16),Z6914,(R u16 Z709 16),(R u16 Z709 16)⟩,Z1924,(R Z3232 u64 64),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R u53 Z1032 53),Z7358,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u57 Z2095 57),Z3735,(R (R Z5174 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5629 u96 96) u109 109) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1471,(R (R Z2449 u109 109) u112 112),(R Z4202 u96 96)⟩,⟨⟨(R Z514 u27 27),(R (R Z5843 u112 112) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u1 Z1672 1),Z2806,Z4552⟩,⟨⟨Z751,(R (R Z7021 u64 64) u128 128),Z751,Z751⟩,Z1971,Z3353,(R Z4982 u96 96)⟩,⟨⟨Z1113,Z7540,Z1113,Z1113⟩,Z2196,Z3789,(R (R Z5295 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5646 u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1507,Z2613,(R Z4248 u126 126)⟩,⟨⟨(R u68 Z580 68),Z6077,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1808,(R u117 Z2848 117),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z887,(R (R Z7094 u64 64) u128 128),Z887,Z887⟩,Z2009,Z3498,(R Z5022 u112 112)⟩,⟨⟨Z1135,(R (R Z7704 u64 64) u128 128),Z1135,Z1135⟩,(R u106 Z2270 106),Z3866,(R (R (R Z5349 u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5520 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1209,(R (R Z7822 u64 64) u128 128),Z1209,Z1209⟩,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R Z4070 u96 96)⟩,⟨⟨Z327,(R (R Z5735 u112 112) u124 124),Z327,Z327⟩,Z1561,(R (R Z2716 u114 114) u124 124),(R Z4436 u96 96)⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z6819,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,(R u68 Z1860 68),(R (R Z3074 u58 58) u64 64),(R (R Z4683 u114 114) u124 124)⟩,⟨⟨(R u4 Z990 4),Z7244,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2038,Z3647,(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5599 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1384 91),(R (R Z7847 u64 64) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2416,(R Z4114 u126 126)⟩,⟨⟨(R u68 Z367 68),(R Z5808 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1608,(R u117 Z2745 117),(R Z4502 u124 124)⟩,⟨⟨(R u16 Z713 16),Z6953,(R u16 Z713 16),(R u16 Z713 16)⟩,Z1942,Z3237,(R Z4726 u124 124)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7376 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u106 Z2175 106),Z3750,(R (R Z5188 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5633 u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1481,(R u16 Z2461 16),(R Z4222 u109 109)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1712,(R u53 Z2810 53),(R Z4595 u112 112)⟩,⟨⟨(R Z755 u80 80),Z7031,(R Z755 u80 80),(R Z755 u80 80)⟩,Z1975,Z3385,(R (R Z4987 u96 96) u120 120)⟩,⟨⟨Z1118,Z7628,Z1118,Z1118⟩,Z2212,Z3826,(R (R Z5308 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5650 u96 96) u124 124) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u14 Z1512 14),Z2639,(R Z4270 u90 90)⟩,⟨⟨(R u68 Z592 68),Z6425,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1816,(R Z2881 u64 64),(R Z4648 u109 109)⟩,⟨⟨Z917,Z7123,Z917,Z917⟩,Z2013,Z3566,(R (R Z5032 u109 109) u120 120)⟩,⟨⟨Z1160,(R (R Z7747 u64 64) u128 128),Z1160,Z1160⟩,Z2316,Z3875,(R (R Z5383 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5559 u109 109) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z7829 u64 64) u128 128),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2404,Z4088⟩,⟨⟨Z332,(R (R Z5740 u114 114) u124 124),Z332,Z332⟩,Z1573,(R u53 Z2724 53),(R (R Z4446 u96 96) u114 114)⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z6850,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,(R u53 Z1874 53),(R u57 (R u53 Z3122 53) 57),(R Z4690 u114 114)⟩,⟨⟨(R u68 Z1006 68),Z7280,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2055,Z3690,(R (R Z5075 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5607 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1394,(R (R Z7852 u64 64) u128 128),Z1394,Z1394⟩,Z2420,Z4122⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u16 Z1614 16),(R u53 Z2755 53),(R Z4524 u109 109)⟩,⟨⟨Z723,Z6976,Z723,Z723⟩,Z1961,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4924 u96 96)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7396 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u122 (R u106 Z2179 106) 122),Z3762,(R (R Z5239 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5637 u96 96) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1497 u125 125),(R u16 Z2469 16),(R Z4230 u114 114)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z5851 u112 112) u124 124),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,Z1773,(R u53 Z2820 53),(R Z4610 u124 124)⟩,⟨⟨(R u16 Z768 16),(R (R Z7036 u64 64) u128 128),(R u16 Z768 16),(R u16 Z768 16)⟩,Z1984,Z3427,(R Z4994 u109 109)⟩,⟨⟨Z1125,(R (R Z7651 u64 64) u128 128),Z1125,Z1125⟩,Z2233,Z3830,(R (R Z5338 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5685 u109 109) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u14 Z1516 14),(R (R Z2663 u113 113) u123 123),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R u14 Z609 14),Z6725,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u4 Z1828 4),(R u57 Z2921 57),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨(R u91 Z961 91),Z7139,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2021,Z3591,(R Z5037 u112 112)⟩,⟨⟨Z1176,(R (R Z7765 u64 64) u128 128),Z1176,Z1176⟩,Z2321,Z3879,(R (R (R Z5400 u90 90) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5569 u112 112) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1299,Z7835,Z1299,Z1299⟩,Z2408,(R Z4096 u112 112)⟩,⟨⟨(R u4 Z341 4),(R (R Z5794 u109 109) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1593,(R u53 Z2731 53),(R (R Z4463 u96 96) u126 126)⟩,⟨⟨(R u14 Z669 14),(R (R Z6880 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,(R u117 Z1903 117),(R (R Z3181 u58 58) u64 64),(R Z4702 u126 126)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7291 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2079 u120 120),Z3725,(R (R Z5120 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5623 u96 96) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1415 u27 27),Z2445,(R Z4166 u114 114)⟩,⟨⟨(R u65 Z418 65),(R (R Z5837 u109 109) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u16 Z1623 16),(R u53 Z2760 53),Z4534⟩,⟨⟨Z745,Z7003,Z745,Z745⟩,Z1965,Z3337,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z1098,Z7502,Z1098,Z1098⟩,(R u106 (R Z2184 u105 105) 106),Z3780,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5642 u96 96) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1501,(R u57 (R u53 Z2518 53) 57),(R Z4240 u120 120)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,Z1790,(R u117 Z2844 117),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u65 Z840 65),Z7065,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2000,Z3471,(R Z5004 u109 109)⟩,⟨⟨Z1129,(R (R Z7681 u64 64) u128 128),Z1129,Z1129⟩,(R (R Z2241 u105 105) u123 123),Z3859,(R (R (R Z5344 u90 90) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z5718 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u14 Z1520 14),Z2668,(R Z4390 u109 109)⟩,⟨⟨(R Z646 u78 78),Z6738,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u4 Z1836 4),(R u57 Z3000 57),(R Z4669 u112 112)⟩,⟨⟨(R u4 Z976 4),(R (R Z7166 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2025,Z3614,(R Z5041 u112 112)⟩,⟨⟨Z1181,(R (R Z7795 u64 64) u128 128),Z1181,Z1181⟩,(R u14 Z2352 14),Z3883,(R (R (R Z5404 u90 90) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5514 u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,Z7810,Z1197,Z1197⟩,(R u14 Z2363 14),Z4056⟩,⟨⟨Z303,(R Z5731 u109 109),Z303,Z303⟩,Z1555,Z2680,(R Z4422 u96 96)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z6778 u64 64) u128 128),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,(R u68 Z1853 68),(R u57 Z3013 57),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨(R u4 Z986 4),(R (R Z7187 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2032,Z3641,(R Z5048 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5594 u96 96) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z1372 91),(R (R Z7841 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2413,(R Z4108 u120 120)⟩,⟨⟨(R u4 Z353 4),(R (R Z5800 u112 112) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u91 Z1598 91),(R u117 Z2740 117),(R Z4488 u112 112)⟩,⟨⟨(R u16 Z710 16),(R (R Z6916 u64 64) u128 128),(R u16 Z710 16),(R u16 Z710 16)⟩,Z1935,(R Z3233 u64 64),(R Z4718 u120 120)⟩,⟨⟨(R u53 Z1038 53),Z7359,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u57 Z2097 57),Z3737,(R (R Z5175 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5630 u96 96) u109 109) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1472,(R (R Z2450 u109 109) u112 112),Z4206⟩,⟨⟨Z515,(R (R Z5844 u112 112) u124 124),Z515,Z515⟩,(R u65 Z1689 65),(R u53 Z2807 53),(R Z4590 u109 109)⟩,⟨⟨(R Z752 u80 80),(R (R Z7026 u64 64) u128 128),(R Z752 u80 80),(R Z752 u80 80)⟩,Z1972,Z3355,(R (R Z4983 u96 96) u109 109)⟩,⟨⟨Z1114,(R (R Z7556 u64 64) u128 128),Z1114,Z1114⟩,Z2198,Z3801,(R (R Z5296 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5647 u96 96) u120 120) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1509,Z2623,Z4250⟩,⟨⟨(R u68 Z581 68),Z6145,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1813,(R Z2857 u120 120),(R (R Z4636 u109 109) u120 120)⟩,⟨⟨(R Z911 u90 90),Z7108,(R Z911 u90 90),(R Z911 u90 90)⟩,Z2010,Z3531,Z5028⟩,⟨⟨Z1137,(R (R Z7722 u64 64) u128 128),Z1137,Z1137⟩,(R u106 Z2272 106),Z3868,(R (R (R Z5350 u90 90) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5535 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1211,Z7824,Z1211,Z1211⟩,Z2401,(R Z4072 u96 96)⟩,⟨⟨Z328,(R (R Z5736 u112 112) u126 126),Z328,Z328⟩,Z1562,(R (R Z2717 u120 120) u124 124),(R (R Z4440 u96 96) u109 109)⟩,⟨⟨(R u14 Z657 14),(R (R Z6828 u64 64) u128 128),(R u14 Z657 14),(R u14 Z657 14)⟩,(R u68 Z1862 68),(R (R Z3075 u58 58) u64 64),(R (R Z4684 u114 114) u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z7256 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2044,Z3651,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5600 u96 96) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z7848 u64 64) u128 128),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2417,(R Z4116 u126 126)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5817 u109 109) u112 112) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u16 Z1609 16),(R u117 Z2751 117),Z4518⟩,⟨⟨(R u16 Z714 16),(R (R Z6958 u64 64) u128 128),(R u16 Z714 16),(R u16 Z714 16)⟩,Z1952,Z3257,(R Z4730 u126 126)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7387 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u122 (R u106 Z2176 106) 122),Z3756,(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1487,(R u16 Z2463 16),(R Z4224 u109 109)⟩,⟨⟨(R u91 Z538 91),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u91 Z538 91),(R u91 Z538 91)⟩,(R Z1734 u42 42),(R u53 Z2817 53),(R Z4596 u112 112)⟩,⟨⟨(R Z756 u80 80),Z7032,(R Z756 u80 80),(R Z756 u80 80)⟩,Z1976,Z3386,(R (R Z4988 u96 96) u124 124)⟩,⟨⟨Z1119,Z7633,Z1119,Z1119⟩,Z2220,Z3827,(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5651 u96 96) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1513,Z2649,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z599,Z6469,Z599,Z599⟩,(R u4 Z1822 4),(R Z2883 u64 64),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z924,(R (R Z7127 u64 64) u128 128),Z924,Z924⟩,Z2016,Z3585,(R (R Z5034 u109 109) u126 126)⟩,⟨⟨Z1161,(R (R Z7753 u64 64) u128 128),Z1161,Z1161⟩,Z2318,Z3876,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5564 u109 109) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z7831 u64 64) u128 128),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2405,(R Z4090 u109 109)⟩,⟨⟨Z333,(R Z5744 u124 124),Z333,Z333⟩,(R u91 Z1590 91),(R u53 Z2725 53),(R (R Z4454 u96 96) u120 120)⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R Z6855 u64 64) u128 128),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,(R u53 Z1879 53),(R u57 (R u53 Z3123 53) 57),(R Z4692 u114 114)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2056,Z3691,(R (R Z5081 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5617 u96 96) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1407,Z2421,(R Z4138 u96 96)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1617,(R u53 Z2756 53),(R Z4526 u112 112)⟩,⟨⟨Z742,(R (R Z6981 u64 64) u128 128),Z742,Z742⟩,Z1962,(R (R Z3261 u125 125) u128 128),(R Z4930 u112 112)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7397 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 Z2180 106),Z3775,(R (R Z5240 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5638 u96 96) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1498 u89 89) u125 125),(R u16 Z2472 16),(R Z4232 u114 114)⟩,⟨⟨(R u4 Z554 4),(R (R Z5852 u112 112) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1782,(R u53 Z2821 53),(R Z4614 u126 126)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z7042,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,Z1986,Z3428,(R Z4995 u112 112)⟩,⟨⟨Z1126,(R (R Z7659 u64 64) u128 128),Z1126,Z1126⟩,(R (R Z2236 u105 105) u123 123),Z3837,(R (R Z5340 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5691 u112 112) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,(R u14 Z1517 14),(R (R Z2665 u113 113) u123 123),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z615,(R (R Z6730 u64 64) u128 128),Z615,Z615⟩,(R u4 Z1831 4),(R u57 Z2922 57),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z966,Z7146,Z966,Z966⟩,Z2022,Z3595,(R (R Z5038 u112 112) u120 120)⟩,⟨⟨Z1177,(R (R Z7767 u64 64) u128 128),Z1177,Z1177⟩,Z2348,Z3880,(R (R (R Z5401 u90 90) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5570 u112 112) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1300,(R (R Z7836 u64 64) u128 128),Z1300,Z1300⟩,Z2409,(R Z4098 u114 114)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z5795 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,Z1594,(R u53 Z2732 53),(R Z4466 u96 96)⟩,⟨⟨Z705,(R (R Z6882 u64 64) u128 128),Z705,Z705⟩,(R u117 Z1907 117),(R Z3182 u64 64),(R Z4704 u126 126)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7292 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2080 u112 112) u120 120),Z3727,(R (R Z5125 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5624 u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2446,(R Z4174 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5838 u112 112) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1628 u64 64),(R u53 Z2761 53),(R Z4538 u120 120)⟩,⟨⟨Z746,(R (R Z7008 u64 64) u128 128),Z746,Z746⟩,Z1966,Z3339,(R Z4966 u96 96)⟩,⟨⟨Z1104,(R (R Z7511 u64 64) u128 128),Z1104,Z1104⟩,Z2189,Z3784,(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5643 u96 96) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u14 Z1503 14),Z2576,(R Z4242 u124 124)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z5864 u120 120) u126 126),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,Z1802,(R u117 Z2845 117),(R (R Z4626 u109 109) u114 114)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7067 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2005,Z3472,(R Z5005 u112 112)⟩,⟨⟨Z1130,(R (R Z7684 u64 64) u128 128),Z1130,Z1130⟩,Z2242,Z3860,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩⟩,⟨⟨⟨Z277,(R Z5723 u126 126),Z277,Z277⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z2671,(R Z4394 u112 112)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6742,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u4 Z1837 4),(R u57 Z3001 57),(R Z4671 u112 112)⟩,⟨⟨(R u4 Z978 4),(R (R Z7169 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2026,Z3619,(R Z5042 u114 114)⟩,⟨⟨Z1182,(R (R Z7802 u64 64) u128 128),Z1182,Z1182⟩,Z2356,Z3884,(R (R Z5408 u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15715 ok15715)
