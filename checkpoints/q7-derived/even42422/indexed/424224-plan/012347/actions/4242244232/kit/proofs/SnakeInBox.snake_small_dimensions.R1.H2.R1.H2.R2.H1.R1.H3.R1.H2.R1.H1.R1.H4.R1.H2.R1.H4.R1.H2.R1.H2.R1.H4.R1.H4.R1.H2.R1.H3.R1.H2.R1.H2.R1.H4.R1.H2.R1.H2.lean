import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24551 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 26216523816) (lf 3589) (lf 3589)) (node (lf 15691170269858) (lf 33317480476) (lf 15691170269858) (lf 15691170269858)) (node (lf 60140229) (lf 13080344689712) (lf 60140229) (lf 60140229)) (node (lf 62758575) (lf 12942912288816) (lf 62758575) (lf 62758575))) (node (node (lf 27015844485) (lf 15421668114516) (lf 27015844485) (lf 27015844485)) (node (lf 8199099917) (lf 8739901728136222) (lf 8199099917) (lf 8199099917)) (node (lf 8389164117101710) (lf 13078212148236) (lf 8389164117101710) (lf 8389164117101710)) (lf 208131)) (node (node (lf 6581131785) (lf 12526305176592) (lf 6581131785) (lf 6581131785)) (node (lf 20897309675536) (lf 8738254339730476) (lf 20897309675536) (lf 20897309675536)) (node (lf 31765065) (lf 6204151675507732) (lf 31765065) (lf 31765065)) (lf 210235)) (node (node (lf 21649239689) (lf 20434151448) (lf 21649239689) (lf 21649239689)) (node (lf 25416259227) (lf 15421642156084) (lf 25416259227) (lf 25416259227)) (node (lf 28625477) (lf 14319194513470) (lf 28625477) (lf 28625477)) (lf 219513))) (node (node (node (lf 99987) (lf 26218096686) (lf 99987) (lf 99987)) (node (lf 8104385361822854) (lf 26876612636) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 9816541705) (lf 11015016163336) (lf 9816541705) (lf 9816541705)) (node (lf 125557) (lf 14318912446524) (lf 125557) (lf 125557))) (node (node (lf 40704651) (lf 11564209944592) (lf 40704651) (lf 40704651)) (node (lf 23264578189) (lf 11979751185448) (lf 23264578189) (lf 23264578189)) (node (lf 115409) (lf 6697144131543052) (lf 115409) (lf 115409)) (lf 198933)) (node (node (lf 28093784717) (lf 12527360030744) (lf 28093784717) (lf 28093784717)) (node (lf 5516420680164066322) (lf 14591647590444) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 42571) (lf 7331425980283924) (lf 42571) (lf 42571)) (lf 211273)) (node (node (lf 49102491) (lf 8740313239693336) (lf 49102491) (lf 49102491)) (node (lf 97855) (lf 14592989767734) (lf 97855) (lf 97855)) (node (lf 29150759) (lf 6626916047021092) (lf 29150759) (lf 29150759)) (lf 21915265040))) (node (node (node (lf 43326085) (lf 30107549748) (lf 43326085) (lf 43326085)) (node (lf 46486183) (lf 11566111543326) (lf 46486183) (lf 46486183)) (node (lf 7614145052117128) (lf 8174200038640648) (lf 7614145052117128) (lf 7614145052117128)) (lf 31780457)) (node (node (lf 45425293) (lf 8736601314180112) (lf 45425293) (lf 45425293)) (node (lf 14914708015) (lf 12529526402088) (lf 14914708015) (lf 14914708015)) (node (lf 6128982939130169364) (lf 11428945218574) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 215327)) (node (node (lf 3898878469) (lf 6063277284020248) (lf 3898878469) (lf 3898878469)) (node (lf 15717386773) (lf 7049679613228078) (lf 15717386773) (lf 15717386773)) (node (lf 49759) (lf 11704633152550) (lf 49759) (lf 49759)) (lf 218455)) (node (node (lf 25677872783) (lf 11842310131740) (lf 25677872783) (lf 25677872783)) (node (lf 50165407) (lf 7895895551027278) (lf 50165407) (lf 50165407)) (node (lf 61197993) (lf 8174891259944998) (lf 61197993) (lf 61197993)) (lf 13425302336536))) (node (node (node (lf 52252295) (lf 13770116599866) (lf 52252295) (lf 52252295)) (node (lf 5372024290913567754) (lf 12528165349406) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54626444) (lf 8386955540200456) (lf 54626444) (lf 54626444)) (lf 65918651)) (node (node (lf 23529856651) (lf 8737563386861584) (lf 23529856651) (lf 23529856651)) (node (lf 32123999911) (lf 7259960945171500) (lf 32123999911) (lf 32123999911)) (node (lf 114393) (lf 12938348886030) (lf 114393) (lf 114393)) (lf 210223)) (node (node (lf 14430743) (lf 8737564460603416) (lf 14430743) (lf 14430743)) (node (lf 48058007) (lf 15417615608884) (lf 48058007) (lf 48058007)) (node (lf 120549) (lf 13492681738288) (lf 120549) (lf 120549)) (lf 199021)) (node (node (lf 15414813339792) (lf 15416273426460) (lf 15414813339792) (lf 15414813339792)) (node (lf 90785) (lf 29973626916) (lf 90785) (lf 90785)) (node (lf 48883881060) (lf 12254912209962) (lf 48883881060) (lf 48883881060)) (lf 27700010012)))) (node (node (node (node (lf 71301) (lf 26216561704) (lf 71301) (lf 71301)) (node (lf 85543) (lf 14592978742300) (lf 85543) (lf 85543)) (node (lf 101959) (lf 13081955302460) (lf 101959) (lf 101959)) (node (lf 62509264) (lf 7331429738380336) (lf 62509264) (lf 62509264))) (node (node (lf 27017945737) (lf 30115953760) (lf 27017945737) (lf 27017945737)) (node (lf 6588484109) (lf 8741138678726686) (lf 6588484109) (lf 6588484109)) (node (lf 13040393745) (lf 5992632050796556) (lf 13040393745) (lf 13040393745)) (lf 222127)) (node (node (lf 9575653213215752) (lf 12801183085584) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 46489257) (lf 7894104281216044) (lf 46489257) (lf 46489257)) (node (lf 56994505) (lf 6697145205284884) (lf 56994505) (lf 56994505)) (lf 220475)) (node (node (lf 42283657) (lf 8738251655375896) (lf 42283657) (lf 42283657)) (node (lf 6697975103968410) (lf 30097850420) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 64344805) (lf 31985818732) (lf 64344805) (lf 64344805)) (lf 213919))) (node (node (node (lf 5509637) (lf 14182430317614) (lf 5509637) (lf 5509637)) (node (lf 6587436581) (lf 15421642156060) (lf 6587436581) (lf 6587436581)) (node (lf 14114132549) (lf 11703821554696) (lf 14114132549) (lf 14114132549)) (lf 65399525)) (node (node (lf 44906123) (lf 12526286288912) (lf 44906123) (lf 44906123)) (node (lf 25412586125) (lf 7893279110618152) (lf 25412586125) (lf 25412586125)) (node (lf 54891153) (lf 12250885678092) (lf 54891153) (lf 54891153)) (lf 213273)) (node (node (lf 7330463521249416) (lf 14588952197144) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 16655125669538) (lf 12530312833070) (lf 16655125669538) (lf 16655125669538)) (node (lf 63003) (lf 11429486808100) (lf 63003) (lf 63003)) (lf 215375)) (node (node (lf 9998687764228108) (lf 17062864416792) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8471207455) (lf 7472855764734010) (lf 8471207455) (lf 8471207455)) (node (lf 61197991) (lf 7331290688813092) (lf 61197991) (lf 61197991)) (lf 13425300239376))) (node (node (node (lf 51726981) (lf 33328787508) (lf 51726981) (lf 51726981)) (node (lf 46486181) (lf 6556134180149278) (lf 46486181) (lf 46486181)) (node (lf 8177645701662856) (lf 6697143594672136) (lf 8177645701662856) (lf 8177645701662856)) (lf 65400553)) (node (node (lf 10607664651) (lf 7048438636105744) (lf 10607664651) (lf 10607664651)) (node (lf 8468059663) (lf 8738528680768552) (lf 8468059663) (lf 8468059663)) (node (lf 16796599297172) (lf 13078212672526) (lf 16796599297172) (lf 16796599297172)) (lf 198949)) (node (node (lf 11422415381) (lf 6555858496933912) (lf 11422415381) (lf 11422415381)) (node (lf 10844765189326868) (lf 8738529486074926) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 115423) (lf 16377557605414) (lf 115423) (lf 115423)) (lf 221531)) (node (node (lf 7821947101064334) (lf 12804386476060) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25684700831) (lf 17070917480532) (lf 25684700831) (lf 25684700831)) (node (lf 61196969) (lf 8597241167111206) (lf 61196969) (lf 61196969)) (lf 17064347627544))) (node (node (node (lf 5509489161) (lf 15419384053818) (lf 5509489161) (lf 5509489161)) (node (lf 8245948290520738) (lf 17063668115486) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14919441935) (lf 8388192490790920) (lf 14919441935) (lf 14919441935)) (lf 128188)) (node (node (lf 27829026447) (lf 7893275889392656) (lf 27829026447) (lf 27829026447)) (node (lf 32123997839) (lf 11980307455020) (lf 32123997839) (lf 32123997839)) (node (lf 108183) (lf 11291507836948) (lf 108183) (lf 108183)) (lf 203057)) (node (node (lf 41758355) (lf 6556270813797400) (lf 41758355) (lf 41758355)) (node (lf 93849) (lf 14181197182004) (lf 93849) (lf 93849)) (node (lf 124647) (lf 16378899782704) (lf 124647) (lf 124647)) (lf 209261)) (node (node (lf 26147) (lf 12530312829980) (lf 26147) (lf 26147)) (node (lf 101059) (lf 25543353918) (lf 101059) (lf 101059)) (node (lf 48883877932) (lf 12942106982442) (lf 48883877932) (lf 48883877932)) (lf 30115938332)))) (node (node (node (node (lf 71303) (lf 13425307579436) (lf 71303) (lf 71303)) (node (lf 5299825134215644166) (lf 13768878748700) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 60658375) (lf 29979891772) (lf 60658375) (lf 60658375)) (node (lf 32004743344) (lf 6697973865543730) (lf 32004743344) (lf 32004743344))) (node (node (lf 7048438653193348) (lf 6062176698642448) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14642600461) (lf 11842312230952) (lf 14642600461) (lf 14642600461)) (node (lf 107215) (lf 6626088192068620) (lf 107215) (lf 107215)) (lf 208137)) (node (node (lf 28089589389) (lf 8740312165951504) (lf 28089589389) (lf 28089589389)) (node (lf 90797) (lf 7895066353897516) (lf 90797) (lf 90797)) (node (lf 65389273) (lf 8597101312237588) (lf 65389273) (lf 65389273)) (lf 222127)) (node (node (lf 79387) (lf 7894101596861464) (lf 79387) (lf 79387)) (node (lf 96829) (lf 7894105623393334) (lf 96829) (lf 96829)) (node (lf 64342693) (lf 6204153822991396) (lf 64342693) (lf 64342693)) (lf 215423))) (node (node (node (lf 9710085) (lf 17068648362030) (lf 9710085) (lf 9710085)) (node (lf 14105727527) (lf 30097850396) (lf 14105727527) (lf 14105727527)) (node (lf 14114132489) (lf 14315161690120) (lf 14114132489) (lf 14114132489)) (lf 33354359)) (node (node (lf 3896777221) (lf 15412515321872) (lf 3896777221) (lf 3896777221)) (node (lf 12942929381516) (lf 12804386482216) (lf 12942929381516) (lf 12942929381516)) (node (lf 108227) (lf 8175712404011020) (lf 108227) (lf 108227)) (lf 220441)) (node (node (lf 13380115) (lf 6062590089247768) (lf 13380115) (lf 13380115)) (node (lf 8201201173) (lf 15416541866030) (lf 8201201173) (lf 8201201173)) (node (lf 108187) (lf 12941315307556) (lf 108187) (lf 108187)) (lf 211285)) (node (node (lf 81439) (lf 12528165338140) (lf 81439) (lf 81439)) (node (lf 17062194735) (lf 8740317803096122) (lf 17062194735) (lf 17062194735)) (node (lf 64868007) (lf 8597928093448228) (lf 64868007) (lf 64868007)) (lf 26212317208))) (node (node (node (lf 18616839) (lf 51182644) (lf 18616839) (lf 18616839)) (node (lf 31317117577) (lf 8737565265909790) (lf 31317117577) (lf 31317117577)) (node (lf 104075) (lf 7330599735944200) (lf 104075) (lf 104075)) (lf 17144231350488)) (node (node (lf 10615529999) (lf 11564232495120) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897720151054) (lf 7473265665678376) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 61017) (lf 6626363338413070) (lf 61017) (lf 61017)) (lf 208165)) (node (node (lf 20440228996) (lf 6133920906631192) (lf 20440228996) (lf 20440228996)) (node (lf 10911423350197270) (lf 8740316192483374) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 12391577405141072) (lf 13079559568426) (lf 12391577405141072) (lf 12391577405141072)) (lf 215393)) (node (node (lf 7824008685366414) (lf 22581628956) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 97981) (lf 15346491738124) (lf 97981) (lf 97981)) (node (lf 8741766846058664) (lf 8175715893671974) (lf 8741766846058664) (lf 8741766846058664)) (lf 26216517660))) (node (node (node (lf 4757210232804084740) (lf 15420057501768) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 88621) (lf 7471615056047134) (lf 88621) (lf 88621)) (node (lf 6020685853485732878) (lf 11015017211916) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 33349183)) (node (node (lf 7259959083474566) (lf 12801165256720) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8386960926002318) (lf 14591636564012) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 111193) (lf 12940775290900) (lf 111193) (lf 111193)) (lf 214325)) (node (node (lf 78361) (lf 11977623100440) (lf 78361) (lf 78361)) (node (lf 127641) (lf 24997557300) (lf 127641) (lf 127641)) (node (lf 124611) (lf 16791485081650) (lf 124611) (lf 124611)) (lf 209263)) (node (node (lf 91811) (lf 17065815596060) (lf 91811) (lf 91811)) (node (lf 11405518674625540) (lf 14525085546532) (lf 11405518674625540) (lf 11405518674625540)) (node (lf 12886153764588590) (lf 6626917657633840) (lf 12886153764588590) (lf 12886153764588590)) (lf 12528863702046)))) (node (node (node (node (lf 75403) (lf 17068647837740) (lf 75403) (lf 75403)) (node (lf 31052357287) (lf 17067426214940) (lf 31052357287) (lf 31052357287)) (node (lf 8106588688450694) (lf 6624300948789256) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64349875) (lf 8386962519522364) (lf 64349875) (lf 64349875))) (node (node (lf 3938827) (lf 7469551592681488) (lf 3938827) (lf 3938827)) (node (lf 14645746189) (lf 7470929203451944) (lf 14645746189) (lf 14645746189)) (node (lf 59089615) (lf 6907838048785420) (lf 59089615) (lf 59089615)) (lf 203021)) (node (node (lf 21647137417) (lf 11565283686424) (lf 21647137417) (lf 21647137417)) (node (lf 46486161) (lf 8739903607184428) (lf 46486161) (lf 46486161)) (node (lf 48733) (lf 6697969839011860) (lf 48733) (lf 48733)) (lf 206149)) (node (node (lf 8140299) (lf 8739488605966360) (lf 8140299) (lf 8140299)) (node (lf 8201198109) (lf 13768356040758) (lf 8201198109) (lf 8201198109)) (node (lf 27577927) (lf 6626778608066596) (lf 27577927) (lf 27577927)) (lf 13420736819216))) (node (node (node (lf 39129733) (lf 26894700596) (lf 39129733) (lf 39129733)) (node (lf 14103628297) (lf 11566092144670) (lf 14103628297) (lf 14103628297)) (node (lf 31329723081) (lf 8174062599686152) (lf 31329723081) (lf 31329723081)) (lf 65400503)) (node (node (lf 23257750155) (lf 10877018323984) (lf 23257750155) (lf 23257750155)) (node (lf 14911036971) (lf 22581635112) (lf 14911036971) (lf 14911036971)) (node (lf 15725791765) (lf 13075519405068) (lf 15725791765) (lf 15725791765)) (lf 218397)) (node (node (lf 7400970914441363) (lf 7469964983286808) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393941) (lf 7471617203530798) (lf 15717393941) (lf 15717393941)) (node (lf 17209720673434) (lf 15964972306468) (lf 17209720673434) (lf 17209720673434)) (lf 221525)) (node (node (lf 10069198377856014) (lf 14589757504540) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11197297449262110) (lf 17067427819578) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 16267907625) (lf 6626366559638566) (lf 16267907625) (lf 16267907625)) (lf 21917362200))) (node (node (node (lf 39654023) (lf 15419383005238) (lf 39654023) (lf 39654023)) (node (lf 8174891678910600) (lf 6556271619103774) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54629572) (lf 8175711867140104) (lf 54629572) (lf 54629572)) (lf 128755)) (node (node (lf 21378702987) (lf 6556132301101072) (lf 21378702987) (lf 21378702987)) (node (lf 23802498703) (lf 11980288056364) (lf 23802498703) (lf 23802498703)) (node (lf 36375) (lf 6626913094231054) (lf 36375) (lf 36375)) (lf 204071)) (node (node (lf 28493292676) (lf 7048714587756568) (lf 28493292676) (lf 28493292676)) (node (lf 10915272581729302) (lf 17065817206830) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 52837) (lf 16790411339818) (lf 52837) (lf 52837)) (lf 197987)) (node (node (lf 59064991) (lf 12804923349020) (lf 59064991) (lf 59064991)) (node (lf 97953) (lf 13075781286926) (lf 97953) (lf 97953)) (node (lf 65920747) (lf 6697148158074922) (lf 65920747) (lf 65920747)) (lf 24470383644))) (node (node (node (lf 27017941639) (lf 15420862808142) (lf 27017941639) (lf 27017941639)) (node (lf 14642600491) (lf 7471889933956126) (lf 14642600491) (lf 14642600491)) (node (lf 8389164252632262) (lf 11291505739788) (lf 8389164252632262) (lf 8389164252632262)) (lf 199555)) (node (node (lf 6581132813) (lf 19360409616) (lf 6581132813) (lf 6581132813)) (node (lf 6588486161) (lf 6556823253969964) (lf 6588486161) (lf 6588486161)) (node (lf 23374361) (lf 16376749153300) (lf 23374361) (lf 23374361)) (lf 213303)) (node (node (lf 9857674860046344) (lf 14176633776152) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8471209515) (lf 26876612660) (lf 8471209515) (lf 8471209515)) (node (lf 28627557) (lf 15968193531964) (lf 28627557) (lf 28627557)) (lf 213369)) (node (node (lf 5263725831013024772) (lf 26862446620) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 55939781) (lf 14525086070822) (lf 55939781) (lf 55939781)) (node (lf 62772943) (lf 6697973597108272) (lf 62772943) (lf 62772943)) (lf 15419376713758))))) (node (node (node (node (node (lf 5639) (lf 14182428744744) (lf 5639) (lf 5639)) (node (lf 8033879178167428) (lf 33056796) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 55937669) (lf 13080347835440) (lf 55937669) (lf 55937669)) (node (lf 16455422287022) (lf 8386823469955120) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 27017941637) (lf 17070935568468) (lf 27017941637) (lf 27017941637)) (node (lf 14645746219) (lf 7895889108576286) (lf 14645746219) (lf 14645746219)) (node (lf 107089) (lf 13490529011724) (lf 107089) (lf 107089)) (lf 209815)) (node (node (lf 10884489741) (lf 7471888054907920) (lf 10884489741) (lf 10884489741)) (node (lf 20897309151248) (lf 12530063273004) (lf 20897309151248) (lf 20897309151248)) (node (lf 23368217) (lf 6696732888421396) (lf 23368217) (lf 23368217)) (lf 212283)) (node (node (lf 42283671) (lf 6556820569615384) (lf 42283671) (lf 42283671)) (node (lf 33738290859) (lf 17070915889204) (lf 33738290859) (lf 33738290859)) (node (lf 28625445) (lf 15968461967422) (lf 28625445) (lf 28625445)) (lf 221561))) (node (node (node (lf 6836920372497540) (lf 13424771230766) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8104935117636742) (lf 15420836846620) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14114132551) (lf 6624850704607240) (lf 14114132551) (lf 14114132551)) (node (lf 16271059509) (lf 15968179900476) (lf 16271059509) (lf 16271059509))) (node (node (lf 44898955) (lf 11839088900112) (lf 44898955) (lf 44898955)) (node (lf 25412589197) (lf 6415535471877160) (lf 25412589197) (lf 25412589197)) (node (lf 107153) (lf 6908250365648908) (lf 107153) (lf 107153)) (lf 199957)) (node (node (lf 28097979021) (lf 12802238986264) (lf 28097979021) (lf 28097979021)) (node (lf 5516420955041973266) (lf 8741140557774892) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 42523) (lf 8386957150813204) (lf 42523) (lf 42523)) (lf 214345)) (node (node (lf 12803069781130) (lf 14588963235864) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471211567) (lf 8741141899952182) (lf 8471211567) (lf 8471211567)) (node (lf 62771943) (lf 8597240898675748) (lf 62771943) (lf 62771943)) (lf 26210232336))) (node (node (node (lf 51714693) (lf 30089971252) (lf 51714693) (lf 51714693)) (node (lf 44387977) (lf 6133921711937566) (lf 44387977) (lf 44387977)) (node (lf 8177095005538440) (lf 6626362533106696) (lf 8177095005538440) (lf 8177095005538440)) (lf 31779433)) (node (node (lf 45423237) (lf 10877037722640) (lf 45423237) (lf 45423237)) (node (lf 14911036943) (lf 7260785042027560) (lf 14911036943) (lf 14911036943)) (node (lf 32940337861) (lf 11703823127566) (lf 32940337861) (lf 32940337861)) (lf 217375)) (node (node (lf 7121154581) (lf 6133646028722200) (lf 7121154581) (lf 7121154581)) (node (lf 10840916898629652) (lf 7260785847333934) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 48719) (lf 12116950016038) (lf 48719) (lf 48719)) (lf 221527)) (node (node (lf 21381328527) (lf 11979749609500) (lf 21381328527) (lf 21381328527)) (node (lf 50163375) (lf 14596210993230) (lf 50163375) (lf 50163375)) (node (lf 31333388969) (lf 8385997494050854) (lf 31333388969) (lf 31333388969)) (lf 14182424550424))) (node (node (node (lf 70153) (lf 14182433463354) (lf 70153) (lf 70153)) (node (lf 25144679083) (lf 12803044304926) (lf 25144679083) (lf 25144679083)) (node (lf 106063) (lf 7331836686534664) (lf 106063) (lf 106063)) (lf 65923773)) (node (node (lf 27824823947) (lf 11839110404112) (lf 27824823947) (lf 27824823947)) (node (lf 25681548943) (lf 7471067179277356) (lf 25681548943) (lf 25681548943)) (node (lf 111303) (lf 8386818906552334) (lf 111303) (lf 111303)) (lf 216367)) (node (node (lf 14429715) (lf 11840184145944) (lf 14429715) (lf 14429715)) (node (lf 64843431) (lf 17066889342004) (lf 64843431) (lf 64843431)) (node (lf 124645) (lf 14317315465264) (lf 124645) (lf 124645)) (lf 200045)) (node (node (lf 18979) (lf 17065547159580) (lf 18979) (lf 18979)) (node (lf 25550741664) (lf 23664305712) (lf 25550741664) (lf 25550741664)) (node (lf 25028547102764) (lf 6697972791801898) (lf 25028547102764) (lf 25028547102764)) (lf 28496930844)))) (node (node (node (node (lf 75397) (lf 23128205356) (lf 75397) (lf 75397)) (node (lf 7394316839) (lf 15417615608860) (lf 7394316839) (lf 7394316839)) (node (lf 20746823) (lf 25261286972) (lf 20746823) (lf 20746823)) (node (lf 62509232) (lf 13080351243312) (lf 62509232) (lf 62509232))) (node (node (lf 27022140041) (lf 33337179256) (lf 27022140041) (lf 27022140041)) (node (lf 14642600485) (lf 15414402269214) (lf 14642600485) (lf 14642600485)) (node (lf 13040390673) (lf 6203738284902412) (lf 13040390673) (lf 13040390673)) (lf 198921)) (node (node (lf 19499129481) (lf 7472850127589392) (lf 19499129481) (lf 19499129481)) (node (lf 46489233) (lf 8738529217639468) (lf 46489233) (lf 46489233)) (node (lf 65385173) (lf 6908251439390740) (lf 65385173) (lf 65385173)) (lf 197951)) (node (node (lf 56967833) (lf 12527378918424) (lf 56967833) (lf 56967833)) (node (lf 8809175004832938) (lf 33319088180) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 61196997) (lf 6203878945082404) (lf 61196997) (lf 61196997)) (lf 210303))) (node (node (node (lf 9703941) (lf 15416559452206) (lf 9703941) (lf 9703941)) (node (lf 5513169417) (lf 17070915889180) (lf 5513169417) (lf 5513169417)) (node (lf 10890807817) (lf 12116138418184) (lf 10890807817) (lf 10890807817)) (lf 65399509)) (node (node (lf 53302923) (lf 12801165244432) (lf 53302923) (lf 53302923)) (node (lf 12942929384612) (lf 8737704047041576) (lf 12942929384612) (lf 12942929384612)) (node (lf 59089553) (lf 6697968765270028) (lf 59089553) (lf 59089553)) (lf 214297)) (node (node (lf 7330465535302796) (lf 15413589063704) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 16654588003474) (lf 12805191788590) (lf 16654588003474) (lf 16654588003474)) (node (lf 6237280849675981850) (lf 11704364717092) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216399)) (node (node (lf 9998691925767188) (lf 11566088993820) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17062196783) (lf 7895068232945722) (lf 17062196783) (lf 17062196783)) (node (lf 64872167) (lf 8175715625236516) (lf 64872167) (lf 64872167)) (lf 15419373043728))) (node (node (node (lf 6907426824589445) (lf 33317488180) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31319216805) (lf 7048715393062942) (lf 31319216805) (lf 31319216805)) (node (lf 104011) (lf 7330462296989704) (lf 104011) (lf 104011)) (lf 65399529)) (node (node (lf 10607664647) (lf 7470651104317456) (lf 10607664647) (lf 10607664647)) (node (lf 14914706983) (lf 12804404311080) (lf 14914706983) (lf 14914706983)) (node (lf 16796195850388) (lf 16376747580430) (lf 16796195850388) (lf 16796195850388)) (lf 199973)) (node (node (lf 4974933053048890372) (lf 7470652178059288) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 93751) (lf 12805209617454) (lf 93751) (lf 93751)) (node (lf 114383) (lf 12117486886954) (lf 114383) (lf 114383)) (lf 207763)) (node (node (lf 7824008820896918) (lf 14591099686940) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25684696735) (lf 17072528093280) (lf 25684696735) (lf 25684696735)) (node (lf 31332864681) (lf 6697972254930982) (lf 31332864681) (lf 31332864681)) (lf 17068642594840))) (node (node (node (lf 9804456457) (lf 17067437518906) (lf 9804456457) (lf 9804456457)) (node (lf 8245123388097674) (lf 21239457822) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14918915655) (lf 8599298724896776) (lf 14918915655) (lf 14918915655)) (lf 65661116)) (node (node (lf 6132957785691270) (lf 8737700825816080) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6697148857535630) (lf 12530044397612) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 102039) (lf 11703824700436) (lf 102039) (lf 102039)) (lf 208177)) (node (node (lf 41758343) (lf 7471064494922776) (lf 41758343) (lf 41758343)) (node (lf 127671) (lf 14593515615284) (lf 127671) (lf 127671)) (node (lf 118467) (lf 12943194355762) (lf 118467) (lf 118467)) (lf 197999)) (node (node (lf 84643) (lf 12805191785500) (lf 84643) (lf 84643)) (node (lf 102083) (lf 25543360062) (lf 102083) (lf 102083)) (node (lf 122479) (lf 13079545936938) (lf 122479) (lf 122479)) (lf 33328787484)))) (node (node (node (node (lf 75399) (lf 14182429793324) (lf 75399) (lf 75399)) (node (lf 5299825683971458054) (lf 14181197181980) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 52792967) (lf 16383604743228) (lf 52792967) (lf 52792967)) (node (lf 60924080) (lf 8597929972496434) (lf 60924080) (lf 60924080))) (node (node (lf 7048439726935172) (lf 10464701460496) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199096845) (lf 6415398032922664) (lf 8199096845) (lf 8199096845)) (node (lf 30253883081) (lf 6204150601765900) (lf 30253883081) (lf 30253883081)) (lf 216331)) (node (node (lf 21647138441) (lf 14587889494032) (lf 21647138441) (lf 21647138441)) (node (lf 46488209) (lf 8739491290320940) (lf 46488209) (lf 46488209)) (node (lf 59093657) (lf 6626913899537428) (lf 59093657) (lf 59093657)) (lf 198981)) (node (node (lf 8141339) (lf 8738526533284888) (lf 8141339) (lf 8141339)) (node (lf 8202775085) (lf 8738530559816758) (lf 8202775085) (lf 8202775085)) (node (lf 60132005) (lf 6626366291203108) (lf 60132005) (lf 60132005)) (lf 217471))) (node (node (node (lf 18098693) (lf 23396678702) (lf 18098693) (lf 18098693)) (node (lf 14103629321) (lf 33319088156) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877872648) (lf 5851894024521736) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 31780407)) (node (node (lf 6047408653) (lf 17061789054992) (lf 6047408653) (lf 6047408653)) (node (lf 89647) (lf 14591099693096) (lf 89647) (lf 89647)) (node (lf 124627) (lf 12938080450572) (lf 124627) (lf 124627)) (lf 211229)) (node (node (lf 40708755) (lf 10878092065816) (lf 40708755) (lf 40708755)) (node (lf 15719492147) (lf 17065815599150) (lf 15719492147) (lf 15719492147)) (node (lf 128715) (lf 13078754262052) (lf 128715) (lf 128715)) (lf 212309)) (node (node (lf 10069194215795726) (lf 12803044293660) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062194719) (lf 14593526638650) (lf 17062194719) (lf 17062194719)) (node (lf 60657319) (lf 13078740630564) (lf 60657319) (lf 60657319)) (lf 13421544225816))) (node (node (node (lf 10231303) (lf 12806293058614) (lf 10231303) (lf 10231303)) (node (lf 46486153) (lf 11840989452318) (lf 46486153) (lf 46486153)) (node (lf 54367883) (lf 6697968228399112) (lf 54367883) (lf 54367883)) (lf 128635)) (node (node (lf 6316367371) (lf 6133919832889360) (lf 6316367371) (lf 6316367371)) (node (lf 23802500775) (lf 8739903070313512) (lf 23802500775) (lf 23802500775)) (node (lf 45591) (lf 6696732083115022) (lf 45591) (lf 45591)) (lf 197927)) (node (node (lf 14588969297028) (lf 11840164747288) (lf 14588969297028) (lf 14588969297028)) (node (lf 10915272581735462) (lf 14591916025902) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 30257295568) (lf 13491876431914) (lf 30257295568) (lf 30257295568)) (lf 217441)) (node (node (lf 42286745) (lf 11980286482460) (lf 42286745) (lf 42286745)) (node (lf 50166449) (lf 15349712975884) (lf 50166449) (lf 50166449)) (node (lf 120427) (lf 12941570111526) (lf 120427) (lf 120427)) (lf 26218093596))) (node (node (node (lf 4758337232222555140) (lf 17069324955720) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6588487205) (lf 7893827524258846) (lf 6588487205) (lf 6588487205)) (node (lf 6020685853485730830) (lf 5991532539160588) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 6885977045520137278)) (node (node (lf 7259959083209862) (lf 14587878467600) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6589012521) (lf 15416273430572) (lf 6589012521) (lf 6589012521)) (node (lf 25473621) (lf 13078214245396) (lf 25473621) (lf 25473621)) (lf 219445)) (node (node (lf 19244814706696) (lf 12527360043032) (lf 19244814706696) (lf 19244814706696)) (node (lf 33333792920) (lf 14595394670644) (lf 33333792920) (lf 33333792920)) (node (lf 100003) (lf 13081975487548) (lf 100003) (lf 100003)) (lf 218023)) (node (node (lf 84517) (lf 23386938396) (lf 84517) (lf 84517)) (node (lf 11406618186253316) (lf 15349719267364) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 12885122300288046) (lf 6908392636441648) (lf 12885122300288046) (lf 12885122300288046)) (lf 13424767036446)))) (node (node (node (node (lf 83595) (lf 23128243244) (lf 83595) (lf 83595)) (node (lf 31050256007) (lf 24997557276) (lf 31050256007) (lf 31050256007)) (node (lf 102985) (lf 7327988395808776) (lf 102985) (lf 102985)) (node (lf 64874163) (lf 8176268602279996) (lf 64874163) (lf 64874163))) (node (node (lf 11278859) (lf 8736188997316624) (lf 11278859) (lf 11278859)) (node (lf 23801976485) (lf 7893141671663656) (lf 23801976485) (lf 23801976485)) (node (lf 54894225) (lf 11701129860108) (lf 54894225) (lf 54894225)) (lf 208141)) (node (node (lf 23794621065) (lf 11840162641944) (lf 23794621065) (lf 23794621065)) (node (lf 90769) (lf 14179330726956) (lf 90769) (lf 90769)) (node (lf 47691) (lf 6909076073117716) (lf 47691) (lf 47691)) (lf 209221)) (node (node (lf 15482395) (lf 13764329508888) (lf 15482395) (lf 15482395)) (node (lf 96955) (lf 7473267544726582) (lf 96955) (lf 96955)) (node (lf 27577895) (lf 6697147352768548) (lf 27577895) (lf 27577895)) (lf 26210220048))) (node (node (node (lf 43324037) (lf 27700010036) (lf 43324037) (lf 43324037)) (node (lf 14105727497) (lf 6415121812836382) (lf 14105727497) (lf 14105727497)) (node (lf 31327621769) (lf 6203875186985992) (lf 31327621769) (lf 31327621769)) (lf 64874167)) (node (node (lf 38083211) (lf 6414432739015696) (lf 38083211) (lf 38083211)) (node (lf 8468586023) (lf 6556822717099048) (lf 8468586023) (lf 8468586023)) (node (lf 6128983214411523140) (lf 16786373269516) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 220445)) (node (node (lf 76309) (lf 7892177451498520) (lf 76309) (lf 76309)) (node (lf 8201194005) (lf 7893829671742510) (lf 8201194005) (lf 8201194005)) (node (lf 25475669) (lf 22053705764) (lf 25475669) (lf 25475669)) (lf 210263)) (node (node (lf 5155429569463331854) (lf 15414394371100) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11197297448213534) (lf 7895894745720904) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 12673603213496360) (lf 6696735304340518) (lf 12673603213496360) (lf 12673603213496360)) (lf 26212329496))) (node (node (node (lf 43848327) (lf 17068650459190) (lf 43848327) (lf 43848327)) (node (lf 87595) (lf 7893277768440862) (lf 87595) (lf 87595)) (node (lf 27970341004) (lf 12937543579656) (lf 27970341004) (lf 27970341004)) (lf 128747)) (node (node (lf 21378702983) (lf 7048713514014736) (lf 21378702983) (lf 21378702983)) (node (lf 32124526247) (lf 6415536008748076) (lf 32124526247) (lf 32124526247)) (node (lf 60951) (lf 6697969033705486) (lf 60951) (lf 60951)) (lf 207143)) (node (node (lf 28494080644) (lf 7259820821862424) (lf 28494080644) (lf 28494080644)) (node (lf 48064167) (lf 12806265531444) (lf 48064167) (lf 48064167)) (node (lf 54887) (lf 12255731147824) (lf 54887) (lf 54887)) (lf 201065)) (node (node (lf 42283665) (lf 13766999693340) (lf 42283665) (lf 42283665)) (node (lf 50160289) (lf 28361959444) (lf 50160289) (lf 50160289)) (node (lf 62772907) (lf 6908254392180778) (lf 62772907) (lf 62772907)) (lf 26220194844))) (node (node (node (lf 27022135943) (lf 17070130262094) (lf 27022135943) (lf 27022135943)) (node (lf 8199099941) (lf 7894102402167838) (lf 8199099941) (lf 8199099941)) (node (lf 7825252091006094) (lf 11703822603276) (lf 7825252091006094) (lf 7825252091006094)) (lf 203659)) (node (node (lf 10876100109) (lf 6556819495873552) (lf 10876100109) (lf 10876100109)) (node (lf 20897309677608) (lf 7049404466883628) (lf 20897309677608) (lf 20897309677608)) (node (lf 25473609) (lf 6274108103346196) (lf 25473609) (lf 25473609)) (lf 214327)) (node (node (lf 19253271211016) (lf 14588952209432) (lf 19253271211016) (lf 19253271211016)) (node (lf 5660817894048293914) (lf 15420836846644) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 27576901) (lf 25274931260) (lf 27576901) (lf 27576901)) (lf 214393)) (node (node (lf 5263726380768838660) (lf 27669325852) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 60134085) (lf 15349719791654) (lf 60134085) (lf 60134085)) (node (lf 62772911) (lf 6909079831214128) (lf 62772911) (lf 62772911)) (lf 17068644167710))))) (node (node (node (node (node (lf 4650039322884967428) (lf 14594745608232) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15690632610948) (lf 12806265531420) (lf 15690632610948) (lf 15690632610948)) (node (lf 30791797381) (lf 29976746032) (lf 30791797381) (lf 30791797381)) (node (lf 62771921) (lf 8597929704060976) (lf 62771921) (lf 62771921))) (node (node (lf 27022135941) (lf 28496952404) (lf 27022135941) (lf 27022135941)) (node (lf 14641550861) (lf 8740314044999710) (lf 14641550861) (lf 14641550861)) (node (lf 13040393801) (lf 15964430192652) (lf 13040393801) (lf 13040393801)) (lf 218023)) (node (node (lf 10884489737) (lf 7894100523119632) (lf 10884489737) (lf 10884489737)) (node (lf 46489261) (lf 7260785578898476) (lf 46489261) (lf 46489261)) (node (lf 31765017) (lf 11702203601940) (lf 31765017) (lf 31765017)) (lf 215355)) (node (node (lf 40185481) (lf 7471614250740760) (lf 40185481) (lf 40185481)) (node (lf 25684694683) (lf 28487231540) (lf 25684694683) (lf 25684694683)) (node (lf 30722597) (lf 25543366718) (lf 30722597) (lf 30722597)) (lf 199555))) (node (node (node (lf 68101) (lf 12805219316782) (lf 68101) (lf 68101)) (node (lf 8104935922943110) (lf 17070110579740) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 10890808841) (lf 7328538151626760) (lf 10890808841) (lf 10890808841)) (node (lf 65399539) (lf 8389848737566780) (lf 65399539) (lf 65399539))) (node (node (lf 53287563) (lf 11976528377872) (lf 53287563) (lf 53287563)) (node (lf 25413638821) (lf 6556272961281064) (lf 25413638821) (lf 25413638821)) (node (lf 59089609) (lf 12113446723596) (lf 59089609) (lf 59089609)) (lf 205077)) (node (node (lf 28093784713) (lf 13764315330584) (lf 28093784713) (lf 28093784713)) (node (lf 32664020627) (lf 15416281317420) (lf 32664020627) (lf 32664020627)) (node (lf 63051) (lf 8598063384919060) (lf 63051) (lf 63051)) (lf 216393)) (node (node (lf 8194894349) (lf 8741137873420312) (lf 8194894349) (lf 8194894349)) (node (lf 8471211551) (lf 15417623494710) (lf 8471211551) (lf 8471211551)) (node (lf 64869095) (lf 6697971986495524) (lf 64869095) (lf 64869095)) (lf 13424763366416))) (node (node (node (lf 43330181) (lf 30115938356) (lf 43330181) (lf 43330181)) (node (lf 61166247) (lf 11840970053662) (lf 61166247) (lf 61166247)) (node (lf 8177644761352328) (lf 7330049980126216) (lf 8177644761352328) (lf 8177644761352328)) (lf 13237654830239832)) (node (node (lf 11839114384516) (lf 6063276210278416) (lf 11839114384516) (lf 11839114384516)) (node (lf 6319525391) (lf 7471891276133416) (lf 6319525391) (lf 6319525391)) (node (lf 16796599297220) (lf 12116139991054) (lf 16796599297220) (lf 16796599297220)) (lf 218399)) (node (node (lf 11416121877) (lf 11565286838296) (lf 11416121877) (lf 11416121877)) (node (lf 10844766129644580) (lf 7471892081439790) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 65119) (lf 12941583743014) (lf 65119) (lf 65119)) (lf 210267)) (node (node (lf 25677346447) (lf 22562230300) (lf 25677346447) (lf 25677346447)) (node (lf 50163359) (lf 8741145926484052) (lf 50163359) (lf 50163359)) (node (lf 65393381) (lf 6626916315456550) (lf 65393381) (lf 65393381)) (lf 14594741413912))) (node (node (node (lf 3359904263) (lf 14594750326842) (lf 3359904263) (lf 3359904263)) (node (lf 31587130027) (lf 14589757515806) (lf 31587130027) (lf 31587130027)) (node (lf 10892383815) (lf 8177086256685064) (lf 10892383815) (lf 10892383815)) (lf 128244)) (node (node (lf 23529856647) (lf 6556269740055568) (lf 23529856647) (lf 23529856647)) (node (lf 32128196267) (lf 7893279647489068) (lf 32128196267) (lf 32128196267)) (node (lf 126681) (lf 7331425174977550) (lf 126681) (lf 126681)) (lf 198961)) (node (node (lf 14433815) (lf 11977603701784) (lf 14433815) (lf 14433815)) (node (lf 8668436843023510) (lf 24460684340) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 117443) (lf 15966582919216) (lf 117443) (lf 117443)) (lf 203117)) (node (node (lf 20003) (lf 23118501916) (lf 20003) (lf 20003)) (node (lf 35395) (lf 23664311856) (lf 35395) (lf 35395)) (node (lf 25028547102764) (lf 6909079025907754) (lf 25028547102764) (lf 25028547102764)) (lf 28505319452)))) (node (node (node (node (lf 83589) (lf 26217572396) (lf 83589) (lf 83589)) (node (lf 7394315783) (lf 17066889341980) (lf 7394315783) (lf 7394315783)) (node (lf 5876288089845695494) (lf 28369279036) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 32004743344) (lf 13492668106800) (lf 32004743344) (lf 32004743344))) (node (node (lf 5921439234722948) (lf 10464695169040) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8200149517) (lf 17063669723166) (lf 8200149517) (lf 8200149517)) (node (lf 54894281) (lf 6625950753114124) (lf 54894281) (lf 54894281)) (lf 201993)) (node (node (lf 21647138445) (lf 8739487532224528) (lf 21647138445) (lf 21647138445)) (node (lf 90799) (lf 12804941181996) (lf 90799) (lf 90799)) (node (lf 56994457) (lf 7330463907602452) (lf 56994457) (lf 56994457)) (lf 205119)) (node (node (lf 56963721) (lf 7260782894543896) (lf 56963721) (lf 56963721)) (node (lf 8809175004832922) (lf 7049680686969910) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 61196965) (lf 6626091413294116) (lf 61196965) (lf 61196965)) (lf 211867))) (node (node (node (lf 18092549) (lf 15419380908078) (lf 18092549) (lf 18092549)) (node (lf 14103629349) (lf 28487231516) (lf 14103629349) (lf 14103629349)) (node (lf 11964549641) (lf 12940772145160) (lf 11964549641) (lf 11964549641)) (lf 64342741)) (node (node (lf 72205) (lf 13763241588752) (lf 72205) (lf 72205)) (node (lf 12942929384588) (lf 11979770584104) (lf 12942929384588) (lf 12942929384588)) (node (lf 43603) (lf 6909074999375884) (lf 43603) (lf 43603)) (lf 217369)) (node (node (lf 7330465535302792) (lf 17062862796824) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 16655124874386) (lf 13767268132910) (lf 16655124874386) (lf 16655124874386)) (node (lf 128735) (lf 12116681580580) (lf 128735) (lf 128735)) (lf 218447)) (node (node (lf 9998691925767180) (lf 11840967949340) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 17062196767) (lf 8739493169369146) (lf 17062196767) (lf 17062196767)) (node (lf 62770887) (lf 12941301676068) (lf 62770887) (lf 62770887)) (lf 17068640497680))) (node (node (node (lf 3936775) (lf 33337176116) (lf 3936775) (lf 3936775)) (node (lf 44386953) (lf 7470927861274654) (lf 44386953) (lf 44386953)) (node (lf 28089931) (lf 8174887233413128) (lf 28089931) (lf 28089931)) (lf 65399513)) (node (node (lf 6316368399) (lf 7892863572529168) (lf 6316368399) (lf 6316368399)) (node (lf 14910508559) (lf 7261747114709032) (lf 14910508559) (lf 14910508559)) (node (lf 48729) (lf 6625951021549582) (lf 48729) (lf 48729)) (lf 202021)) (node (node (lf 28628560531) (lf 8737289582694424) (lf 28628560531) (lf 28628560531)) (node (lf 8470160935) (lf 8739903875619886) (lf 8470160935) (lf 8470160935)) (node (lf 114335) (lf 12254925841450) (lf 114335) (lf 114335)) (lf 211297)) (node (node (lf 7824008820896910) (lf 15415736553500) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25683648159) (lf 12937537026056) (lf 25683648159) (lf 25683648159)) (node (lf 65393353) (lf 6909078489036838) (lf 65393353) (lf 65393353)) (lf 26212367384))) (node (node (node (lf 9808650761) (lf 17068651507770) (lf 9808650761) (lf 9808650761)) (node (lf 8245948021818506) (lf 6556821374921758) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14918913551) (lf 6624438924614668) (lf 14918913551) (lf 14918913551)) (lf 125116)) (node (node (lf 7259957204161670) (lf 11976549358608) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926004390) (lf 12804923353132) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 126615) (lf 12116141563924) (lf 126615) (lf 126615)) (lf 197939)) (node (node (lf 48053911) (lf 7893276963134488) (lf 48053911) (lf 48053911)) (node (lf 86681) (lf 15418152481844) (lf 86681) (lf 86681)) (node (lf 124651) (lf 13080633310258) (lf 124651) (lf 124651)) (lf 203119)) (node (node (lf 85667) (lf 14179586563100) (lf 85667) (lf 85667)) (node (lf 104131) (lf 58540140) (lf 104131) (lf 104131)) (node (lf 17074804303) (lf 13491862800426) (lf 17074804303) (lf 17074804303)) (lf 33337176092)))) (node (node (node (node (lf 83591) (lf 15416291016748) (lf 83591) (lf 83591)) (node (lf 5299825684776764422) (lf 14593515615260) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 60661447) (lf 16385215355964) (lf 60661447) (lf 60661447)) (node (lf 124531) (lf 7331431348993084) (lf 124531) (lf 124531))) (node (node (lf 7048439728771718) (lf 6414020422152208) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746213) (lf 6556135522326568) (lf 14645746213) (lf 14645746213)) (node (lf 54894281) (lf 6626363069977612) (lf 54894281) (lf 54894281)) (lf 198925)) (node (node (lf 28089589385) (lf 17061790674960) (lf 28089589385) (lf 28089589385)) (node (lf 46486161) (lf 13767013863468) (lf 46486161) (lf 46486161)) (node (lf 65385161) (lf 6697282644239380) (lf 65385161) (lf 65385161)) (lf 200005)) (node (node (lf 15481371) (lf 12802256827416) (lf 15481371) (lf 15481371)) (node (lf 8202775069) (lf 12806283359286) (lf 8202775069) (lf 8202775069)) (node (lf 118375) (lf 6696735035905060) (lf 118375) (lf 118375)) (lf 219519))) (node (node (node (lf 18106885) (lf 26220194868) (lf 18106885) (lf 18106885)) (node (lf 6587435529) (lf 6063278089326622) (lf 6587435529) (lf 6587435529)) (node (lf 31327621831) (lf 6203737748031496) (lf 31327621831) (lf 31327621831)) (lf 33353271)) (node (node (lf 9432437527680004) (lf 19360397328) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 6589011495) (lf 15415736559656) (lf 6589011495) (lf 6589011495)) (node (lf 108179) (lf 8386818638116876) (lf 108179) (lf 108179)) (lf 212253)) (node (node (lf 47000211) (lf 6414433812757528) (lf 47000211) (lf 47000211)) (node (lf 7126927893) (lf 23386941486) (lf 7126927893) (lf 7126927893)) (node (lf 104091) (lf 13491071125540) (lf 104091) (lf 104091)) (lf 214357)) (node (node (lf 10069198377858070) (lf 13765120637980) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062190623) (lf 8741142436823098) (lf 17062190623) (lf 17062190623)) (node (lf 8671741968485542) (lf 16377276061732) (lf 8671741968485542) (lf 8671741968485542)) (lf 11979106311192))) (node (node (node (lf 18632199) (lf 13425310200886) (lf 18632199) (lf 18632199)) (node (lf 61170345) (lf 11978409008158) (lf 61170345) (lf 61170345)) (node (lf 54892173) (lf 6909074462504968) (lf 54892173) (lf 54892173)) (lf 33355379)) (node (node (lf 6316367367) (lf 11839091005456) (lf 6316367367) (lf 6316367367)) (node (lf 23802500751) (lf 14178793856040) (lf 23802500751) (lf 23802500751)) (node (lf 42567) (lf 6626775655276558) (lf 42567) (lf 42567)) (lf 200999)) (node (node (lf 28494080658) (lf 6415395885439000) (lf 28494080658) (lf 28494080658)) (node (lf 10915272581735446) (lf 8741140826210350) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 30257295520) (lf 15965777612842) (lf 30257295520) (lf 30257295520)) (lf 218465)) (node (node (lf 42286737) (lf 23099103260) (lf 42286737) (lf 42286737)) (node (lf 50166433) (lf 13075512851468) (lf 50166433) (lf 50166433)) (node (lf 29153899) (lf 8386822127777830) (lf 29153899) (lf 29153899)) (lf 42756124))) (node (node (node (lf 4758337233296296964) (lf 26894728264) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8200149547) (lf 8738252460682270) (lf 8200149547) (lf 8200149547)) (node (lf 32132931215) (lf 6202638773266444) (lf 32132931215) (lf 32132931215)) (lf 33354337)) (node (node (lf 74257) (lf 15412515334160) (lf 74257) (lf 74257)) (node (lf 6589012497) (lf 17065547163692) (lf 6589012497) (lf 6589012497)) (node (lf 23374409) (lf 15964432289812) (lf 23374409) (lf 23374409)) (lf 220469)) (node (node (lf 9857674860046344) (lf 12802238998552) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 95803) (lf 15420031537204) (lf 95803) (lf 95803)) (node (lf 8530729332999330) (lf 13494292351036) (lf 8530729332999330) (lf 8530729332999330)) (lf 203659)) (node (node (lf 7125357093) (lf 24441808924) (lf 7125357093) (lf 7125357093)) (node (lf 5840189336398889988) (lf 29973600292) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12886153764576302) (lf 12255717516336) (lf 12886153764576302) (lf 12886153764576302)) (lf 14182426123294)))) (node (node (node (node (lf 99979) (lf 26217610284) (lf 99979) (lf 99979)) (node (lf 6415535501558918) (lf 15420031537180) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 10890808901) (lf 6624438387743752) (lf 10890808901) (lf 10890808901)) (node (lf 65922739) (lf 13494278719548) (lf 65922739) (lf 65922739))) (node (node (lf 4794436536768141323) (lf 10464720859152) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 23801976461) (lf 8737566608087080) (lf 23801976461) (lf 23801976461)) (node (lf 107209) (lf 8596687921632268) (lf 107209) (lf 107209)) (lf 215313)) (node (node (lf 28089588361) (lf 11977602119704) (lf 28089588361) (lf 28089588361)) (node (lf 91699) (lf 7895890987624492) (lf 91699) (lf 91699)) (node (lf 63069) (lf 12939154192404) (lf 63069) (lf 63069)) (lf 197959)) (node (node (lf 41760403) (lf 8739900922829848) (lf 41760403) (lf 41760403)) (node (lf 49641133) (lf 7895892329801782) (lf 49641133) (lf 49641133)) (node (lf 31252071) (lf 8174890991509540) (lf 31252071) (lf 31252071)) (lf 13421542128656))) (node (node (node (lf 51712645) (lf 28505319476) (lf 51712645) (lf 51712645)) (node (lf 23800925861) (lf 6555859302240286) (lf 23800925861) (lf 23800925861)) (node (lf 31329718921) (lf 6626087655197704) (lf 31329718921) (lf 31329718921)) (lf 17075645566134)) (node (node (lf 23257750149) (lf 6555170228419600) (lf 23257750149) (lf 23257750149)) (node (lf 6589009423) (lf 7471616398224424) (lf 6589009423) (lf 6589009423)) (node (lf 6128138514200037396) (lf 6624851509913614) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 210207)) (node (node (lf 3898878483) (lf 8736602387921944) (lf 3898878483) (lf 3898878483)) (node (lf 15719492133) (lf 8738254608165934) (lf 15719492133) (lf 15719492133)) (node (lf 25475613) (lf 16377289169956) (lf 25475613) (lf 25475613)) (lf 214359)) (node (node (lf 21650814607) (lf 17063668104220) (lf 21650814607) (lf 21650814607)) (node (lf 50165431) (lf 8740319682144328) (lf 50165431) (lf 50165431)) (node (lf 65393383) (lf 6626778876502054) (lf 65393383) (lf 65393383)) (lf 13424765463576))) (node (node (node (lf 43851399) (lf 26220231734) (lf 43851399) (lf 43851399)) (node (lf 7931189803) (lf 8737702704864286) (lf 7931189803) (lf 7931189803)) (node (lf 54629516) (lf 8386818101245960) (lf 54629516) (lf 54629516)) (lf 128699)) (node (node (lf 23529857679) (lf 7470925982226448) (lf 23529857679) (lf 23529857679)) (node (lf 25681548967) (lf 6556273498151980) (lf 25681548967) (lf 25681548967)) (node (lf 6165082517612825622) (lf 6909075267811342) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 208167)) (node (node (lf 77335) (lf 7470927055968280) (lf 77335) (lf 77335)) (node (lf 48064151) (lf 14180660309044) (lf 48064151) (lf 48064151)) (node (lf 6381115388755739682) (lf 12942925920304) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207209)) (node (node (lf 59064985) (lf 14179318126620) (lf 59064985) (lf 59064985)) (node (lf 96945) (lf 29972572180) (lf 96945) (lf 96945)) (node (lf 65918635) (lf 12117473255466) (lf 65918635) (lf 65918635)) (lf 25007256604))) (node (node (node (lf 20573393541) (lf 27700034638) (lf 20573393541) (lf 20573393541)) (node (lf 6051088909) (lf 8738527338591262) (lf 6051088909) (lf 6051088909)) (node (lf 8389164252632206) (lf 12116139466764) (lf 8389164252632206) (lf 8389164252632206)) (lf 204035)) (node (node (lf 6581132809) (lf 7471613176998928) (lf 6581132809) (lf 6581132809)) (node (lf 10699422554935312) (lf 7471616935095340) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 31769177) (lf 6625951826855956) (lf 31769177) (lf 31769177)) (lf 219447)) (node (node (lf 19253271209992) (lf 15413589075992) (lf 19253271209992) (lf 19253271209992)) (node (lf 5660817894048289818) (lf 17070110579764) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 27576869) (lf 16792827258940) (lf 27576869) (lf 27576869)) (lf 215971)) (node (node (lf 23264053893) (lf 28476205084) (lf 23264053893) (lf 23264053893)) (node (lf 52791941) (lf 14525088692272) (lf 52791941) (lf 52791941)) (node (lf 62770895) (lf 7331292299425840) (lf 62770895) (lf 62770895)) (lf 26213940254))))) (node (node (node (node (node (lf 69253) (lf 15419379335208) (lf 69253) (lf 69253)) (node (lf 15691169481860) (lf 13768341875740) (lf 15691169481860) (lf 15691169481860)) (node (lf 8036632260609156) (lf 13080613125170) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61186737) (lf 6909217270168624) (lf 61186737) (lf 61186737))) (node (node (lf 22722978441) (lf 17072546181216) (lf 22722978441) (lf 22722978441)) (node (lf 8200149541) (lf 14589768542238) (lf 8200149541) (lf 8200149541)) (node (lf 10892382737) (lf 21511591948) (lf 10892382737) (lf 10892382737)) (lf 220075)) (node (node (lf 9575649051678728) (lf 8738525459543056) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 46489261) (lf 7471891813004332) (lf 46489261) (lf 46489261)) (node (lf 59093717) (lf 6626776460582932) (lf 59093717) (lf 59093717)) (lf 219451)) (node (node (lf 40184457) (lf 7893826718952472) (lf 40184457) (lf 40184457)) (node (lf 33738815147) (lf 17072526508084) (lf 33738815147) (lf 33738815147)) (node (lf 26511909) (lf 16380778830910) (lf 26511909) (lf 26511909)) (lf 201607))) (node (node (node (lf 3412485) (lf 13425308103726) (lf 3412485) (lf 3412485)) (node (lf 86569) (lf 27681922076) (lf 86569) (lf 86569)) (node (lf 14112034313) (lf 11291504691208) (lf 14112034313) (lf 14112034313)) (node (lf 64349909) (lf 16380497287228) (lf 64349909) (lf 64349909))) (node (node (lf 44899979) (lf 19340998672) (lf 44899979) (lf 44899979)) (node (lf 23801973389) (lf 7048854174194728) (lf 23801973389) (lf 23801973389)) (node (lf 30253879953) (lf 8597100238495756) (lf 30253879953) (lf 30253879953)) (lf 211225)) (node (node (lf 6203464102779016) (lf 14176633763864) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 12806297306258) (lf 17065548771372) (lf 12806297306258) (lf 12806297306258)) (node (lf 38427) (lf 8601361919826964) (lf 38427) (lf 38427)) (lf 210255)) (node (node (lf 9996488740972556) (lf 15413596962840) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17062196791) (lf 17066890948662) (lf 17062196791) (lf 17062196791)) (node (lf 61198023) (lf 6909078220601380) (lf 61198023) (lf 61198023)) (lf 12803737941008))) (node (node (node (lf 51718789) (lf 33317480483) (lf 51718789) (lf 51718789)) (node (lf 31317118601) (lf 6415396690745374) (lf 31317118601) (lf 31317118601)) (node (lf 8177645701663880) (lf 6626774849970184) (lf 8177645701663880) (lf 8177645701663880)) (lf 65400565)) (node (node (lf 73231) (lf 6555857423192080) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 7894103744345128) (lf 14910510631) (lf 14910510631)) (node (lf 14872050501780) (lf 12940773718030) (lf 14872050501780) (lf 14872050501780)) (lf 220447)) (node (node (lf 11422413333) (lf 6415121007530008) (lf 11422413333) (lf 11422413333)) (node (lf 10844766129644564) (lf 7894104549651502) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 48671) (lf 13079022697510) (lf 48671) (lf 48671)) (lf 212315)) (node (node (lf 25677344399) (lf 12529507520540) (lf 25677344399) (lf 25677344399)) (node (lf 50159263) (lf 15421650026580) (lf 50159263) (lf 50159263)) (node (lf 61197001) (lf 6697285060158502) (lf 61197001) (lf 61197001)) (lf 15419375140888))) (node (node (node (lf 3359904261) (lf 15418170064954) (lf 3359904261) (lf 3359904261)) (node (lf 6556273527833738) (lf 15414394382366) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 10892383759) (lf 14311933124616) (lf 10892383759) (lf 10892383759)) (lf 65661116)) (node (node (lf 27824823943) (lf 7471063421180944) (lf 27824823943) (lf 27824823943)) (node (lf 32123999887) (lf 8737704583912492) (lf 32123999887) (lf 32123999887)) (node (lf 111255) (lf 8386956345506830) (lf 111255) (lf 111255)) (lf 201009)) (node (node (lf 41759383) (lf 6415533324393496) (lf 41759383) (lf 41759383)) (node (lf 93865) (lf 13768878748724) (lf 93865) (lf 93865)) (node (lf 120551) (lf 23664318512) (lf 120551) (lf 120551)) (lf 207213)) (node (node (lf 22051) (lf 23367539740) (lf 22051) (lf 22051)) (node (lf 36419) (lf 29976772656) (lf 36419) (lf 36419)) (node (lf 25028547102764) (lf 8175716430542890) (lf 25028547102764) (lf 25028547102764)) (lf 30107549724)))) (node (node (node (node (lf 99973) (lf 12804950881324) (lf 99973) (lf 99973)) (node (lf 13838868007) (lf 24460684316) (lf 13838868007) (lf 13838868007)) (node (lf 54366919) (lf 25261293116) (lf 54366919) (lf 54366919)) (node (lf 62496944) (lf 16791205107760) (lf 62496944) (lf 62496944))) (node (node (lf 7047339141565572) (lf 5569595485728784) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645748269) (lf 6133923054114856) (lf 14645748269) (lf 14645748269)) (node (lf 59089615) (lf 11288812996620) (lf 59089615) (lf 59089615)) (lf 206089)) (node (node (lf 23794622093) (lf 7895887229528080) (lf 23794622093) (lf 23794622093)) (node (lf 46488233) (lf 7472853885685804) (lf 46488233) (lf 46488233)) (node (lf 59093705) (lf 12114520465428) (lf 59093705) (lf 59093705)) (lf 209815)) (node (node (lf 7610840062175368) (lf 7471889128649752) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8809175004828826) (lf 7471893155181622) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 64342725) (lf 8174203796737060) (lf 64342725) (lf 64342725)) (lf 213375))) (node (node (node (lf 18094597) (lf 17065826906158) (lf 18094597) (lf 18094597)) (node (lf 6587436553) (lf 17072526508060) (lf 6587436553) (lf 6587436553)) (node (lf 14112033289) (lf 13078211099656) (lf 14112033289) (lf 14112033289)) (lf 17075377129684)) (node (node (lf 3896777227) (lf 14587878455312) (lf 3896777227) (lf 3896777227)) (node (lf 12942525941900) (lf 12529507526696) (lf 12942525941900) (lf 12942525941900)) (node (lf 109267) (lf 7331287467587596) (lf 109267) (lf 109267)) (lf 218393)) (node (node (lf 7330465535301768) (lf 20434139160) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8201201189) (lf 14591904999470) (lf 8201201189) (lf 8201201189)) (node (lf 128723) (lf 12254120535076) (lf 128723) (lf 128723)) (lf 221519)) (node (node (lf 9998691925764108) (lf 21220047900) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8470158879) (lf 7895892866672698) (lf 8470158879) (lf 8470158879)) (node (lf 62770855) (lf 8386821859342372) (lf 62770855) (lf 62770855)) (lf 26210270224))) (node (node (node (lf 10228231) (lf 42794036) (lf 10228231) (lf 10228231)) (node (lf 61166245) (lf 7893140329486366) (lf 61166245) (lf 61166245)) (node (lf 106187) (lf 6626912288924680) (lf 106187) (lf 106187)) (lf 65393369)) (node (node (lf 10611335695) (lf 8737288508952592) (lf 10611335695) (lf 10611335695)) (node (lf 5442533085787212814) (lf 7472853348814888) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 45639) (lf 6626088460504078) (lf 45639) (lf 45639)) (lf 207141)) (node (node (lf 28628560517) (lf 11565306236952) (lf 28628560517) (lf 28628560517)) (node (lf 15988452903) (lf 7895891256059950) (lf 15988452903) (lf 15988452903)) (node (lf 115297) (lf 12942120613930) (lf 115297) (lf 115297)) (lf 213345)) (node (node (lf 7824008820894862) (lf 17065010286620) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 13150432353438) (lf 13074975980552) (lf 13150432353438) (lf 13150432353438)) (node (lf 61182633) (lf 7331290957248550) (lf 61182633) (lf 61182633)) (lf 26213891100))) (node (node (node (lf 9808654857) (lf 26221280314) (lf 9808654857) (lf 9808654857)) (node (lf 8245948290253962) (lf 7049402587835422) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 6020121941324106766) (lf 6694807669316620) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 33355375)) (node (node (lf 7259959083474570) (lf 12526286301200) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960926004366) (lf 13766999697452) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8670640303869078) (lf 12253580518420) (lf 8670640303869078) (lf 8670640303869078)) (lf 207155)) (node (node (lf 6414433838244998) (lf 8737701899557912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 127657) (lf 17067426214964) (lf 127657) (lf 127657)) (node (lf 120515) (lf 23932753970) (lf 120515) (lf 120515)) (lf 205711)) (node (node (lf 87715) (lf 15416541862940) (lf 87715) (lf 87715)) (node (lf 100933) (lf 15348108648484) (lf 100933) (lf 100933)) (node (lf 17074789935) (lf 16790399801386) (lf 17074789935) (lf 17074789935)) (lf 51182620)))) (node (node (node (node (lf 99975) (lf 17065558470700) (lf 99975) (lf 99975)) (node (lf 31050257063) (lf 15418152481820) (lf 31050257063) (lf 31050257063)) (node (lf 54365831) (lf 11013942417416) (lf 54365831) (lf 54365831)) (node (lf 30729779) (lf 13081961856060) (lf 30729779) (lf 30729779))) (node (node (lf 7048439728771716) (lf 6554757911556112) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641547789) (lf 7048716735240232) (lf 14641547789) (lf 14641547789)) (node (lf 28105872017) (lf 6696731814679564) (lf 28105872017) (lf 28105872017)) (lf 199949)) (node (node (lf 28093784719) (lf 10878086297624) (lf 28093784719) (lf 28093784719)) (node (lf 90793) (lf 7473266202549292) (lf 90793) (lf 90793)) (node (lf 56988313) (lf 8597238751192084) (lf 56988313) (lf 56988313)) (lf 202053)) (node (node (lf 8140307) (lf 7472851201331224) (lf 8140307) (lf 8140307)) (node (lf 8202770973) (lf 8739492632498230) (lf 8202770973) (lf 8202770973)) (node (lf 29151847) (lf 11704351085604) (lf 29151847) (lf 29151847)) (lf 221567))) (node (node (node (lf 37032581) (lf 25007256628) (lf 37032581) (lf 37032581)) (node (lf 14105727525) (lf 6133646834028574) (lf 14105727525) (lf 14105727525)) (node (lf 31325522569) (lf 6625950216243208) (lf 31325522569) (lf 31325522569)) (lf 65400551)) (node (node (lf 9432439138292740) (lf 6062589015505936) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 6589011471) (lf 17065010292776) (lf 6589011471) (lf 6589011471)) (node (lf 109141) (lf 7331424906542092) (lf 109141) (lf 109141)) (lf 215325)) (node (node (lf 47001235) (lf 6555171302161432) (lf 47001235) (lf 47001235)) (node (lf 15717393957) (lf 6556823522405422) (lf 15717393957) (lf 15717393957)) (node (lf 128667) (lf 14315704852516) (lf 128667) (lf 128667)) (lf 218453)) (node (node (lf 10069198377858062) (lf 14177439071260) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 11197297449266222) (lf 15418160365626) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 119401) (lf 6204154091426854) (lf 119401) (lf 119401)) (lf 13423691717656))) (node (node (node (lf 37556871) (lf 14182432414774) (lf 37556871) (lf 37556871)) (node (lf 61166217) (lf 6415534129699870) (lf 61166217) (lf 61166217)) (node (lf 54889101) (lf 7331286930716680) (lf 54889101) (lf 54889101)) (lf 33355323)) (node (node (lf 10615537167) (lf 6415394811697168) (lf 10615537167) (lf 10615537167)) (node (lf 32124526251) (lf 7895890450753576) (lf 32124526251) (lf 32124526251)) (node (lf 42519) (lf 6697144399978510) (lf 42519) (lf 42519)) (lf 202023)) (node (node (lf 14588969297028) (lf 6556133374842904) (lf 14588969297028) (lf 14588969297028)) (node (lf 10915271640894486) (lf 15416549752878) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 30257291424) (lf 22859012138) (lf 30257291424) (lf 30257291424)) (lf 220075)) (node (node (lf 30241275537) (lf 12530044393500) (lf 30241275537) (lf 30241275537)) (node (lf 97969) (lf 29967308812) (lf 97969) (lf 97969)) (node (lf 28628523) (lf 6626779413372970) (lf 28628523) (lf 28628523)) (lf 51144732))) (node (node (node (lf 20573393543) (lf 14596229081166) (lf 20573393543) (lf 20573393543)) (node (lf 6588487181) (lf 12528184224798) (lf 6588487181) (lf 6588487181)) (node (lf 32132404879) (lf 10189301360652) (lf 32132404879) (lf 32132404879)) (lf 197891)) (node (node (lf 2285640201) (lf 17061789067280) (lf 2285640201) (lf 2285640201)) (node (lf 6589010449) (lf 23118506028) (lf 6589010449) (lf 6589010449)) (node (lf 31765077) (lf 21513689108) (lf 31765077) (lf 31765077)) (lf 210231)) (node (node (lf 19253271211028) (lf 13764315342872) (lf 19253271211028) (lf 19253271211028)) (node (lf 8202774059) (lf 17069305270324) (lf 8202774059) (lf 8202774059)) (node (lf 117349) (lf 14318926078012) (lf 117349) (lf 117349)) (lf 211321)) (node (node (lf 5262036981152760836) (lf 24979728412) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11406619796866052) (lf 14523475451942) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 12886153763527726) (lf 8597242509288496) (lf 12886153763527726) (lf 12886153763527726)) (lf 14594742986782)))) (node (node (node (node (lf 83603) (lf 23396640814) (lf 83603) (lf 83603)) (node (lf 8104935923207842) (lf 17069305270300) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 14112034373) (lf 7328125834763272) (lf 14112034373) (lf 14112034373)) (node (lf 8813030826419378) (lf 8387374836385852) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 37558923) (lf 10877012555792) (lf 37558923) (lf 37558923)) (node (lf 25412589221) (lf 11842331629608) (lf 25412589221) (lf 25412589221)) (node (lf 54891153) (lf 6626775386841100) (lf 54891153) (lf 54891153)) (lf 216337)) (node (node (lf 23798817421) (lf 20414740504) (lf 23798817421) (lf 23798817421)) (node (lf 7933291059) (lf 8740315924047916) (lf 7933291059) (lf 7933291059)) (node (lf 47643) (lf 8597925945964564) (lf 47643) (lf 47643)) (lf 209223)) (node (node (lf 41760395) (lf 7895888303269912) (lf 41760395) (lf 41760395)) (node (lf 96941) (lf 8740317266225206) (lf 96941) (lf 96941)) (node (lf 29150791) (lf 12116667949092) (lf 29150791) (lf 29150791)) (lf 13422884311056))) (node (node (node (lf 39131781) (lf 30089963555) (lf 39131781) (lf 39131781)) (node (lf 44388005) (lf 8737290388000798) (lf 44388005) (lf 44388005)) (node (lf 8177645701663940) (lf 7329775102217224) (lf 8177645701663940) (lf 8177645701663940)) (lf 127609)) (node (node (lf 38083205) (lf 7469963909544976) (lf 38083205) (lf 38083205)) (node (lf 14911036967) (lf 8738253802859560) (lf 14911036967) (lf 14911036967)) (node (lf 6128983214411523092) (lf 6695220254615566) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 213279)) (node (node (lf 7121152531) (lf 10878111464472) (lf 7121152531) (lf 7121152531)) (node (lf 15719492117) (lf 12530331708462) (lf 15719492117) (lf 15719492117)) (node (lf 24422941) (lf 16789606033444) (lf 24422941) (lf 24422941)) (lf 217431)) (node (node (lf 21650812559) (lf 21239446556) (lf 21650812559) (lf 21650812559)) (node (lf 50165423) (lf 14595405686856) (lf 50165423) (lf 50165423)) (node (lf 61198025) (lf 6697147621204006) (lf 61198025) (lf 61198025)) (lf 12803740038168))) (node (node (node (lf 43855495) (lf 13768902611002) (lf 43855495) (lf 43855495)) (node (lf 5372023466279846922) (lf 11978428406814) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 53053580) (lf 7331424369671176) (lf 53053580) (lf 53053580)) (lf 65922747)) (node (node (lf 27824824975) (lf 7893138450438160) (lf 27824824975) (lf 27824824975)) (node (lf 23533014671) (lf 7048854711065644) (lf 23533014671) (lf 23533014671)) (node (lf 111315) (lf 8175712672446478) (lf 111315) (lf 111315)) (lf 197931)) (node (node (lf 8139287) (lf 7893139524179992) (lf 8139287) (lf 8139287)) (node (lf 50163367) (lf 14592978742324) (lf 50163367) (lf 50163367)) (node (lf 118501) (lf 13080364874800) (lf 118501) (lf 118501)) (lf 209257)) (node (node (lf 59064977) (lf 14591636559900) (lf 59064977) (lf 59064977)) (node (lf 96929) (lf 28363014180) (lf 96929) (lf 96929)) (node (lf 61707947) (lf 8597104265027626) (lf 61707947) (lf 61707947)) (lf 26221245468))) (node (node (node (lf 22720877189) (lf 15421659725908) (lf 22720877189) (lf 22720877189)) (node (lf 14641550885) (lf 12803062133790) (lf 14641550885) (lf 14641550885)) (node (lf 8389164252630158) (lf 12940773193740) (lf 8389164252630158) (lf 8389164252630158)) (lf 206083)) (node (node (lf 10884489743) (lf 8738250581634064) (lf 10884489743) (lf 10884489743)) (node (lf 20897309677584) (lf 7893829403307052) (lf 20897309677584) (lf 20897309677584)) (node (lf 25473561) (lf 8596276678510612) (lf 25473561) (lf 25473561)) (lf 220471)) (node (node (lf 40185493) (lf 17062862809112) (lf 40185493) (lf 40185493)) (node (lf 5660817893911712794) (lf 27681922100) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 30726757) (lf 13494560786494) (lf 30726757) (lf 30726757)) (lf 217465)) (node (node (lf 11842341913732) (lf 30089963548) (lf 11842341913732) (lf 11842341913732)) (node (lf 28641168005) (lf 15349722413104) (lf 28641168005) (lf 28641168005)) (node (lf 62770863) (lf 8175717235849264) (lf 62770863) (lf 62770863)) (lf 11842341328936))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa282ed765dd8a54d9d932a48aa9763cc667185d834e08d6a54e95267609d8a54d8a26283928254c82c229f828a7458c465485d8b35a953a761ccea54f49572558aad760d53e2a69d822aa9535760cd6a33a953975fc63e1c55d7b2e29d2a2ba5d731cd9d71754c0d60ba5d2b32d8cc9100cb1a1005c672a69c6572cc9f62458aa1719c7827194d8f3888d8d35acd6a4e05c2336086aa37dcefa37d4e6b3a88d573be8d5535ac6d6549952254f8e6a3ff8d6a54d8a9272c83b21ef87b251a8cce1d98cba32c952a194863e1ca9c2135ac6e24a09d521b595260b08e6a29e89fe0bb8d523c48d6a74a8cd975dca922889d6d75cccba3335d6f2508aa575ac9ba3538f1a39d5d671998f1a37b86a9758c2c21d29d5d743dd0e35e5d5f27f8a820cd9d5b04b8369755c7a26785d531b895220a19281753c1be23d5d4b2578991262c7f22625d4725789893aaceae3aa426b09a864d750c35674fdcfa3545d3b0c982be73d836904bdc7a0bb412b04a800e04b5d0b2569d09743cf1a3a65d072a6878a0b6839539ad38274386e24a08e6a54a832a3108c5654c9522256829227c897e1ca9d05743ca7e7435d370cf81b20e45d1727c895a7454dff3888dfd3c5cf1a3c55d332e68c2574bc1ee0d44e6b39a9d2732e8cd1747c7920b69c6539ace6a743cc5654c4e6b1c88c427478e6a54d9d0e51a83b272c5d0f4e09d2629f895a0c99d0625f89f24a083ba72c4e6b4e08a7e2568c422798e6a743897d39ad38229f8e6a3be8d6e7499d2b1c883560ca873654a5d270a286e24a05d1f4e08a7e25687223108a9a2a4946a54d83262799d1e7425d233be8e69747dd0e4e05d1b3c48f1d745c97e0bb9d133998f123545d0f0a49521742c97e741ce6a3be8d6e0d55d033128c522ba4d8b3ab8d8973fdc9e0d55cfb3c48d6973dc35673ccd7a3c68d6573bc9fe2a85ceb0cf83950fcc06a0fc4b671fc898d2d8cb662d889dd633c3da2d998cd739cf023b6ceae35745470f7814615184d936bcdae3388eea3b68be1738cb06634583760d8d95130cb5e2ed84c21124d9b2ad8bc91fbc7ca1fb4bcf3668eea3b28bcd731c3e230c865538cce9638c5cbb3698d9171ccc423365c572d28ae9209c82601158d71f289721fa58d32ea8bc5633c0c21114d2f3c38d2d632cf1a3bb4cef33b80093acc5be02e84d62b38449160c58217d41373ac8135631cbba29c58973ba8ec9376c082103c3d61034cf30f59c5504dccf204d4d633c28dd9344cd12358584b29988b904dc1366128cd9622d8363b1584b62888c20ffc3d602085520ff583f02e844160dcf0e373413704d842a1508b220f5984a102442b2c8816f0f5840104dcb220f584022c8816e0f581361568082102413762298ce2eb983e0f38552628983663181362c0842960fd88a05b989672e856e63280ba60f58cb622816e62583d61599cba15c84422d798d110ac42a12f4ed32f48d073418ed1369cf0a3694cf30f584e233c83fd628c3d60248b26102587f020984b02488c133dccf636b4eb305b849e3094dbf17d8d333698f0a3724cf3020983605b989614898cd10acdbe33c8ec271c416f05b842934ac5a61344aef186862e547454b1f480922c9880d14dcf0a36f44c300884d505bc3d6152854e14d98ce62b9836622816e13098c62c984921024abb3ba8e2d130c54e60d805e6338b021f2854a62b8536622816e04d8bae0f384e20f584921028ac62c898d62f38ec23b28cf233d8dbe38b84c21fb86ea1bb89726289cc6612416f04d8bae0f384e20f58016012809202298c661287ca2c0834a05b8d2a34c8cf233d8dbe38b84c21fb86ea1bb897262898d616bcc32196442b12483d673698c67388402022984a0209836012801600487ca0f58ac22b18aee2c68b2263298ce63589721fb8e2638b8cf233d8da63ac8eca10a988a2eb850a2f3442b135856616b85aa16998d260f987e2ea8b2e02983ca2ae842a30b869619598a1738c492737c3d60ff5cdb0f580922c98405735c14e1335cd33b29ccf3ba8d99732cbbe05584d9731c26a19641e33c68d79077c1de00881e1392d1ee4bf80d65bb4d0f0278b361084d0b3bf8f023428d0e3928d5e21989b20bc5cc33bf9cbf3b98e4972ed87e625856a6225873118845261c5cb72a49cb32888aa9723ca967234cc32ee84d532fccc232f8ae972bdc6e0e888930cf8045221c892271888572acf123995ca729f897a0d48e6a3be8d6d728ca7a0d48aa2727cd6a3c48e9d6b0da6a1249ac1726d8f212498f9396cd0e3965c972a5881e227891a23d5c9332e84c61ce871d723c81e23f5c8b22788b1721d88e61e85766295c832ed84dd71fc2f671ecd7a3c68d4d71dcd8a3ab8f291c5c32a1ca86f51c0c70205484d91c4c71629b871171ccbae2f15c6f0b4833a0e85c6b1748449719c3420e55c6318f86a928cd09a4248ae9266c95a2668a3225f5c5f0e5833a0a85c5b0b28369052c1420528a71715c08a1035c530f183f16dacb022c39b69) (ReplayFast.packedGroup 6 0x35589fe0bb5d7b0b48045753c89e23c5d3b71498361815d1329388dd742dcce7145ceb2878aa572cdd120ba5caf2838aa5350ccee3505ca72ed84d9728c092723cb261035c6b29e8aa1717dd4e2a8587325e8e7234493813c6ca222a94f130b093813c3cd564e04f0b207887d3bec07201e898d3bdcb7a75e4eeb2a19e113b9ca7e7424ee32a39d39342ca063424edf2a69cad3b5c95a7294ec72a09ca13afca9a7174eb331a9c8d3abca8272c43f32c383f13a5c3de3ac4e932c087ed130c3de1304e231179871343c4663434d2b0f68d290dbca8e0db46470f69c69190c3d219044bf0f48645108c3ca10843cf0f384bd1f9c7ca1f947eb1f287e91f8c7ca1f849832568981237ca86237497f256897d25dc95a25d43772a383750d9ca8e0d943732a38371339ca8a33948e72a188e5238ca8623843f70f183f50fbc3c60fb4e133888e1137ace2237a4d273ab8d2535cceae35c4d1b3ba8d1938acf0e38a4d473c38d45365cf0e3654e8f3c38ec504ecee604e4d3f3b98d3d38ecefa38e4e7f3be8ef5378cefa3784e7b3c48e79387cf1a39f4e033c68e01370cf1a3704d033878d013a2ce1e3b84e873878ebd38dce1e38d4d1f3a58d1d386cede3864d4b3b78d49206cf0a2064cef3c28ced3a0cf0a3b54e173c28e15295ce922954e7f3a28a5539ece8e29549bb39f89b938fce8626e4e3b39e89b9349ce8226e481b38e8819340ce3e206413b3498139002cd020024cfb33e8009109c3ca1095c830b2836b2a383692a8c9fe1aeca822a8426f30c826e1ae8655262ca122625ae72a69ce960fc3be76d426b0f88269330c3da60f45af0f885ad30fc3de3304aaf0f79c81102c3d6102480f1f4880d25ac96630f47030f7870109cc96a09c44070f58405111c3da111444b0f68449133c3de1334a932a48aad2a9ca922a944430f6844110fc3da10f443b0f68439265c95e265498f257898d23dca9623d48331f58831137c3de13744d30f784d1136c3de13644d70f784d523eca9623e48f32a588f123fca9623f49032a58901196c3e219646570f88655193c3e219346530f886510e7ca9a0e743932a683910e5ca9a0e5439b2a683991e4c7926b95ccb0f79cc971bca9a71b43a32a683a1785ca767455e130d98a4e2375cef0b08e6b27f8a820bd8e6a73b5d5f0af9d5d783c06e0465e0b0928129781cb4a2e85e032a5881e2775dff7688d7d74dca9a74d58970b09d1538bcbca6258e2d399ce663c48d520b95dfb39989b63c48d520bc40fb03e8c8977dc1b206d804577cdd420b95def2a382be0da5deb2429dc9100c3d61005de732d8cb22ba4e473be8e45753ce6a0b94687114868535dce2235d4d5f3ab8d5e0b951b703791b5746d5320a18d6e35582e5381dd1a381495732b874e75f43af2a483ae255492f2a6881e24b9d4d778c5ee1059a8525ec95a25e5ddf0af828629f9ddb3119d15775c28a7455dd33918efa34e5dcf1c88355772c8162195dc709d89932858991742c2927425dc30a4835576fc6721998355769cd8237d86b1377cdde33fc00a3a58cfd766c2be0bb5d6f03482f5716ca8e1d99c59756ca8e1d79c5939bceae39b5d3f3119489289ca922899d6d393cf1a3935cd73108c890bec0d203692b10b9c2fa26982e5723c7623714993257899154fc906309553b25689ee0a48c4629f897d262c95e2624b672578b6554dcb7228080da205890e2194c6f31b8b7a328552b2778ca22e68831264cc5626455232ed8c1d51ad8926df84566cd538327c9d994a0dd023364dc710586b135ec92a7234d6b3b98dc52aacd7a54a95362aa93820ec946a0c98a8e0ee92820af8d6a54e8a0a548953e0a1875a7564d7b1cd8d7954bc28a0d54d7b35e953d462dd3e0bb4d7b54d8aaa35a953a2a283ba0ef83b24e09282462946a28282be0c99d2654a875a0da8d7a3c68d4e761952e0359da60ba5ae72a682da0d083a154cc32a1ca82860d55527316951f3138ae92bbc89e22e4aab2bb87224e09d8a54a832a54d8a9235a953a2aa89e2283952254c8fff0a48a7e3119d092bbd382762952a548872a3ff9ae61f1953e1d58aed3ffd5263ff87861eb86be5479aba6a2856a15e9a9e735998d762ccba1cd8cd154ddd8a54d5d1f2a69d1d76ec8ea0775db72a4895503edcaa3bc40ef03e80ee0115db31aa86f71bd9daf37c9da33c48e0537bcf1a37b5d9f0b5813e01158cb6328ded39dcf1a39d89b9761ca922528a1e2a94e573b98e55760c94622e552754993827609dae2789d864629da251a8a8e0c982ca76295362878a26283952e4a095320358a7e0a29d1676782f576bdda251a9d864629d8a54d83ba4a09d8a54d8a920c98aa654f8d6a54e8a0a0b28a8e1d99c5a35e894a3c6952e3539dab03582f5761cd6a54e83be7615da70a19521768cd6a54e83b2761dd8654d5d972a49d6d760d3825499d8251a8a8e0c982ca76589e276295362898a0e4a095320a28a7e0bb9d16767cd4e3108f1a35e9c5a75c874a54a5d9b)) (q (ReplayFast.packedGroup 6 0x256883e3988e7272a8e763448ef20bc884e3225f7b785976d7ddd27e33a92757dcd32233a93297dbd30e7daccea4c55f675398cea53b5f635c88cea5ca551b0af812e77b499b0358e69260d796546977120fc95a26689827d882f23538d1239d8f0620f5f63210885e39d8eee3225f5f0b282c249e551b5469d624d4487327b8a0a4cf486b21c886a2775f5b2d38b4a2775f5729d897d7ced34227f97897cbcb223175d5f6b89de572cd72653a9d5e4c45ae32c48cd939bdae239b866672c5f174bf96c65c1970e0b09e1574fca9a1e75afb0b082ed6b8dafa74f9ae159cc7661da96717b2cc623199741799cc623199749797c0121355e5324d825d789cc466255d4f0af94e974fc65e69f5cb319e9a5d39bce6e6b54a9324c8a9139bc66e6984de739b8de558fc74e763562f0b0960f18f874e31a95c72559dae1aa42eb4bf8f125b1415f753815e4ae960e0ef83b246e949a0c982be761961e28180d659095e20a182ea35381e277b83661da818e06795c658b89323009e2623f560f4ae9eca58e963e57e82c259095e20ad8d4e3808956762960d58fd6421b59f1545bd63e3c6ccea59042b70a182ed057dd4e0ad83b205792620c99d864ac89ea4b18f1a4aa86d64b0916e4a98ee61c8872a7ce549776189427978cd13c6dd864ac89ea2a3895a0b29ebe31a8d7e3609caa38e88164ad89323c692c254e92a545bcc464a94e6773e8359057c2b60ec83be7538a7e0a289f2761815e1b59cb2528916e52580d674f8e6625f5d2f2f58c1572cc6d60a28a7e0af9cb274b9d163108c4675c95da3c3c2be3c39e8572cd1c6794964d057dd860a283b20ef8a7e0579d7672c948e528916e52580d62509e6572cc2be7cb8c4275c938235381e27a19ebe57c415f0ec94a60579cb23109f3f1ef8cd97cbc28a29f89f225f8e620789cb27af91ad0addd4e0ad9eca4af9f3e4aa92c633a9f2d7cfca7e4b19f3e1c887364ab92a60ca89560a483567d4cd723835f3f4b18cda31092a629f829225f8e6238089567cedd264ab5ecf7439eed0addeca7539f3a7b382b61b596460a29f3e0ea91be1b38aaa03482e63549caa54e95e57cfc2b61b5964652782be0a28a7e7d442b70a29eca29f86d67cf83aa0ad86ce3368aaa310897e39c8d1233a91c27d2c0d20b942b71cd8cea2a2828a29f895a57a96160ca8cae54c8d6635b9cfa3879d223a7889625e86ba1f7890622c42ab0ad80160aa5f3f7d282be1b58cea5285ecf7b395fe0b09f497b3dece1ef9f4e0b08cea5805ecf0a28a7e1ef86de2aa9f4e0b09ece57580d20b98d5273e9caa54c897e7ba95f13c3cf0e3605f3b7539f3e7ce964e7d583aa4719e530a286ce2aa95ee0349e517d5d4a60af9f497d4dd1631195e57d3c28a7d0ca7e7d05f4b0a28a7e7d1c7be7d0dc727455f3f1b59d4e7cec28a29f87be5819f3771c98957ccca2a2e6887d7cbc6d64b05d2f27c828a0af9f2e72c8c4275c86d65859d867a196267cc8d8172cc2be0c989f20a28a7e72c897e3988e720788d7674b83657cccd567545f2f1b591c1057c3be471400b05787e638d80097cac0820624e970538e957c0c1d22405d4f7c083b24d692364ef9d864ed9d764f193ca3189d4e76293b1753c9f225682be2a38cae7a1875a3608d8a38e8f2a204881633993ba2f589327535f2724c8c023085f2324c88f17c0d3c24f29f0233a93c57c0c6d64ef92367b293ae0b093ca31a9d8a4ec874e7c093a97c7c9223075f1b4b18cea4b05f1733a963d7c4ccea5865f0f5738cea5745f0b05184d57c1d3c633a93c97c0c28e7bfc63e0bb86aa7becdee3535ef724888f97bcc7da29c497725d883f20f8c897bbca761ae5eeb3109d717b9c75e06683717b8c7520db5edf0af828e0bb9d163538a3e0789c592e5de865854b872e18b962ba4d0334080097b6ccea57b5ed70348e69293c19e29388e17b4c19e0d95e870cd9e857b3c2c20af91ae0ea948d7b2deca4ae89fe58e5ecb27c89e64af5ec738d8da17b0cc663225cc37308c897afc3267165ebb0c983697adc8a222f5eb304f81897abc81e23c5eab0c983557a9c9463095ea3067836d7a7c1c20728045191c0ba1914cd779e8cd5722c9227225e9b74386b97a5c97e72a9e933a786b97a3c74a0cd9c81293ca4e0d95e8b2508a91796ca1224e8b661fc9e593b1dc6a3a681e227f82be0c9836607b8ec53c2c7f23c25e871d69ded3bacd563ba5e83205819e7a08ee972cdcb225f5e83391886579fca1e7645e7b29988bd790de424e05e770a282e579cc11e00982a179bc28e7455e6b7798a71799ca0a0b09e2e7458d523109e6372a8cca25e8a661f788b1797ca6622e88b2021880d796c8b223088a2795c07e0625e533999539793c10a1ff888126ec9ba72f8865792c3420e85e4700c82a1790cd123cb5e3f2ed84d53bacd823948ee978edde63345e3731b9de63335e3322888b578bc2c20bd5e2b20588dd789c9c62a95e232e78c25787c41212c5e1b2839d91784cea2) (ReplayFast.packedGroup 6 0x4b78cd232e8cb24c9865218f874668a4ef34d089e629f9fd2074933a24486ba3a79caa71c897d37ac7221ef87367559326379c74e4d441630ea81b206e87c64b7873e1cd92c24c984ce12e8746681400b058800920fc2c246242eb1b386da07d82ea20f87b21e888727df8dea1e08ef229f953a3798e723448d7654c8f125c84ef33bc973a4fc975d3bcc286678872a2134deb07d8dea5438cea5414deb1b386da07d82ea20f87b254e8e723448de63c494e5379d53a39c8d123c4937120fc83e1e09f7520fc83e311953a0a49f6e39c9f7237a9dad1a3cc4654e82921ca863e37942eb53782ea1c886ce1b681f63bc8c460a4953a39c8dea1a39f6e18f87367dc54df0ba86ce1b681f63bc953a39c8d123c494dd59ccb7603994f33478eb9537c2ea1b386da07d94de3bc54e31818b067428dd1537d53a39c8d7629f873654c9f614dcd53a39c8d760a48a7e3119fda54c8cea0ae9f6271994ed3bcd37220f88724fc87363bc53f30b0918a583978d462c28629e918a54c469329e86920b9820a08086ba727835d1a4ca7a3548d5673e8ea20d7820671a42eb18b86ce1b681f60ba9f7e4dc9f6e1b787c654e8e7235d8d1237a829229f8c4611382e67f6953203182ba26d9f6203e9f6632e83422db871a0e8863a1a386921cc83e62be805605784b27149c9202e8d961128dce2af8ad22d78c5e6939a221609a494dcd73a49cccea5d042eb1b681f60ba8f1b18b87c5398cf1a58e42eb21c82ea0b082b63538d523809cfa72a953a398978e29e95324dc4e6333a8956749975d0bac2ea20fd33e33a93450bac7c231988723118a7e54e829203e9caa2db8e9e0ba934e54f9eed0bad53a3988e0233a8956749932107ddf7e1b786da1b39e8a1f087be1ec83b20ef81f60ba883e4fc94de538927249f953a3988e022559d2649b54e328282c20ad8d4e3548dee72a953a543963e74994f1537d26a53891760a1953a39c8d120b99d8603594dd4fcc32607d83be4fc9a1a28282be0a182ee3538d5234481e272a8f0677b836654e974247e9eca7a19672067971e5cd9d723108c8a2db9f25686d30a27b8c463b9872a74993054fcc1f64fc92ee6869ebe35f9caa54e9d264c75a1b74993294fcd2ee0b2832628282b60a1812e354876672a953a4dcdd265d9483f0ba86ce1b686de7df9e8a1f087be1ec81f60ec93f248b93724d8937e2829fc2311828e3198a8a20f9d864da53f32a393f2504924250789ee311828e7f08c6220f9d8650353f34bb9a1a4fc9d264915a1b3108c4675c94294fcca0a0b28c662a393f20a39ede20f9d8651053f34bb9d2650a52ef7de89777e29e8d0bac6ce1b686de7df9e8a1f087be1ec81f60ef83b20ba93ea48f935e7f0914e5018a0a319876676193f20359e2e35381e237b9e8e77b86aa4fb832218e8cba1c642eb1b386da1b79f7e7a287c21ef87b207d83b20ba92f64b992660b283262a38c6629f89ee25693021d99ebe35f8d823639caa39f8e3a3cb881225d92ea32b8ce639e8bd622588d67c892f125dc9ee76192ee75c8c4225d42eb1b386da1b79f7e7a287c21ef87b207d83be0ec9a1a0ba96be53291e67898d823559fae76196e5789debe5c25a1b0b082be53042eb0a28a7e7d19e8907dc3be0ec9e264bf970650082ea53491ee7538a7e0a28d4e35483260789cfa0d9835206781f607c96fa2479a19789c3b27f49e26515941a49694664de9fc227c8c6a1d982ee7b79a32759dd663535e277f59d4e3348cba7f78a7e4e08d5273e95325c99e265dc5fdf5cf979254297621d995c57f6ca7e7455d4f0b09d4d7f5d31249e9f5e4d487665719d264c95fd37f494560a392597f4c2860a4934175ec2d675e5fcf1e883957f2c1ba0e65d5775599e5571cc6a5715e2731a82c27899fc653e95c718f95c57f1c28a27c832604b5fc30b082be4d85fbf1e381ba0e75daf18f872a1a359eb76b8955321c0d66108c8612b99e97eec78e0e749bb2a1881626e40fb27b80fa25f5fb729f9dd70b09dd57ecc32677b5faf28280d678b5fab07483997dec2ca7de5f8b3628df97e0d9e219799d17dfc6da0aa5f7b1d29d8d04bc2ca04b9c81379cde61a35ddb2e7895222154eb2739d91260ddda26094ea5d149832609e271d3876653e5ddb7769e2633a874e1d994f5789ddda7e09f8a29d9f7a5359e2649f5f7b1d282ca4ca96e23119f79776df7e5d0931653b96ca5d28a760af9dd97e0df825db5f7f7df9f617e9d68e33a96957e6df9a7ea9fa66eb85266495fab139851214399297e9c4f613e993d7e6df9a6cc99161409b217e6df9a644851a6c95fa313985161439bd17e7c4f613f9c017e6c4ee13a99197e5c08a7e4cb2210354af52b876a1d594d952bd4ae1d6966d7e3dcb21d3876652c574f7e397265d3875659e5f8f72c96921d294b972cc75e1d1876253f54eb5c9974e53a875a72c5f8b5d097665439d624d15f875ce8c465b05f831d295157dfc75a7d9487327e88713bcd75e213ccea5d9483f))) (q (q (ReplayFast.packedGroup 6 0x8b98de0d299b5548da4a1ef87b24ff86ce5b083aa533875e1b692fa1b7970e282832604b82c23199c823608df61ac856a159857e15e99ce693801218a95220fe8561548c5665485a4f64b834a6f1552354884d5673c012086817a6739e3e6695a4b03f862a05f9a2168ac57a6a45a23251825d5e4c62a1e39fbe5e489ce686c07e021898d61cc2d261c5a0775e8391308c25a12b8c2161cddf6224c2d20e7839a0b588915e4c2d27ef81ba0b5839a093833e03f80455d0c13e076499b24589993a1c3f62dd8e86368553f1cd81f520ecc864bf41f70ea87821f141631b6816220e81f61b794df4bf8c864be53f306e81b22ab527b2e78c21321ccea4c0483b05881f620e93fe1b3816207d883a5b082c25c0927a5339e42321527b1b3816207d883a5b097027f187665c44c8718b81f6058883a5c086ce5b082c21b7970e319895a1b688724fc953e53797122a28e7649e91ea32196ea5cdcb9e571c93a3094c8707d816220e97020a286ce5b082c229f9d1631086de5c39f7e7cf8c8549ec8121e3927a0ea81ba5ba839a2058a6a5bd8c02240553f3539381544ca6622c54df07d883a058966218b97020a286ce5b082c21b7970e3199f7e37b97121d886aa1ac863a53787b21e096da32b8ce615f99d9537da1215a857a15f9a0665f8ce6691814e3298aae1cd94dd4fcd7020a28a7e0b093f1537c3421c653f31f798714dcc3420e64f1327389d6222483b05881f61b786da1b3883a5b197060b094020a29f1631089fe4e08d563a89eee2418a760a29e623544ef322c8a66332483b20e816233a9709260c982322483b05886ce20e8e6333a96c920ec16233a82c23198a7625689fe2a0940618b828a3c48d4e3548d5639d9caa3a8897a7bb883a379c90678896f10bac2c23558df60bd86b20319e1d058ce620ba8ef20588c460a38a767458e620ba86da07d88723bc8162311828e29d897e72a8e9e26d80fa2db8de62419eed058ce620ba81621b6934f33a925d4cecada317527b0459dd93c6cf1a7e0866a1989a613c6d9de6b586766974ef339882ea0588cea5164e6305886de51582ea0589f7e1b786da1b38a767f4941a49682c23989f46506943218f8ef10b4c33a0b483953bcd41a50c9d624de99de193833a0b49fce1a44e631b786da49686ce50682c229d9eea74542eb05881f61b782ea5174c3b7b187e520fc95209746931948c3a30c8ccd187c2d271942eb05881f61b6925605881f61b686ce76294520a388720ba82ee3538dee505946258f942d0bac2c2505416307d86da1b381620c982ea21c861e1a482ca20f82860bb812e354876672a953a5e3483f0b2934e4cf8a7e0a4883d1a4d30e5ce9f860af82867f6461f1b682ea1b3861e33a93161b682ea1878cea05892ee1a48c6629e81f621c934654e829218b9caa03e8e9e260cb6e54f86b91a4cc423119d724c7461f0588a7a1b681f60ba88720c983620af82860bb8cea3538d520789cfa72a836a0d5835254e87221cc815a1a49d5a07d86de1b686ce26081f639896a618784c61564de718b8c251a4c1620af86da07d82ea21c82860bb8d5272a953a1b397410bac1621b786da1b39fd20ba86924c4973e0af89fe4629e167ba97251a4c6da1b781620d89f5e0ba8a7a7f483261a48de627f812e0bb87423548f1a73e9dcd379c6da1b781620d89f5e0ba8a7a7f48de51a4c6da1b781620d89f5e0ba8a7a7f48692379d342279935220fc32631a87667af8d7e3609cfa72a8df625f9dbe1aa469307d81620d886da0f087be1f086de7d782ea29e9fd20c989fe0bb8d4e3548d560789cfa3a883660d5835271a818e1cc815a241815e094849a15842eb1b686de05881f61b397464d2978a7f187665e5416307d9f7e1b786da1b382ea7f481623bc87be1a497461cd976a379874e5e546933bc87a21ee87be05886da1b782ea7f49f7e1b389fe1c899da1a4873e1cd927a47f883e483527b49e82ba0b09d4e7ef9ae6580972659e84ce12e99d549ed9da27f8a7a46282ee5858d5273e835e14899ed3bcc1621b686de0ba9fd207d86ce3bc95125429d4e27f918a7f69eea53e4ef305886de07d82ea1b69fd249e933a4dc82c227f82b63558ea271a918a1f086ce7df8ef21b793f27d097614fcc9061b7834232e871a3368c2630c8b9231753730b09f425e2533b1b386de7df81f60ba86da7f481623bc8f1949ec6ce1b79f7e07d82ea1b69fd205897465cf89e649e872a749972549ed9e21f083aa683869247f4ef31d087b21e08de65c9872a7554de70b08de65e497965dc89f24624de70b08c6a57197627f693827599d55058c6da1b782ea7f49f7e1b3931249e81621d087a21eb878e1e092de4d4932631a895632b872a18f8e0a7689a0e37d8f1e1a9857e33941630589c6e1b786da1b393127f49f7e3bc87364c9864e18f8de668a4ef305886da1b786ce4c493523348a6e32e83a24c98deb0ae960d058c6da1b79f7e1b3931207d934a7f4862e058913637a8ef2) (ReplayFast.packedGroup 6 0x1e8874202891ea1b692fa1b396c20b086de5c38c6628280d678b8d4e3568dee3c58d3e1ac97120458a8a339857e16697c6615821239d84ae2119ac903dc0a247a86da4be86ce5b082c21b7970e3198a0a06981b25f497d603d96ea0359e2e6178d4e129848612b8e766af9a8e6c1881615f857a21196f66c3999223a9b0103dc1b206980a247a86da4be86ce5b086de5c38a0a422908205882d603d8892664839e1ff810a3c4985e12a81fa6af40f706c81621b692fa1b396c21b7970e28280a206982d60b4908a420837a61784a6121810a03d9abe6a3804615a814e6a8437b20d81a606c97d65f480a247a86da4be86ce5b082c21b7970e3198a0a11380ce0de86b26a38dfa11f848a3499a666c18b322be8e850dec6da4be80a247a80ca03381b205886ce5b086de5c38a0a31981a60b582d228488365f597d215982c2421896e1078b661fc82760a89afe0bb800e00487e235381da3898e7623188190b5ca1247a82c25339ee609ccd8235581cf0bb82762d941b302886da0f087be1f081a602891ea15986ce1b692fa1b781622578a9a4ff81b200381ce5ba8a121ff810a09c85ea57983fa2e784b23c48b6211242731b386da1b7816202881a61f087be06c92fa47a93fe07396ea2848272207892a7934273004800e47a85665bd81da06899ad073c0d6073989201c806e06a9a11073c5ea57983fa061c18615841b35b0970e06c892224191ea1598c664be96f6073827207680ae09e893a5ba427b2a182c23198a0a20580d67eb979e75a42734ff91ea04f814e09e816609c427b65085ea09cc55a57941cf47a81a24ff92fa0b0908a4209c6e66b99b60a8997e0d298de07183a20b5804605199a615c856a12f86b237f8e5d071ca6e33441b347a908a42081b271b82a207196f6068841a67241c771b81c60e88ede29a882e23d41c727582d623d88a601141b347a85664be96c20b0970e3198a0a42290820df837a1a481c6073827a01181b209c82760bb8d4e37b86b249e96ea04780d6624857e63041b35b082c25c38c66282895e18e86aa37e8eda0bd9fae06c80c65ba864a284881e7808c7a2d2888d1a4d3fe47a96f61a4803204f82a21069c2a690834a65b46935bd91ea4be81da00980ae0a8841a62f861f03582e912fc8e620582e9106c90e0bad6ea0a0ca122d9427b2f58a9a5b08c66282908a420895e07181ce23b804606b8f2229c8ca6339971106cd6c20b08a0a25782ee7eb82765ba82722849e0230d865106bc2c23558df60bb86aa09d863a09c41a71b396c21d89711028c946028413b6ae856a1be41173298cd1028c1ae18a86da4be86ce5b082c21b7970e3198a0a06980a21d0811653387825c496da32b813a06f96f62f78ce63c88d560bb827606d838a0e381b21e087a24229082011869209c413b5c48c66282825a12684ae0ba8f223398bd630841170288742069811618a86de5c386ce5b08c661b692fa282813a096849a12b82ea3609fb24ff413b1d085665b082c23198a0a421907e06383723608d863638d5637d8f2e0bb82f61ac86aa01480c6106857e15a8262097815a09e86ea5c48ce62948a4a32a813a37784bd09ec3621e740a306981ae1b396c2422908261c94ce1d781161b692fa1b396c20b086de5c38c6628280a20bb8d4e0788dee0dc857a1ac40a31b692fa1b396c21b7970e2828c6618a811606981624ff97d65f49b0207a85660b0908a420844e0c9827a0a09c823608d5637d8e3a0bd86b21aa8812028884a031857e15a96ea039825a0979b0e6a88a122238d1604f8aae2ed8b8635886ea30a84bd069c11618a86da4be86ce5b082c21b7970e3198a0a05887be1ec83aa4ff94ce2a3875e0c9812e7208d823558df60bd86b215e81a60d2861e08697b26728e3a2129e225ba41a703198120699c29187c0c65ea996e069ce3a204884a5ba8b9e284888d045c62a1b692fa1b7970e28286ce5b081a604587be0ea93fe533875e0c9812e1ec81ab650834a6fc411709781166b141a706b86ce5b0908a42081a61d0875e1d194ce5b683aa1879c667678891069c1ae18a86da4be86ce5b082c21b7970e3198a0a058844e06987a21ec97ca5f19ac6045825a615813e06a96ea28488622048cef2e7888d218c18e0b0908a4208e3a38f8d823448dfe0dc82ee1aa94ce09d863a06d838e0e2827201141ab5f197ca218884a3498f0271c8c89045d7c65f282c23198a0a03184ae0459e2e6b296ea353884639d41a707a82c2421907e6009c126af98060ea823208693fe533989266b832606a81a604b9c820a0827a3608cee38e8d1621280e506bc62a1b692fa1b396c20b086de5c38c66282908641f804a69287be1ec83aa4ff94ce2a3875e0c9812e720827a3608d5637d82f61ac841a10795226009bf238e834a650821a021824266b9c0e70481ae069885634055231b692fa1b396c20b086de5c38c6669283aa533875e4ff83267208d8237d86b2282812e1ec87be159857e15a857a6739522)) (q (ReplayFast.packedGroup 6 0x1b682c227f940229e9c6a39a8ea23928d5604242d71cf87c5069c6ce1b7816208680a20cb862a0ea82ea06987c6004953e1cf95ea59996de13387460de413b03d86de08680a25c587825b78cae1b381620cb8c6a1e396661eb87a21d089fe04e91ee0d28cd23368cb632c8c5a28c8b823058bd62fe8ce65be8f263ca81a23958eaa06dc8e206bca361ae413b1b780f61e096de5c58cae1b3821a028832e31a878e59987ae1ec87a21d0940204e8ce62f58bde5be81be24d8c2104ec32a29e87420b089fe3c78f223ca9da23558df63aa82f61ac86ba031813a241872e097825a57a817a05c838e0e281b606b804503dc6ce1b7816208680a20cb82c227f8cea03d87a21eb8cd23368cb632c8c5a2ba8b8230989065018a7a71a8e6a3a88d560bb82760b59ea647c42d703582825bc40ff17a9a9503dc21a0288cea1b386de0cb8c6627f862e03d940629e8cca3348c421c887be1cd873e5b895ee0ca82d60d6815a05991f261c894603f825d0b5cd6e73e8e7e3a7898103dc6da058821a028833233a9de632e96e22e0862e1b386de058821a028832e0b089fe3098c162418bfe59a87460df87c60ea91f250182d629e8ea239a8d5603582ee03d96f10dfd66a32e96e232d87be1cf95ee134837b12e9aa10cccc5a3328cda29b87be0b483962739d46752880a0a8432f39896c50bad09a42498710a5cc2623a8c1509cc08a26540cf022809226340cb0a580ce08680a2032829633a909e428862e09c91f250182d729e9c6a3ab8de509cc62e05880ca09c8c6608680a227e9ea62518b6e2e78b822e48c1e7798cd233287363108c4e3228aea2fc82d50a5c0ca08680a21b68c85033c21a028816209c82ca0328c6627e8a8225b8e9a3a881e237b8d567a380ce04582f60a5876676296e10a5c05277b837229183260cc832e0268e3a0a587ce35042d73bb8f020788eaa7a396d25b393ee2429c6909ec62e5cd42731b380ca0868e6202840cf0f283d21ab40cb1b786da4bf80ce032827277b81e23638e9a3cb94021b79d8a5b7862a1b396c61b692fe08680a271a89065c58c6a32b8ce62f58c1d09cc6de1b396c61d99715033c6de0c99401032c21a02886de1b692fe27f86ce0d89d4e42390965b1816225b91ee0d282ea0b5827209e8a3e0cc832e1ae8e6a3a880ce0328d5633e82ee352829509cca1227f82710b5d2fe0d88e4a39a8a3e0b5434b241891624496ee5be8b9e2848f090bac36208686da0288a7a1b791ee4bf86ce753816239a8ec603d8e490b5d4d24bf96ee3928a060bd8d4e078827b7169715084cd863958d822a38211086c1b20584213067881638e8a4223741b32839d95045ca0a0bb40ab0e78a6a2758901023dd460239d49028c1621b786da1b3970e0289662184811602a81b25b081ea4be87361cf96da08694ce7a38d823559fae084421b1cf95e64ff816607a92fa086833e1cf95e61cd96da1ef97121d39abe640818a0209a661459b09086c7be0b4873e1cd96da07a908a420839a0e581c207281d227380465bd8efa5c4874e09e821379696e906cc1b274996d906cc16202a80a259886121b686ce5b086de5c397121d38cae4be8c66422908206c8d4e3c58ce62f58c16073ccd22e08b9277941b30b08a0a0bb9fae09d82e906ac3620f0408f02382a102ac162420908a028966204591ea06994ce1b396c202a8d4e07893fe7af9711069c3aa06940ab1b692fa1b396c20b086de5c38a0a0bd80c647a81160289662319908a420816202a97122a281aa2fd8bfe30096f608481b25b6874e32b8ce63c88f2a38e8d8a5f49e8e073421320488165ba8a122548ced06cd52675c41ab05880a259881161b396c21b7970e5c48c6606c93fe27189ca08496da75c8c5a06a8b8210b8b69084c74e32b9b0e33983aa3ca94ce3629ebd06cc1621b692fa1b396c20b086de5c38a0a0bb827606c898d073c3aa53341b305880a259886da4be86ce5b082c21b7970e28282ee09d86127528b1e06a8b827a941ab420908a77980a259886123058cd212787be1cf9a7a6b49b1214595e502ac0aa5c441a75e4987102ad3fe1b7970e3378ce22a28bd61b692fa1b396c20b08a0a0bd82ee04580a25988612319844e06a97d26af81a61808e0a3748df638e8cf61ac80aa2cf842106acbd647a96621ef83aa5339ebe3608df61ac84120278b4217884220868da606a8dca18041a704580a259886121f19abe1c887361cf96da579832a1be84b613985da11f9a65045c0a259886121b692fa1b396c20b086de5c38c66282816225b844e1d087a21ec878e1df94ce5c496da32b9e8e0cd8d82363812e3558df63cb82760bd86b21aa8ce6014809e2d082621088daa3698d963518dca0a5861e1809aba1bb872e0d29a9657983ee63e8542696410b0bb80f709d8281028c16202896ea28486da4be86ce5b082c21b7970e28280f635381cd03dc0f61eb87a202896ea1d086ce5b086de5c38c663c597120458b9e74b8ce5028c0f61eb87b2) (ReplayFast.packedGroup 6 0x2469ead06bcd860788e563a681ae2374aa73938b65292ca4a2a95ce736181e23958e9a06d5c9f0669ee1724c24208f8c2571ddc760dd497f0a2897d00fc01a00f82a1720cd567665c7f13f9a9d71bc0562c183f5708c52e6b35c132c9880d703ce8a36e5bdb0229cdd6edca2e0a780956e0c9463075b3b0c982865465b1f1178d013a9dcbe3a946271898561371c2ca1d78dc518cc2ca1d79d5a1059da5043c10e18c825d6c5d8a222f5b130af9c7e0d95b0f77f86f96c0c94623059930bd818e664480320089956bfc3365e85ac70598359075c0ba07540971ff8efa68680ce0255a7b300893223e4cbf24c9cad2a9ccbe29c48271f58825249c9262a9412f0af812e72086627085a4f020997d653c3d66535a4b2b58ae231e9809690c0ae075483f044883d4a5d2960369131684c08a1024b6310e843e02f8b610bcca0a0af82f1055c15613759cf7328a715d2d9ce1d6874a5d259cf5db87665c85087421875a1d991f5672c0ae04659af2c8854e10159a70af9ed1270c9c229c59930318259357cd5e3c04887628888565fcb221024e8735f8e8565cd9721d6876a5a359735db87525ab596f3608d565fd594f0f7855564bc61a1f158df1ee825d632c0b6048533b2b09339630d8ca76358bf1c9989b12e86f9620cefa0c758770038012075586b529963606791c5619db3e5f79bb9604c4da2b0840d602c7d625889dd601d94e25c98e94dcd37214884ee6f65373706850a6ed4fe72b08ace2e8443710d84453f2c16e2c88cc93f1c0ae01b81213edcfc63f280453eccfb63ec80453f8cfe23f980451e5c7964dc54eb53a839d600c2da1e6839d2e1c4622e142b70b082b55fdca0a75b57eb2829ec110dc3da10d483b29d88395f7c4e67e757db21c9f395f5c2ca7b954af7e394ad5f3ca7a7aa481f2d7881d20bc2ce20b57cb0ea9fbd0fcc3c60fc4e930178e91130c5c2130555b0b395595f1ca0e26357b30ee9e19556c3a671941a70699089552cf9633a8f99388c952556441f107954a3889b1e11a98815ebc01e00e818a5eac9465cd43e70f9870214a887d1c2c70a29c57a726085555e8c75a7a8579f24897355e4c9065cdc7d21f688b1556c7d21f5811228b8881555c7d21f688bd552c41e6269b3a1159b8154fc7d21f59f31549ca7615c8c29548c72a0ca835552adc6a727953151dc28e0a18fc9206c81a0da546f1f48b3149ec63e6b5518b1df87c5425cb6e3054bb32d18bb22ba4b9f0538bb62e74f133c49096143852a60250975f7851e5fa508f2ff8bf62ba5087484874a4804e6339897a65e8852a5eb4b6b0298b69343c3ca343507f0f784da2b780453c4d8225ff85165f94f0b05184cd101c0821014edf5f097da14597cd1afc6be3b1cb5210f4e870cd9ded398ce6214b85266084e635f985325fa4e5f504942a1d39459392dce63224dff21d8121379ccea5074c2f459916a33a916110dcad610d8045190cb52111426330b826219043cf2eb83cd377ce467724d9b2d7843d356c0ba10e4d4b5f997fe11497f5351cb521104d4333a939934fdc763394d332968cd1349d5525568cea5554d1772e8cf9340c09e32a4b2f2cb8b7533ec0a61668ca933bc74e1d69475337d54a556875a51b4cab2d08421321c14e2ab4c2b2799eed1a9cb5e33046a31a989b61a84c2305385be1354bf30159c51030c0c202e88f52e1c0a62e14b9f17384d52e1cb362dac57a17e8d321084ab32ac8d992cfc78e2cf4b67205890a2374b3f0ea9fc91e4c1d21e44b332858c567514a8f2fe882a23c4a4b227892220088b101ec86e2c5807a2034a4326789b21ae9d0e0da49d70b6878a0ea839d272cc662dc8c89271d93e6cc852e700498313484de051856123bc01a00d8189238cb1e336441f107846e1188476619441f10784721169875107c41e61a48a73178cd9223cbb67c24703223870264a84fe64647031428701223d9666d684fa6f4487f21f85021499b2d21fd93613d991d218c45a1189b31212c84a2189bd61409971218c50614c992d212dc2e6f1850a6554847211884a6d9851e6d2484b143851670b48476cd9c1614a9bf120ec9e67a5482f0e98395207c5c210f481b2799ecd202c72a3b947e31cc8fb91f3c91e2a9470314b9b251acc08273746af05886e51a4c0a21b9464b57a863e58546470519ca518ad6de1d294d1187cbb615146131d2874652a46031708485052c14a7954573727835912fdcca2ed870229c44ab59884ba5b644872ed84d110bda1a097441f1199b15106c7461059a8d0fed40250c863e50643ef5069726753837d0f4c2c20dfc9fe462437b29e828677c435f27b8ffd0d3d01a3eb81663d140fb31180f90d2c07e0ac43332d7864503dc34e28f835d032c87e12b8881028c21a02886de1b6883a032821a02886de03d82eb5348cea535410b3168cc903dc21a02886de04280f642681a733a90a104ec2a2263410b1b7821a028909233a909d03dc6de058821a02880f604e81a647b834a1b3832e)))) (q (q (q (ReplayFast.packedGroup 6 0xc9819e6c452071fc88b11dfd2624d681b2527837752292061df94920df82c252386d60dd94a11dfc9fe1df877a521948e52982c20ad8cea35394a237b86de3ac8aa9481c9fe0b8837652994a21b586de5238aaa0b082b658b8d4e5248dee39387363ac815e64b94850ddccea52942130848375479d1e669651fb1429b21479da9613e98f9469d5ca4698a264a851a757291a675d95cd469d1a676195bd469de8a0ec948646995b657095d1469de8a0ef91a64e983b252183267eb8d4e0789c5a57451cf08f821e0e451bb46e9fa25f79bad46edb326d684f26c9519727c83260a49519275c1be27544971258401221c9522e68886107431729f9dc10c1c3160c189dd2f9c57e2f9517f2058a0a38f8d122094e877628e85457c93230751331e3992d3a1d1fa1b59222689921e4819a2a45f8a2644c92261d68e8647e9222689921e4899d8668a917e481875a32b8a2644c8a0a0cd91e67688162465812a46e878645799fa617515f629872a45751bb48191ce62f91ba68bc73e1888cd23368cb632c9f2e5e95a2b6269a26487589b0ec9e8947ed1fa62692226898a264875a2733a9225626c6e247ed1fa44c91e6481915e58b9225525c32a1cb98992c7c9423348cda5258a662c759fb0ec917e45799fa4798d820a19c811ceccba1ce8cd167ec3b21cd917e4819e864895297135877e136521716f8b5233051974a5919603780d248552974a5932d203cb1620359f721587e51b0c9ce1b09891650c66a19c9a7d633cd062f05893633844602f89dd620c8561f997ef38c8ece2f057a30c9863121bc86e3c94d1734583f54fcd66a5998cea59846831669ad268a9995166c682161859a6a14683662857e660467f06281420e4412300880120484677501940233a93fd167c59e55b466f6ae84526a2465f19f867619b867a1979a2d19fc68219f9b6219c9b4119fc66219f9b451a0d9f667e866667f466f19d9a2619b9a3d19dc68219d866a709487f008801204647031c0887e14c850664440634fc806201a9a354fcd9fa0199b4d21ec31a21e81292c2cb0a1a080620fd4f272c58ba1253c94e73a48272819da903cca2e209804603c8881370c78e7ea40ef06f893603b488b02b974105dc11228b87f20a0893e6ed88820a6882605d9e31208c8222224267099834535ac14e15649ef0b2960d24ac14e13746ef27b89fa5c0469b3188c665b2459f55c8cea55a43330cc86d20e9955a167869a1bb8cea5b2892a1f1873e16846ef1b48332167869a57986221b48332167869a57983a60b5469b0e982ce0e58a6e0b4955a138869a33a908a42096da5b093fe1d38d6a028956a3f28dc26cd9b7e1bb84565f29e9e62491ea01b81666504dc317985f259897ca47a4d6b138861a18b85b212a86ee6dd469b138955a0e982d219382ce5b2892a02895721a691f25f2966a10597a11a6c5f26a19abe1a69ab524ac61a59a892a18b957124ac41a5b8459f1eb859d1bbd6c2598841655a45a37b695e5167c78e1d0833206386d20e9955a1678bd616896ca59a86ee24a9a851bbc78e59a86ee24ac41602895711bbd55a1e3966a02887a255c85ee5e891f24fc8cda156855605e997d168cc6233a96da5b0966232b8ce63c98d6a1bb85a212d84ba579873e336855a15580a269346ef10580a255a459f1e387420cc86d255682ce2a680a21e8859e33a96c2598956a10586ee6e197ee2f796f63368c163079ae224a8ba22b49f5a2868c5d1bbc3a617b91ea06f96f62f79a91167c18e5c496ca55c96e259a89fa31984163368c163078c422db8c8a3bb8dc237b86a216785ee25191f1167db7a1bb859d5e8d66a5b895ee12e85e66db85b305384cd0ccc6d202880ba0cc844610e8b5216c8c15567ca1a0a79881547dd4a0cecc3219440ef0b39d360e4825a0ce80ed042c10a5478cc939ccaf65e88d0d35dd53a0a48e7235d80f5143c50e56740972848095570c6d657383be0ee93a646992a20579cae2418a0a0c995b20a19d9a5468ce2353899e32f95c175adf0e5725d672ee84d9756c076755cb1a1024d373b48d35271c13205a40a7029857a108450f75589c6143851265949c7755994a14989c5755c52a14b851664f559f755959e6458532271559f147959d755db3e647851a6d65d4f2ee84d174bc60e4238c153b8c2863b85d1709982a1739cc6637149ab26a88d639e57a336a952b38a87e53f1c04e2bc8e5721787e5393cc5675c480b0ca8809361c28a5464a4f0a28ee1267ce4e0788a4d239cd867398e5626788e5272ca022724bbf2799f55085c2163f141572ef8155290cc6e54a4213243821106bc75a0cd819e24497a229081ad744cbd63395d0f2449d09646c28e20e559f1489919465d196035959d200df92200840d2c7cb1e22c5d0b39381e206783720db89b27444aeb2e38b7e2ba49632589ef1727caca2b88c5d2d9c93a22c4a972279ef5292c95e2a5889e2488a8e2924807201898d293c19e29389b2239491b0cd9c9d237c89e) (ReplayFast.packedGroup 6 0xd887ce57b8286777837e04596425928d4e249894e078986a0d947cf282833633a875a546828676195e50bdc1aa0be8a0a0d886d20bd962a57793b61d68f0e268961d0bdc2fa0af81aa3588aaa03782f67c193ca4f0983e451882671e9e850bdc2be28282f635381e27a195ee777837e590964a7868a0e0ef87ce38942fb0cd86d206a8d622aa92364b19f1a4a9872a1d692be761983e4ac912204a8a020be8ffe4ae9e1a1ec87be62941ab1b492c235891b659195ea2aa81aa47080d24f18a7a0a18b960b941ab06a95ce1b492c235891b659189fe57a964e18d88b63549cfa7c18a7a0a19532585873607d94a21da898922dc6d24b091b659195ea2aa93c627f903240b828676682e652880de1e283aa61c962622d9d0506ac6d24b08d6246d964627f95ea06a9f060a1952a76682ee52882ba5f2552b29e8b973549cfa54c8793762961506acd6246d861a1e196461b492c257a8aaa47080d206a94a21e49f0658c8a7a0a1891271741ab59192c227f964e0af81aa0bd87c635387360788b951e4c7927c196164efca7a74651b71b491b658c8a9232f815d46dd83e4b095ea2aa91c203491b652882be4f183260a19ed271e82e546dcaaa4b091c203495ea57283b24f18a1e283828604a82aa610517f0be91b53f1c0d23adc3366c44d631b38d61293ca7e2934d633588a263ad9d763584ebb0a295e13adcd6206c86ad389d62a4f291c658d80d64874d6302886de1b686ce358412f0cd812d358dd8a2dd9f0633c9f1a0f49f125854cf35808cea5814b774af95fe584964a0b0960e4f044270b084252bfd02a33a9035268c2861df898b0c99519214ca8645f44a72689db1125c28e0a193bd124ca7679b44270df93c90c2c2760a3899259042b357f949e4bb9611098d2ee586412f04b9db1091c1621ec9e19048c0827e482b1014c122014850a13c85066b484e20919a7e6ba9a366ae42470c282466419c9a736424737683fe2c99ac1048c05214284f26b484e20988122091842612498fa6d89ac9124c49212583fe64244270168b022eb9a5a69c8c0e6209a6d091c262014850a13c9ad213882460c2c7ba6964123098805214284f26b484e20c288362178852048824709183fe737807660b42471248425048da5a63c984e09184a604842b306280320ac82a22869d45091c23609198610c2c262014850a13c9ad20c2898a69683fe63e498b1ee82610c2c0526b4830a016898a2bf84a66134aff124898b13c9a5a109c49a615430b01484f26b4830a2cd898a1249ad20c28b36109498b696847e6a144271209a510c2c44e2c08b7654a8eb5098c05213c85066b49a7e6ae84926b49a7e68a808b02080671389cdd014c30a6a98b020149ad269584e26a48066126849e6148eba6aa40676ac8b0220d9cde05b800e005808a01d8abe2b18b1a67598526aa89720198e263698d621099ab226284666a084461a586b60989a99262c98a559406701998d50c2dad2695827302484e272340536b49a5601484920149ad269584e209c84966aa42736b49a561389bda0c298526b49a561389cda6a9885e67586b263d8fc63898da6737801610a816e6ac8ac625c8272109c6726a686561a586b66a0809e2cd8466109427309c96e5014dad269584e242089d60209cde1389ad2695908227580827e49ab22bf830a614805233c8b1a2c99aaa6a98ebb3ae8e570168e55014c4e26b49a5642089d6020830a61499d60149aa62009c11014c4e26b49a5642089d60209f926ac8afe0148ebb38c8eba6d05b632c68dd96d0c44e11f849e6a09aaa2cd885e2dd405301484e26b49a5642089d60209f926ac8afe635885e1279aa90c2dad2695849a138807673740b302c830a0465b370088189048c06e04881896b4c4fe1459a961ee9a3d6a4c4e210a8b223769a9212490816a4c4922755a2b68a98fe63d85066435a7f6959a761419a6168fda3e14a9c7d68fdaae13d9af568dc4927365a2b68a9aae1409af568ac5321429a9d689da2663d84e663c5a2714484ee695508342085221429a95420daae13b9acd275d8fa64384f263d479b7b183f112ac2da12a96621e6839629b93fe420908a60081c20b481ca01189d647a861a02886d255a92fa0349a12579816617c98fa01b985512ac9d647a84aa17b9a2512ad71274796da1d585660b6878a68a84aa0e75a2b1e286226af5a271b3956912ad5e616c84aa6a849d774796da4ff99fa598971274189d629b96f668986d65c35a271d58cae31894863c79da25259a1257942730248271684c73e33459fb06e9801084c2ca31a8766084592f0a2897962fc7565254efb06e98726868efa09357df0ae837d25fca7e25f492728389250d4ca7e0a28351572c3b276455c32f78ce556fc2ce0e99fb925acc4e25a826a752549314898b5522c28e546479706e879505dc8b60a0817674548b729a893e1fe817e22d54871d58bde32b8ce5489d2261d48756520522751e876a56552232c89a11395caf6395521f)) (q (ReplayFast.packedGroup 6 0x77942b31e38aaa0b4985e04a887e1868b9a6af9b06118846e6a39a6602d807610d426f01186d63588aaa09b841a07d81160ac84261d395d610bd1ae5f297de4eb442727f91b257c95da2cf91324ec83221c88a7a0a19d420ad42b327f80d20ac95f257691324ec87220a19e2e29e8d523559cfa3a8835671a83222448dc2582441b1b586e258192c657b8116109961909bc0461b586e23588aaa05783aa09b960640e90364b195ee4f291c60b080d229e83d239a961a2448342292963509bc3aa01186d63588aaa09b91ae1d3811646c426f07d86e205787be1b580d20ac811609b42b31d393ae4ef95d509bca16408901e098cb3231588e278d41f71b586e24aa81161d392ad03ed64a03e949e01186d61b895e62dd81171b88cba1e083421cd8e4e1c6815e719826e33640fb01186d657f87661b892be03e9612393963a7f193c103ec0461b595fe1d986e24af82c231a95e618f8261011c1f624980fa3588aaa01196461868b725888b6e57140fb07d89265928d622aa811657f964646980fa5279ce637e8d8a0118b725889ebe22d40fb2498d622aa81f601196462dc96220458b6e0ac80fa1eb95c503ed5fe469964a1d88aaa105902a03e41f724982b20458d622aa8792253841a5938c6a07d91c210e95ce105876210f94a24f1842e1e080fb03e9a8d10fcdc67e297d510ec41a593811624987920ac85a2585843a1d3878e0b4864e1929ad910ec41a0ac89261689616045879252882ca10f41f70ac81f610e85a31cd87cd10ec41a5858116249879207d843a10fd3c6106964e04589261e4960e57a443b0ae82ca5f294a107dc41a24981161e48d622aa95ce07d93c610bc1162498792106964e1d88d622aa841658595ea1928c3507dc6361cd81f627b93c5106dd8a33a80463588aaa2dc962a2db841a574861a571441b33a961a0118d622aa8b7258a892625381161e48b6e0ac856610b95c61eb841910bccea58680463588aaa3208116249879210b833618c441b03e84190bec6f61a8404724980467c193c10bdc2ca098c9761aa40fb10f8d5a10e8ad60038891011c0fa35889260ac81162aa82fa25782f61e887ba1cd86e61e48a1a25382622a682ce0b4896a5679a4a6b9839e1938b62737987201185a246f80ae59291a617b876251a426309895e6592961258382ca527496b2868a9a0b395be5679a4a7a7494f2bf902d168caaa2d89f0e10585a233a87621929b8d168d61a57b863e1d19b8d0bec92645b96390bdc2fa03e8d6224982b20458aaa2538a1a1e482f62a6955a0b391321689a4a25a45a3579964a58491a6168895618f84163828df61a8496b24982fa25380fa0bd82ce358955a2a681161e48a1a2578aaa2d8896a1059f0d25ac79225a95ea593864a585874e30dd9ea1a8496b2578cea2bf95ee586863e1ca9ba26e29ae27d686527798c3625a42f704589261e48d620ac8aaa33c82621f39d6a27b8d5e0bd49ef59394a231a97a1098c26257a964e52889ee585426333a82f609895ed33cd646579949e5929e660b2960e58497a275a87cf1869189168c7421d887c618691a503ec92604580fa168879333c95fd168c5a2593879257a45a331987ce1684d5f31997a1342c72a3ff49a34aa82ca49840fb24980fa0a485a257a40fb24989b60ae82b204589a233c80fa59395ea0b294a271996162e5c9560ca872a3838d720c540fb33a80fa57b49a359180fa579494f7c692bd249cd620458a261b947cf0a480f90accd621f381161b983ba0e996465799d8a0ac47cf0be81167c68cf20e99f061f38cea57a94a20b2879358387911f3d64e57b94a64bb87cd0bec11635882e21b942f75269e1a10b41ab10a8cd905dcd0a32241171b481aa04582f622d82fa10b817605783aa796442f5298cea52741771b482fa2bf8d622aa81764b1903a57b94a65928a0a1e29d1e7418a7a58683221ca94aa0de8ffe24180c603496424718a1218d842e61c41771b482fa2bf8d622aa8cea5279d0629b81762db8cd21ee95c51ffc0d277c41775799d060b6878a4af8a0a0a18c6203e963a1ff8c423228d5e034817646f47ff2849d4675287fe3af42fb0be9e7d0bdc1161b482f67c193c20be9e890bdc1161b481aa3588aaa0bd92c657b962a28282862dc80de24982fa786964254e9dfa03e49270a1964a29e82e63549cfa54c87cd0bdc1161b481aa3588aaa33a8c620bd95e64af962252782862828b720378d5e3228c423328cda29b87be74140fb29f80f90bdc2f60be9e1a0aa877e2aa983e04a917e610477f0a18eb90bec15e0ec877d0bdd89a49841171b482f60459d8a4ab41170bd81aa3588aaa28282be0be81167c193ca4f093b64ec8c622dc9d72310983e32291463c08eda20941170be82f61b481aa3588aaa1f38cea318811606c815e7a241170af8a0a579961258882862dc81163448f067359d710bec2f60be87cf76296190bec1aa33a9d8676296110bdc1aa0be82f61f388b77c19d864f047cf0af8336) (ReplayFast.packedGroup 4 0x9bc3764d641f712593a906fce4e05785a1045c0fa01186d61b88d622aa826e10681be4a892aa4a981f604584164ab863e1a88df2768895648d41bf0118d622aa81be10d82c21099efa10e44372aa80d21b595d604595f24ef93ad06fc0461b58d622aa81be57591ae04586360ea95f24eb8a7a0a1832a1ca94aa77c890603180de09695f6356888506fc0463588aaa0b0843a37e8eda06f8436451443b31a8eb256c811656e874e71841bf0118eda10d8d6218d86d606f8ec67a944370b089fe10b93820bb9dc657841bf358804618d83aa0b08c6a2aa93a604587623ac93b237d8cae3c8948633993ba06f859910bc9fe0ad441b1068045109c9fe0acc2c275b426f011826e10680461b586e235881160ac8436109843e10e842d192d7de5f2443f1e3901a40591aa4ea861a0ea97ca2738efa0aa877e679443b0b08c6a32b837e18f91460ea8b3e44c83221c89db1109c4260ea91b110dd2aa44892a64ab97ca37a92350acca821b586e20ac92aa4a992ae31a863e32b92361c58a7a583832a3839da238489a626b8a563aa8f1e22586ba3ab8ce624189124ac8bd67ab92b50acc1ea1b586e22aa80d20ac87be0578a162cc8c5626487d22388cce00f8c6e))) (q (ReplayFast.packedGroup 3 0x2e695c503ec0461b886d603e8116057948e57592aa58182be27f826e7668d4e0789e8657c81be56d876a7ae93ad09bc2760a3899257e415f04580463588aaa05786e24b1926231a92a61b589a248d832658386324ab81be4a8415f03e811601186e2358826e52995ee27f830a7589d9a5868d52393873673e9caa590815e06a8bbe4f282aa5f3867a674426f03e811609b804504bc76631a82c232b863e04b426f09b837209d899207dc77e07d43731d98c6a0b089fe2a09d9a5468d4e3558d1228f8a4629483260788f163a88e3e0dc8ce62a8881206388da2f5890623f93b9) (ReplayFast.packedGroup 0 0x470119d7603e415f0c989f23614117))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,242125811912511557938190854),(15,42807445),(17,88108),(20,22859012653),(24,6909078241572869),(25,22591899693),(30,31328406153),(34,22591904301),(35,16796599267474),(37,28641142917),(40,86580),(41,10351221367918095),(42,4294723088496277134),(44,11565176787588),(48,14321487269511),(50,7614145052117161),(51,29046950533),(59,1912739008543337558673),(60,984109663875323186975876),(61,19524392069132),(63,3176526482360259601),(66,8812204305777826),(67,7329984501064332),(69,65376944),(72,6907978864468109),(74,13766483845257),(75,2290928897293041177),(77,14315832778760),(78,7614487966327940),(82,4511425012188913805),(85,27295046827),(87,5849485163033),(88,108713),(91,30646816933),(93,293118359379474330660644872),(97,12942929381509),(105,30115951156),(106,25278107813),(107,1173118888356141088273),(108,115413),(109,3252647643033599254030),(113,96411),(115,16037725688482),(117,6133578140294794),(119,14179607584911),(120,211743),(125,14591626064405),(132,600553625773413312766478),(133,13766481484425),(134,115369),(145,59080361),(152,8775780696422562),(153,12803069782666),(154,25012299413),(156,51726893),(158,103081),(160,55939732),(165,31192866959),(170,55652501),(172,9857678891561489),(173,9857678894709273),(180,25543392915),(181,25547594400),(185,37587527688),(186,17063662086174),(188,9859943408871432),(189,4156024447329311),(190,1126370396328040090650),(193,8670639495398041),(197,9998210895723034),(203,17066883312692),(204,4475463076669092404),(206,32932195507),(210,28493292685),(211,13423421188109),(212,9998206727893516),(215,4263158245243418),(217,19657937923086),(218,19662099985430),(219,19662099985422),(222,1749511363776492040),(223,3416945662898710),(228,11016497343630),(229,13078217176214),(230,13078217176206),(231,13078217174158),(232,13078081645710),(235,59063953),(243,10492439491008010),(244,3416945937627673),(249,12942115363365),(251,1172865719138445887564313),(252,20075359784997),(253,10280715587439108),(254,8738530559813148),(255,25411275405),(256,31317905573),(257,15691170269837),(258,30645766788),(259,30646815364),(263,8174891275718697),(264,10351220965264902),(265,9858297366852113),(266,32928518309),(267,9858297369999897),(272,15828877659782),(273,15829951401606),(274,15829952974470),(289,16448965138603),(292,4088064373961238),(297,576950710029208548553750),(298,7893896528707636),(303,2310156275844569979051),(304,16448427742887),(307,12805221734026),(308,16105367754923),(309,16103756617354),(310,16105367230090),(311,16105367754378),(323,12942927009837),(333,199467),(337,16105773553293),(338,28506688165),(348,12426413599896588),(352,10703685445507112),(359,17072539068456),(360,49110688),(363,32932193938),(364,12805221734031),(384,16448964613799),(388,6132946891992628),(391,16449370936973),(393,12942524359308),(394,4474125997360049716),(396,4155541796699674),(400,16036109831814),(401,16448964613773),(402,1616959504220268280345),(403,25012299410),(404,32529542323),(405,32528492178),(406,32529540754),(407,8597929985124405),(411,3392910798193971749),(413,33344743452),(415,1589307898742986840708),(416,8385997507206191),(417,2841881319476121849364),(419,4263158111562269),(420,33333784628),(422,24459406900),(424,21311373730854),(425,16447352950415),(427,33341664408),(428,23129574029),(430,24202299093072),(431,16037319364775),(432,4439649722866683543),(443,15421648712244),(448,6626366312176164),(450,4511425016226477739),(452,13081982624938),(462,95917),(485,12874072276625),(486,22343102517285),(504,6555502685743661),(505,22278551144964),(506,11406619797654020),(507,22278554290692),(511,849632535856824985617),(512,14660377323652),(513,29046941829),(514,4087445900257821),(515,16040144767620),(518,1750392832935080982),(519,16448427479207),(520,8178677567555720),(521,19251257945105),(523,25543128217),(524,15833181032070),(526,7984500744212),(527,7084174932779660),(529,6697973623847981),(530,6697972812250157),(531,7471884971321402),(532,1118156606040701152273),(536,3392910653373043239),(538,4439755275993715350),(539,8741766837915785),(540,15421656855129),(542,16040807440521),(543,11565311006345),(546,7259957204163209),(547,16447354001037),(548,3501489495608204420),(553,17074970798268),(567,62496457),(568,60132028),(569,10105486972067342),(571,23128252557),(572,16383207118022),(573,14321487285390),(574,16383207117966),(576,16383071587470),(582,19661701529105),(586,16105367754383),(587,14252096437905),(597,11056628142729757),(600,33612727962),(602,1173114750784469993337490),(606,11969020535539732),(607,11970669802961433),(608,4221996718662178468),(610,3100489519739412),(611,29046966420),(612,65383060),(613,32805062804),(614,3419216088935441),(615,14538715573272081),(618,3848347807923899764250),(622,558200063828146558086152),(624,17209049584794),(625,9432437528205828),(626,13237654550507049),(629,6204153310239244),(649,115353),(652,4476101559684493364),(656,603209014832459006557629574),(659,2994940296313369),(675,31058927306),(676,59088544),(677,62496398),(680,24202299088921),(681,14537822084567566),(683,16448965138058),(684,48883879468),(686,203589),(698,8530729728574626),(699,54632076),(706,20081801185813),(711,59091132),(715,12674015933009960),(716,65383108),(719,23529862289),(729,53056196),(730,1839195711235432463),(737,3697732239499279),(741,4474264344095261),(743,32123213455),(748,4530145099213014178),(755,20149464254508),(761,6597182617747481127),(764,10280714513697289),(776,16103487917711),(778,47270111824),(779,17072532764688),(782,20148247366148),(783,17271987721866),(795,33484295896),(801,16448965138063),(810,10351839440555526),(815,59091663),(816,15828877659791),(821,32800602252),(823,3356811769602137128),(825,13449173917031486),(827,3284542377976165928),(829,203559),(830,20218434833935),(831,7298155903778819076),(832,10351839440555529),(833,208749),(834,2182844293479414298),(835,20217631100425),(836,221977),(837,1025597568283200200196),(838,203529),(839,207625),(841,8741140838767656),(842,8245948693173927),(843,201485),(844,114364),(845,36133193772),(847,10106658568592446),(848,7892861297381404),(849,16035036089990),(850,4023837646518253609),(853,215833),(854,12530342776463),(858,6626779837831307),(861,4263158245243404),(862,31998186126),(866,219935),(867,221983),(869,201509),(870,16448428265639),(873,199463),(875,10387031881973294),(879,20278834386984),(880,14248461811354),(886,30646815373),(887,7587727005261271560),(888,215861),(889,12523210566684),(891,211767),(893,215863),(895,4204719950711295108),(896,211771),(897,196411),(901,199487),(902,204607),(903,7444245549811274778),(904,27028959889),(906,201541),(907,22348487510060),(908,207685),(909,208709),(910,7588219999861902358),(913,215881),(914,9895139481800792),(917,43514104329),(918,219983),(919,7471893155184156),(920,15349719308333),(921,14678213413581836),(923,8597929985130549),(924,1894049866114142724),(925,7444104811786046486),(926,7516303143849202714),(927,215929),(928,199535),(929,28491950096),(930,208751),(931,201581),(932,22279762250253),(933,12530075127439),(937,181065),(938,220001),(939,24202299085329),(940,10915890115400214),(941,3100283360254984),(945,16036111405223),(948,54655240236),(949,1588262417285523468),(950,219929),(951,15348108705837),(952,1659510224232135193),(953,2092772301066222106),(954,5064866169173584910),(956,64069828),(957,8777708744311970),(962,12805221734029),(963,4474264337791513),(964,15349722466349),(965,211839),(966,6626916073285685),(969,8741766838717096),(1004,3283766948358286364),(1005,3824198903642761244),(1009,1587345768453513742),(1010,33599606949),(1016,1681505132091699915806),(1017,17074032578728),(1023,2182844293613632026),(1055,3356741605425482884),(1056,12117486885389),(1057,6556819497172496),(1059,8531072653024930),(1061,62480489),(1100,25278890143),(1111,32002907824),(1125,2994939356789273),(1134,6626779440642093),(1139,6238580965450381),(1145,3176526772429676589),(1150,1626381703966952278029),(1153,28643005641),(1157,16034633436815),(1159,1588048768432087560),(1160,32927468181),(1161,6555859303554600),(1180,7471610093414454),(1182,3392980741199261237),(1184,8777019928705186),(1189,16106038318730),(1211,8322989976095),(1230,33350342356),(1235,10461626251288),(1244,6908254392179213),(1263,3416945662898696),(1276,17072540641326),(1307,65383107),(1309,14594715431445),(1313,13449173369910831),(1314,1588262008191202329),(1316,3391496124143770120),(1317,5660817893910927901),(1322,1750639123142818329),(1323,6556823548657215),(1335,17072534874136),(1336,1965296500801282052),(1338,15487425658510),(1340,185097),(1348,65904836),(1351,7614486632031892),(1352,9998691797842452),(1353,1750392832666121228),(1355,5119331988141257753),(1356,9998691797842457),(1357,11548799724179985),(1358,23380884744733),(1359,33474843331),(1362,17068642583064),(1365,99980),(1366,49102489),(1383,14658763566213),(1391,23529861774),(1392,6885977045511994415),(1393,60920496),(1394,59093151),(1411,4472477100292630),(1419,4472477100292633),(1423,5588940276184672790),(1436,496791068624948602080260),(1485,106691),(1488,7259957204163206),(1490,7894105623395871),(1491,4474127653900185663),(1508,99921),(1511,106179),(1513,4221996718662179492),(1514,99985),(1515,51206285),(1516,59091609),(1521,30254925972),(1522,23529860241),(1523,9999035523676692),(1526,8741145934869076),(1530,13237654558633497),(1531,43649389668),(1533,9859944751049745),(1536,12599194369678),(1537,2253678528049456635916),(1538,16934844335766),(1540,6556135953077380),(1549,156453),(1551,115345),(1554,65904780),(1561,3392911073621336109),(1564,3501489495608205956),(1565,11978433175173),(1567,54610565),(1570,187185),(1572,2273100658525699920039),(1573,4087720777101844),(1574,115359),(1576,51728549),(1583,5660997938939976221),(1584,6795689815638305302),(1585,8283611403474586),(1586,7048441742037636),(1587,54655243364),(1588,25028816324652),(1591,7331358888499336),(1606,4088064381053465),(1611,6128138514196347417),(1616,8596278272615957),(1619,25279158947),(1627,10106235355671569),(1628,7894104549654047),(1631,32927468164),(1636,1324184252760779798096911),(1641,10068163423646225),(1643,16860072462989),(1650,5921439236297348),(1651,4511425014074005146),(1661,11406619394183684),(1662,12599194369681),(1665,1792258148155000427652),(1668,128173),(1670,29046938245),(1672,12116140824712),(1673,5992634760847917),(1674,12942120654893),(1675,17070933236909),(1679,12942120606245),(1680,6132957785691273),(1682,8741009044106390),(1683,32927468173),(1694,15489718378126),(1695,6626366317419044),(1713,5119330268141073425),(1720,61196988),(1721,13078217174155),(1726,19253279076884),(1727,10071468409634321),(1728,51454604),(1731,5174429134292276250),(1732,3098358543817736),(1733,27156105868),(1735,10351839844781577),(1741,11839114382980),(1742,3100492473055769),(1752,31317904013),(1754,16377276058181),(1760,62480529),(1782,23129574037),(1795,188199),(1800,6203451058178573),(1812,10280714513697284),(1813,4458087161577702562),(1814,19670830431770),(1816,5588619562386745878),(1818,24202295917081),(1819,10281334062729737),(1820,96373),(1821,13479879285156878),(1825,1755833597797380152840),(1826,106180),(1828,31180792461),(1829,54366862),(1831,33350330563),(1832,51730597),(1833,16448964613770),(1834,213845),(1835,59091664),(1836,12803045617199),(1837,65389216),(1838,151333),(1839,217929),(1840,11583989342064728),(1841,32931145362),(1842,27295045803),(1843,203557),(1844,187173),(1846,26486067365),(1847,23129574020),(1848,25028816295973),(1851,3419217036325384),(1852,147229),(1853,10104245042033684),(1854,213789),(1855,12426413599896596),(1856,8777776389260450),(1857,24603868826),(1858,14536653850295825),(1859,14537822081400337),(1860,13456871170567230),(1864,215893),(1865,96443),(1866,125163),(1867,4367662907744148130),(1868,33474843312),(1870,1803166914215944196),(1871,15350127750318),(1873,32805857988),(1874,32805857940),(1875,17273598859435),(1876,5047132827281795089),(1877,31316855428),(1878,31316855433),(1879,8847319953406114),(1881,17273598334602),(1885,127713),(1887,5660817893913029149),(1888,53027468),(1889,115401),(1890,187),(1894,19253272785428),(1896,213819),(1900,577218187818277337052182),(1901,59064465),(1902,8423450695245967),(1908,168721),(1909,4087720777103897),(1911,4263157299952153),(1912,3176385745946169873),(1913,17279518606498),(1914,5912388563428479496),(1915,19662099985433),(1916,1659437721558722568),(1919,161567),(1921,8742729321386152),(1922,7367300252774537),(1923,5921439235773062),(1924,24271000972308),(1926,59091616),(1930,11757088458445326),(1934,15836132243618),(1937,20440225412),(1938,13081841052814),(1940,7295281163212936),(1941,11839786261130),(1942,28641155216),(1943,16103756617349),(1946,2125490676725617083546),(1947,4087720776577558),(1948,7047339814490756),(1949,19252869607944),(1950,65898636),(1951,59085472),(1952,491939214894153164399112),(1953,19670831480345),(1954,115360),(1955,38401764895),(1956,28600345604176),(1958,19735533105232),(1959,3500961729889246852),(1961,60907665),(1964,11839114910340),(1965,51452043),(1966,19662099986966),(1967,19670830431773),(1968,13237654558650423),(1973,1750639120719555601),(1982,159513),(1983,558052020690233587936276),(1984,8388132652801695),(1991,62496432),(1994,11841933744778),(1997,6620995567497748),(2002,19246962976785),(2003,12930677748246),(2004,161565),(2006,8213862748890262),(2007,8736602387934743),(2010,6414017346432024),(2014,10915478337514015),(2020,32928516740),(2021,32928516757),(2022,6626779440683053),(2024,12942091508261),(2025,7894104556205102),(2028,19662099986969),(2029,7982882241049),(2032,12528158519831)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24551,get4 s24551 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24551 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e542a71b88ad62b7856630182ae2f787562588a9a3cc801e01082da1e2865e3cd8e860a9828a691496375d8f561b88f320ab8f4a31a94863ca8eaa1f38f351c0c0460f9c3e61c0494f1d2874e3fe48ff24e953d236de9a7ae48171f488151aac6aa3f48a7e1df46ab29e8a761aa48b75eb9555205cb323fb413b1f4801e0108a1604e47cf5e49c691e5c7d22cc8e865e488191e4c95254f477f1f48b3244046ab1f4801e010803a00b8b323ed436732e8365197ca1631c9809182c9425cd43672a6834225842af0d990f643e82ae1978f850abc36643d82ae43e82e2182873632e87d20078ae20108aca33382a25f18c5d197ca26182ccea43c42af41d87d200780420ab90ee18286aa43c460b0d990fa33a90f50abc0422b8865a431836643d801e2b58aca00b896e3119c9e0ab90ae18f816240184461029b926d1841611483ea4149bee18290250abc0422b8865a0d9896e72790f6311801e0108aca05886d2401840a3e182ae197828e1cf99fe0fa90250d9c3661b590ad0e3c4a275643670d986e23e1436751b90ee0e390f23f08a221a590765728fea0d991950e3d0fa51b90761df8f8643b8a9e5e4838e3a681e23f08b967af8fea55690c51dfd0ee2798a9e0a382c20bb8d563a897920e346f768f9a7d1aad7c65ec82a10e3d0ee30a90f10d9d0fa1d990ad097ca5e29689dd040c9f677a40c724190a24279e8a5c4890a5bc863603186aa056818261c95ee50194d61cb8a7a0c9835a3598d6e35581e27a396ca04086d24c0410327f82be6648365031c63620f9302254825e79f971227f80c6095818e04094d66c48326501410318d8952097810209590a242798720e390a2427877d1aac17e040825d1a3cb062f19cd22fc468b1cb9ac51a1cbea2ad8bed199ca7a52a463b7578cd1177c0ce75544970af84950ebc49a65f437b65f8ca109ad89a096c7b21e0878e09688160eb825a1e0878a1e3826a5ab96aa4f7874259d837a5a78a1a598895618f872a5838e0a2698de239f8df61a884121778c4275287ae1e886da22d9551177c68a7b0845a1b695510dec68e598426b1e0878a1e387a20de967e4f996b259a868e18f872a5a99ad6286826a547437b17788da336833a1bd8379177c8fe4f843af09687821e2878e18e83ae4b8967e26893e50ebc3ae1d088da33a85de4f88286599463b59d87ce5ab45df0b089fe31a8cea7bf96650ebccea4b7425b1e383ae177863a09693e518ec5de1e0878e4f5425b1b885de1e3923a1e3825a177914a1e3878a17786de4f4878e31a863a109938518ec78e1d08d4e37b87164f345df18e87a21e2878e19986e2177803e0aa826351b8261177ca7a67889921ca85de5949f36597466718e878a1e386e209d8992177828a0a1965d177c5de4b3463b1e887821e2878e59b904e41282625a286660a28639199d04e41282625a28a7a3368c42625863b1b892d1177d2e24b28b964b543af1e383ae1b892d90ebc7821e3968e1e2967659887925ab425b096878e17783ae5ab45df09687821e383ae5a385de1e2879659d45df09685de1e383ae4b6425b09685de1e0878e1d0863a4b492e24b2863e19989561ca8e0a33a8de237d92de1e886364b28f6a3db82621b782aa4b592861a882921a19a0d199c5de1e3923a18ec25a17783aa1e0878e1d087a225d894e2688c6a1b7863a40f9042098965e71c9fb5098ca16098463b0b089fe0ad837e3538d5237b9caa1aa863a1998b3231598a239b46670a182aa5a299e2199897d268c2c25a5837e59a49771e8863609687821e387424f393e64f58c6a33a8cae1c593e237d8f223398bd63368c96305494f0b08a9e249837e205492759a837b33a9665096c3aa1e2878e59f863633a967a1e0966e17796521e886de55192ce4f4872a0ca8a7a0de9aba52a80c611789060968d5a6a248177e99691177c6e21e0878e17796965a48cea289968d177c78a1e385de59f967a2898cea59d45df17788161e390620b3877d205c78e20589262899661249c8161e38cea59a4817205878e1a393e6205868e1e388ff33a8a264f745df1e390661b885dd205c78e1b888161779065236ccea59e48b70c3826a6279be21179b89205c8162a682ce1e286e21e388862869a4a1df48875a98cea5a848170b3878e2899056416877d1f3d2da1e5d6621e4d62e4f7461761b845e6c645df4178cea0eb9055175c3aa2a681ba1e58b3e5f286161758a620cf89ce27698922b38b5e13685dd175c3aa06e87962cf861617585e20cf9ca51dfc7a233489462998a6e32c9d8222c91ce3098c1e2c58bb119ec28a19e471b29a88b1103c01210347170b09c611bdc72a49e467b2819d51166c19e24388160af8eea209458b0339f91125ca060359e81077c382077443f0c997ce73c836910ecc6a32b89563818ce510dc7de722441b0b08eb101cc07279c43771d68ee10dcdcd20fc430b2e38c250b7c02e01082de602426f0d98e9a26986b906fdb7a66a858a6eb40fb3158cd9) (ReplayFast.packedGroup 6 0x15c82aa1ee86ce6769df255c8fca11a99d1163c15a7609cca42045734c0828a50144bf5c28cea5c044a71438562011448701b814608e818910fc49e65f43bb2c38c3a0fc438717486a50d9cb067144353145852263c41bb06e85b10cfc3de004803a0538891072c16e7378ac200484d9041c5b2133833e0e6404b1cf9cca0d482d20d98b9e16c814e07481ca16a9d66136907e2b38ada2e981060b4865a0128a9a02886ce05886de31e896e2578a7233280960e188322778986305849e0ee8045102cb062fc43bb0ee840a69a85166f9866a685440b2c097ee1fb43bb67b9ade19a9a750dbde7e0c7cfe630541071cf836605384da2b38ac20d482d216c81ca41f9d6616a8b9e07481ca3078c16041831e0b686e63258cc90c7c0422a68396298831e3278c923258a410c7c93a2e841070b386e22e88a2e041831d0d9c3521cf8a9a0e68a6229b833e12f84ce1ee85e10d4c73e1e9826a1e385b212186810abc5ce321413b1e882d1032c72a18f874a0cd82ca3b8898a28e84a5010dd8a04e804203290d233a90dd032d83e032835201082ae28990c23d4859a3e0435301083520db836662690d10d9c3660d4436f0d4813a33a80420d990dd0d4c13a18287963fe40cb28787d200787d600b9e7e032894a22083be0ee81190a9c3260db415f1ce804504ec2a604e815e444426f1d98c6a34f9ebd057c13a102826e1df86e23fc8fd23e3815e3fc87660d4440b04e82a6010836643442a775d826d04ec26e5ea813a007803a555873a062413b5ea804223f90c23ef8f5204e86e23e0413b29e8eae3a88d560b880d604e9e76432426f0109d8a436425b29e8326244819e239899e09b404301082a60ab825a1028f963f691167a181e23a687ce182910d102ca2644391163f6875a1028a7a10f910627981ae15c443f29e87d22b78ae22b58aca2868a32263872a09d97ce10f9cfa2699e91096c0420a982ae3fd91161638a263f686d242d874e192825a2f7843a426464b1aa882d163c0420a982ae3e5858e42d864a74186ab29b9a1222d464b3f683b20ea910e3d68a7a24494aa426458f0a980423f6911658b9099107c3be786440b244890a3d68e22439421329e952d010c212182840a3e387d200787da00e802e5ea8f56555818a2d9873e04790e20358f8e3f4801e01082a2422872a0a19845102d7aa235897608482ae33a8a7a244864a3e6431b2e88c15084c58e25d858e08482ae0c68a7a27e8e221b48cea3fe90ea42e9e8e2429e990c6c6d208482ce5f28a9a0a9858e18d8e22692802e2b5844a0078aca1b6831a2e8840a1078cea404458f084860a0ab8fd21b4858e1aa8ff1163c6d20b397ca41690b21d18c661f4911232b94863c79da21e4949601142131b4821200e802e18288163d5858e076878e0b38a9a0a99a4a2788961163c3a60b386ea0ab8ade00e8ad600b95be0e784de301905a1e281a2112858d084c60a2058fd20ca8f560ab87d21f68ff206791126bf8d823918b664388a0254d8212230900d205c2ae235896a205894e33a86d242e481724489fa25d8a7a1ae8e9a742881525dccea3f7496b23589fa25883a61ba82ae2b7803a2b5802e09a878a1e381a211284de0768c06163d982661858e66549630e982ce2a682a600780422b9803a2b58aca00b882e0e783221b686d2076840a6928446186896a44c8a2e0c687222e8841e3e8900a3ff9001235ccea3d748c31b390b1205ccea3fe479733a8ff11e4c94606088c11aad0b24bb908915cd7aa3d6434f2828fc5032c7d21f58a1e25280c90aec32a29e9c6a059872e15c42a70ab9d761b882a60ae834e3e3908a3f4962e0d4c6d642c434f0ab82a624486e21f48b320d38f763e28a763d8832a0a4872a258434f0ab82a675d86aa24487d22cc87922a88e9e72a9cfa27f81ea1e58fae0ca835225f815a0d38c421cf8cd51e5c912007804200e802e52a94761e582c21b58fb11e5de122a84793007804200e802e3ed94aa41e42bb3e691122448fde29e86490a9c6e275d82ae0a986aa3e68f5e4448fde0ae864b52a90a10aec90a1e490e90a9c81623587960ae82a625d801e010803a00b864a1b58fe1192c01e010803a00b86d64118fb2192906925dc6d63d2496373f8c29205c2ba23587960a988163cd962e3d148171d38c6a0b08cae2058f9e3e983aa2cf91320c8872276c863e3eb481775d82ae32b89fe31a874e1aa82c22a1832a5e48aa23a68e9e3c58ce626a8e7625688160ea826a5f448d71e582ba0a99d763d58ff2416865e3f490b258b90891e5c2ba75d82ae1b589621e586aa31a82be1d6833632b8a861df895a27c9e8635f8d823638e7a38e8f2e2358ce51e5c75a0cd9d761e549631d6833675d90b21e5c9fe77b81e21aa8e9a5e486b90aec2a61b88f323db82ba3d987961b58f790aed7ca19782ba3d88f7a5838f751e5c74e1b89d763e383360b287d25e48b322068f89197c3aa67e42a75ea865e0a98f39197dd763d586e23cc87560cd82be)) (q (ReplayFast.packedGroup 6 0x144990d0cfda5a70898f9084c112025813a12e87be1e89aa104ec7521d594d5025c7a202580ef1ef9e89025c39a03b94de0e686760e680ee1ef809612a8691025c1120ca813a1ee839a03b87be1cd873e1c88a7a0258e9e73e83560d682760e5833e01240971ef9c6a1a4980219781d20848cea025421308491ed0e5c7be420413b1ee839a03b81121ef87361cf87220e584fa04193f212e813913ec7221cf87361ef811203b839a1ee80960e5c4fa5728a0e53a89ce0aa85b202883960c88a6e3f285aa12e8602501970a55c828a1799a0116ade7e55085aa597965a03793ce29f9df1180c4ba1d59b2a23c9bb113ed23e4c092ca4bf8cae1d594963189da23c78cea52192fa2a492f10e6c7ba03b808e0aa87be1cd873e0e6804a1e8833d0e6c0ee02387be04487361cf87a20b480a21b5864e13e82aa50193025c2828a67799d61bc99e50cfc96a2a6833e0e6839e02884da2988ace1b044fb0b4864e18084fa6af86f26ad44fb13c84fa6c246036a584fa6a845ab59793ce0a292c913ec74e2e3955e17585f247741a701b85aa19f40ef1b880ed03fc87a13e40ef0b38a2604487be1cd873e1c8809603b826a23a82d20e783220cc81a642494025c396665f281d27a791ee5be959e05989122e640ef03b86d20cb40ef1d582ce15981521ee80ed025c7be5c480965c540ef12e8cae31a8602424940242694967688f1e52196fa03b80fe47b460332b8cea0cc93fe5259da23c7948633996f62f58a950cbc32e5b0415313385b20548391069c1a6426421324496f904ec7566a841131cd87be7a296da5b881124ba8cea1b896dd044c7361ef9e8a5b696e22d887360b8873e1ef811253196e24fb808e5b582aa0a299ee014804a180896a67c8a9633896d26798bde09a408f1ef8c56285813a02341131cd93ee0c987be1c8867a4788b762f18d7e0789cfa3a69db65b68a7a5f3835a09d815a2bb96ce24f82825b582124ba81126374aef27d8aee1ae4b771cd87be1c893ee19e8b764784aef241890a2bb96d12ddd6e22dd983e5b6467b0c9816619e96d678696da29e835a35981e22f196b61b58b672d896e119ec32629f835a3598d6e0788d562f196b65b88b665b68a2679f92ea5b382be19e4b6733a8b652f1debe5b8458b72885892efda0214898e52ecdbbe64e85226f74b9f2e784ee1429a1d2e7d8ea13c98ed103c4d21338ac2103458b1629d45293c75a2934b9b549970513ec4fa2e6852e47e4b9b64584fe6494b8f2e396561d396512e3c7561d896b52ddccea5ad8b671b596dd2d8ccea5b74aff7d68ba100cc032005818929dccea53348f31458afd232d45633a9451206c3366c39e8d204c9e629d895a1d38c6a32b8a8a0cd9e8e2068d7e360890639e8e3a225881223288f24fd4b171cf80452bfc4e66f54adf2c88dd92b5ccea4f74aab33a942d2a1c6521938ada00c84d929ac95e29c480f021880d296cc027c74a5733a9211294d2263374a4b31a8d8237d871501ec07a6c048f323c88f62f5818e71d8ce5275c636688494b7e98a2628395ca72b841e4b494b24728cbe2529686166968123ac26a20b44fb21e9b3e6ee84fa652422b42089d502bc5ce02b88ea08a81d9291cb0201787e5076c14e0764a432be8472714421f087974128bdcda1c048735f6887227989f24d246131848a2e5304a3f5cf83d25e24a3b7ac800e5d04a334999e8e4b94a2f1d2875259447ff1ef99e5105c2861ff42fb1d184160be4a230ca9cf62464a1f0049e4527bc6ce48c49c31b8923d26fc91220e49ab2c58b1275149a30ca8d09267ca7a3ab497f15591ba011497717185b125ac5be16c496716185f9258cbaa2f3494f15d85f5029c462029492f07c8b8523fce8a2f8422708999c9029cb3602948e715f9b1d1f4c85e1f448df33a9435236c9662578b123258c5d235c55601148c302681fa03948b726f89c1220c4ea65945031408882649850664f488314c850a6eb45036529bba1409c0121ec87a144852213b9b2d21ec87a64784e664d487b13c8516644470f0fc836670e470b1c3870920ccc76715481760199451feda2647947f71f186d20f047eb21787e91b0c9da1b047d30168e711f3c13e35a43bb01a83b914fc53e07247972829af910ec74e10e477f27c992d1afcb0267d45d32c385d11aac9f225f46a712b88791a0c48a1af43af01d83ad192d79e010462716f8cc22b38c21002c7ca002460b0608625174c06a1fb458f2ba893a30688b21fd908d15cc8de2fe889e7259c8a22e87fa1fd9eb27799a1106eca7a23640c757b816616391f1025cc7e02582ce0cc87a20e7409731f86924c08c7e7418a6e15c970a7418a6a1e282da0e794061cd96e21cf80461c887ba1b39572031827602581ba47c816617c98fa61585ab01b9eb106ec04606e99fa24984ba1799a95025d0a242780de03496f247c809661c40c729e832a0d59df273e80de0348e9e5bc91f271a892e03196fd15cd4064c08a7a1cd96e20ca873e1c8896e) (ReplayFast.packedGroup 6 0x2cf81560df81622578a7232d97a624a85420eb824d0dfc09618d86e6094c73e1b7843105fc73e18d83de0df87421f183be33680961ab86e61a4810a31684e615083ae127817e305890609994ae5d38252140931650786665ca450372c894a4bb94bd139da1232d873e3368c5a04283de18d856226082420998c1d0dfc73e02586360df81621b9843333683de3258c4a3148c162ed82660fb97a6107c01265f43ef0f782662ab437f1cf8cda310809618d841e31586920c68b6e7a9436b33a94fd0c6c3ee140836a27f82c20df831a139437f27f837e50c9b3a53e437f0b089fe0df84310dac36a4c99f5e496960e4d4436b27e8cea0da9329140c5024d285124c845030b085025da945e5839795140c2c2282831a50b850253d43ef0fb94e64c394165d18a0a6ce43ef14689fe14f8cea0fb453f5079b3a53b451b7da9311144d2ee49d45030b09eba2628d820a18e7e5fa970d139d7ea3bb8cea07894367ec94fd10cd4660f4812e4de436b7b08eee33a81e27a3927d0c6d8c27b0422f7538cd1053cc1e2d18c25042ccb23138ccd032c7d60328041025c6ce04287b20da86d605387be18d8cda3348c5a3138cba32d822e15588d67e682425eb9c923078b462e880960a0422f0f789820998c1e08b895217884320c644bf12f970512accea4d043975438cea542436b04287be18d86d63349ea632c9ae2229426730080424234253099997252d875654541e75528f8d053c14e1b398a21e4417f09482ae307414f04287be05341272998a8e779410f140810e04984ee22041270439bd21469935043c51e14884f264a410b04387a2079810e04286361b3817e33683ae65f817a093410b04986361b3810e1de8786138810a05f86f50c7c57a6dc42775648cea56541e704381e6138817e1de89761e886f5095c72e2d940970aa803e02541e704387861e2863604980461cf8cda1b387ce0eb997e003817a79481e505fc7a2053c6ce06a4127043877a1e1804618d873e34c81c633685561b597a64ce815632d8a69043c6361f1814e049873e1cd86d61b3810e05f8c26088822905fc6361f1814e1cf87361b586ce04384020db414f18d8b161f1412718d87c61cf86d61b3812601186361f187361cf810e0db41270ff9cde01d824d044c36e011410f04385461878511043c1120428256043895200484da2fd831d044c14e0ab8512136410f04282560938952049802202d84da2fd85e1042cf0a13385b2095824e00880122548125032c93623d40c70a180c9025dde6042407b1ef84e676d839604e80c6025807a16a926501ec7be1399db618d81120e5832a04e80961cd873e1c8807a4be853e0da8d660d680f629f8276251810e05f97023078802187836d0dac1e212a407b139863604483960ca813a03187be1c88a7a33a836a0d697ce05685e609d92fe2649ea601e89d50daca7a33a875a0ca8cae2a28d6673e81e23c58e9e7a3836a0a989a626b89b606386ba3878ce624188962338bd623e96ba1b596f9179c4e618d87be1cf853f056810f2519ea604384020cf44e7044839604e80c602587be1cf87227a284e614f91ea33a86e247b453f14f85ab5338cea1b894d114fc1660ca8cae1d686e214f8a7a33a835a3599cfa0789d0e3a7891a0a996fa26796660638c0235e96ed14fc1660ca84aa35f9cfa768835a52586fa29f966212d97021868a1a162836d139c32a44992fa0598a7a33a835a4bf8d6607886d628c44ab5339e8e1b496c10e5c72204480c632b80964d7875a0cd839612d86fa3838d8a77b923e4d79e8e1b493e90e5c7be0e59e8a4ff4397025935e1ef83960318cea50086d64fa82ca044875a32b873e1c8881a20484e64fe8a161e8858a69943970e580c604480964d7861a1d687be1e89abd0e5c0c604480964d7875a0cd8cae1ef87224f384ba1be8e0e36283966a5875a0cd85ea4539db64ff9dee48f86e233a94010e5c7be1e99aa1031c09604487be1cd873e1c894d6501833604e9302289971229e87ba1b496ca7a38d7e0318e650aec36e051833d099d97253d42137a7889104ec7ba0e584b60ae813a0b881120ca80961ef87361cf872209982aa084828a676839a67480a2072439b14599ed099dcca2578b322649ca228782667598ede29c4213532965e5c28cae084875a20687865af43971ef83961ee82290e5c7be02887ba0ff836f01484fa0e59acd0aec7be02887ba0ae805208a839a13e42bb02582ba53494d61ee87a202887be1cd853e0cf861e0db9e1a29d436f0b882aa532828a6798ce267c42bb1ee87a202881120ca87be1cd872208484aa1ee80a213e82ba14f833d0aec61e1518c1e305836e2418fe65c482ba25491f1144cc1e30589523f944fb0149aad12ac7be12d805208a839b6b383fe0e5c4e669d421332b9e861d68d7e6af9da21be84f26c2413b04484ba15980961ef87361cf813a08487a66a8840e3c29b0a699852e640421315987be1cd873e084840e0d4cf0a0cfc33e0d49a76))) (q (q (ReplayFast.packedGroup 6 0x191c4220009c51183c05a2bd88c253c8b2d182c06e08e8dfd12fc8e670384bd179c1fa25945e33249891176cbba24a45d7066819e4f6455715597a605598c50e6d9da0e699d10d5daf60d59a61163c18a05181421c7434b00c8349131c0d662741db13181d915cc3b21f140ab1e38dc207480a9154c60e305452f62381ee66a44fb1089c0e2f8400b217800912fcb422f943bf2af83bd12acaf61fa44131e38411125c9d21b0435b1f5835910fc056290443b29f877d10cc05a1af429f286829d105c9f2522441319785d5048c552048429b243849503cc93a03c92050a0c9f65d640f322882821fc893a0a680f10d6caca2b883590a7c29e20143ab1708c050e5c30a332437722588b10d6c2661f69f02010435714b98fd0c2ca6e32c83923bd89ce2768ca10becc423bc42b33258cd9093cdde34e422f1559a4e15641c301499ed069c98225f413b1ca8375032c2b27be8419025dd8a02586e2093809628994525d7832a5e38cae03295060d686d2011973a1cb874e12f895618f843a3828bd637d86a2104813a5a782fa0d5413b18695be1e381c23078c1605885da24e8fe613640cb289978a5d786d25ce92ee5c040970329e8a7628096093975e4cf83965144097093933e514910243f80ca21c81a65dd893a0258e8615c978209e95ae034921e5418a9a04e86221cf9a12071830a0538a5e2999e6904ed75e011816604e913208b843e5a7413b10c813a0a18d6e3559f49069c24e5d780ca20d8096069978222789220df88ba18686223c2969e0d8c43e01141a7093933e3a180d651480ca5e388725e2859a54183621cf84320aa804658b8286059973a61098e20b681a50d8dc7210540cb76287be2c787be093975e43f91024cf80ca54183aa3a1978e3368cd231081265e084aa5dd8a06105978a1b5973a1d3836112ac24e1ef90fe4408cd2049978232c8cb62998e86514893a2ba88ba571861a18887b65a7804628e8756068872e66d41272489c8a2388125105d78e318816256b8b7273095350d8d78e4cf94520aa97021ca962e0a1973a1e28675032c36203283c10e5d78e5c0962e1b597390dfcc2622c880e22e435705895ad093c3560548a9e516824e0df9251093d45a2a7824e1b588c9093c9fe51686ea5048e5e31a81723a193fa1c58dfa3b6824d0dfc6e2232424f0ac824d054c41605483550d6c3a61cf913268b41530548566186835a0b383a61e388ea1b89ae60588a6e3329a123f2933a011837e0db435b1868a7a1b8864a05c8e861b4835a35f81e273e8e9a10b899e011873e6848a6632d8cb20e5994e16343975de8cea5df435b0e584aa7a39271054c6ea0d682ce0e986e22219a2e1ba8046054843f12e84f90d6c6e205c8e860e5832a29e8a9e221816224684be35f872a73e843e0d680460568622684873e2999b1615844ab5cf9e8e542442f0ca8689105c42e0d584aa191861a0ca8a7a2a781722968e8605886d612f872a199841624495a112ac61a12a81723a1861a29e860a17881160f482c226696e512ad30a12a81720458e86179932e3838eaa267442f10b835619e86d6221467b19186d605c8e861928a7a2a782aa12f872a199828624189162448a220e5878a19d8756442977e15c978519dc7fe68c46471b584a910bc35610b860b2a784aa12f8a3e0f4927112ac4aa4d1442f0d580ca3a1842e178c32a29e930a5af872a105816255e442f0328e860ca8a7a17880461cb81660d68d6635b9cfa3808d563a7899e179842e10996e6559862e04545e74d189564bd45e31ba86221cf9a120458cda2998cb65e9854a22f816269342d718882d50d5dd8a0d586e22139761144c79262886090c2c93a0c2435717885110c8c7221ef83560c89d05178dd8a5d98cea1b59761144c51217840f705980f5144c5121ab89fe05c9d8a3a1971e50a96d60b082b629e8d4e266816237b97525628116106861a5a245e37629765144dd8a4c7443f05987320d643b71e685d1094c1c60e4417f53482ca50096ee5c394d227d81b905ec51a235417305c863603289467a9814e1b686e22e88f262c48ef105cc0ca18d83b620f8182254830a376825204440cb18d817e144873e1568556336817a032809610f9c91032c73a144409718d85121cf817e1558cda2c883d6156817a05c81c602587c665f816210f810a1788c1609980ca681879d144c04614485e61ef817e18d836d180d97619c9951179c5e614487be05f863608a8045179c6363768b1a7a945e318d822230945b30278b3659c451318d85127a945ab237943114fc99605840cb1f680c9144c17e18d85126d88046146d1ba146853e13a851e6cb453f6cf85066c8451b46e9fa214a9865144c63605f810f0438045140c1467598cd1139d74a53994f61d3951510cc07a579417f05f82510efcad22de8c5d0dfc4d616884d9094c63676289467328c1e1919d81093c1624e541f701e804504ec72203d81f60a1813905fdd8a18d82521cf81c63368d3205f83aa) (ReplayFast.packedGroup 6 0x35093a10f1dae201a8b460f183de1288f3678e44a330284da12883f204d44db76281a50f1c49e25f41a725f8bb606941370f1813511bc46e11484626d5446f6c6846e6e844d76bc9a8a2e1998d11aca2a11a809212fca2a208807611a448f1239c35125c5ce76e448f66e8b866e6446b65f8c6d0fcc54222341f311a81f20fc446b658846264843f366f8462667431f0c799a215a999d0c7c56e0c743c7082820265743bb66699b219a997902dc0b666340a70299b550eacbb62d783a90d9c542140406b01a8366305438b2d084f90dcc54a22f436712783433368cd265f8a660b1c08202488bd039c04e03942430eb8cd9081c19e080921665a996663f99222ea857e2398b421ec8dba135995507fd19e4688cea466413760c820604d419f067983207c9839043c55a04341d75249831067c1fa08098d9064d97e33641830829aed02dc1fa616409b2d48c9e178406b026844e01a818206780b66de88626ff8c1e21d819204a419f060806a046c37212940b706080b6129806e01a809a113811a064c3126ae418301a84a6067809a01a9b3206084e2701897e62384566de84726ff81d66fc8ce211397fe2d484965fe84a60518c1e0648189060c06a701897e6cc809a62384566de84726ff81d66fc8ce20159c022ea8b0612980462f281823b28c1e2ae88ae6fd87e60369169067daba0908c1d064c00e19086c621a916a036944101ac06a0e29b8201a86f225f809a0888366075884633885f245a406b02684a601a81923078c16065c0461298182113887604a83420ee41930fc8c1501ac0461298182026844e25f82220d9921601a9b5e61b999a07e81d66d28ce245a406b11392162db83c611a98b662e979a60e8baa2c18bca07f85860758ec23b28ece341890622b98a63858e822ae8dd662a8ce217487ca01a86862f885fe1f98196064819e2ce89ea33f87760b189b911dc23269843f31238c1d0d0c31219b41ff113921611a983a62b858607f88d207598a633886860d085fd0d9c36661b84766d5436711b846a62c4223185846a1149879026c09a088988e0d9838b30784e2129848625f437308c9ab90d9cc1e12982227009c062ea9b322c188ae2f283726fd422330784a622b82227139b5e1bc9c3e2c183f20a3ced23684223129809a25f8222138828e121986d0a3c4e2129897e145848662d422312988aa22b809a25f8146011818208897e65f89b5a61b9b4e2ea8b022f28ec23418da637585826d2870a0a3999a33e9b1a1238c150a3c5c60e29a41088c09a08540037388ec23b28da673383f20d99b9a000857e32a421712988ae12f8c1624e848e08582220a38b0673889623b083f23698cfa66e421712b821512fd8b662a8372738440b61b851662d43bb0c49a610d0ce8a375428f6709c3a33e9cba0fc422361e88766a284ae0c49e09075c5ba1a040e36e686766e5409b307809a12988aa7019b327008baa1a380e266a8b060759b7a0a38cf9075c09a12986ae25f84a60269b327009c062ea868e1388b0605180327959a0e07598ce36841d771b8b0a19a9c0a6f886b673140e31389c022ea97fa5ff897e129814608881d66de86c230f8f0a29c870a163834261d409b12988aa22b809a038804612f86f20ee9b566d3860e66643bb14586a2711860e70e40e312988aa22b84e206085567129b5e70f885e0ee409b12988aa22b840a01186f212f809a6d69b4e6668baa2c081fa0389b1a239828f36a8e8e2f040e3251871d026c04612988ae01585161a89c3a02681fa2c384da6e988e63458daa36d8e2a34787ee038896e0b8828e0aa9a39136c4a601185161ae81fa1c744bf01186f23c4890625f84a6051822213697e26d681d62ea9b1a1b084be2318a39136c0461bc8f1225f84a60518056145981a607981670e8b0e0759ba623984be36a88c638a87e6210885a28e88e636c8e1a15f818e01184a605185c61b088462e9889a2f684da78a86ea39487721db82ca1a78e39075c96a30881d60d098c5102c4a622a88ae25f814613881821559c4e6d78b061028d923688d963698d063738ab22f28ba619f9baa179867a1c7c48a450467f609982a0278422253856670c870a13745e71c7897d155c4e225f84a6051867e5f997e26d69b4e2ea8b022f28ec23418da637588e617985826c6999a1559b4919fc4e225f84a605180561c38d923688d963698d0637388e6179858219f9ce260698226e99c2e155c1d616f870a0e2c38a155460f217860d075c5be075471f12292151bcdc4e1459b5d1b0cb4215985c63408dae21144d733888fd12fc04625f86c271388e615f84be36e8ba63a284d61a185c633888451b0c5166d78baa12f46bf7139b5a239805672e870d1a2c68a6c646bb0909af51abc2426ae46a366a8516670468b6de85166e9467b015870e3688d0619f81fa6fd9c0219e9c0519fd9ba67199c219ecb0e63446770fc9836160460b1b8812917ec1fe15e8b6a17e988a2ac448f02d848e182465f38b8e55)) (q (ReplayFast.packedGroup 6 0x66f8dbe343407f62d986e62c8b062cd87b272185f63749cce33d864500ec0b61f184961e082ad002c03a3369c026239bfe2bc807e4889a0e02783ca07f997e02480821679bf664f827e002407f7008af2129897e6cc8456138828e10f405700083f230540030fc802e015987a6de80023029b9e082807d03adb7a6e9868a0859b1901fcb46302858e05c8f3e0dc40030fc802e0158c1e0d09baa6e99b7a129868a6c688ae00040570ac817201f805600b80ea0468c0a04d81fd046c0ea015807e0fc802e043840213881f208181fd03ac1ee015407f0fc988e015802e01f8c0a61f819101fc09e7009c06089813e6fc405705c83f200b807e129897e05180ea04680563029c4208281fd015db5a015803a3079c4e22b88e670e86be36a8b0e1388d9638a9e560fd9a3a0a485d1046c97e129811a0618c0a060845613881fe090820a6d441831ec818207f4187027819606180461bc8226211411b129897e051858e062811a2d18231090c0562c18bf274e8d960828dce2539c2908cdae2088c64a78e411b13884a625f814630788ae24e88aa3f985566d79c3e6da868e2fc8ab63648d963698dce19f40eb0fc802e01f840a62d897e0468c0a62b85fa60e9d8a0ab407f62381727009b322c1805602784a600e8222021807e6fd9a0e04f9bf20899c063029bfa10c885638c8e363678d220fd828603a42272ea8ce21658389088dc026cc8b06129897e051818a138828e2fc421701594e1065c4a625f814630781864a5893a3f9411b61b8c1e08598b901dc4e2062402f0fc802e01d811a0658c260929a89065c11a0fc807600b838e1299b1a08c866d046c3f201d9b7a00b82220fc81ee6489b7a6e98522144804501dc07609083f200b8076046845211d84a5046c242046407700b83f201d8196089846211798b2336997e02081d607c422762384666ff8512100402f0d0802d07ccb1a60c98b633698a262a8b022f48eca2ae8a463a4883625b83be2e84197065846211782b262c419762384660ac9bfd00bc3f207c9b7a1a2802e088819611b402f0fc8d4a12981f26de822201b9b1a02c97f211b86a67d6858e00b866d07cc3f201d81f2045c11618241f30fc84a625f814601d806e06284e202c886235281f25f89b561a99f5a06583f2129858e698802f0c49e0e00b837107cc4a601b80b221884525fe9bfe1a99f5a21b9bf6089893a04a8ba20c38b1226a9a0e07c9c09089c4a601b80b26ae87b20c482260f0871a0e8407708880766cc40e702780e5116c16e7378ac279743f3188861a0fc8cd27499e7a7538a2d115dd8a14043f30fc814614e8cd27499d650fcc23666b8cd90dcde3a33488e2544423718880c201141bf08d806e63240c31f086f502ec89e03040430dc83f2186862e304892222b80ba01081be395885e38c8ece1168472115445b553959a0689191115db5a6c98bae2f0421f2af844102ec0ba087437f0df986d010c04270e444b1ed9a290fccaf22be9b590dcc372711437f13f98850dcdb5613f9bcd06fd9c266684fe668406b1578701010db4e13f9bc900ec03a0dc806a00e9d863348a663029cae0df403b00e858e01a804206f41f325c809506fc06a06f834213641bf1b78039010cbfe3008bf6010928104fc7b26ae4077115988d00ec1f201a813e06f803a336817230b846a65f9a4e17380760c0c52e64f403b00e81bd07bda4e33641bf04f81f2163806a25f9b321318bfe30085c201084a26de845a18e9bfd04fc06a13e855a00ec1f25fe97fe01a854a336817230b813e64f810e2ed803a30989223018b562d695c6749836613782ae7ad802200499aa26181ee277988e6ae8302047403b01a8bb63368b221638b4600e413f3368b2205c81f2700858e01a80820fc864a6eb8bae15f9bfe3098af2248813e0629e3a22b84e22d78bca6fd81be3b2888a2ae8e56623413f6eb802204f99aa06f859217581a22d7844a6fc878a4db457f3368b222d19e39156c06a25f84c60588cda3168585131c4da01a43c719a9a0d07cc1f20f183732508c2507cc37207c846b15f8cd907cccda07c8c560dc858e314806a3128266025864a0f18c262418c4215b8b5e1b8836611a846e4e6938a64692310dcc6de07c436774981a605583660dc41f30f18cda01a817230b84c613e84a217c804608b85c2173846e15081f113eccda16384fa16044c705c8c2e15284c617b84a1131ccda13184fb3168161131c54a05c8c2e0f1806a156810e16e8ad22d78bfa0c795c6749888a1b386da19484fa0fe943e131925913ec4fa178988615a9879178c5c633a943a0359255171d25e035944116ec64a1639e39156c17230b806a1368cda76283ae156403b3349d8a779803a13743c70f19ae2163806a0998cb2334458f0f583de25f45870f78583099810a05843c705c83c5156c2ae0fc819d0f1dae201a8b4633683c6156864a15b857f25f822e06a456f0f78bb64a0455b2e89d8630b84a217b854b4f884fb2b593e5128d39e) (ReplayFast.packedGroup 6 0x21809a2a7872a000817229e8cae33a873e011808e44d80e24c4842e7d49d7d021ca9e045872a000801e05c8a7a021809b44e873e011842e73e8e9e2679e5a4cd40871e28a9e045872a000801e05c8a7a33a86d60798f9244d873e1ef804610b8d6673e8e023a780da26792de4cc861a00b8a1268680ce0cf401f04581722a780960aa8292007932a3df912e33a9326021873e33680aa31089be4c640871b58a9a046804600081661ef98e25ed81c23c2804a18785a60268c15007c1160258292279895a29e8a820ca872a00795220d78d6635b9cfa4d49d223a78cae25e8c2a38787de2418375007ca9e045872a00080960a489e60aa817229e873e1ef80461b595222028d6e73e8c427488e9e25e8c2a1f7890604d8166638801e5eb88ee0e59c8a021974104dd13a2e59129045c1360258f722a7930233a92fe045873e098413705c912604d81274b992ea3dc8a9e04992f2045873e02a41174ba81164a9807a00041274c08a7a33a92fe32b874e31a8f763dc891230a8e9a3a78f1673e8ce6049842e2f592ca01185526848b7a2e29de504dd30233a86d64bf4133241804f013815104acf22744412731a8762570411b04592ae1cc92e9045c72a1cb92a503cca9e00040eb33495c632d8ae9039cd9a3b18c15038d3521d39311001c142001409b122809902bc64a02b40ab02a8cd1036ccae62f40bf03b8b1d02ec0ee33440b72b9835902ccc7e0cc40af0a780f102ac64a04940a71cb8001021c64a3328a6661288b223b80320219e9e0c2409f30080a901fc90a0408ea62a840736879c1a25c9c1d01bc7aa1e9836d01aceaa39681b5018ce96012405b0c9831673c82a5015c16617a98f9013c43a1aa87de0be4043459922a4608a4e483403b51994321d6937900bc2d20844027209940d008c02203480da4cc402348680de44d400b61b984619a989d001c0320d1400305c8002009847e00080062d7800a0e1802e04385c2207844200880be2ab877a79287f500bc00a009805e11a40270008006002897e00b8026309402f302848a1708d4602e83a9009c9220ea40070028006305400b0028482000400b188800200285a600984420089d8a13340272b39d8a34a400b000800a01a847a0d0400b009800a188801e000802e2d785b618b844100bc02600e8046000862e186802e18b8c1224e81be01098b500ec0020f68b52303809d009c002001862e18d8622186802e0098b5e007844100bc0561018022087402718b8c1224e81be188804618d80420df401f0039b35001c0022d483da08c4003007800200984a61268006000801e00981166e99b7a6488522043844e61e82021818dce34b803a667802e305403b013820214889c5009c0060078002009807e309849a1139b1a1a2816225b88ae0ed9b99009c0066e9801e6de800261e802612c9ba2309816225b89462bc805e6dc84f22eb88ae6e6805a38b84a9009c0060078002127987a6de844e6c680ea1a281ea07e820a1b6999e6a29b9e0f088ae0e08c0a0389ba9001c17200086de018801e001810e305802600bdd260ab40270078006129800212680620078c1600184a61638002113802600e802e2c99ca2138807208885822ca806e2da857666d40731ec84d500ec0261299c026239bfe64f803a66a8af20139ca204c84e234d816901bd1d64748cea4764063007800604640270678301001c01e0008006009823a12b8c25009c01e000800601f8c26305849a01b844e25f848602b81621b686ce02884e224e88ae047807200980622659cc602c83ba15e85f63749cce33d870e029407f12b8001001c01e000844e02d8c2612c894622b81621b680e6138854201f8005039c08200c82a2200405f05185427ca402f00b812a12386060178dd23738d1a34b8136039885e27199bd04dd8b224b983904ac1d61489c466709c3a15e87d100bd962659983200b9959046c002045c49e129409f5eb837101fc116027856615d856a01f409f02785f63748dce33d8e8e34384222ac9c45045dc026eb9bfe6fd8af22eb865d001d88e62d988615a85f63748dca3738cf614d8e8e0f380062ac842102dc002007864a16381cd02cdbe20f19b31024c44a21240571539f29007c62e000400b08f9af5000c1720fc800a0458001002c3f20028c160008cda00780560eb84d9015c5ca11a401f05c87c60c495c604a400b0028b460fc858e08c400b00083f230788760e39ae22e88b4e7818172129806e33480b21a9825d000c05600083f2007800901fc31e6a7807e6f1401f1638cda3128c56314846a099809206498a2007856e12f8365024ccda312858e3148266136403b700988e6ff9bf600bcaf2217805a16c400b00083f23098946015802e0fc800a61e83426de897e03a8bb607e999e1739d8a24a400b00e83f200b8002015800a33681fe65f800e020846a06a819e0ab8296076407f0a581dd00ec3f225f802e01584a611584e2000800a30981fe00e807e07e873a25f81a60ab8566)))) (q (q (q (ReplayFast.packedGroup 6 0x2c86e61cf83c21f1878605091664de925a01593e1050c0b20f0844e1b9873e05087c61e1815633a937645881324954157113916a497937e01593e5050dd8a04f40b31cf844e76286d228980b20e9813e336822e12d81564dd9416050945d055c15600e815d054c15250140b328986d21cf844e76280b215987c61d0826a04f8cda08b84b60579376505945e4ff94620cd9f7a18f8cae37c9da21bf415f05594660fe941a4de8cae0cd9c5a77f86fd055ccea501941e054d2ee4df41434bb93fd04fd4362aa943102cc6d21cf844e76287c674f879e0b380b1046c0ee046413724c9422166942504cde860af996d049c75a1d39361046c78a15c40e703993d21d5941d03ac44e4c894f60159209039c0e61d1876250d40e74f5874e4f9409f336997e15840570348055026d66a5c5819a2829b11015c5ee06698560159989017cac6195405721f9a41013c0d208340434e88cea4e74023015861a01380420258a5a02680221cf8cd23368cb23108c5e6b885523098bd6241825a20e82925be8cea5bf4023762804e2a7804601780020088255017c04201181660268326015861a07a809627987221ef807a3b995260a48c42241805e332834a612409b762804e0078a9e016809a011873e000872a0ba409b007804e0159d8a016832a1868a5a01080962a781661cb809e5498912540405b0da94f9015dd8a013805668b8045015c0560c9804e01080962a7809a06680e62d98732016835e1da9771039c7520298726016409b0108166015804e0258a9e026809e7e9409b0c989e629e96665ac96920a481ae3b584365a640577628096279801e0158cea026409f05980a61cc8d75026d4d626894fd015c04e02589e60078a9e53494ba53e880a1ca8c420009d2a1ef873e1348361013dd8a1b8809601582922a7801e01081ea0f082aa5ee804e18686d6017873e0588cda08b8c523128c9a3238c960f782de74b405f07a804605998e2070805e0e6404f01380571b880421b780961b5805604940871cf81f5008c022000406349f926e2e59269013c0960a4804207a801e2a783c20aa804e1b5873e1e78002679872a52b969672c9729013c04605998e23c281c1010dd8a010806202580420138172478808646586e244b40871b59085018c172027404f007817245e4043025804e05c832a00780ce1ca835e48a80422e591361b48099013c6e2013809605c86d642180624658135018c086449404f1b8801e1b581724479172461962e45d40231cc8045007c022007955a0e982ce2a68a9e01886e21b68b66013800244c8732011862202cccda071822e0388391018c02200783a60b38a9e1b886da01380021ca80e602c8251013c6da05c955a0e982ce1cf87a21ee804620b839e6b9804e0cf9e56018836d039c17202991ee5b1859e01182d6188826a1e380e6778409f295920d026d1fe33a920100bc78e00b408f1ca8001013ca6e3f240231b4801f762802200789fe29e8a9e0278286046804e1cf86220008cda1ca8c4202382c20ad8d563449e6e3a88f060258aa23158c5a2419a12309814e2db9ec243690d6779408f1cf8cda3108a9e000872a188972a42a90a633a97263158c4a025883a24580ea5c6404f046801e027828600889fe29e8a9e0118732026800235b9cfa3559d223a782b67d28aa22678906013808e04c8cea560827a5cc413355f827a5cb411b0278022007817229e8a9e046873e0008cda1ca8c4248491f633a82c24839e6e3158095046c01e02789fe05c8a7a2a780461cc800204682b60f48d52355921272a8ea233a8aa24838906023804d046ca9e02780461cc8002007802205c8a7a48091f633a953219991fe35b89060239d2201340f72f58762339409f008869205c801e0088086028805701580461cf86223368c42315822e02583de0a2883a24189163079d320538bb641c9d01015ca7a2a7807a029906e5ad8056558826235480d273b9caa04c408729e8a9e3d091de47880ce02980461cf826233680963109dd5015d56210996b5008ca9e03d80221cd8086000402300780f60a182da1e289fe05c8a9a2a780561cf86221b380020718cda1b5872a0e88c4208b80e20f782ae13280b63078c162418b6e6b888da20c886a71a8ea239f8d560b982ee26d8c8a0089591015c6ce0078a7a03d82862a780461cc80020c89cfa3a78aa21ef9d0629b82da1e29ae61b581723f2811a07f8912015809e5698cea56a405707f82da1e29ae60118d261ee85ea0159e56676411b0fa99d21ee8117795833d03ddd8a1e280a20b6801e27f81722a68a7a2a786d616780ce0348b6602980461cf862233681c6310822e0e883de0ab8c1e30580e213289062db9ae223680b671a9ed620c8ea226c89b621a8e7e3918c8a21996ed038c5da055892a036ca6a4ce40a701e80a5033d1f233a91ed026c73203d40871cc815d007dd8a00740571ee87be015401f00780864ca8f7e33a93260238261021c01e045817229e8a9e1ca8002) (ReplayFast.packedGroup 6 0xed62e0319481009c042762805605886ce1b68a0e00e91525029242572941e4d89fc27a18d823559d86009403b01080560589cae28382461b680a21b386de03b9d8a572810a194809a18f807e0b0803a31992ee054913e1d39d8624c980e4da88524db403b4de803a5198a4a7a3407f01f925d026d15649193667618135015c0420139d8a4e48056026938e4e293a201a93560cd875a105808f06c809501ac62204640570138042762939228992321a5938a1b9805672d89f24e883b204b9355010c04e762806a010808e02a86ce028809e5c840ab762958e0279569023c04201a808e0b886220139d8a27f801e1cf83c23369a120b58cb61d0800202a86ce028872a6ce94d902ac73e76280b608b8786137841e260404301a804e010939a1b39415010c06a01086de1b38de6506404301a804e4e386d6010406b0238622762806a02a873e6538cda02e86de05880a20428c5a0a19a120008ca61ca976a434976e31987967798d4e2e08f1674b8c1603d9fa502ec04e023806a1a582e202d40ab02f806b02382c2188804e762806a4e6942e3f48fce1b78162028945e319873e3369a125188c5a3299de61d3963e2e080b901ac08e1889d8a02a86de05880a21cf994e0428cda6848c5a32985aa01a8fda5199de61d38c6a2e0871602ecc1637d812901ac69627f8c6633a8fde45a9de62e0814e74b8c1624193e60398bd62fe87165138dfa068806902ac08e0b0804e1cf8cda31093a233a939e01584924e2408f0139d8a02a873e02e86ce02886da490808e4c140bb02b809a02380b34a286d2557409b026938d02ac04e762873e02e80be02a80a21b680b102fc73e3368c42188994e1a59d8a008801e098810a31680be02886da0f082d61d0879e0c6826642540bf1cf8022188994e098804e762859e000872a09d40bb01380ba4e686da49540bb02e86de1b6934e49640bb48c86e201040b71cf9d8a1b980fa00880ab02a958d02cc08e4c840af55d86d24a440ab0239569027c73e023409b1b489ed018c72a0a480621d69a3101fc12648f924248b8c6a18f82f5013c04e1cf844e76286226538cda3258c9a3238c52312822e3058bb60fb82665e980120de40571cf80fa025404f188805a01380561cf994e336807e02686d202780021ca970e4bf91ee426801e0088a7a27f80d25348c5a06b8eb66849de65be818e299882a2fe8901027d7164d4979648a80d24ef409b015804e1cf9d8a653807e0ca8cda02680021ca970e42696c6007802218a8c6a534810a31686326849de6599814e74b89062df817d026c08e5c5407f1cf9d8a336977248390da5da802229e801e31694fa6849de6053890601f93260af9ed501fc01e53e80221b497260b2876606e80ae0a0404f013805b06c80bd013c44e02c86e6015873e762805a2a6878a00782da000994e33681c608b8c420e8818e0ab80e207485be3078c1602d84ca2418b6e6b888da20c86ca21a85ae2bf8016278809e056809a1ca807e4be96f65ba804e7749535026d32248296da5db975603482863188175016c44e02c86e6015873e76283c20b587421e18002016832a1ca809a33a80aa02e807d026d30253591f20348099016dfa603a89fa33a805a2d99b3a4ca40bb04c92f902cc73e1139d8a34c8cda071822e02c83a60b3839244c80e102cc73e0158a263368c42113822e65386d202c832a000872a0cb869a02e8cae33a94ce4229ebe18c826e36096622f58e7e1328c162728b6e5ba8c8a2ba810a1bb40bb1cf8cda5c494d6428802227e82ca1d28c5a06e9a12779890605340b31cf8cda310844e08b994e28986d276280b23188cea53d972243496da0c99ebe18c8d7e3609fa672a8e7e132953a27280965d5810a3168aea74b40b31b49d8a1cf8cda0ce8d32289844e53f96e25db972a43783260088c6618c895e286810a3169fa66849de674b8b4a2d39f5a17783060bf8f1902ac0021ca94cd01fc0021ca91e9015c44e76280b21b98056046807e5199432459937a49682be7a18d823558826761943d01fc44e02c86e6015811a1cf9d8a02e9d866538cda08b8ca62998c4212d807e0378102318814228281324da8b723228efe72f953602a936d050cc6248b924a1d68a022dc8c8a3bb8efe3c59cbe33995362f5915e4934103497937e510834e2dc829a063819a5139a7a4f940df453911a45a913e4568a0a31883361d68b720378c8a3bb8f023808eda1be86fe19882f101fd24650d91564d994222828c620af8b7239297f5015c44e02c86e61cf9d8a0158a9a1e282da0508fda3f59166517925a0348cda071822e0e882ae03884ca06381d23078c165128b6e2369ae220c886a50f807e0408a362a98e41050c73e11380b21b980561e282da2a69d8a6538cda071822e0e882ae038818e0748c1e30580b613285be2418b6e2369ae220c86ca21a8c321968afe00589e2027815a0509162495944650e80d2093804d050ccea45a925e5139442171804e7748101015c44e)) (q (ReplayFast.packedGroup 6 0x9c82c622f814601c401b00886e21b793ee0038019008c05a04f401f00987be1ee801205c803d006ccda31582aa1b7801a1b580260ce80621f08f19005c732002c05a002801e0098086010400b002801e0148026021862e1eb871208d806600b8016017400b007800a0148026021803200e804e008802a18b808a000805614184f66d940576ca852a6f5404f0078026021861a010c04205e403b007808600e861a05e801e0098086010c0a2020403b021803a028806900ec0320078026021862e1ed808a1bd4033007800a0148026021810e1868092008c0ae18494c61d796b5007c02602180a202d808e00884a618687c20074023009805202d80a2023804200c800a021814602a861a21184e6014802601381ea01d803a0a78021010c7ae02740330288032186800a009804e07a808600680be0184033002804e07a83c2009804205180320218cd1010c02601380ae17a8086009805602e862e6ae98fa14c9acd007c0b2015400b0298052013808600280c200793ea44c80ae0108cea50082621b780964e289e603289c1030c0264ff808603040a70289d8a00980c64ff80a65b640c700683a601480260138086007923e4e293ea1098d4e37b8042018841a18680ad014c026021805201693fe030c0021cb9d8a5b640bf0f085a102dc086749404f05c804e01691e9013c08600280ce098804d02bc0ae016966102bc086002892609880224f3401302d87be762801101ec70601e402b02b802a70584ea6f5402b147802902bdc2e6f184f26fc409b13880ad020c4e202040631388099011c4e20184027009804502ec4e21164007138800502dc4e22b740b3138840d02ac4e23c2408f13881c901fc4e26f6407b1389d6501cc4e260440371389cc900cc4e230f402f138816d00ac5066ec401b0098035003c7361ef87ba006817200b87ba00387be1cd8026011803200a9a5e0cf87be5ef97c21cd8026011807a0018072674994233199ce0db403300980462a1864e00c87f900ac7ba1ef8026011807a00a9ab619a803e676402b009804601e87ba1ef851601c802a02c40731ef803f00980460ae811500ddcda1ac80a900bc7361ef87ba0068026011800e03b86d21b5807d006c02601186b20728229003c7ba1cd87be006800e00986b2044400f00280263c28546051802e1048ace795800e0238049006c7ba1cd8026011807a02d9cda05b9cde6f6842a07289962b18016025865a006807200f8036180867213b8bb102dc7be02d408f0098626023844502dc0260cf804502cc7be67b409f76287a20288026027804501ac02601a845a02040af130848a305402f192802d02ade7a3f2403b00e940501ac02601a8045015c0560d5401b02a8bb200689722ef40ab13c850a205401308a802610a847e0589f9200580127e59cca759804a162834622d403f6fa995213b9bc100dcb9e682402b19a9add006d37264c400b009804600287ba0f783d6006803603f8172062400b002802601183de0f587ae146400b02b802601183de0f5801a0f8802a1c4817202a80b23d390ce7618a2642f8f7e047803e3ee80d61cc800902cc0ae00980461c9805a00040ab00980462a780aa0f783e21c4802601187e203c40af02b9d8a41b40af00980460f783d602b903e186851902bc172009804612e8f4200980460f78faa23b872e0599929020dcde020810d02ac726000408f0b6878a0e740531b48051015c05614a8526643405763c853269d405300980462a79d8a014878605c861a1b386d602383c21f1807e072805501fc1720f080263b7836e0cf82ba73285460019d662b08ada01f8cc9023c0521b3861a7628026011808e1ef809f06a809b1438502146408f0b68a9a18681721e1802644c9d060e7809e2988a6e0cf814a0db896a012405302687be762802601180aa014878a041806f1ee836d014c07a01b80ae014836e69d9b0a18b808d02bc0263c287ba0cf406f00987a60d4806d02ac7be009840e015c6ce1ee8055027c0267418a6e1b38fc9026dd8a00980461b386d606a80260718cda02683e63989cca75380da134409b0098f0a0308519023c3ea294407f29a8c5d01ac50e3c28519018dca22519b023098b9237640570ff8229013c0224534043501801e5c4403b4fa87664d7402705c8042086804206c80420188056289803a00980ee01380960aa828a01a86d672d958255787b20ec8cee1ca9a3101ac02629f8042018805628980ee01386e601a807e023956e04e947d023c32a3c394721ca835d01fdf4e0af9481018c026015832a0108a2600e804e4a380b21b5872a4a6835e0234057010803a009804e762918e55d80ae55886d601a8286564947a2829dde0c99d9a0258d4e72b81e2669891e561403b010821a0158042289869600980ee0139d8a1b980fa72d80960aa87b20ec80620a289f200e957251c874e26240634a280624a74057762804e01080ee009959628992921a595621b9828603e9cb602583b227c947a1d98989) (ReplayFast.packedGroup 2 0x9400b00180020098726002400700987ba0038272004807e001804604840071ef87ba0018229004c7be1ee800608a87ba003801209c853e0ff400f1ef800601b8025001c0261ee873600381621b387be00d8022051861e01e8cca0078c1e22b898e22d8172026804a00140230cf8036))) (ReplayFast.packedGroup 0 0x5a7628006000800a0068016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  intro h16 h64 h78 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u120 (R u102 (zu 53 1 [55,61,37] (by decide)) 102) 120) 126)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24551 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z931 u90 90),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1774 102),(zp false [23,30] [40] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2823 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z180,(zp true [41,47] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1103,(zp true [14,38,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2048,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(zb 0 5 (by decide))⟩,⟨⟨Z365,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),Z365,Z365⟩,⟨(R (R Z1226 u32 32) u56 56),(zp true [21,26,59] [] 0 0 (by decide)),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨Z596,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z596,Z596⟩,⟨Z1500,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1500,Z1500⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z985,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z985,Z985⟩,⟨Z1841,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,⟨Z2946,(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1127,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1127,Z1127⟩,⟨(R u120 (R u102 Z2089 102) 120),(zp false [5,23,30] [] 0 0 (by decide)),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,(zb 9 0 (by decide))⟩,⟨⟨Z394,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1278,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1278,Z1278⟩,⟨bk45.1.2.2.1.1,(zp false [9,30,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 35 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,41,59] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1572,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u92 Z1020 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1885,(zp false [3,18,51] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨(R u102 Z289 102),(zp true [7,14,59] [] 0 0 (by decide)),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1157,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1157,Z1157⟩,⟨Z2179,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2179,Z2179⟩,(zb 14 2 (by decide))⟩,⟨⟨Z470,(zp true [11,19,21] [] 0 0 (by decide)),Z470,Z470⟩,⟨Z1327,(zp true [22,28,35] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 42 4 (by decide))⟩,⟨⟨Z758,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u96 Z1601 96),(zp true [38,41,47] [] 0 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u120 Z2661 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1067,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1067,Z1067⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(zp false [3,30,54] [] 0 0 (by decide)),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,bk109.2.2.1.2.1⟩,⟨⟨Z340,(zp true [7,21,59] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1187,(zp true [21,22,38] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 22 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,21,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1394 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 53 0 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1784,(zp false [29,30] [40] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(zp false [23,30,39] [] 0 0 (by decide)),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z185,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z185,Z185⟩,⟨Z1107,(zp true [14,47,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2058,(zp false [5,17,20] [] 0 0 (by decide)),Z2058,Z2058⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1232 96),(zp true [21,28,47] [] 0 0 (by decide)),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨(R u92 Z608 92),(zp true [11,26,59] [] 0 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1513,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u127 127),Z1513,Z1513⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [22,38] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z990,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1849,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1138,(zp true [19,22,47] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨(R u120 Z2094 120),(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(zb 11 1 (by decide))⟩,⟨⟨Z402,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z402,Z402⟩,⟨(R Z1302 u90 90),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1586,(zp true [28,35,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zp true [7,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u92 Z1026 92),(zp true [14,21,28] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1889,(zp false [3,23,30] [] 0 0 (by decide)),Z1889,Z1889⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨Z304,(zp true [7,19,35] [] 0 0 (by decide)),Z304,Z304⟩,⟨Z1162,(zp true [19,28,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R Z2204 u110 110),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z478,(zp true [11,19,28] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R Z1331 u28 28),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 44 5 (by decide))⟩,⟨⟨Z772,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1610,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1610,Z1610⟩,⟨(R u120 Z2667 120),(zp false [18,24,57] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zp true [11,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [28,47] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1090,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1090,Z1090⟩,⟨Z2006,(zp false [3,39,54] [] 0 0 (by decide)),Z2006,Z2006⟩,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z346,(zp true [7,22,47] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1193,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1193,Z1193⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,22,28] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 53 5 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [21,28] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z959,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [24,29,30] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z190,(zp true [7,11,21] [] 0 0 (by decide)),Z190,Z190⟩,⟨Z1111,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1111,Z1111⟩,⟨(R u120 (R u102 Z2078 102) 120),(zp false [5,18,29] [] 0 0 (by decide)),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,(zb 3 5 (by decide))⟩,⟨⟨Z383,(zp true [7,41,59] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R u120 (R u96 Z1242 96) 120),(zp true [21,35,47] [] 0 0 (by decide)),(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z618,(zp true [11,28,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1519,(zp true [26,28,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [22,59] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z996,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),Z996,Z996⟩,⟨Z1856,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z258,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z258,Z258⟩,⟨(R Z1147 u118 118),(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,29,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zb 11 5 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,14,21] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1313,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 41 0 (by decide))⟩,⟨⟨Z724,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1590,(zp true [28,41,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R (R (zp true [25,62] [32] 0 1 (by decide)) u90 90) u127 127),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1031,(zp true [14,21,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z310,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z310,Z310⟩,⟨Z1174,(zp true [19,38,41] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨bk43.2.1.1.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [11,21,22] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1381 u28 28),(zp true [22,41,59] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2457 u16 16),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 47 2 (by decide))⟩,⟨⟨Z776,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z776,Z776⟩,⟨(R u96 (R u92 Z1652 92) 96),(zp false [5,17] [46] 0 1 (by decide)),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨Z2678,(zp false [18,29,51] [] 0 0 (by decide)),Z2678,Z2678⟩,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z162,(zp true [35,47] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1095,(zp true [14,26,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2020,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z351,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z351,Z351⟩,⟨Z1199,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1199,Z1199⟩,⟨Z2242,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 25 2 (by decide))⟩,⟨⟨Z565,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z565,Z565⟩,⟨(R u96 (R u92 Z1458 92) 96),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u127 127),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 54 5 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1753 u38 38),(zp false [17,29] [40] 1 0 (by decide)),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R Z2809 u56 56),(zp false [23,24,29] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [21,59] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z980,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1833,(zp false [3,5,29] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,11,41] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1115,(zp true [19,21,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u120 Z2083 120),(zp false [5,20,33] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(zb 5 2 (by decide))⟩,⟨⟨Z390,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨(R u120 Z1246 120),(zp true [21,38,59] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,29,30] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,35,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1536,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1536,Z1536⟩,⟨bk49.2.1.2.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1005,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨Z1880,(zp false [3,17,51] [] 0 0 (by decide)),Z1880,Z1880⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z276,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z276,Z276⟩,⟨Z1152,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1152,Z1152⟩,⟨Z2175,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),Z2175,Z2175⟩,(zb 13 4 (by decide))⟩,⟨⟨Z455,(zp true [11,14,41] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1317,(zp true [22,26,41] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 41 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1596 u32 32),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2648,(zp false [18,20,29] [] 0 0 (by decide)),Z2648,Z2648⟩,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1038,(zp true [14,22,28] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(zp false [3,29,51] [] 0 0 (by decide)),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z328,(zp true [7,21,28] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1180,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1180,Z1180⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [11,21,35] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1385 u28 28),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u96 Z813 96),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 (R u92 Z1657 92) 96),(zp false [6,30] [40] 0 0 (by decide)),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨bk113.2.2.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z176,(zp true [38,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1099,(zp true [14,28,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2043,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2043,Z2043⟩,(m.conC 0 (by decide))⟩,⟨⟨Z356,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z356,Z356⟩,⟨Z1213,(zp true [21,26,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 26 1 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u90 90) u127 127),Z1477,Z1477⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 59 1 (by decide))⟩,⟨⟨Z906,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z906,Z906⟩,⟨(R u102 Z1768 102),(zp false [18,29] [40] 1 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u120 Z2816 120),(zp false [23,29,30] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [19,38] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z932,(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90) u127 127),Z932,Z932⟩,⟨(R u102 Z1775 102),(zp false [23,30] [46] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2839 u127 127),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z182,(zp true [41,59] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1104,(zp true [14,41,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2049,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,(m.conC 5 (by decide))⟩,⟨⟨Z369,(zp true [7,28,41] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R (R Z1227 u32 32) u56 56),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u92 Z597 92),(zp true [11,26,28] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1501,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1501,Z1501⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [22,26] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1843,(zp false [3,9,29] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2962,(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1129,(zp true [19,22,26] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨(R u120 (R u102 Z2091 102) 120),(zp false [5,23,33] [] 0 0 (by decide)),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,(zb 9 1 (by decide))⟩,⟨⟨Z395,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1279,(zp true [21,47,59] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1583,(zp true [26,47,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 Z1023 92),(zp true [14,21,22] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,(zp false [3,20,29] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R u102 Z292 102),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1158,(zp true [19,28,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2195,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2195,Z2195⟩,(zb 14 3 (by decide))⟩,⟨⟨Z471,(zp true [11,19,22] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1328 u28 28),(zp true [22,28,38] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 42 5 (by decide))⟩,⟨⟨Z761,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨(R u96 Z1603 96),(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2664,(zp false [18,23,54] [] 0 0 (by decide)),Z2664,Z2664⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [28,38] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1070,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1070,Z1070⟩,⟨Z1996,(zp false [3,33,39] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨Z341,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z341,Z341⟩,⟨Z1188,(zp true [21,22,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 22 3 (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1395 92),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 53 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R u96 Z1675 96) u128 128),(R (zp false [15,23] [40] 0 0 (by decide)) u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,29,30] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z941,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u118 118),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z186,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z186,Z186⟩,⟨Z1108,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1108,Z1108⟩,⟨Z2067,(zp false [5,17,23] [] 0 0 (by decide)),Z2067,Z2067⟩,(zb 3 0 (by decide))⟩,⟨⟨Z380,(zp true [7,35,41] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R u96 Z1235 96),(zp true [21,28,59] [] 0 0 (by decide)),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,23,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 30 0 (by decide))⟩,⟨⟨(R u92 Z610 92),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1514,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u127 127),Z1514,Z1514⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [22,47] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z992,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1850,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1143 u118 118),(zp true [19,22,59] [] 0 0 (by decide)),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u120 Z2095 120),(zp false [5,29,30] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(zb 11 2 (by decide))⟩,⟨⟨Z403,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z403,Z403⟩,⟨(R Z1304 u90 90),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2312 45),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 38 3 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1587,(zp true [28,35,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [25,59] [32] 0 0 (by decide)) u90 90),Z87,Z87⟩,⟨Z1028,(zp true [14,21,35] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1890,(zp false [3,23,39] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨Z307,(zp true [7,19,41] [] 0 0 (by decide)),Z307,Z307⟩,⟨Z1166,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1166,Z1166⟩,⟨(R Z2206 u110 110),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z484,(zp true [11,19,41] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1360,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z773,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1612,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),Z1612,Z1612⟩,⟨Z2670,(zp false [18,29,30] [] 0 0 (by decide)),Z2670,Z2670⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [28,59] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1091,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1091,Z1091⟩,⟨Z2008,(zp false [3,39,57] [] 0 0 (by decide)),Z2008,Z2008⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u110 110) u118 118) 126)⟩,⟨⟨Z347,(zp true [7,22,59] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1195,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1195,Z1195⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,22,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 (R u92 Z1446 92) 96),(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,30] [46] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2787,(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),Z2787,Z2787⟩,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [21,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z960,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨bk107.1.1.2.2.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(zp false [24,29,57] [] 0 0 (by decide)),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨Z191,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z191,Z191⟩,⟨Z1112,(zp true [19,21,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2080,(zp false [5,20,23] [] 0 0 (by decide)),Z2080,Z2080⟩,(zb 4 3 (by decide))⟩,⟨⟨Z384,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z384,Z384⟩,⟨(R u120 Z1243 120),(zp true [21,35,59] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 33 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,28,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1524,(zp true [26,28,59] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z999,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z999,Z999⟩,⟨Z1862,(zp false [3,17,18] [] 0 0 (by decide)),Z1862,Z1862⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z261,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1148,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zb 13 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1314,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1314,Z1314⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,28] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1032 92),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z314,(zp true [7,21,22] [] 0 0 (by decide)),Z314,Z314⟩,⟨Z1175,(zp true [19,38,59] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,20,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u96 Z1653 96),(zp false [5,29] [46] 0 1 (by decide)),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2681,(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),Z2681,Z2681⟩,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(zp true [35,59] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1096,(zp true [14,26,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2021,(zp false [5,9,20] [] 0 0 (by decide)),Z2021,Z2021⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z352,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z352,Z352⟩,⟨Z1202,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1202,Z1202⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),Z883,Z883⟩,⟨(R Z1754 u38 38),(zp false [17,29] [46] 0 1 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2810 u56 56),(zp false [23,24,33] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z981,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),Z981,Z981⟩,⟨Z1837,(zp false [3,5,39] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,11,59] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1122,(zp true [19,21,47] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u120 Z2085 120),(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(zb 5 5 (by decide))⟩,⟨⟨Z391,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z391,Z391⟩,⟨(R u120 (R u96 Z1247 96) 120),(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨bk45.1.2.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u126 (R u96 Z1549 96) 126),(zp true [26,38,41] [] 0 0 (by decide)),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1008,(zp true [14,19,26] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1882,(zp false [3,18,23] [] 0 0 (by decide)),Z1882,Z1882⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u102 Z277 102),(zp true [7,14,26] [] 0 0 (by decide)),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1153,(zp true [19,26,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2176,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Z2176,Z2176⟩,(zb 13 5 (by decide))⟩,⟨⟨Z459,(zp true [11,14,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1324,(zp true [22,26,47] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z750,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R Z1597 u32 32),(zp true [35,41,47] [] 0 0 (by decide)),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R Z2651 u56 56),(zp false [18,20,30] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1042,(zp true [14,22,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R (R u102 Z1991 102) u110 110),(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z331,(zp true [7,21,35] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1181,(zp true [21,22,26] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,29,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 18 4 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1388 92),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u96 Z820 96),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1659 96),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z177,(zp true [38,59] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1100,(zp true [14,28,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2044,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(m.conC 2 (by decide))⟩,⟨⟨Z357,(zp true [7,26,28] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R (R Z1223 u32 32) u56 56),(zp true [21,26,35] [] 0 0 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 59 2 (by decide))⟩,⟨⟨Z907,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z907,Z907⟩,⟨(R u102 Z1769 102),(zp false [18,29] [46] 0 1 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2817 120),(zp false [23,29,33] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zp true [14,59] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [19,41] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1777,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),Z1777,Z1777⟩,⟨(R u120 Z2872 120),(zp false [23,29,57] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z183,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),Z183,Z183⟩,⟨Z1105,(zp true [14,41,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2054,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,(m.conC 9 (by decide))⟩,⟨⟨Z372,(zp true [7,28,47] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R u96 Z1229 96),(zp true [21,28,38] [] 0 0 (by decide)),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 28 2 (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [11,26,41] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1506,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u90 90) u127 127),Z1506,Z1506⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [22,28] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z988,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1844,(zp false [3,9,39] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨(R u126 Z2973 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1132,(zp true [19,22,28] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨(R u120 Z2092 120),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(zb 9 3 (by decide))⟩,⟨⟨Z397,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z397,Z397⟩,⟨Z1299,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1299,Z1299⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z688,(zp true [11,47,59] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1584,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨bk113.2.1.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zp true [7,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u92 Z1024 92),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,(zp false [3,20,39] [] 0 0 (by decide)),Z1887,Z1887⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z294 u78 78),(zp true [7,19,21] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1160,(zp true [19,28,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2202 u110 110),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z472,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z472,Z472⟩,⟨(R Z1329 u28 28),(zp true [22,28,41] [] 0 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 44 0 (by decide))⟩,⟨⟨Z764,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),Z764,Z764⟩,⟨(R u96 Z1604 96),(zp true [41,47,59] [] 0 0 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u120 Z2665 120),(zp false [18,24,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z146,(zp true [28,41] [32] 0 1 (by decide)),Z146,Z146⟩,⟨Z1072,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1072,Z1072⟩,⟨Z1997,(zp false [3,39,51] [] 0 0 (by decide)),Z1997,Z1997⟩,(R (R u126 (R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z343,(zp true [7,22,28] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1189,(zp true [21,22,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk107.2.1.1.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 23 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1412,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u90 90) u127 127),Z1412,Z1412⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 53 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,23] [46] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2757 u38 38) u56 56),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z953,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨Z1807,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),Z1807,Z1807⟩,⟨(R u120 (R Z2889 u118 118) 120),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z188,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z188,Z188⟩,⟨Z1109,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1109,Z1109⟩,⟨(R u102 Z2076 102),(zp false [5,17,29] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(zb 3 2 (by decide))⟩,⟨⟨Z381,(zp true [7,35,59] [] 0 0 (by decide)),Z381,Z381⟩,⟨(R u120 (R u96 Z1236 96) 120),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨bk107.2.1.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 30 3 (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [11,28,38] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1515,(zp true [26,28,35] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [22,47] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z993,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z993,Z993⟩,⟨Z1852,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1852,Z1852⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z247,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨(R Z1145 u118 118),(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,29,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 11 3 (by decide))⟩,⟨⟨Z404,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z404,Z404⟩,⟨(R Z1305 u90 90),(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 38 4 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1588,(zp true [28,35,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1029 92),(zp true [14,21,41] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨Z308,(zp true [7,19,47] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1167,(zp true [19,35,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z489,(zp true [11,19,59] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1371,(zp true [22,38,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 47 0 (by decide))⟩,⟨⟨Z774,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1615,(zp false [3,29] [40] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u120 Z2671 120),(zp false [18,29,33] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨Z160,(zp true [28,59] [32] 0 1 (by decide)),Z160,Z160⟩,⟨Z1093,(zp true [14,26,28] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2015,(zp false [5,6,29] [] 0 0 (by decide)),Z2015,Z2015⟩,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u110 110) u118 118) 126) u128 128)⟩,⟨⟨Z349,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z349,Z349⟩,⟨Z1196,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1196,Z1196⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 24 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,22,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u96 (R u92 Z1456 92) 96),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 54 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u118 118),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2801,(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),Z2801,Z2801⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [21,47] [16] 1 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z962,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨bk107.1.1.2.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2893,(zp false [29,30,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z192,(zp true [7,11,26] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1113,(zp true [19,21,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u120 Z2081 120),(zp false [5,20,29] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(zb 5 0 (by decide))⟩,⟨⟨Z386,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z386,Z386⟩,⟨(R u96 Z1244 96),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1525,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1525,Z1525⟩,⟨Z2575,(zp false [17,20,30] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1001,(zp true [14,19,21] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1869,(zp false [3,17,23] [] 0 0 (by decide)),Z1869,Z1869⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z270 u38 38),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1149,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zb 13 1 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,14,26] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1315,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1315,Z1315⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 41 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1592,(zp true [28,47,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2626,(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),Z2626,Z2626⟩,(zp true [11,22] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u92 Z1033 92),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1973 102),(zp false [3,29,33] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z317,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z317,Z317⟩,⟨Z1177,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1177,Z1177⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [11,21,26] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1383 u28 28),(zp true [22,47,59] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2484 u110 110) u128 128),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u96 Z811 96),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u90 90),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u96 Z1654 96),(zp false [5,30] [40] 0 0 (by decide)),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90)⟩⟩,⟨⟨⟨Z165,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z165,Z165⟩,⟨Z1097,(zp true [14,26,59] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2032,(zp false [5,9,23] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z353,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z353,Z353⟩,⟨Z1204,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1204,Z1204⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨(R u113 Z2521 113),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z894,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),Z894,Z894⟩,⟨Z1755,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z1755,Z1755⟩,⟨(R Z2811 u56 56),(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(zp true [14,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z983,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1838,(zp false [3,6,29] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z218,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z218,Z218⟩,⟨Z1124,(zp true [19,21,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R u120 (R u102 Z2087 102) 120),(zp false [5,20,57] [] 0 0 (by decide)),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,(zb 7 2 (by decide))⟩,⟨⟨Z392,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨Z1254,(zp true [21,41,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 34 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,38,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u126 Z1554 126),(zp true [26,41,47] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.2.1.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1016,(zp true [14,19,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1883,(zp false [3,18,29] [] 0 0 (by decide)),Z1883,Z1883⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127)⟩,⟨⟨Z285,(zp true [7,14,28] [] 0 0 (by decide)),Z285,Z285⟩,⟨Z1154,(zp true [19,26,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2177,(zp false [6,9,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(zb 14 0 (by decide))⟩,⟨⟨Z460,(zp true [11,14,59] [] 0 0 (by decide)),Z460,Z460⟩,⟨Z1325,(zp true [22,26,59] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨Z752,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨(R u96 Z1599 96),(zp true [35,41,59] [] 0 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u120 Z2659 120),(zp false [18,23,29] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1044,(zp true [14,22,59] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(zp false [3,29,54] [] 0 0 (by decide)),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z334,(zp true [7,21,41] [] 0 0 (by decide)),Z334,Z334⟩,⟨Z1185,(zp true [21,22,28] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u43 Z2225 43),(zp false [6,29,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 18 5 (by decide))⟩,⟨⟨Z512,(zp true [11,21,41] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1389 92),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2505 49),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u96 Z822 96),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z178,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z178,Z178⟩,⟨Z1101,(zp true [14,28,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2046,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(zb 0 3 (by decide))⟩,⟨⟨Z359,(zp true [7,26,41] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R Z1224 u56 56),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1490,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z921,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z921,Z921⟩,⟨(R u102 Z1770 102),(zp false [23,29] [40] 1 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2819 120),(zp false [23,29,39] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z934 u90 90),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,(zp false [24,30] [40] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u120 Z2885 120),(zp false [23,30,33] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z184,(zp true [47,59] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1106,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1106,Z1106⟩,⟨Z2056,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z2056,Z2056⟩,(m.conC 10 (by decide))⟩,⟨⟨(R Z375 u16 16),(zp true [7,28,59] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 Z1231 120),(zp true [21,28,41] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨(R u92 Z605 92),(zp true [11,26,47] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1507,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1507,Z1507⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [22,28] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z989,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),Z989,Z989⟩,⟨Z1847,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1847,Z1847⟩,⟨(R u126 Z2978 126),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1133,(zp true [19,22,35] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z2093,(zp false [5,23,57] [] 0 0 (by decide)),Z2093,Z2093⟩,(zb 11 0 (by decide))⟩,⟨⟨Z400,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z400,Z400⟩,⟨(R Z1301 u90 90),(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk45.1.2.1.2.1,(zp false [9,54,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zp true [7,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [25,59] [16] 0 0 (by decide)) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1025,(zp true [14,21,26] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1888,(zp false [3,23,29] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u92 (zu 59 1 [58,57,27] (by decide)) 92)⟩,⟨⟨Z300,(zp true [7,19,28] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1161,(zp true [19,28,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z2203 u110 110),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z475,(zp true [11,19,26] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R Z1330 u28 28),(zp true [22,28,47] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 44 1 (by decide))⟩,⟨⟨Z767,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨(R u96 Z1606 96),(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u120 Z2666 120),(zp false [18,24,30] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z152,(zp true [28,47] [16] 1 0 (by decide)),Z152,Z152⟩,⟨Z1089,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1089,Z1089⟩,⟨Z2000,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z2000,Z2000⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨Z344,(zp true [7,22,41] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1190,(zp true [21,22,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 23 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,22,26] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 53 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R (R Z2759 u38 38) u62 62),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [21,28] [16] 1 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z954,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z954,Z954⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [29,53] [46] 0 0 (by decide)) u118 118),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨Z189,(zp true [7,11,14] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1110,(zp true [19,21,22] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u102 Z2077 102),(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z382,(zp true [7,41,47] [] 0 0 (by decide)),Z382,Z382⟩,⟨(R u96 Z1238 96),(zp true [21,35,41] [] 0 0 (by decide)),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z613,(zp true [11,28,41] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1516,(zp true [26,28,41] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [22,59] [16] 1 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z995,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1853,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨Z249,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z249,Z249⟩,⟨(R Z1146 u118 118),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zb 11 4 (by decide))⟩,⟨⟨Z405,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z405,Z405⟩,⟨Z1312,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 38 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1589,(zp true [28,41,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [25,62] [16] 1 0 (by decide)) u90 90) u127 127),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [14,21,47] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [3,24,29] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨Z309,(zp true [7,19,59] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1169,(zp true [19,35,41] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,18,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z500,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z500,Z500⟩,⟨Z1378,(zp true [22,41,47] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2435,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 47 1 (by decide))⟩,⟨⟨Z775,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨(R Z1624 u127 127),(zp false [3,30] [40] 0 0 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u120 Z2673 120),(zp false [18,29,39] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z161,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z161,Z161⟩,⟨Z1094,(zp true [14,26,35] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z2018,(zp false [5,6,30] [] 0 0 (by decide)),Z2018,Z2018⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z350,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z350,Z350⟩,⟨Z1198,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1198,Z1198⟩,⟨(R u107 Z2241 107),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 24 4 (by decide))⟩,⟨⟨Z559,(zp true [11,22,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u96 (R u92 Z1457 92) 96),(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1731,(zp false [17,23] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2807,(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),Z2807,Z2807⟩,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [21,59] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z969,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z193,(zp true [7,11,28] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1114,(zp true [19,21,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2082,(zp false [5,20,30] [] 0 0 (by decide)),Z2082,Z2082⟩,(zb 5 1 (by decide))⟩,⟨⟨Z388,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z388,Z388⟩,⟨(R u120 (R u96 Z1245 96) 120),(zp true [21,38,41] [] 0 0 (by decide)),(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,35,41] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1527,(zp true [26,35,59] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1002,(zp true [14,19,22] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1879,(zp false [3,17,29] [] 0 0 (by decide)),Z1879,Z1879⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z272 u38 38),(zp true [7,14,21] [] 0 0 (by decide)),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1151,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1151,Z1151⟩,⟨Z2155,(zp false [5,30,39] [] 0 0 (by decide)),Z2155,Z2155⟩,(zb 13 2 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,14,28] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1316,(zp true [22,26,28] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 41 4 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1594 u32 32),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨Z2628,(zp false [18,20,23] [] 0 0 (by decide)),Z2628,Z2628⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [14,22,26] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1982 102),(zp false [3,29,39] [] 0 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z320,(zp true [7,21,26] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1178,(zp true [19,41,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk43.1.2.2.1.1,(zp false [6,23,30] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z509 u90 90),(zp true [11,21,28] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1384 u28 28),(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(m.conC 10 (by decide))⟩,⟨⟨Z812,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (zp false [5,53] [46] 0 1 (by decide)) u118 118),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90)⟩⟩,⟨⟨⟨Z172,(zp true [38,41] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1098,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1098,Z1098⟩,⟨Z2038,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),Z2038,Z2038⟩,(zb 0 0 (by decide))⟩,⟨⟨Z354,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z354,Z354⟩,⟨Z1207,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1207,Z1207⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1471,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨Z2522,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 59 0 (by decide))⟩,⟨⟨Z904,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z904,Z904⟩,⟨(R Z1756 u38 38),(zp false [18,23] [40] 1 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2812 u56 56),(zp false [23,24,57] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z984,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1840,(zp false [3,6,39] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2942,(zp false [29,33,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1126,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1126,Z1126⟩,⟨(R u102 Z2088 102),(zp false [5,23,29] [] 0 0 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(zb 7 3 (by decide))⟩,⟨⟨Z393,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z393,Z393⟩,⟨Z1255,(zp true [21,41,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 34 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,41,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u126 (R u96 Z1560 96) 126),(zp true [26,41,59] [] 0 0 (by decide)),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zp true [7,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u92 Z1017 92),(zp true [14,19,59] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1884,(zp false [3,18,39] [] 0 0 (by decide)),Z1884,Z1884⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u102 Z286 102),(zp true [7,14,41] [] 0 0 (by decide)),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1155,(zp true [19,26,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2178,(zp false [6,9,30] [] 0 0 (by decide)),Z2178,Z2178⟩,(zb 14 1 (by decide))⟩,⟨⟨Z465,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z465,Z465⟩,⟨Z1326,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1326,Z1326⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 42 3 (by decide))⟩,⟨⟨Z755,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z755,Z755⟩,⟨(R u96 Z1600 96),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u120 Z2660 120),(zp false [18,23,30] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zp true [11,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [28,35] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1065,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1065,Z1065⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(zp false [3,30,39] [] 0 0 (by decide)),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z335,(zp true [7,21,47] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1186,(zp true [21,22,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,21,47] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u96 Z823 96),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z179,(zp true [41,47] [16] 1 0 (by decide)),Z179,Z179⟩,⟨Z1102,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1102,Z1102⟩,⟨Z2047,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,(zb 0 4 (by decide))⟩,⟨⟨Z363,(zp true [7,26,59] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R (R Z1225 u32 32) u56 56),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 26 5 (by decide))⟩,⟨⟨(R u92 Z594 92),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1492,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u90 90) u127 127),Z1492,Z1492⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 59 3 (by decide))⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1772,(zp false [23,29] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨(R u120 Z2820 120),(zp false [23,29,51] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(zp true [19,21] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
