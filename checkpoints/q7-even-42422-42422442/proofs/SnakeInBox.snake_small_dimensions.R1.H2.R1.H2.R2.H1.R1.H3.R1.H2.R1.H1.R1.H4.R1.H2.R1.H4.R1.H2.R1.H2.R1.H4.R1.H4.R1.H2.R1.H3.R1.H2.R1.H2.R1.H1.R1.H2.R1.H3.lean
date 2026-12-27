import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130793) (lf 57349) (lf 57349)) (node (lf 12550627467) (lf 10200776728) (lf 12550627467) (lf 12550627467)) (node (lf 33538661834773) (lf 1071972719321268238) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 882798996190953514) (lf 1745107) (lf 1745107))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 13825064988) (lf 30239724216359) (lf 30239724216359)) (node (lf 94902964506261946789871642) (lf 950373881993625642) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056347) (lf 8560226090190170095654) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723237347941498886) (lf 3375437) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8633913990596238000266) (lf 112161729380396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 175926021685296) (lf 792721504474628104) (lf 175926021685296) (lf 175926021685296)) (lf 16443547813)) (node (node (lf 46731190509587) (lf 11678277678) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122137102) (lf 139654621249594) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 738678309348737038) (lf 59928820162629) (lf 59928820162629)) (lf 140203773485231))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 1335443) (lf 1335443)) (node (lf 105014166282395) (lf 113259898847256) (lf 105014166282395) (lf 105014166282395)) (node (lf 134702322573477) (lf 116009483894820) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 1071954578587369522) (lf 729111) (lf 729111))) (node (node (lf 1138699) (lf 3309863) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 1116991674238009374) (lf 1384489) (lf 1384489)) (node (lf 9224218816401005428890) (lf 950367285460631602) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622460577) (lf 9002857881465015205936) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7600842271574581174406) (lf 3539287) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538393350157) (lf 1116994973846683694) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377247941) (lf 6936768480020026228744) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902)) (node (node (lf 117110136283269) (lf 1835171) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015105872015) (lf 15034073166) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 792721505279934484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909393))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 123156108132496) (lf 927833887449874460) (lf 123156108132496) (lf 123156108132496)) (node (lf 12819292339) (lf 127557510103144) (lf 12819292339) (lf 12819292339)) (node (lf 1777753) (lf 1098992669026058320) (lf 1777753) (lf 1777753))) (node (node (lf 42333143932939) (lf 3375413) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879653543) (lf 17046945822) (lf 11879653543) (lf 11879653543)) (node (lf 103916332548268) (lf 1062965523287736382) (lf 103916332548268) (lf 103916332548268)) (node (lf 1990885) (lf 8707908141265799938108) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390243469) (lf 7822320306140008218676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 6936615359831718608908) (lf 1646665) (lf 1646665)) (lf 1117020815994978472)) (node (node (lf 12282159251) (lf 900799095143366672) (lf 12282159251) (lf 12282159251)) (node (lf 3288702993) (lf 950350789967396872) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 8707655917696434176020) (lf 131405532684431) (lf 131405532684431)) (lf 7852679219))) (node (node (node (lf 13355786375) (lf 3457297) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 918833285130780700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12148088985) (lf 1098994318561935396) (lf 12148088985) (lf 12148088985)) (node (lf 761883) (lf 7674692301558441803812) (lf 761883) (lf 761883))) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (node (lf 140200551866543) (lf 1099009165123027054) (lf 140200551866543) (lf 140200551866543)) (lf 7047258181)) (node (node (lf 97317584773257) (lf 10939924496) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189349415) (lf 109963377180726) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668971721) (lf 6494019602851450667020) (lf 128107668971721) (lf 128107668971721)) (lf 1941613)) (node (node (lf 88520954912905) (lf 100065222246416) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439284424723) (lf 950356287794053132) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573325) (lf 1071946882005975076) (lf 123709085573325) (lf 123709085573325)) (lf 1117027414004498644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 7822176175558769311768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 64324987412501) (lf 950349691261059092) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1098971778305130538) (lf 1744981) (lf 1744981))) (node (node (lf 110510650499207) (lf 3490079) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 2080796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105016045559987) (lf 1098994318964588586) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 7010609518202224869418) (lf 6241820701) (lf 6241820701))) (node (node (lf 96216999387271) (lf 3359055) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538393350187) (lf 15033794604) (lf 33538393350187) (lf 33538393350187)) (node (lf 1614019) (lf 1062937482117349384) (lf 1614019) (lf 1614019)) (lf 7047274535)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221931) (lf 112163608428616) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 855771899660582926) (lf 59928551661581) (lf 59928551661581)) (lf 1144045712696983758))) (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 17046896664) (lf 105014031999119) (lf 105014031999119)) (node (lf 12148056213) (lf 116009886548010) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038938879508502) (lf 1044938478381236284) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9597722763) (lf 3195179) (lf 9597722763) (lf 9597722763)) (node (lf 26940786663433) (lf 100066161770526) (lf 26940786663433) (lf 26940786663433)) (node (lf 4094124077) (lf 1071972721737187378) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976446263456) (lf 7010609522600271380530) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 59927477723173) (lf 116559910174766) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412634141899923931268) (lf 7010609499510527197192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915977)) (node (node (lf 7822230218758660702340) (lf 2031811) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010555477762724118670) (lf 16644735060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806735) (lf 936836693356052500) (lf 61028331806735) (lf 61028331806735)) (lf 7315726417))) (node (node (node (lf 13221601413) (lf 3293449) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 810742494416699420) (lf 319523) (lf 319523)) (node (lf 12819292311) (lf 134154579869812) (lf 12819292311) (lf 12819292311)) (node (lf 15101272277) (lf 6936723459416915230756) (lf 15101272277) (lf 15101272277))) (node (node (lf 42333143965709) (lf 3408183) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637749927) (lf 7527082322370501181480) (lf 15637749927) (lf 15637749927)) (node (lf 4228341807) (lf 1044951125180874820) (lf 4228341807) (lf 4228341807)) (lf 1990887)) (node (node (lf 88520417992841) (lf 3277173) (lf 88520417992841) (lf 88520417992841)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 765699906978791436) (lf 57729796874249) (lf 57729796874249)) (lf 7449960491)) (node (node (lf 6715326495144419672198) (lf 9663905808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 401425) (lf 950362884595482632) (lf 401425) (lf 401425)) (node (lf 8781650092016033906830) (lf 9002857866071852417044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224480056519836713138))) (node (node (node (lf 11208417415) (lf 3293461) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 927841584031383580) (lf 125905692598437) (lf 125905692598437)) (node (lf 100067639099544) (lf 950363986120392742) (lf 100067639099544) (lf 100067639099544)) (node (lf 104576584825608356753915930) (lf 8560226089090658467876) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90068884478223274941366282) (lf 95669054717996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551833759) (lf 6936606350433440595976) (lf 140200551833759) (lf 140200551833759)) (lf 7315693605)) (node (node (lf 6493974569610265067656) (lf 10201096216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 26941189316623) (lf 15033876534) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 6936768482219049484300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307900154029)) (node (node (lf 10805780617) (lf 7527172381168909221904) (lf 10805780617) (lf 10805780617)) (node (lf 92487031301390908245950482) (lf 1098994316951322636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573265) (lf 801732003874881574) (lf 123709085573265) (lf 123709085573265)) (lf 1103514964915290292)))) (node (node (node (node (lf 1335429) (lf 17114816747) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038557708) (lf 95667712540696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 64324987297813) (lf 950357387842568212) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1044931881311469616) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110511187435657) (lf 3227941) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059360903) (lf 6715398556030482104350) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911276715) (lf 950373882396278832) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 6936777509209513541680) (lf 14832804045) (lf 14832804045))) (node (node (lf 113811198713999) (lf 3539279) (lf 113811198713999) (lf 113811198713999)) (node (lf 24741897609229) (lf 1116991675311751214) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412161093) (lf 6936714436824497684488) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375)) (node (node (lf 83418980840614172431630340) (lf 139651064447030) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155279) (lf 17047289928) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323595) (lf 6936768483318561112078) (lf 130306155323595) (lf 130306155323595)) (lf 1144045712428351662))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 900806791724777500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9002857884217955877012) (lf 116010423418930) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777815) (lf 936853186835775550) (lf 1777815) (lf 1777815))) (node (node (lf 10403045515) (lf 3457327) (lf 10403045515) (lf 10403045515)) (node (lf 57727649128485) (lf 102265185058846) (lf 57727649128485) (lf 57727649128485)) (node (lf 4094074909) (lf 950367286131720252) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 9002857882564526833714) (lf 827459) (lf 827459))) (node (node (lf 26939175837705) (lf 3309923) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390292621) (lf 1008906384169156660) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302198343) (lf 7674701293364533772296) (lf 5302198343) (lf 5302198343)) (lf 136904835899561)) (node (node (lf 2080579607) (lf 6420151563962208682000) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959233624260750) (lf 2080992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 6567779561946705330196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315529777))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 954857684640038940) (lf 1368227) (lf 1368227)) (node (lf 105015642841239) (lf 950357388916310052) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 6936741473815424745508) (lf 15101272265) (lf 15101272265))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289445) (lf 1008906383363850280) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228243487) (lf 1044951125986181200) (lf 4228243487) (lf 4228243487)) (lf 1925315)) (node (node (lf 114909770817679) (lf 3449251) (lf 114909770817679) (lf 114909770817679)) (node (lf 130304812884109) (lf 15033860148) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 1044923083876270092) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091)) (node (node (lf 1261056275853262868) (lf 92368640737296) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 797232803100295312) (lf 936823495659749384) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523155985) (lf 792723705108496420) (lf 44535523155985) (lf 44535523155985)) (lf 13724904574675183108148))) (node (node (node (lf 40133315338247) (lf 3473689) (lf 40133315338247) (lf 40133315338247)) (node (lf 125906229502117) (lf 918844280247222300) (lf 125906229502117) (lf 125906229502117)) (node (lf 136351522816152) (lf 1062965521677123622) (lf 136351522816152) (lf 136351522816152)) (node (lf 2056413) (lf 6567833615037838524454) (lf 2056413) (lf 2056413))) (node (node (lf 25839664226315) (lf 3260741) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218878664843) (lf 98967589650476) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019321196298398) (lf 6936615357632695353352) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15906709733)) (node (node (lf 1812111379) (lf 1597468) (lf 1812111379) (lf 1812111379)) (node (lf 34637770743847) (lf 109963645616186) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 7674692288364302270476) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676)) (node (node (lf 1269787) (lf 112159850332176) (lf 1269787) (lf 1269787)) (node (lf 133603213615283) (lf 950350790370050062) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085524113) (lf 936839992696242214) (lf 123709085524113) (lf 123709085524113)) (lf 16712130803)))) (node (node (node (node (lf 1335431) (lf 140204578889919) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 102264782405656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12148170901) (lf 1044951121959649300) (lf 12148170901) (lf 12148170901)) (node (lf 9002984002601856041108) (lf 855781796473192498) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 1008901984646184990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7010609527555859234970) (lf 1071972721602969648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 7674692308155511570480) (lf 1827023) (lf 1827023))) (node (node (lf 6420178585566483398790) (lf 3473749) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59926403964941) (lf 100067235512366) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115943859833552900) (lf 6936723444023752441864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047)) (node (node (lf 117110136283283) (lf 13691805772) (lf 117110136283283) (lf 117110136283283)) (node (lf 96218744414351) (lf 16644669516) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 8781496933888400261134) (lf 130306155323533) (lf 130306155323533)) (lf 7449976881))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954577) (lf 783718697226534940) (lf 123705863954577) (lf 123705863954577)) (node (lf 11437260579116744491030) (lf 122608298491966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023623) (lf 1062957274937262148) (lf 2023623) (lf 2023623))) (node (node (lf 13624500363) (lf 3227955) (lf 13624500363) (lf 13624500363)) (node (lf 10920940892388331929608) (lf 113260301500446) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 103916332548268) (lf 1071972722408276028) (lf 103916332548268) (lf 103916332548268)) (node (lf 942147) (lf 8560172059089269456956) (lf 942147) (lf 942147))) (node (node (lf 10035244958226898321416) (lf 3244397) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 130303739125925) (lf 1116994974249336884) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512007) (lf 8781587002582412951560) (lf 13490512007) (lf 13490512007)) (lf 1117020816129425576)) (node (node (lf 10671562903) (lf 774698303697944592) (lf 10671562903) (lf 10671562903)) (node (lf 3288719377) (lf 950337595827666952) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 6936741465019331723284) (lf 114912858267791) (lf 114912858267791)) (lf 663601))) (node (node (node (lf 2617368583) (lf 3293455) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 918829986595848220) (lf 29140078370853) (lf 29140078370853)) (node (lf 16711606453) (lf 950373881590972452) (lf 16711606453) (lf 16711606453)) (node (lf 14564270233) (lf 8707655926492527198244) (lf 14564270233) (lf 14564270233))) (node (node (lf 112709673787531) (lf 3244349) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879653513) (lf 7822320299542938452008) (lf 11879653513) (lf 11879653513)) (node (lf 105015911309487) (lf 1071984268823871592) (lf 105015911309487) (lf 105015911309487)) (lf 8929278100447367282850)) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 8707709976289488486540) (lf 7822257256844736544822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 6936714439023520940044) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787)) (node (node (lf 88520954929301) (lf 1116988374763552784) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318323159184) (lf 1098994316682887176) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436448841) (lf 882795697656070180) (lf 5436448841) (lf 5436448841)) (lf 136905641205973))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 927853678659469340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064487979) (lf 950357389318963242) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 6936777503711955402790) (lf 2056403) (lf 2056403))) (node (node (lf 25840603750411) (lf 3408201) (lf 25840603750411) (lf 25840603750411)) (node (lf 129205167055019) (lf 7527172396562072010796) (lf 129205167055019) (lf 129205167055019)) (node (lf 4228358193) (lf 7674512142180183867400) (lf 4228358193) (lf 4228358193)) (lf 16443613413)) (node (node (lf 12013723795) (lf 954855490918711336) (lf 12013723795) (lf 12013723795)) (node (lf 61027123585067) (lf 1144027567532654650) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 8707800028486463782924) (lf 13893197963) (lf 13893197963)) (lf 7449960527)) (node (node (lf 10671579283) (lf 16644177936) (lf 10671579283) (lf 10671579283)) (node (lf 8929061900174174208146) (lf 950363984509779982) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229187940496) (lf 792727003643379754) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783987))))) (node (node (node (node (node (lf 90119) (lf 16712114409) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 7526983234382605828120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64325524299827) (lf 1098994317085540366) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 936842191719497770) (lf 1728707) (lf 1728707))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 14227767324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94905178124558541550665770) (lf 1044951123436044330) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956932425629850) (lf 6936768498711723900970) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 87420906365067) (lf 3391821) (lf 87420906365067) (lf 87420906365067)) (node (lf 8633913991695749628042) (lf 1144026467081486380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1597507) (lf 801728703729385480) (lf 1597507) (lf 1597507)) (lf 15369543845)) (node (node (lf 15944596496389) (lf 13087653934) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524510375) (lf 17047175226) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 792721504877281294) (lf 44535388872717) (lf 44535388872717)) (lf 140203773452495))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 1597587) (lf 1597587)) (node (lf 88521357582479) (lf 116558433779736) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685058213) (lf 122606553661476) (lf 12685058213) (lf 12685058213)) (node (lf 974919) (lf 1098976176351641650) (lf 974919) (lf 974919))) (node (node (lf 1006739467) (lf 3424553) (lf 1006739467) (lf 1006739467)) (node (lf 26940786663461) (lf 98966650126366) (lf 26940786663461) (lf 26940786663461)) (node (lf 9224227823600260169882) (lf 950373882530496562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764496) (lf 8707746005082144538672) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 59927477755949) (lf 102266258800686) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111747289221) (lf 7674638242969750470664) (lf 117111747289221) (lf 117111747289221)) (lf 1908841)) (node (node (lf 810731505810817156) (lf 1835203) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 131404458746023) (lf 16644685902) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 801728704534691860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909361))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821472912) (lf 954855485616750620) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12282388647) (lf 129756533358700) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 1071986464424575084) (lf 5973385289) (lf 5973385289))) (node (node (lf 42334217674763) (lf 3424565) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318121824393) (lf 94569274638376) (lf 97318121824393) (lf 97318121824393)) (node (lf 12685050028) (lf 1071972722542493758) (lf 12685050028) (lf 12685050028)) (node (lf 1876163) (lf 8781695117560772362300) (lf 1876163) (lf 1876163))) (node (node (lf 88520417992845) (lf 3482023) (lf 88520417992845) (lf 88520417992845)) (node (lf 130304007577765) (lf 109963242962996) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 7674485122781442850828) (lf 57729796874309) (lf 57729796874309)) (lf 1925227)) (node (node (lf 10671546503) (lf 918813493921284112) (lf 10671546503) (lf 10671546503)) (node (lf 401453) (lf 950352988990685192) (lf 401453) (lf 401453)) (node (lf 8781650092566125297862) (lf 6936777493816350752788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515))) (node (node (node (lf 10134610055) (lf 3178773) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 954862082686615580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16711590057) (lf 950352991003951142) (lf 16711590057) (lf 16711590057)) (node (lf 1007691) (lf 8560136017098110894116) (lf 1007691) (lf 1007691))) (node (node (lf 112711552835717) (lf 3440961) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 15033761832) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866527) (lf 5239505895649074839560) (lf 140200551866527) (lf 140200551866527)) (lf 7047258149)) (node (node (lf 114909770817673) (lf 13087408144) (lf 114909770817673) (lf 114909770817673)) (node (lf 34637904994347) (lf 112162400469046) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 6936741460621285212172) (lf 128107132035209) (lf 128107132035209)) (lf 7315693645)) (node (node (lf 10805780629) (lf 1008908580776525840) (lf 10805780629) (lf 10805780629)) (node (lf 63225878470707) (lf 950362884863918092) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858316945) (lf 1098968479770247204) (lf 114912858316945) (lf 114912858316945)) (lf 1117027414004498612)))) (node (node (node (node (lf 1106053) (lf 8255332411) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 92369177608216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 33538661720085) (lf 950350790772703252) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 801737501433020464) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187370119) (lf 3522847) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 1008898686111252510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105016045559963) (lf 950357389721616432) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241755165) (lf 8707709972986590625834) (lf 6241755165) (lf 6241755165))) (node (node (lf 113809185431687) (lf 3440975) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055131661) (lf 16644407340) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630403) (lf 1098966279136378888) (lf 1630403) (lf 1630403)) (lf 7449927719)) (node (node (lf 46731190509573) (lf 13087703092) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015240155303) (lf 116561655005256) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 1062937482520002574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144045712696983726))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 8191075032088930599054) (lf 756691601501437980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16443154597) (lf 122606956314666) (lf 16443154597) (lf 16443154597)) (node (lf 1777875) (lf 1062952876890751036) (lf 1777875) (lf 1777875))) (node (node (lf 10403029131) (lf 3244331) (lf 10403029131) (lf 10403029131)) (node (lf 57727649128487) (lf 1144014371513876510) (lf 57727649128487) (lf 57727649128487)) (node (lf 4094124061) (lf 1098994319501459506) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 8560136024794692288562) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3162467) (lf 26939175854089) (lf 26939175854089)) (node (lf 59926403915789) (lf 15033810990) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 7231970428395444469768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835915945)) (node (node (lf 954862087049461892) (lf 2080931) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8781505959783715651750) (lf 17047388244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 1062937482922655764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315726385))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 819749693805658140) (lf 352291) (lf 352291)) (node (lf 12282290327) (lf 134155385176180) (lf 12282290327) (lf 12282290327)) (node (lf 14564368585) (lf 7674593222366639472676) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217805837) (lf 3424567) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 7822230227550390878248) (lf 128104447402121) (lf 128104447402121)) (node (lf 4228341791) (lf 1062965523690389572) (lf 4228341791) (lf 4228341791)) (lf 1892547)) (node (node (lf 97316511015049) (lf 3309941) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915460010125) (lf 113261777895476) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485877828) (lf 792721504743063564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7181262891)) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 950363984107126792) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 8707908119275567382548) (lf 1712209) (lf 1712209)) (lf 2007157))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 12214255644) (lf 99517145063557) (lf 99517145063557)) (node (lf 136351657132200) (lf 950367284655325222) (lf 136351657132200) (lf 136351657132200)) (node (lf 1827037) (lf 8707800041680603316260) (lf 1827037) (lf 1827037))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90068884532266470469812234) (lf 7379508371979579588652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551768223) (lf 7674476113383164837896) (lf 140200551768223) (lf 140200551768223)) (lf 7852564549)) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61026184060967) (lf 16644489270) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 7674638245168773726220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307497500845)) (node (node (lf 14563942553) (lf 7600959357463881646096) (lf 14563942553) (lf 14563942553)) (node (lf 92487031319405306755432466) (lf 950340894765252622) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 846768000148668454) (lf 123709085556937) (lf 123709085556937)) (lf 1117027413064843444)))) (node (node (node (node (lf 1597573) (lf 17114816699) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 11363716799950764785684) (lf 950362885400789012) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406084) (lf 1062946279820984368) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110512261177481) (lf 3260709) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875364007) (lf 6862972508620426952734) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911276699) (lf 1044951123838697520) (lf 105015911276699) (lf 105015911276699)) (node (lf 778319) (lf 8707664940288851722288) (lf 778319) (lf 778319))) (node (node (lf 96217938911371) (lf 3375445) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403964965) (lf 98967723868206) (lf 59926403964965) (lf 59926403964965)) (node (lf 55530505183301) (lf 7674584199774221926408) (lf 55530505183301) (lf 55530505183301)) (lf 15638257863)) (node (node (lf 83418980840616371454885892) (lf 12483584058) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458762415) (lf 113263388508236) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 7674638246268285353998) (lf 114912724082829) (lf 114912724082829)) (lf 7449976937))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 918821190502694940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1499191) (lf 122607493185586) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 1062953976402378814) (lf 1728711) (lf 1728711))) (node (node (lf 11476787339) (lf 3522863) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 1144016570537164830) (lf 57727112224777) (lf 57727112224777)) (node (lf 4094009373) (lf 950373883201585212) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 8707718984583891894322) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3342691) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304007577771) (lf 100067638165556) (lf 130304007577771) (lf 130304007577771)) (node (lf 6912860231) (lf 7674728314962298044424) (lf 6912860231) (lf 6912860231)) (lf 128108474212521)) (node (node (lf 3691192343) (lf 7822104113566684741648) (lf 3691192343) (lf 3691192343)) (node (lf 1450033) (lf 2081016) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 6936714443421567451156) (lf 131405666967755) (lf 131405666967755)) (lf 860241))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 11543085084) (lf 1400995) (lf 1400995)) (node (lf 9076653868811560468630) (lf 950362886474530852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 8707628904894762926116) (lf 16711950553) (lf 16711950553))) (node (node (lf 81000834017453136196747268) (lf 3440955) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11342749833) (lf 100066832859176) (lf 11342749833) (lf 11342749833)) (node (lf 34638576148511) (lf 1062965524495695952) (lf 34638576148511) (lf 34638576148511)) (lf 1925283)) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 6936768500368374268044) (lf 16644472884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 1062937482385784844) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059)) (node (node (lf 10330573011789929414664) (lf 1144006673992843280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97318457409704) (lf 1044951121154342920) (lf 97318457409704) (lf 97318457409704)) (node (lf 5436465225) (lf 801730904363253796) (lf 5436465225) (lf 5436465225)) (lf 1675403389523623988))) (node (node (node (lf 22541666164741) (lf 3490073) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229436549) (lf 927851479636181020) (lf 125906229436549) (lf 125906229436549)) (node (lf 1531963) (lf 1071972720931880998) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 6936768496512700645414) (lf 1810587) (lf 1810587))) (node (node (lf 25840603766799) (lf 3293509) (lf 25840603766799) (lf 25840603766799)) (node (lf 129204361732267) (lf 100067101294636) (lf 129204361732267) (lf 129204361732267)) (node (lf 1144019321196232862) (lf 7674485120582419595272) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16443580645)) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 25841409253391) (lf 112162668904506) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 8560136003903971360780) (lf 13893214411) (lf 13893214411)) (lf 130307833036972)) (node (node (lf 2080612379) (lf 113259361976336) (lf 2080612379) (lf 2080612379)) (node (lf 6863008549520194945170) (lf 950352989393338382) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 941365585509941392) (lf 1062940782262845478) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114800375)))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 7822320290746845429784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16443154611) (lf 1062965520469164052) (lf 16443154611) (lf 16443154611)) (node (lf 9003002017000365523092) (lf 882803394237464626) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 95668115193886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9224227824150620029098) (lf 1098994319367241776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 8560136023695180660784) (lf 2089183) (lf 2089183))) (node (node (lf 7600770206283894702214) (lf 3539285) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538393350181) (lf 7527109347266800336942) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747322053) (lf 7674593206973476683784) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015)) (node (node (lf 99516071190661) (lf 13826023502) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403384971431) (lf 139654621397068) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 738678309751390228) (lf 130305886822541) (lf 130305886822541)) (lf 909417))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 810740295393411100) (lf 123705863905425) (lf 123705863905425)) (node (lf 11437512784544503578662) (lf 116011631378500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630359) (lf 1098986071956291652) (lf 1630359) (lf 1630359))) (node (node (lf 7453250302387237781643) (lf 3277107) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318121824421) (lf 116558836432926) (lf 97318121824421) (lf 97318121824421)) (node (lf 103916332548268) (lf 1098994320172548156) (lf 103916332548268) (lf 103916332548268)) (node (lf 106994141370981130044981282) (lf 8560226102284798001212) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 3309933) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130304812884139) (lf 102266661453876) (lf 130304812884139) (lf 130304812884139)) (node (lf 15503843527) (lf 9002947931467330224136) (lf 15503843527) (lf 15503843527)) (lf 1049465172316979368)) (node (node (lf 10268893319) (lf 783705503086903312) (lf 10268893319) (lf 10268893319)) (node (lf 401455) (lf 950340894362599432) (lf 401455) (lf 401455)) (node (lf 131405666967695) (lf 6936768486617095995412) (lf 131405666967695) (lf 131405666967695)) (lf 13577299093589848621104))) (node (node (node (lf 9597689991) (lf 3375377) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 927837185984806940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12282306713) (lf 1044951123033391140) (lf 12282306713) (lf 12282306713)) (node (lf 16711884953) (lf 6936777502612443775012) (lf 16711884953) (lf 16711884953))) (node (node (lf 112711552835723) (lf 3277117) (lf 112711552835723) (lf 112711552835723)) (node (lf 15637815465) (lf 109962437656616) (lf 15637815465) (lf 15637815465)) (node (lf 105015911309471) (lf 1099005866588143720) (lf 105015911309471) (lf 105015911309471)) (lf 1876069)) (node (node (lf 97317584773261) (lf 1597475) (lf 97317584773261) (lf 97317584773261)) (node (lf 8707709974640019669132) (lf 1116994974383554614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 7674584201973245181964) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155)) (node (node (lf 84122774184073) (lf 95667175669776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 950340894631034892) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 936838893184614436) (lf 5436448785) (lf 5436448785)) (lf 136905641205941))) (node (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 13690830876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576115755) (lf 950362886877184042) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 7010609516003201613862) (lf 1728667) (lf 1728667))) (node (node (lf 43432789794823) (lf 3424585) (lf 43432789794823) (lf 43432789794823)) (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 516157) (lf 738678308946083848) (lf 516157) (lf 516157)) (lf 15906676933)) (node (node (lf 7748434236364146507923) (lf 123156577935400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 116560715481146) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634004080183119200394) (lf 8707908114877520871436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449927759)) (node (node (lf 10671579275) (lf 17046831120) (lf 10671579275) (lf 10671579275)) (node (lf 8929061901273685835922) (lf 950367283044712462) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 801734202898137130) (lf 1728595) (lf 1728595)) (lf 17114783975))))) (node (node (node (node (node (lf 155655) (lf 16712016089) (lf 155655) (lf 155655)) (node (lf 33537050976269) (lf 1116979579207270424) (lf 33537050976269) (lf 33537050976269)) (node (lf 29140480991253) (lf 116009215361044) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 1044928582776586282) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120685952419553314) (lf 1835036) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94905178124558541550665754) (lf 1062965521945559082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 8707655929791062081578) (lf 1810525) (lf 1810525))) (node (node (lf 96216999387275) (lf 3457357) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417261) (lf 113261241024556) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 846764700003172360) (lf 565315) (lf 565315)) (lf 1892455)) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015240155307) (lf 7600977402648716738632) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162573) (lf 801728704132038670) (lf 59928820162573) (lf 59928820162573)) (lf 140203773452463))) (node (node (node (lf 7158066364012550996100) (lf 1148553160883421374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282391) (lf 15033630744) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058197) (lf 116009618112550) (lf 12685058197) (lf 12685058197)) (node (lf 581655) (lf 855787294031331388) (lf 581655) (lf 581655))) (node (node (lf 2885787659) (lf 3457321) (lf 2885787659) (lf 2885787659)) (node (lf 22542605918217) (lf 6863008537417445982238) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548349) (lf 1044951123972915250) (lf 1548349) (lf 1548349)) (node (lf 8302034753247350751392) (lf 8781532981377116962864) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9346855575561) (lf 3539291) (lf 9346855575561) (lf 9346855575561)) (node (lf 59926672416781) (lf 109962840309806) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 8560081958509419560968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047028777)) (node (node (lf 954846693886673028) (lf 17047486659) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131403384938639) (lf 17047339086) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 846764700808478740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505))) (node (node (node (lf 10000375941) (lf 3178761) (lf 10000375941) (lf 10000375941)) (node (lf 123156108083344) (lf 11274616860) (lf 123156108083344) (lf 123156108083344)) (node (lf 12282388631) (lf 129757338665068) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 1099008062188847212) (lf 5973385241) (lf 5973385241))) (node (node (lf 15944059559941) (lf 3506485) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289447) (lf 1008901985317273640) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564735) (lf 1098994320306765886) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 8781713131959281877052) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015053) (lf 3178869) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915728511117) (lf 7822338320538517733428) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 738678309214519308) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 12282224791) (lf 927820693310242832) (lf 12282224791) (lf 12282224791)) (node (lf 3288670225) (lf 950356287525617672) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 9002812830075578630164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880243))) (node (node (node (lf 11208351879) (lf 3227925) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 136351521865756) (lf 99517413531813) (lf 99517413531813)) (node (lf 16711590041) (lf 950357389050527782) (lf 16711590041) (lf 16711590041)) (node (lf 614427) (lf 8707709969688055742500) (lf 614427) (lf 614427))) (node (node (lf 774698310208405636) (lf 3473729) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90067113590792198824411146) (lf 16644374568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015642808479) (lf 720652915320127496) (lf 105015642808479) (lf 105015642808479)) (lf 7852630117)) (node (node (lf 114910844559497) (lf 10200834072) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189349391) (lf 113261912113206) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769540) (lf 7010528436916257636364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315497005)) (node (node (lf 10268876937) (lf 102264245534736) (lf 10268876937) (lf 10268876937)) (node (lf 92484965266054652776169490) (lf 950367282910494732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 765703206855852070) (lf 123709085573321) (lf 123709085573321)) (lf 1117027414004367540)))) (node (node (node (node (lf 1138821) (lf 8255266875) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 6641602569237720039448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 64325524299813) (lf 950352989795991572) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 846773497706807344) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 84122371432581) (lf 3178789) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399648939) (lf 950362887279837232) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 8707718980185845383210) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938927759) (lf 3457359) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926672416811) (lf 17047060524) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (lf 6912794663)) (node (node (lf 46732801187861) (lf 12215148598) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 15034024008) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 1098966279539032078) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1076488969238724782))) (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 774706000279355420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16443154581) (lf 116010289201200) (lf 16443154581) (lf 16443154581)) (node (lf 1777863) (lf 1071960076145508412) (lf 1777863) (lf 1777863))) (node (node (lf 11476770955) (lf 3260715) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241161) (lf 1008908581716049950) (lf 57727112241161) (lf 57727112241161)) (node (lf 33539064504349) (lf 855787288863948860) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 8707709977384637136946) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3195235) (lf 44531361898505) (lf 44531361898505)) (node (lf 59927477723149) (lf 16644423726) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670172895966150788) (lf 7674692286165279014920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608430249)) (node (node (lf 954862087250813060) (lf 2080963) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8781442908838841073806) (lf 2031840) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100948774286038799349235726) (lf 1071944682177413140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 893009))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 837764092583575580) (lf 417827) (lf 417827)) (node (lf 16577388711) (lf 950350791846445092) (lf 16577388711) (lf 16577388711)) (node (lf 16711885013) (lf 8560036937906308562980) (lf 16711885013) (lf 16711885013))) (node (node (lf 80999653353768227677749252) (lf 3506487) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653541) (lf 1008905283852206120) (lf 11879653541) (lf 11879653541)) (node (lf 4228309039) (lf 1071972722945146948) (lf 4228309039) (lf 4228309039)) (lf 1892515)) (node (node (lf 114908697059465) (lf 3342709) (lf 114908697059465) (lf 114908697059465)) (node (lf 130304812884133) (lf 1008922876843819060) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 846764700271607820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235)) (node (node (lf 1261021641035644936) (lf 7822176171160722800656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97318524526737) (lf 950367282642059272) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523156041) (lf 747687708834709540) (lf 44535523156041) (lf 44535523156041)) (lf 1675403390463279156))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905424130181) (lf 136351924568092) (lf 125905424130181) (lf 125905424130181)) (node (lf 136351657132184) (lf 950373881725190182) (lf 136351657132184) (lf 136351657132184)) (node (lf 1810643) (lf 8707908128071660404772) (lf 1810643) (lf 1810643))) (node (node (lf 918828891648401540) (lf 3195205) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 7527082324569524437036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 860289795624386718) (lf 720654014831771656) (lf 860289795624386718) (lf 860289795624386718)) (lf 7852564517)) (node (node (lf 7674638247921714299016) (lf 1335324) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61027123601455) (lf 17047142454) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769480) (lf 8707655913298387664908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307833233612)) (node (node (lf 14563877001) (lf 7822320286348798918672) (lf 14563877001) (lf 14563877001)) (node (lf 102816619602099) (lf 116009215311886) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724066449) (lf 855775199403425830) (lf 114912724066449) (lf 114912724066449)) (lf 2023543)))) (node (node (node (node (lf 1138823) (lf 16846315707) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 7822239225953552613400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058227) (lf 950363984912433172) (lf 12685058227) (lf 12685058227)) (node (lf 8117540287063797563540) (lf 1098975076840013872) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427527) (lf 7527055295275178770462) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015911211163) (lf 1044957720908464176) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 7010609521500759752752) (lf 778271) (lf 778271))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538124898317) (lf 6863008546213539004462) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681079912863791333380) (lf 8560027915313891016712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831)) (node (node (lf 83418980840616371656237060) (lf 13087752250) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221903) (lf 116561923440716) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 6936777490517815869454) (lf 130306155323589) (lf 130306155323589)) (lf 909421))) (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 88521357598865) (lf 954849988058529820) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638307680295) (lf 116011094507580) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 1071961175657136190) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 3162419) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 11658617006051033448476) (lf 1044951124644003900) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 942187) (lf 8560145037491505184828) (lf 942187) (lf 942187))) (node (node (lf 44533509398541) (lf 3342697) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915460059301) (lf 7527109350565335220276) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893181639) (lf 8560226073697495678984) (lf 13893181639) (lf 13893181639)) (lf 136904835670185)) (node (node (lf 3691241495) (lf 83572547584016) (lf 3691241495) (lf 3691241495)) (node (lf 3288719405) (lf 116009483362340) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9002749779680795328532) (lf 114912858300559) (lf 114912858300559)) (lf 860209))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 139649519812636) (lf 1466531) (lf 1466531)) (node (lf 12282405033) (lf 950363985986175012) (lf 12282405033) (lf 12282405033)) (node (lf 15101272217) (lf 6936768495413189017636) (lf 15101272217) (lf 15101272217))) (node (node (lf 81000834017453136398098436) (lf 3506491) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15637749925) (lf 102265856147496) (lf 15637749925) (lf 15637749925)) (node (lf 34638576082975) (lf 1098994321514725456) (lf 34638576082975) (lf 34638576082975)) (lf 1990851)) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 8707709976289488486564) (lf 17047126068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 6272631652368769122316) (lf 114912455614601) (lf 114912455614601)) (lf 16846282987)) (node (node (lf 1261056275853262856) (lf 94567664025616) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97318457409680) (lf 1062965519663857672) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523123217) (lf 846766900637040676) (lf 44535523123217) (lf 44535523123217)) (lf 136905641320661))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 954873077803057180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638710399027) (lf 1098994318696153126) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 7010555472807673069606) (lf 2056415) (lf 2056415))) (node (node (lf 43432789811215) (lf 3342661) (lf 43432789811215) (lf 43432789811215)) (node (lf 102815948431499) (lf 102266124582956) (lf 102815948431499) (lf 102815948431499)) (node (lf 1144019320927797406) (lf 720657313366704136) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15638241477)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 61026049810471) (lf 1008919578711539770) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 8707709956493916209164) (lf 15772262603) (lf 15772262603)) (lf 130307430383788)) (node (node (lf 3959660571) (lf 116557896908816) (lf 3959660571) (lf 3959660571)) (node (lf 8929061901273753084066) (lf 950357387439915022) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322190992) (lf 1071947981517602854) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130791)))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103915996995749) (lf 1071972719723921428) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 936846589766008882) (lf 729159) (lf 729159))) (node (node (lf 7379454317793767399558) (lf 3227943) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 6862999530218191224862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9224227824150620029082) (lf 950362887414054962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 8707709976285125509168) (lf 1826975) (lf 1826975))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941055082509) (lf 7822257252446690033710) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 8560036922513145774088) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927)) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 131404458746027) (lf 17047322700) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898132676) (lf 747685509006147604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449944145))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 88521290481808) (lf 900812289282998300) (lf 88521290481808) (lf 88521290481808)) (node (lf 11437512784544503578646) (lf 116012436684880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023575) (lf 1062963872007028816) (lf 2023575) (lf 2023575))) (node (node (lf 1155085) (lf 3309875) (lf 1155085) (lf 1155085)) (node (lf 11342766245) (lf 15033679902) (lf 11342766245) (lf 11342766245)) (node (lf 12685099188) (lf 950367286265937982) (lf 12685099188) (lf 12685099188)) (node (lf 1892581) (lf 8707800054874742849596) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750792) (lf 3342701) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130303739125901) (lf 1144016572013559860) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893165191) (lf 720654015100207116) (lf 13893165191) (lf 13893165191)) (lf 9150634525732254580904)) (node (node (lf 12282175639) (lf 819734300642738192) (lf 12282175639) (lf 12282175639)) (node (lf 3288719377) (lf 116009215262728) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 7010555462912068419604) (lf 131405532717255) (lf 131405532717255)) (lf 1990771))) (node (node (node (lf 10134560903) (lf 3408145) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 954858784151683100) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16711606441) (lf 1062965521542905892) (lf 16711606441) (lf 16711606441)) (node (lf 761931) (lf 9002812838871671652388) (lf 761931) (lf 761931))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637749897) (lf 7822338313941447966760) (lf 15637749897) (lf 15637749897)) (node (lf 140200551866551) (lf 1071986467847127148) (lf 140200551866551) (lf 140200551866551)) (lf 7315726437)) (node (node (lf 114909770817677) (lf 89619861569552) (lf 114909770817677) (lf 114909770817677)) (node (lf 8707709976289488437388) (lf 102266795671606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 8560027917512914272268) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187)) (node (node (lf 10805780631) (lf 1116991673298485264) (lf 10805780631) (lf 10805780631)) (node (lf 32439284441139) (lf 116009215295500) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 1044925284241702948) (lf 5436416017) (lf 5436416017)) (lf 136905641074869))) (node (node (node (lf 79790579942186610048679940) (lf 3473693) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 954876376337989660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 32439015923739) (lf 950363986388828202) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056395) (lf 8560136018197622521894) (lf 2056395) (lf 2056395))) (node (node (lf 43433863667727) (lf 3457353) (lf 43433863667727) (lf 43433863667727)) (node (lf 8633913991695816810658) (lf 109962706092076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 516145) (lf 747685508200841224) (lf 516145) (lf 516145)) (lf 15906676901)) (node (node (lf 1220629) (lf 123158389915688) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 15033909306) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 720657313769357326) (lf 1679437) (lf 1679437)) (lf 7449731119)) (node (node (lf 12550660251) (lf 756688302966538264) (lf 12550660251) (lf 12550660251)) (node (lf 1482805) (lf 1044951121556996110) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 846770199171924010) (lf 696403) (lf 696403)) (lf 17114783927))))) (node (node (node (node (node (lf 155659) (lf 1121531563521933528) (lf 155659) (lf 155659)) (node (lf 51129237020685) (lf 86871619387416) (lf 51129237020685) (lf 51129237020685)) (node (lf 64324987412517) (lf 122606285127700) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 1062942981286101034) (lf 1728659) (lf 1728659))) (node (node (lf 84122371432583) (lf 3473695) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 2031644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 94905178124558541550600218) (lf 1071972721200316458) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 8707664936990316838954) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365063) (lf 3490125) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 614467) (lf 1044923083607834632) (lf 614467) (lf 614467)) (lf 7449944167)) (node (node (lf 46731190542357) (lf 12080930868) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524510351) (lf 7822338331533634011208) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 846764700405825550) (lf 51132458639373) (lf 51132458639373)) (lf 140203773255855))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1089541) (lf 1089541)) (node (lf 105014166282383) (lf 16644243480) (lf 105014166282383) (lf 105014166282383)) (node (lf 16443220149) (lf 122606687879206) (lf 16443220149) (lf 16443220149)) (node (lf 974871) (lf 882808891795603516) (lf 974871) (lf 974871))) (node (node (lf 2885804043) (lf 3162411) (lf 2885804043) (lf 2885804043)) (node (lf 57727112241189) (lf 1116992773749653534) (lf 57727112241189) (lf 57727112241189)) (node (lf 4094124085) (lf 1062965522482430002) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976714764448) (lf 9003074054247129382960) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 26939175854093) (lf 3318163) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538124849165) (lf 113261375242286) (lf 33538124849165) (lf 33538124849165)) (node (lf 7822338331541218279556) (lf 7674647250169005228040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282128667113555558440)) (node (node (lf 954862087250813074) (lf 2031779) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 131404458745999) (lf 15034122324) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 855771900063236116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 893033))) (node (node (node (lf 11074117765) (lf 3260681) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 783720896249823260) (lf 303139) (lf 303139)) (node (lf 12819292327) (lf 130856044986478) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 6494001601647080685604) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740957921293) (lf 3359031) (lf 24740957921293) (lf 24740957921293)) (node (lf 11342766217) (lf 95668786282536) (lf 11342766217) (lf 11342766217)) (node (lf 4228341815) (lf 950373883738456132) (lf 4228341815) (lf 4228341815)) (lf 1925351)) (node (node (lf 114908697059469) (lf 3228021) (lf 114908697059469) (lf 114908697059469)) (node (lf 130304812916909) (lf 1117004869854134324) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 747685508469276684) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763)) (node (node (lf 12282159239) (lf 136349105750032) (lf 12282159239) (lf 12282159239)) (node (lf 401449) (lf 950357387037261832) (lf 401449) (lf 401449)) (node (lf 8781650092566125297806) (lf 7010609506107596963860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552453) (lf 12080021532) (lf 95119098552453) (lf 95119098552453)) (node (lf 16711491737) (lf 950362886608748582) (lf 16711491737) (lf 16711491737)) (node (lf 1007643) (lf 9002857874867945439268) (lf 1007643) (lf 1007643))) (node (node (lf 918813498284261508) (lf 3506497) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90068884532267570048622626) (lf 17047027752) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551833775) (lf 6493884492663606050824) (lf 140200551833775) (lf 140200551833775)) (lf 7315693637)) (node (node (lf 114910844690577) (lf 10939990040) (lf 114910844690577) (lf 114910844690577)) (node (lf 61026184060971) (lf 116560447045686) (lf 61026184060971) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 8707628891700623392780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429720636300764741676)) (node (node (lf 14563877013) (lf 1144016569597640720) (lf 14563877013) (lf 14563877013)) (node (lf 92487031319406406334308386) (lf 1044951121422778380) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 792724804620124198) (lf 114912858284177) (lf 114912858284177)) (lf 9150688575524852891828)))) (node (node (node (node (lf 1204357) (lf 17114816755) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 94568200896536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 64325524299797) (lf 950356288330924052) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762089264516544363790356) (lf 882802294725836848) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 92919001391241) (lf 3195173) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 94568603549726) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399583387) (lf 950367285326413872) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 8707800044979138199594) (lf 15101305037) (lf 15101305037))) (node (node (lf 113810124972175) (lf 3490127) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124898341) (lf 6862999539014284247086) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (lf 16040927463)) (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 16644636744) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 6936723447322287325198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144045712696787118))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104910) (lf 819741997224149020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 134702322458773) (lf 122607358967856) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 1098981673909780540) (lf 2023641) (lf 2023641))) (node (node (lf 13624254603) (lf 3309867) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 1116994972772941854) (lf 26940786647049) (lf 26940786647049)) (node (lf 33539064438813) (lf 950363987596787772) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 8781496953679609561138) (lf 942181) (lf 942181))) (node (node (lf 44533509398543) (lf 3228003) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390292645) (lf 17047076910) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 8560136001704948105224) (lf 1630279) (lf 1630279)) (lf 136904835899593)) (node (node (lf 1237015) (lf 6198790635077291409424) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651726) (lf 17047683296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 1098966279941685268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 892977))) (node (node (node (lf 13221798021) (lf 3260685) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 918828887084204060) (lf 1351843) (lf 1351843)) (node (lf 105015642841255) (lf 950352990869733412) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 6494019616045590200356) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309023) (lf 1098994320709419076) (lf 4228309023) (lf 4228309023)) (lf 1990891)) (node (node (lf 97317584773263) (lf 3252619) (lf 97317584773263) (lf 97317584773263)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877768) (lf 882793497290637324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603)) (node (node (lf 10330573011789929414664) (lf 1008898685171728400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97318390276241) (lf 936823494854443016) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465229) (lf 765702107344224292) (lf 5436465229) (lf 5436465229)) (lf 13724904574675183108148))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 12482723868) (lf 99517413499013) (lf 99517413499013)) (node (lf 136351657033880) (lf 1044951123167608870) (lf 136351657033880) (lf 136351657033880)) (node (lf 1810635) (lf 6494019617145101828134) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 102816082665643) (lf 7822230229749414133804) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298414) (lf 6493893499862860808200) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 6778560549)) (node (node (lf 1543675923) (lf 548892) (lf 1543675923) (lf 1543675923)) (node (lf 61026184060943) (lf 7822320309438543102010) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 7010609501709550452748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307833233580)) (node (node (lf 7969714099905612644488) (lf 7600977371862391160848) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816485367955) (lf 950349690858405902) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556881) (lf 882796797167697958) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647)))) (node (node (node (node (lf 1204359) (lf 16846250171) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 100065759117336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12148170917) (lf 950367283447365652) (lf 12148170917) (lf 12148170917)) (node (lf 9003002018649834406036) (lf 846774597218435122) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379382255801213173892) (lf 3326245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 7600842271570151194654) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001528610987) (lf 1062965522348212272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 7231970450385677025328) (lf 1843423) (lf 1843423))) (node (node (lf 113811198828687) (lf 3424597) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723179) (lf 1116992774823395374) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681115941660810297348) (lf 6494001586253917896712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015105904807) (lf 15034056780) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 7010609502809062080526) (lf 114912724033677) (lf 114912724033677)) (lf 7449976913))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 10603446300) (lf 123705863954585) (lf 123705863954585)) (node (lf 30239992635415) (lf 116011228725310) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728663) (lf 1098982773421408318) (lf 1728663) (lf 1728663))) (node (node (lf 11476885643) (lf 3195187) (lf 11476885643) (lf 11476885643)) (node (lf 10920940892388331929636) (lf 112160789856286) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 103916399665325) (lf 1062965523153518652) (lf 103916399665325) (lf 103916399665325)) (node (lf 876611) (lf 8707718990081450033212) (lf 876611) (lf 876611))) (node (node (lf 44533509398537) (lf 3178861) (lf 44533509398537) (lf 44533509398537)) (node (lf 95119232770189) (lf 1008908583192444980) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503794375) (lf 8707800026287440527368) (lf 15503794375) (lf 15503794375)) (lf 1117020816129425608)) (node (node (lf 10268893331) (lf 756683904920027152) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 950336496316022792) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 6936723450620822208532) (lf 131405666967751) (lf 131405666967751)) (lf 7047094321))) (node (node (node (lf 2617319431) (lf 3211535) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 900815587817930780) (lf 1351717) (lf 1351717)) (node (lf 12282405017) (lf 950367284521107492) (lf 12282405017) (lf 12282405017)) (node (lf 16711885001) (lf 8560081973902582349860) (lf 16711885001) (lf 16711885001))) (node (node (lf 95117487743115) (lf 3178813) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447385737) (lf 1144016571208253480) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638307647519) (lf 1062977069569114216) (lf 34638307647519) (lf 34638307647519)) (lf 1597603)) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 8707655931444491223180) (lf 7527109351664846848054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 6493992581253686394892) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819)) (node (node (lf 1261056275853246472) (lf 1008901983706660880) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97318457376912) (lf 1071972718918615048) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436465169) (lf 855774099891798052) (lf 5436465169) (lf 5436465169)) (lf 136905641320629))) (node (node (node (lf 40133852274697) (lf 3375389) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 13422362652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638710399019) (lf 950356289807319082) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 8560081975002093977638) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 3375433) (lf 43433863553039) (lf 43433863553039)) (node (lf 129205167038635) (lf 1144016571476688940) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371806279240076607646) (lf 6936642379230459625480) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15638241445)) (node (node (lf 12013707411) (lf 783718698635870248) (lf 12013707411) (lf 12013707411)) (node (lf 34637770743823) (lf 113262180548666) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 8707718963693170966540) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 3959676955) (lf 15033565200) (lf 3959676955) (lf 3959676955)) (node (lf 8929043885775664726162) (lf 950362884998135822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229322158224) (lf 1098969579281874982) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130743)))) (node (node (node (node (lf 1597579) (lf 1148555360443678942) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 112160387203096) (lf 88521357615247) (lf 88521357615247)) (node (lf 99517816152213) (lf 1098994317488193556) (lf 99517816152213) (lf 99517816152213)) (node (lf 974937) (lf 1062947379332612146) (lf 974937) (lf 974937))) (node (node (lf 7379454317793767399556) (lf 3260711) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 1008905283181117470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224227824150619963546) (lf 950363986925699122) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 8781496952580097933360) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7600842271574581174410) (lf 3424599) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 59926672416805) (lf 1008908582789791790) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 7674611221371986198536) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959)) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384971407) (lf 116562057658446) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 765699907515662356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449944113))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 123156108132504) (lf 918826688060915740) (lf 123156108132504) (lf 123156108132504)) (node (lf 11437512784544503480342) (lf 122609506451536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002143725928598) (lf 1071971071261786192) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 24740957888523) (lf 3326259) (lf 24740957888523) (lf 24740957888523)) (node (lf 92919941079177) (lf 16644292638) (lf 92919941079177) (lf 92919941079177)) (node (lf 12685099180) (lf 1044951124778221630) (lf 12685099180) (lf 12685099180)) (node (lf 1925349) (lf 8781587031169715273788) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915728511141) (lf 7527172400960118521908) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 6493893502061884063756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117020816129196200)) (node (node (lf 10671546515) (lf 837748699420655632) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 950349690455752712) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 8560081965106489327636) (lf 131405532717199) (lf 131405532717199)) (lf 8255348851))) (node (node (node (lf 11208302727) (lf 3440913) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 11677319196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16711606425) (lf 1071972720797663268) (lf 16711606425) (lf 16711606425)) (node (lf 1007709) (lf 7010609514903689986084) (lf 1007709) (lf 1007709))) (node (node (lf 112709673787525) (lf 3375425) (lf 112709673787525) (lf 112709673787525)) (node (lf 8560081976655523119240) (lf 113260972589096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015911243935) (lf 1099008065611399276) (lf 105015911243935) (lf 105015911243935)) (lf 7852597349)) (node (node (lf 114910844559501) (lf 79169333723152) (lf 114910844559501) (lf 114910844559501)) (node (lf 1433647) (lf 1144016572147777590) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 8707601870102859120652) (lf 128106595131529) (lf 128106595131529)) (lf 9224444023324234301610)) (node (node (lf 10268893321) (lf 98965710602256) (lf 10268893321) (lf 10268893321)) (node (lf 63225878454323) (lf 950352989259120652) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858317001) (lf 1062939682751217700) (lf 114912858317001) (lf 114912858317001)) (lf 134705544077493))) (node (node (node (lf 79791760605864921497911300) (lf 3490077) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 136353266909212) (lf 1368103) (lf 1368103)) (node (lf 67623924949035) (lf 950367284923760682) (lf 67623924949035) (lf 67623924949035)) (node (lf 1663131) (lf 8781496947082539794470) (lf 1663131) (lf 1663131))) (node (node (lf 81604190059559036492267526) (lf 3539273) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8633859947400709554314) (lf 7822338316140471222316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 499761) (lf 765699906710355976) (lf 499761) (lf 499761)) (lf 16443547845)) (node (node (lf 15944596496403) (lf 918828892922937388) (lf 15944596496403) (lf 15944596496403)) (node (lf 91277957943850287122169894) (lf 16644522042) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 6493920524759159963662) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485263)) (node (node (lf 12550627475) (lf 900803493189877784) (lf 12550627475) (lf 12550627475)) (node (lf 33538661834789) (lf 1062965520066510862) (lf 33538661834789) (lf 33538661834789)) (node (lf 942163) (lf 855777398426681386) (lf 942163) (lf 942163)) (lf 16577781943))))))
set_option maxRecDepth 524288 in
private def p27658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7c380827d001e012c1458cf91a4e100426043df85aa34d4795882b083e093c69d83df1a4e3cc46968f33081e347c2d08cf887bf0b5469a86df057a346c3848f2b054220ac20f83fd04e6093c1ef83dd081233e4025827d0dfa1c0c69b8d330a0a168468f8f070e8e0a1435d889b12aa24b22d0c3fd1d9e012c415841f08e6093c18080ad1e6e1682798c3fd1e5620ac20f847309713cae415841f04e6348c1278f311a3e3cac69382d51a6a3ccc696834d0ee93cce23983fd08ee34c422083f507e61f0c0bb8d3b081e33e2795cf311a3e0c14415841f07ba11e4696834b069a33ac69b80a50e8e347c1508273057a0b5468d8f071a6a1c241428f2b05d124f641f893c905f254c44c482b8492346c15e824b1a3e0ff4127897f0dfa0ce413b441f87fa09cc691824f1e5a107c182827704ea1bf40238d37064a33aa20fc3fd1e5a3cf469982731a46093c4bf86fd04ee09ec1a6834f0672003c0098027009634b46758d1f19f2029420784011a76349c3e183f708663ccc2218f151a36229c454882b105e226c20f87e30556200c69a4f2f9a6e09cc7978d229e7b093c027870304f53cee69b83fd04e6348c12782771e5f1bdc797497f84e634dc3d78d22913b20cc44e45a1849e09f43818d330dfa34dc1398d2319d616842c4897e92671aec41f89329e731d4c3b74f37860a09cc691824f001a02b413e8ceb0dfa0c9469b4f358a16019c2e087190a7d0b9e3a382e68ea31d3c3a886829e2b0c141398f151a453cce68f8d231e0e0d8c2278d309e630ce469b82731a460b54797c7ab1a693cb616a8d3504e61ed46914f159e2a0b9c6758747069e34da78ac0a506160b9220fc505050a1aac382870b1e2a1b6469c85890e9a34da139c41f04e53cae44d895511513ca6005800d05361b1c17f4f278f9e22d44a98944917705cc1f24837906e22ea792cf2110953c8e284804f0e0614a2434c509009e1c0c295483b907621a2790c953114d3c7e3a98770926f226c45bc955116d1c1e126800500a60fa4219829c8b4f005417f45a18b4e19bc2d0441f849e0d0c19f8341065e34dc6968ceb1a3e1c1c20f8d330e0624dc166827a926f107c6998703068634dc19f8d2d068233ac1978d1f0e0e1d1c18283fd085233e449584171a4d21464938850925700c41028509014a092c23c817305d6229c415884b10c6034c0c9857d0c1214b220fc34119d60cbc68f80a5068634dc3a3824b067e34b418286e70b1224ac20f8d2708f20bac453882b126e1d9a20fc0350a0a107c2108cf91a76081430580d30a323c464268939929e23ba495c34119d600d41a18d370b121b9c282833f1a5a0cbc68f8707014a1d1c1258305049e0b3413d86c10e0234ec3b38937127220ac41988a711de0bac28c847308f2182c6938f1119f11c1e052874704960c14127800f004e013c137804b1a6633e428286e70b120814069884b109a20ac41988a711de0bac28c847308f2182c6938d3b05171f0c1fc4273859a093c78e8d331e3e00340138047009633ac67c827304ee0ff420b842b0846349c69d8d2d049a05cc3e0860b040a064c431882b116a0fac239847908ea347c698838505f509ce0258cf9008e33ac013800f001a141412786bf0d821b6c37b86fd0e0209cc69a8d371a761624305851911d623bc41588331132229c495884d0516347c1258747014a0c6417580d308e60814260c4c11a590a2e17f835f07120e1c1c18d3919e6346c3a2870700b2092435d828b0f8210cc1fb8d269e3f0b3478e8d33049e09d413c83fd0852105c21584230d7e1b6c67c8d271a7634b40b9860b049a1f043e88945105622d41f5847308f211d468f8d31070a0bf278ec24f009e1c0c13c4f1b929e224278cc6e9006e098a78bc75d01720c02788c17707f125fe4bf8f1104f93c5642588eb01a6063428c492f906624bc35d4f1381661d6417f4f118dfa1dd63d58d368ee71dcc35f87749e1f0d1c3b74b85849601641b9828693df0e4c1ea49eb90b604864ac8880823f047c00a812093d327ac2ee85d913d127ae4f789e90b9e27aa4f7c5db0bae2e124f4c9ef0ba627a2786c0570e120a1a785c6f30fc13c2634b86a1103e19f42e148fd928623f2783cd1b1a460d8468f47418d2e19442f886a48e7f1d0435e873e9e0b1a5c30086490c7d345615582a31a293c0e34b86530d4d15761cd8f008aa315742a8863e9e031d643c64eff875a0ea427387550f11205e2508815902e205436c456f83f600922b4c56f0c5a15a23aac7570eaa1a0a77ec95712293bee0fd80ba9df3245c4a8887a9def12c42804ef59bb20b347074ef39a8a0b346a5490f8d3618fc40c8682908321044874ef18ca21a5c2f28eed0cde1a8a2efc6990a6a15cc2ef85c49ddf0bbc1e583ae9ddb14d434b85e50b893bae40988229dd31a5c2f5868f0d453b9e34d87fd1026209c1cf849e9dcb204c3e383f88f231d64181478f8f221b1c3c74ee383aa3b86440895910d513ce3fe84f2893707d425684848933126c34084989dbf06fc0fc82329dbb0e9414f4edb8792176c064813a9da71a540f98ed29db307f41164ed7898e3b561ee843c88270f7425384129da7133c0574ed18f3a1e5c76040af836a085a055c0ab015e1a0a767c6d30d7e012c13e4ecd84960de423b82e69d9705dc1fb4ec9848e097a763c04501cd) (q (ReplayFast.packedGroup 6 0x3f4e0d881d083ab01d40ea4f518d363d42057c69509ae02ba7e8c87910b93f3e47e887090bf0734437885e9edf019c08e490992b22422310c03d01c9075e1298f6e839b075c31081cc9f631a5c11b8fb09f9b199c32f820c9f9721bc4714fc98c42187c21f451b8c02146a7e3c0c90ba204ea38fc6010e3d3f1626685009283250c4a04f978d361fcc4104ee78ffa3b9c7cb4fc3821a091273ac2811ce93ea63228fa8916723a44594f13850210fa458c9431161185e30086169dcf204c26e81fd1f7e127c7738f129f8306840cc80249f7f1a740e281fd04653ef60fa84ad030a08327ddc0c904153ee62b986829f6f110c2184f6d8d3a3db27dac6971f613dc62dd811e8cd719cc3358f709f6702340438024919310f424288c911a3255c468460d8bfa144430648c792b2231a7d8c6550d4d3ebe3c08fac923b256448e86289f5b1fe43fd86d891af235c25a490d928624327d5c07703a93ea60c381d09f4f0f7424d4ed98d3a138c76c4617833e185a7d2c7150e753e8e37b82769f4304442ef4f158c023c52445c8e911153e7e34785ef0d49232e4a888ca90df25444374f9d8fea1fc436c4947929e251a7cdc811101e1b627ccc605101e1f227cbc69b1026138c4134f95821e17127c9c6010d22185a309c6010c2d146e28d86129f23239c7ae82189f1f1bc43b74f8d8c02184a7c5c41509713e260bb83f29f0f07d4255820c9f0b08347c1c87910d93e060f981b11eae085a770cee103a1027e0d88f68813b0274005809e9eff1c3c7bec6f10e753dee3c087850db13de63eb87db0db1245e0c385fd122d3dde37987e89eeb0f74444849b125223527b9c3dd1d513dc60e2822c83f707ec081822a9ecb19142fe8f64922b24a447348818bfa19140d8818903a221ac436895912ae220448a82170cc218427b7c75305fd3db626d81c51db13d4626e8f509ed714d42b64f698d2a132c0fb821691f324544ab88f89ecf109c2614f658c2207447b1c91512ae21b248bc611122e254443d820c9ec31c3c40f4f5f8c021f643aa86d89ebb24a4444487992ae21e27adc88112b2237a7acc1f31da63d5e106888112b221da7aac1b91db13bb60fd822c84bf00ec12f471f8d22146c30a45798af23bb238ec71f0e3a18fa7a9c7590f153d464098ecd8ffa2082416c2510e3e20b2414c2511052113431f871f1d9920a6128829908d61fd44144873925221ca7a7c2ef09853d360b8888c9e971bc439c4f498dea154439e4f47860a1dba7a2c24708f60c4c1734f4390063d06379873890cb0e143a982fc81db095443240e981d2003407645a78e361d642d3829e9e7f1bc438a82c50e713cee12a844f0e2a0b141c582989e6f1bfc3f148a98e9a0d6a44cc74906f6029c17446ab871a1c54162882a84bb01641b9824711320a1c35586b304ba349c7984899848e226444d895312aa2234454825d0d5a3cc2784c62d0c5e3c2246dc93f11b53cce45387cc9e63029c1b982e89e5b089c2764f158d1a185a766c06b05350e1e05983869a77081425a4d3785b60f5a698c5050b121462696c3050985349e790888c9a47095420d87c307ed23ce49388f2870f0e1c17f4d1b8de21db267cc82f111933ae1538d1a97a31d1c3b34bcf87220f5a5c2c35f07ad14e629c8024929b141430585169123091c18380a705ca22ac4a7889104c523be12a86c70d9e0a7c00b83fa91b31d2476648b5840a20fa432c015003a0a7c36483fa907f028c09380cc9067110c235482d80d60a72414c71f0c7d1efe41f894c840308040ff80248eeb22ac44e8b8482df3cb40b74587905200222bfc82d001114b637e876e883f08a408c4273808e093c13943df8a12166c296428b8a0a1bac305851884e7108c13e416f84e6348c127816f060a0a2c13c8277008e33ac19084231a590a2e0b782731a461bf469b8325064633ac696842312fd05be3ba8d2d083e34ec1ef800f004e011c675804f1a66012c0b78cf882e3254c45a416f8c161bac102828b04e6348c1278bd1179e05bc25a84f908e634c40b88d1f02e6349c20b844107e505c612787bd0f82349c20b844107ed05be30586eb0a0a2364419886511de251c0c981950a2e14643e8816f02e2191c2c3857f0f7e19a449281d51087210c43a43df84e6348c1ef87af1a6d347e3e88193125b20ec4a543df925a33e43ba8d2d083e34ec145824f0dfa09e413d8339082e347c1ef8d27049611e43e0817307d63c54797c8b9129e22aa496c24f085224b413d4f2b8a1214b2783c06b0c7d3b3e387873a9a73141428c8cf38fa2252647888a7927e25223bac42304e6348c45386f70dfa1dd24bfc24f008e0d2c13a48a7883e34ec79e8d330dd61414127827704f60cd41a5834d004e012c68f83df19d634dc67c824b014a1d1c2c4860b05d21464453895311d520ae032829a89831c0412784c0883f1c04127841f098310ac13b441f883e25fa1efcd1f04e6348c783836507be0194679441f869a34b413984ff1a450f7e68f82731a46093c1af8f0706ce0a6c38d8d388517093c1fe882b083e11cc1ef84c1125a09ec0078ecf1a7625fc1458339069a349c68f84791a593b3e1fe83df049e24b413d804b19f213042078d2d069a25fa496c6fd1e5d1dd63ba8d348b43005c0d544c187be0ff412782770dfa3cea1efcf2b1056107c23983fd049e) (ReplayFast.packedGroup 6 0x421e3ac839b05fd14b63a9852ca10b40742d85083815a0bfa21ec43d118e21aa286c50d0d05420638087e0a0ff03f410a507d8a6203dc2d8507b8e1e3e6a83cc63d046541de38786f30db141d626b80f3043541ce03a82b8a0e307dc26a8218a0df011c13e472d8e5a1ccc36c506d8df241ae3a686d8a0d3204c24e5067874a1e32832c0f50429418e131906191ea225a82fc7830efe1b6282ec6fb0a51416e0c688f8a0af207c4108777098a415c2d8421783e6085a82cc53f0c7d415e488888b043118963128214a0ab3f1c3cc858ea0a7048410c50518d921f8a827c6ff0a49413605480e4a097204c41347f18fe21f22824c0490a4d411e2988f18a08b08cc821c113022a0092490c065124141063f9881ea07f1a7431c8633104e0884341503d8e621b6281dc7031e55189631285aca07309ac012503789a607dc7ff50358e9a1dc24acc64912b140ce31c85c8a06313a4116495190de2542817c63d04593d7e7af8610a05b194435347ff8a1e05f430a428f851e1ffc390502b8c961f6428e8f8ca0531ff42748826a04f016c04b502589c64082811c017034540864098820a03f208440f84c50eee086c2d7901d921a221a80dc1891ec9082e34588791206082c2c6c6650b1940660fe8232a02f00740d14951910a242c4a850158b0e22322dfc7550b7e15ea809c5350b89071e2ba86828383071c0e050118ca61a8a48cc5111fce162c482891891f31a1c28888f91fcd403e0df802489df08ac0fe84eea01b02ec012500b8dfe14a23f5c77d0b611f963f586c10fc9402632986a8a00f06fc0bd48438d16061c421500590721aea801cf4d07d13fe632886a29f031bd42944f5f9ec6073a798c68d0c921a8a794c04f0e0609f278cc5710b553c3e7c68613034214a248dc04d0a51210e2888fe71236210c7d44f0d8d1e1a8a76ec1b31f5134e64378fa88ad31cd42b44d318dea149268ac8311099256634686a692af00fc021861492ab14847c641c183820092480c58b0b56242448049538faa3d7a495c401125525463498ff8929f1a547c049178d12245a4a1c6eb1a7122461b288908e0f094438348818d2a220212fc6ef04bd21961298864927f092479849358dce34c22d3c2530b4d24c63a78f0e92530aa468a48bb849a22ea493c2ad1e190b9e12582e6924b094c7944923848e3c6210cc69504310a0e12482829243094476e43e9849a0fa21f3c24d07cd0fae12683ea87cb09341f2428784920a1a142c24905090ba612582e885cb092c17242eb84960baa176c24b05d9145628285148a2f141428b45198a0a1462131c24704c516b634985ac8c2317f4308421d8d2a087210ac6950429086e34a821a8b631a4c2d845ab8d2616aa2d7c6930b5d0986123826084b7091c12d487f925221fa418c94f106115fe4aa857e91db2554476488f92aa223a482c943120921864a18860914b250c452483d92a220f2451c9511145230e4a888c2923f255c48f490392ae240a467c959119d237646e893491eb237447a4859924e2162424c9271091219e49f88668b0f254c2c3485592a6215235dc9310d7519a64928668923f248c3344629924218a241ec91f0c51002641e8008906b20d4004483190620022800c709051309241444fff836a085e34a82169fe7106c3e18179088a0fda28dc64b0d22146a3fdc69b0ff53e7e34b8f9e9ddb1a747764f8984aa3e22145c039051522661258898870f094c1c3482b84a220aa2aec71b0ab93bae34d8eea9dcb0954772479184a61e4213ec24f04f909ee127827a8a4b1424292452b8a1214aa3e4c6050f9105ee303817a84ef093c13b4279849e09e213ac24f04e90a76128829c853f094414f42fb84a60bea353c6970d4d1a9634b86a48d471a5c351429b84a20a6a14cc25105310a5e12882968c37180430d46158c02185230cc6010c3115ee286857a8a4f142429345298a1214a22e2c6990b891aa634b86a88a7f142c29f430384a60c0a17ec25305f90c06129830085ff094c17f45c78d32171a2e1c6990b85172634c85c8904f1a6c413481f8d36207a411c69b1045344e0b78d1287f309541fc43fb84aa0fea1fbc25507ed0fce12a83f287eb09541fa4ecb84aa3b2a118c69d046108ae34e822a845b1a74116422f8d3a08ba410c69b1041209634d88249f7f19447f944db89b63efa7ccc7f91f311aae12886aa9e2f094c78b4ee98ca23ba276fc69d1dbd3ff60e284e504671a741194ffb8a6e18fa7fcc2150cca16b27b0c163013919ae274866a8ff71fec7b04ff791a2220a0fdc69d03f53fd63058c9a9fe71a5c34785eb0d49241e49489069fe31bdc39d48f991f2152a081c103020e00927f7c1b91db13fb67c281cc9eab1a5c11b8f549fd717bc11e4fdf8d2a06c410b4fa38d12061c7c34f91849e3e8a47dc95111f5183e2fe81871f0e3be4307491588be13b2444c889122a140247fcf8711d33f7c2804875876e1a4c7c8454d90ea153447488fe9fd31a240c381cd1f063e1a7c8c0fd1f2122e64a788b89f2b1a7429a85e71f293b3634e84e91d9923de48488f681bf037c0124fe78bfa183a7f2c0c9041d3f8e3448fe1830e3d927efc87911c13e467c885009fbb14c42a74fdb9212216a7ddc68b1f751d0611d87409fb314442a54fd7831a083221fc885119610fa41cc009124e20e27eac6f10db1))) (q (ReplayFast.packedGroup 6 0x3caa000c08300020212289c5d90ec6144c2c5517992e625d401250ab8376022c0f75013845e08c433990aa8bcf179c8095177838a1394118467f8bd21a9431686310b8a19fc115509d8d0e4272555c4c71555446612891189fcb1a2c7f250938366424a47cc64311f145863a99160a1f70c2c87d45578c5a155a853c307214d41d60da90749c9b1a6c72651758e1e3d2a878c71b21e143b634790ec9a2f1d6468b4e47815a391a490c041124140c60e2903084bf091c12f48658666219249ac0351269169e1cd85a6a2a719248a950a3885e428a8b9c3f11f3145c67828f310b7216fe38c878c8b7b3c1438c85bd0f1902d634180b50b7d24062b88900a2df07f4115508b80ee422a726c6030a16196c3f9863e9a4b19243468f8c9a3b1a3c3534d0d859e09e2494cd0d1a4a24a472682af1a3945b612b8d77065235ba24ac4950d0539de87483549a4b34346928e57054a39da8b5c2d1229145a63268614a2cf196c301850b0fee06f431f516588820fda8b1c4ad03ea08328acc4b122b145861998770a2bf268c36c515d839218fa8adc4b11b4945660c686891eb1455e4748fa2a2ab026c3b6874f103d454e34686148ccf12dc177827106a5120e27090208903120c3338480a07b1cac81e49178c8a245a87ec0b30eb243f24c1c0fd04310f7e02486fb07bd26064c089830db1453617d82fd001a45320ebc0ad03ad1f263e486d8a2a31d7c36c49278492249a7a6cf4d07d5453e02f8094a1e7011c879514d8d7e09e28a5c0ad05f5452637b9147808e09e28a2cd270875450e0a78391023d3ece2238715053125f63e083ea92f725f44bd8fb2a28307dc7ef513f8dee0b5c895c04104f10b2e165912aa27b1614527513b80fe44e64248894a26f1b1c3b851358c162a0a57cc58915f1449e3769126a22f1a6c34b8bb0852b0bcc1788295222e0a7245ac031116942be8578262852b1b2c14a8024a2671c5414e5131913222ac78d8922a25f349c131512d8f8205cc1f4512b8e2a017c14e51298e8e0ba2801c7c102e6400c13151278066098a892c71b0531448e0328296a22b00c41029114a2331c5488c512180be0a6a88fc05f052d4476092805500f9443667c910ca2371bb43e087cca15f42bc06651198536445e00d86d8a22b2144066511380ae441a888c71b0535443e3a482e8a21b01641be9106a217017c012510988aa0a7a883c70b050d44163b486d8a20702cc3c846278e3620aa21dc03304b510e621d862708714406059839905fd033e01a85151e22033a1c3c75306660e1a833c74d0e3616ec83350ff80663b2287ec39f05fd43ee052836105d1114632a823b1f3d076e0bc845107ed026e3a6876c80bb01740ed809a9f77157c37a80430a5518463088ef91f75155e31d855703dd067637886f9100d0236327808d033a07ba87ccd691caa0cac74e50e985fa0c0c056835c8a53010c37a855f0a51391e19b804701d5345e1c482fe9a1f0fec2184d0d9a1e0ac415582b51a19343e68782b3054e345a687ce471a1d420e3ac9082813700fc04d4d779aee43a46b183131ab143a618c90e89aef35d473283111d1535be6b78315064e394a6b7cd67061e357a10fc2a705563952058c21f016204626b2cd6f1aca3a3418a8d769acb0c5c1968d649adf3adc74483191add43de00c801b1f5943d602090f38dfa09e2878c39b053143be064813ea1db178435150eb8e0209da874c32b1ca1439e1c490e58eb20bf2871c3131b55391e1568e4692430b3c13a46618dfa09da108c71b1241082610486610421438602480a901cd437e05680e68c37012c30d50dd8096013c30a50db8d961b443c650d98d7e1e32765c6490d1a436c3e18ecb21b91f1e7c690d90c251f161fa87c70f8a208286ec7e30dfe185286dc6131f1a05dc86cc04d0345435e3388673093d43562fb85f50e3f192c38f50d3808a012430a50d18de20b7a2b7d0cb046208bc0e1856e82133eb44124105820a042401250a1808e4282867cf9b1f5f20847d78822a19b1bfc36c485791da215a085c53d02161712858d0cd216210142008dd4a19b368c70b840b1ba5432e0fc81bf045943268308514a00f07e480350c7942e0f7450c50c58b7617d2861c03d01cd43062b885aea17f0bbc24c50bd8cfa208a0ffc1ff07ed403e0e1900e9dc3061c32281f31dc128be0d981b1145d42ee0868230a17319442f8856ca16f19442f886a89fc31a240d98fe0a16b07cc7ef50b38af61a0a842d085043942c66d283ff1b353b860da8ee11ffd42be78d884ca15b19c441050ab8c621a9a852d0a5215a42ac74183271ac142b6183831d0636358a855c30f062235a2852d0a51caa355c18a8e4ea14b42946aa83211ca142a6183831f06363a2a853c30f06263a72852c30b06123562851c04b0e0209f284cc1b11dc23f7a48cc6870ae223e43d38918940b06d40d98a048ac315842a9863ea12f1c4c388863e867b426419e8403212d428637e834f04f913de34e869b09ed427e0d981d0a13338bc84c8e22a13b14447f3509b814e0d94172509987fe378a84bc40d1ba50cf670b84071ba9075e19e81d6a12b0bbc24f4d3d85ee1b62499c933112d33b669e8ced0262360a849c18503a142462b881ad81fa407a0d3c1ad001e069a847cd391109025e0068096a11b011c072508b877a04f2844c5bb0bed) (q (ReplayFast.packedGroup 6 0x2fc004883511ea219c14580cb032502fe05f80c3249e064a92fc60b0a0a223444988950b0e219c479819301820a2a0c8c173032149763e083e8a4b71bb4208803704c144e6017913900fd22660538899020221644575259802a003414d82f104f1495e3718260a4ab1a041195253847242da928c0fd036a086a7fcc5f11ff13eae11d8fb49a0f191c7d5483d8fda20f233fcd010f6a341a0ddc5e90cfd041e0dd8235020e08aa496c1730c161f040c8892d0fa1493e74085189287182c3e08942a49b05cc0c7524b8a6e15aa924c017003a047286dc3a504221c6c08f90db0f1e1e3476686bf1f35491e1f98f8902f207ba8ddc571237544e689c825ea48b1a2c5cb524381660c0a920c4e303fa4084775863d21fa08ca91fd19f06b209d291ec04124771bdc13d52398c0e18040d552378b2a0d6291ac7c307e946ae21791aaa4670154014812500fd48c6370892711db1454476889aa45f0b6487cc1e9012941e6006811c9ab343e46ac40b5816a41e230bc64f0c2d48b61028192987f30f461f86828e9f1d4c3a7849ea4571fa48b487e2a45300c410280cca44f10ac8c45225884609d287fc2b121fd488e02c8369050d43e691190f906360c746ba50f9a44635b419390f8a4470ca4195831f1ad135669118d591aae0cb487c4d5986463562911ce591abe0c8473252219bc6366c3058dd88eb71c7482c42fd8eb60bf27e3c185129d189648481210c4917462b885d101ee16bc7ed8fc682eb05d40d151f58c0218143f444ef846e06e4277921ea117177484550558ffa209a33fc10f0cfe08e433786730b8a18ec11542158ae2174407a868b019207cc10a91f51106221c481886120a9487e0dc823704614876409881ea0a3200c37990510e79486e007800b07ee1b2414e521980521b742c492178a8e145290ac4910f21484e15e8296a157061c84c509d830e253a75bc72f0e523e6a5bcc4cb16f125563ec864d12a92ace2e78eb6810b2acc042467f847219fa4bdc643213923be32c90aa81db113c1cb849101da23bc181429584a20a52308c6890c2124662e9891892570c54495408f811e25ea82dc64320b5210e32288429ebf19147af5033a0662092908c4210f861fa2907c4cf09a22c5a8fac0f523ea16ba906c7010fd1482e1ac919f06a535661928d58939b273403b8ad89b271be43f44d439a8604c46c945738c0e18141fb453d8ae614f27c9c64d1f2548260d8821aa3bf1bf413287709e2b03cc78a4fb98aee02ea286c6030a193a0643388f09cd31a647dc45238a4618524f9c0fd13e534d62708fae8c4b03d431241b79a6a39a41528e80832f06dc0cb81ee8043004401081a2895f12bc8ef52078df63caa902c3131bf9480e02581aa962b133c58a48d782e2235a805c6152016184a900c1b5099e086a8ffc25504a2114a8fec455042147ee1549112a3f3095412984989f9f12cc8ef4f13836a135c789443f8df61be47c640af836a135c0578281087d074e0e98fcf1fb947de02281a4a3eb2444445821489ab174c29880fd09a947ce363876e89ab13543be90849187230c46947eb8a621faa7fbcff7090d47c602d8024a3df06c40da8a16a3db00b413051eb950629dc2888a7aa3d30eec1e489daa3cf0f1c505465d8cba083a824c597209147961dd8b18a3c70eec1e38ac6a3c300fc0d251df8d16032c107498389a2260c5104b27964e03d44ed51bda37a08628eec7fd09ce208258ac4d11629476e3718262a3b30f1c52150bf89c242fa8ebc3eb0d5e098a8eac455053542fe25b90bea08f434c07345cd8b9a411a4d8c3c9077626c28e9c5e10d49474632a86a48a43148469251cf896229ba829d05311bd16de2db863e9e6f185479b8612a39b28e41e289ba9083210447351cb8b9e2a02825c7fd09ba412a8e4c6fb0a49471e1408b2aa38b227442651c392522b0a7ecc5d91fb11d763ae857a9e2b0ee409d46518c6a207a29cc6491e2914d632885350bca159a285c50b0a71470632490d3234946fe3fe84e7104d46f64f5813aa377247c441410b8bd2042a8dcc6f10e6d46de31185aa958b0eec1e38ac4a36b23cc28b51b38b9e03f475b421d8b9e03f410e901d1d6d024e049856ca363011c8c450518d7a41428cec29f0a761c6c2e44a098d7a46724d9ca0900f226ca81dc04f207546be20d87e6a35b10a48d5c04b04f54636025918c82ef05dc1fc51a98d8a1b4c3b851a7852e0a64034871ca34b192478a900b22a5468e3a98300a343093c12983529f0315647c0519f8dfa09ea3b6c7530ed94676363876ca337016c04a51998e020d048a35197889e0fea8cac7fd1049464e1a487729e2f1a6c78b80ad0d062044180519187521e328c7c571203d463637e827ca3170bd424f51898e0209ea29ec53d0b91171e08885c6a30f1c0c837518589aa45028c1cb6100ee27828c0c8cf090d45fe03a813ea2fb1c043f1517b8b8e172429a85f8a18303cc10c4f6b878e2d7e1e489d09567133c2658b5e810b02145594eb78efa430208cc00b001a0462759c6510bca3daa4d7c3c7079226ba254c4a709522bc2756ce59214e3a12746cc9719ae1e7c66e4e879d0e3a3475984791d6d3a1e7568e8b08ea3a1a756c47b08ee3ab289bc50b0c0618fa06ec0d701ba0092555cf4b0de244da028c2d50ab20142042c4cb1555020e2b685670dea) (ReplayFast.packedGroup 6 0x20b4899806907c9219646c8de31c6e38246d98d271e891efe0b987c10f7e49721f2c8d902e6219450487c10f7e0f9423d89451b9d1efe37287be94133124625863e917f201438a829905363ecc225845900d622fa46cc4050812378a45fc8bf0c7e1a6c5aa48bf8cf220845aa4865987230dc31f43858e2a0f6c68b88652162236414c829b1f66112c0358385187230dc719863f100a3cfa1c2cfb31a2e05cc45f8a09070a2a72504ca0906660f4a54ec6ab1f661c5414c844b04620f6c24c8b3d08b22a742688b0e967b345c45f48d987b6345c43290b107160e0c1c7849911b23cfc4018431104a2cf41c2c3851c1638921f2c3eb07ca1f042198c49189623ba705c47508f637f246cc17307b6377c7158e331d0e381c7218037061e23646f6c8ab1e3622e48eb4d178d561c540b986db0dea1bcc3788e391c8a377c6c584110f82345c1af838b07060e3c7198e071c861d246d0c0a708f60bb479783ea9a2f1044305803902e60a6414d843300be497468488bd02e223cc41d888d0a2e064403d925a90cb1c540b988651bbe101439c8a098d56362c6228c430e2a200c4028e4511de10cc22c844b088e49744148e33106e0d7c1c1838f115a381c7218749014e11ec1764865868e21943b949459c1230ac614911b11de2514219817124b921966b787150e7617b479f8805068e1aac432816b0596116426148658bda0d1c2cd81570ace130c22c882c8e3f371405f87110e3e37ac4328df30de235bc1a3877314121dbc363873a94130d1c2f68df10ede1d343d08df492630d1c37889310e7e3d2c5558fbf0ff62eba432cdc50e2202fc0138dcd006e2824617886494131ba42028173100637dc3e087cd128a229c0b8889307d636cc49184731bca0c1487388658f2a37d238fc0271b9a10140b9871f100637dc37687c10f9a2514453817111260fac6bb88651be51c7e0138dcd080a00dc39f85410e3e1b6c37a86f30de237bc6fb8df30c1635dc83085168e3f009c6e684a507b6345c2188037185e37d439f87390d921e546f987e10e3e28226bbc3291245345e0138dcd080a00dc617846b086637d46128c270f2a37cc39f854110ca22ec45e817111e6223468b86ef1bde15440de84709a2f098c18283271556351c2be859b0a2a37ba432c47308ea11e46f688651bc930be3878d16804f30bc6bb8d9d004e36826bbc6f71aee36846d18443082e486c13d4d778e2a30bc37b8d77180e301445f880511de111c27d8da69aef30bc013cd77004d30be37b8dff1b4a37ac6d08d77185d37fe19f842304ed009e37b88bf004d0e1623a84791bfd009e20081730dee0e147058433117622f441b883b115a009c1828341065e0d0c6a38de51be602943a382ea804f1bdc13b82791e3a452421580271bde351c6fb860b2459382e1c2840102e611bc23581cb085637dc3e083eb117a20ec70583411a8e00c4102924c9c1709e478e80271bde182c0c84d7782e61bdc40188051c1635dc1fe8423222e385470c8df70f8238d43e6894502e20fac1c2c47308ea11e46f68de5070a0cbc8a64e358d5a1bac7588dee9c331c5414c88ef071613ec61b4e159bd630d438a88ee9aef1bdc13d8f3d04ee002c0138047068644cc6bb4e0b90061bdc22c827b1e7a09dc0058027008e0cbc19f83431c1635de6fb8def1a8e37cc2048d769c170f6c38a8447053612641c788251c2a382c71687951c55382e2008e0a9c2b38cc3ca8e349c1711d459e4da18dee368440188051c2a382c22c8447088609dc70c833f09f6385a70acde91bee105c13d8277008e0cfc6a38deb040a103c5334e0b8dee1c5414e800b04f6445c20b8c3111dd368637b8da11c1622fc6f44e0b882e11aa6d0c6f7185e37a422084171bda09ec79e8277004e011c6f78305065e0cfc1a18d471bca37ac6f982050b1202943a3847701a63c941754c2f8dee22fe38a87388e2302fc6e28da11bce1c4437b87150e721c546178c2d1006201470a88ef0866110c22c8e0b1e7a10240b987c11c1e4974375860b1e4d1c466f38715185e30b46d080bf1b8a37443888803100a3854376841111de10cc2218e0b02e61f0492e87bf917e1efc3e648ef905a0a74034863e8e2336846e88de70e2a02fc6e28711053a200623788ef0e7d1c4638a8c2f185a10cc22584431e92382c70787111e823852388c6ef02e6101430587c1089b3c9c92e40bf9b8a18bc31e88010e22113405f81ef08dd396e44a860b23691c466e28d9d1bce396c3884eb1809e3cf478e8423082e0d041978deb1bd2351c4958de49ccf1044491471199fa00ac38888011e9637cc31c862f0e7e1ce42a086db0dee1bd43798dcd1bde159c6fb84110c16145c479889512460c141958d471cbb057c1ec4d179e9637cc39f87390a821b6c37b86f50de637346f78df70822182c28b88f3112a248c6d98305065637946a380ad1a2d396e6e288010e223d2c6f9873f0ac637263d68df09b8b0b6c1648de69b6b44341304db38626248a6d8c0391bf6250c7044d778b12250a6b7c34707b120d600a800d013110366bb88351ade10341ff8dc49aef35dc6d88e670812396a6d8c401081e39726bbcdb11b66100c6da4d6f906a370c2038dc8906b104420584051d61091e2558af4818735dc6b7832d062e355205fc44d05950026208860b048e1bac282925f04c6)))) (q (q (ReplayFast.packedGroup 6 0x44ca3dec1eb03ba18fa3b8c1e50ee11dd61668dfe8ee300fc16c814b23351c7e8d3844b10511c460dc823722dd1ab634791d28d4b00fc0d5466b846e19540e286970ffa13a4818866b243e3bb433d86a50c7e16e47b7437788aa0dda32cc4cd0a023d6c928464b907222ba2cdc6530fe6201a2b0c8891ffd155e1f684a28aa7036c0718024891b08b47e1823286ef41543fe862708a50cce3ba893e86631fcc41242ff8d5a1ad47a6826285cf0e6438a882a831f180c30286770cf24542075c6eb066502fe05f89cd00f601d44f640bf9366286a050c6f50a55009e2c085450a29001e6e280bf0e22009c00480a1000e063c19880eb05ce1c54401880506ee10447118c4b05fd0dde611837685ff110c47742e781d60ff417388331ba50b9e1fe83310e2a1044238846b037a110c6198e230de60bfc39e40eb85ce03ac400913281d70b9c19886ab0e2a110c2258c331ba636140758f49006e1ba470e8e1b0b02123414d801500be340c2a2851511e622544918db30f2e0c146fd90871c4112361c1838f09190b9e1988715100a22fc1c5838f104a0b9c5aa448d9bf63884189913085cf116488b88ee831f001c05080271b9a37a4374818f100637dc20882e7082a37ac1948d771126225c453893d0f9a1f4c35a86090c161d9c6f787ad0afa1bd46f883858ab21492173c18f100637dc0138dcd08220b9c4018df7100a30946138469088a0e1484b873b0dea37bc30c844d8c162d3a173c18f100637dc0138dcd100a117c6e4844d08e612341ec83d7060a0bbc1af8e671bca223479082e6891b1044374815f02ca351c0f7832b02f2399c1fb88930f7a3cca226c3f3248e005c007856302ca02621fdc6550d510bfe32c85570c7d063e0138dcd006e30bc6fa8c25184e1cfc2a0818f1bee0bfc0358def0ab21e5c6f842ff860a0ca41898deb1bca105424684b8831f1cfc3798ff308361f0c39c90970c961f9a035c6e9006e396c73340078142009c0358c27184a37346f48df3006e1bc417f873f1e96150436386c9126237ac20583fb089a37bc2af85510ab233f42228ff31be237dc3768263112622544338851031e351c00381cb08dd063e1a4859b1555001e10281332452001c0c7444d806e1bbc8318517129a18248d78df687f71bc47a342ff8de2009c6e68037184a309c40188051bee104437682ff0e761b1c3649097088a05e41fd83f708e610546f5844d1bde182c3e9894b114e23cc449828b04c615f41828770889b1bb42088037089a098c44988db114e12d43e982050c120f7c6a342ff900637dc3768411100a1bc401b8c25184e15041c282ff082a37ac1998def0aa205e422682631126236c45387cd0fa61ef430483fb07be11cc69d8d46889b0c3c1938de51a8e166c8b043338c1625344a487d285ff15046fb86ed082200dc6128c2705fe37c42b0855902f237bc1fb87bd07c90bfe2a08df70dda104437880370b961aa417f817907ee1ef41f28def0abe33f4226830506660d241a382631bca351c6f588950266029488a444d8d9e1dba1f2c60b19e6253217fcdf7184a309c2a882fe870b200c6fb8805184a309c22c84450ac2154435482ff9bde18643058b4c80d70bfc198911700d50dde47784431ba50cc638a86070c0a19e433d8c3108863cec14c857307f60e0c20a849e80d7201438a8b0f0c7e23bc03584430536387c1c786f11c421cec2a987a11c390bfe35587151e7e377c70f8c43188a362c01b8443161e0b2c14c913301d63d24684835f07060e3c00b80531c7a38e47038e431a46151409686ef014e16a4722810110ae2532050c027180e30146cd8da31b3a110c38a88ef0142201479f8daa8013371405f8711004e00246038c051b36367438a8b0f05fe36ac3788f3f100a1cec31f855300d636a414d838f0f4236b217fc6ab180a301c38a8b0f0142111c17f829b00d618fc40280eb1b521e5c6d687390d7e1e2c3c685c50cfa208217fc0a1088e369c3748c05180e1c54587835f07060e3c6cf8dad1e8a22ac4a382ff100636bc3e084070f990bfe6028c0701d61e5c6d440a18d5635f46028c070e2a2c3c1658299226623bc67a835f07060e3c02988051b3e36b407583131b5204b42d488988013371405f8711004e1c7c1c2800907ca1c547a04009870a0f94355871502e6093446c80091892378c6c68c4b161e3d2401b86e91c7614140758e410b020bfc68580550a8a145447588f302e2161c44a80a1014e248c704830507060bec14c8473086622ea17fc7150596017c223829b06be0e0c43240eb8ac21cfa004c8d9070a0f94355871502e61b94004829905363ecc219844b0016005402f925d117a05c4479888d06ee03ac491830505fe1afc39c40eb9846308467d8f49005648846ec8519126a15f46a2833101d50dde3e088d902e60f6c2268db31b02375c1bb8944889b373c6158c291aee3d246fe8a9d1c01002637287c107ca1aac38a817306be0e2c1c18945141230ac6148b0f1e923804305800908661132004cc2918561c545878f491c0200dc0b991330016005402980091a92250c2be85811c06057c0734b0f8c62112c4774a9d9b6215f42c485811a92380c1a2815f01d128266d98747062622347908f4505d2029c6c449459b02375c6e787471b410f9638a8803100a236445f835f07160e0c43287bf0866) (q (ReplayFast.packedGroup 6 0x2a3c57a9037095207dc1ee8883110a221c2b088d11196243424284811dae10e4404880d0c461fbc40f83330eee1e1c3dc85b116091226244841507e90f962ac8aa485db165c7c04289842603fa0c8c38f222105160af82ec800f05141448319061a0c5c6968761060a001c6e28e271b563832003c0070322353c7798f1c8323108c837897f0e063bd2003c0071ba235146ec81910f52376c176c59701d106460af87a91bb5001e0c88dd11a8a377416d8e5d1bb6130c1fe8427084a10546f18d9b000e374c1e987971bc20e4c6eb84350f7d064621182ed1c1e461c6a5414585120c641868d2d060a06443d383e5028a108c1768d4b1b9a3842176c423059a20a44bf8d50828b00bc37387471ba235146ee82db1cba376c01388eb1e420f641e9814506be3604053879705da378423983931bae11ec7c58dd28fa3092c05380550b0d1976373892c87cb06441448319061a34b418283e51ba235146d88cfa87cb108c1f2897f04ea010467243e5859a0f92312c30507a5186e223912487cb0b4c680419185120c3418b8d2d0ec2371470682cd0ec234b46e28d1f008e0a2418b830d1c1a1b9c1828275229246641fe8e291c5e186c6d28039082e385c3e081910a820f920c8c7c10072182c37380eb0f9e151c4a58d051076055c0c881cb013903ae01c80ea8c370c1402387d0851334b43b083051b9e186c2a086251c020a2468f8dfd008e0c8c6fc82cd0cba09d42148d9e85131894700861b1a5a373c3b083050846354c14482cd1b910a2670484230dce150413a897f04ee002c007804b0082352435e86c10dee367c67f85891c0a182c4a688eb105e05c41448e0915920ab46f2829d0866110c8968dfa95932b2428d8aca8cbb00e432e494d80722532312cd2d1b9e013c182870304fa3c7416684231bf20c8c6fe461b9a5a373c31282cd0c4a34b46e78761060a186c7028829229236ca30dcd2d1b9e0c1430d88f180961f4621482748c3736bc67f8d2d1b9e0c1478e8e010a8e00bc31287611b3e197468f8d490b124864475882f244a003c21190eb04ee3824360860b0c360a262048dfb07ee10cc2218de500ae1c2415682888c372d0459f86910c35197678e8e010dce011c8cc82751c120ff4305894d11e2229c3e887c1082e37ea312cd2d1b9e1d84182865d1bf2189419180471bfa48946968dcf1b9337246fc4dcd8dee41ba6e4c2d50f5638126d7cd2d1b9e36bc6fc83231bfa0b4c1828041244936be6968dcf060a01043b08921059e36bc6d9c4231a3d36be0ab8dae90b70a2c01c860b10b534b6182831f06260cac6fc8d491a5a33fc6d8c15705b20f626d7c83501c90b161628fa49a5b0c143b08daf063e0c4c6e48dcd1b623d9c6d9841124b622340b88d2d082a37ec4be8ddf88e612fa696c7611a5a36ba4bec17312f9373618287611b9a36ba6e4cdc91b9b10942614dc985660a940038e049aa70c14875870120de354c166865c9aa70b343124d1f9a3e35346a483171aa537166e78ddf062e37526d9ce09062639126d8d0e31b3d36be6d78329240936be703830f1c5534360208d0c9adf0b6c6b74dab859a3c7268fcd1f1c0e0c547154d1f865a0c646fe485d860a03a242dce8103291d6e305803902e61f042048d1e8cbb197419283191bf11976703830b1c2518966a58d53061a352209dc0f503e6031c1e0813b10b6217431288790cb90a46148875a9b4308e46d04da984723db26d3cfcb0a0134e669c897a8c37013c30d4da3a0621a047664da1821a45da6cec4cf1dc136363448187099612ac4a74d8ba01e18fa6c4c5310baa16c26c2c679208135f63cc87ab19b135de26f8f549a8f061c7f34d3b8c8e426269cc91312121732693c4c51a471fcc8104d178d1a19243ee8d2518563c3a685c807207a11a22a6c6470fba33f47c6817d0a1e1532684c7871a0742f48194611830e19143084cfd8fba3e4a67ac01501cd33ce7e882088a9b15340e64c4b8fe640921fdc23b07f5185e3ee8616988b425c39d4c3991d2083a4f5cc2f13d63c52619c7d50fb23dea617c4d121811d5e3aa903c8af71d5c2bd4833836220ca615c6f5100d309e35e870f0fd2201a611cd3910f5301e2cb90e0969b16ec3c74b3d8e0246aa58ac7f3215a3c0a587c6e1242d2aae0fe881309c6127a552c2db0e752a7654e8e4b055a06da54ec257056606da549c4eb022e209c33e86810b9218ec1194a91871e465250dc95903c614e2504c06507320a5a4f6c4cf09962d6a4e6caa3094e2ac24d9c25504a6128a4a4cd4b024a34024a2c94512922a942648a909293131c2668a92928f3c4406940cf8a8e033a4a2c4cb162924fe19586e9215d24f618c8e4e92631af48f940618aaa018429f491d8dda47b246cc25104a60eb245fc63f0eaa16fa349c647213d073e29886930c8e17f40c386891ebe073c3e5886b10e2247447e87ed1fba1c8c40342fd9ea20bf4872881e913313f4712486590ca3b4475d87931d79219675f8ec30f523b1242bc8572152429c74148579caa39941868e50906701d43228ee3228120a61688f9084030094100918a83bf14c42ea80f52109021e043809103be4162400c6891fad1fc611a8fee8fcf196c3f981b90d3a08dc7da866d0ce219cc31f90411e6a08aa39cc23707f50fc636c8739102a1f5c1f887f08fa7089c8a147cd8592) (ReplayFast.packedGroup 6 0x21a180c31f010d09de13b82750d7e003418048c99d2639642028dc08da30e7c881465f9bd638341b58e2c8a171e1c54944d389d61e1c08b8d0280db403c012850b00d912b625683dd09a607dc0da8fc7167e197c46446cb8c7a4092217cf8d085e1852009c013132a26b44d486d10d961fcc4a1921c92b71a3c11c8f029287120c3c6477981ee422a36ac7251fb91b0e34891688b5f1fcc2414503836207cc83f4203846a06e410144d581ea1f12101c4eb2175004e00989a883bf00e420289428277454c8518d24823b07dc26a40c581ee16ba061c3a5023901c63ee851a803f021c8b680c2802726444b580130d861a5c8b3898e8027266c4c8801f00261b0c4b586d5036a194c34b81f7099611cc281895b12e226642558ed308a21a3c7748f0d1106221c4b18203132e172c468886101ea0f2409d880903be121c24291bd027a1df43bc83e1014a031403889d48dab1b547d583fb0be226b44b88671132e3b4c82088870daf1ddc58546d5836a25c410a89628d871b4436a86d70d961b0c8af401f932225ac4d189ac8027006c00f8013004645e24d1c1b91c99264636a86d70d861b4436589a31322457a4cfc3dd1b8526460e58333132236ac4cf4991835e06cc6c287f313210f4628480130046193434883d11f19268e0e5897513460ccc4b88d8d133d26464d28991038a367a6d5c5b112e10cce28480130046454c1998d249b4f3e147e94d9f8fee36126cdcf51204a0722286c69d03fa14326c2c6970ca644da6c0c2d72479354e34e81c5226d19d633c86750c7d35460ae80e89a9f1be436c4d4b871a20aa6a4c6df0a8e25326a2c701242134b61978d0c99cb0b4c9134b0f8e8e43ea586c12719c92976913880694af295c52c851114b906ae0d5800b20f12c2e48685cc961314c482d4b0587b6126a2abc4db03fa412c4098ee721fa155c2614b019f82435257ec1b31da92bd60cf8cfc95e70e541ea4ac999f2249a547c1891fa5294e274919492a303d42ea8531036225446834a4d8bd20fea25dc1f301e612ea507c01100424692506cf311a4a1bd42ac873a93ab192c174461d81523b1a2d8cc231f4516860178b0e89770ef406491bc87a31854199c7dd0345072600d8023039244da148c0770a6203dc2ea813d1fb616c2123cda71a0d05a63f9833120f62082043cb0916162c3412383d10fe6120c0438465097605a2043c08706662c2c586824707a20a442348afd04760f62043cb0b161a1fcc123833307a20a44329869b1586021c0b48465159218044ac8a1b0f7a07a4401882d13a905a65858b0d048e0f443f98483047a25640b4408796162c3412383d10fe6120c0438465097712ec798816889772c2c2328b0d048e0f443f984830be217bc68b81698c3a2a3a043cb0b161a1fcc123833307a20a44329869b08d23eac11d83fb0cda19c43468b15216e17a48208785074e021c0b48b010c7e07bc29f80450b410a4632987f309061a6c22c845f09ce12ec1988821162a1e1c3388679047a1a8c7fc85ef02c6059c0a88a0d08960a42506c4e70fe6208434086790ce20cc43c087850f0e117c22c865309061a6c56189d51dfe200c39d83010dee1bd400a800d003a349429f81a31dca18fc20681af141a293452443d19616194c58687f3048e120c34d8333158613ac25f833110422c543c387850ce219e434082390d460f1c1ec83d108b2071489b91ff0c7e08cc0308f3521b63adc4ea43d196162c343f9824709062bcc57a8a53098e12ac74a424796162c343f9833315862c243298ae907a234045078465076e2bcc1408b05204a294c25f824707a639ca582c6531a022b0c1e98ae915e60a041db87f31bce294c11e8b050d1a3cc47fc85ef1a2d2bc62808f5b1da5283e1998b0b161a2c2432983d11a022ba456183b709860f4c5798af114a60a042588e7293ab201c875892887a32c2c22f8a0f16162c3422c845f16120ccc1e8494b9e6a08ca1e8cac315d20edc7a884bb15e22bd44a584a70992140446f8121230a2a3c4ea823907a23a5268fc953100d340634d91251b0a469a67fce6f1ce611e47384b0780ea3fa2577c1f30c8a42aa0eac1b303a92bb67ae90368407007c01182030a191cf637987e10d921cf2575c0751fd929365758aef10862bb23e2d0530a0118765078af514a6363458343338666117458544b98d124272199caf31616118c199861d097233fc5248a4d14aa131c25383dd0f8a3aa267fcb0b08c60ccc30e84b9161a2bd457882470f8a33ee2638f728c3b348c586458f8b1e18743ca85aa839f01dc0e74899913238325a0cedd1f063e8a59fc1f321312c165078af3151e36745834b0183ba06e457ec95915932a3c5838af115e64564529433386662c2a4eacb0d09d22a3a496c80110ee21e446388cf11c210e424083610a010cce199846308ba119c4968b089193187c464492d961a2bc45078af3098a0eec4968b0514a613140c284b10a02196446f88e1151e233c43c84e31f9a3e9c57a494b92b22c1c0c48a530986069c8ad492d8366194c4968f31160e294c7d484b11b4d24b68768b010366172c2f285e915fa275403b8d0710e221848778a52908317343f7c8410a011efe2f4823c8ec31a2c7e344a987921582199cae90666119c585433385422c2c231845d141e2c3457981b315e2131427584e10fe6))) (q (q (ReplayFast.packedGroup 6 0x97c63f47338c0a180439987350ab231fc4a687e11911274601682af080e225447989d10ab231fc4a68f4319112746157802d080e225442488a913a127be1648626932315044c849d197e624742cc85f30b7627724c8cc77005a0abc2038893114e1e84643870f132209564f491b904aa200c63c8dab1911264663b891d8f5e32123d0c02d055e101c446882f0d4a318c16487151efa1e6464246a586d647ea279c66d0c561a8a0efcbc30162077c15082db07960b046418c6300ae00b42038895109202c433c86350cda18ac35187a70f363214643834917be0984919807f17e6170c4108b4c84c318042a0854718fe16548e441df9786077c130440781620c14764825b0dda1b8c1fe8c89063e320a1a2c35f072a0e34643911318c509861eb80b1068e27441308bdf068a0d2463d8c850f2a13ec643839318f909862e1812518fa2fcc1ca8261190d0d4638789e8868f02c41528c63071e0e2c6438c7d04c31e54642834709f631ea0efc66d0c56331a0afc60106a10516305858915fd03a63008607084a1a92058c0b10f96098431a862b010e03a40a28baf100e0b6c0af83d9190a0cac6a8415f828a03a40af8c7b01621f2c13086350c562ebc403819d05b635bc1e981df0a2e101a244c2a51b69101e64387a119010ebe0a78c2883bf1d343879035154a3e843c441458162057c63d86050cf218d4410848918f2101c40f826107261f2c31583d305420b6c16c880717862d4c48e8425111a30340b88b1081d3098433c86350cda18ac35386a302ce03a440f89ef104100be2a3802e81d30984315866d0d461a9c0b3815f18f6021c05883af190a0cac5ef80e9098605142be8415084a31fc63c81df18190ebe315866d0d461a9c0b387cb0c6a35bc4038bb282bf021c05887cb04c219b431584f3064e2f7c0af83af0d4616648c943af8c6a18ac5d78c29100e056c16d83d882bf021c279832717be19e41308635103e20841c98d1d07aa057c64140b199122a845a380b118f61be41308991010e0c9c5ef83af18521814300824508ca1f826a8c3af17bd2646130866d0c562644663c6a71593059c351499181620ff4550899104c20f641ea82a105b60b64160835f19062f0c6318ac924ad02c664480b11541057e0af87b319012d1e21380b09543322404384f31ece31ea1d7c15b18510c7e30286011eed0c060f48c2884c331dc55082611912109c05883011909098663b8087063a0c7c5ef8c8504c20a8415882a3055e320c6318bc304a21c5416591210b7227a422383ae84c32d1c1304c078c1630325a3c3fd08222064606426193221bb45508261111a05c42618415084a31e46068b119bbe25f2550cc7b0636021a31cd223050e18e45f949e98c0a180c378906a93bb1e8c64349918c0200ec0198c7f07be2f7a487c353010d1ba63a6878c8a2f059c61443518a82151c2a48c7f20923202061c6030c0e094403280a9004a0114606871506a232143748c07018631fc0c785170de6182c64448a980aa04ac03f435186a216646a8481d86ae021a000c601009202841768541190204dc0004819808a48e23e9c155185118e6113835f09d9170e092813117e630a400c8c7689eb13d461445b9807a180c30380a923e116d62f989e9190113d6300860703c20692279c329061e321224bc6010c0e47da249c3091ae9122e24584931ac20c5c6b44493865a0c64741448b9ada3a1418a8e9c860f0c1c18e83250616394a183c48b1abe0c1c6b3448b861a0c7c6aa43c1878227e21c8c31d064a317208cc589198d02c637c91f48037161466540198b86089c0a78391047a0f5c23386390032116c27a4019844e0e443e986990b72053c120869f0c6a08f432a85b50c7a13cc24b83d707aa17942f08f710232131448788190162124c2458019003620740f18461201622a43f2840c903b0d0c134875f1f5918e6113814f0722170c7b8863909ea48742764639844e0e440a7823d08b60f5a306c6430c19170e0a78227047a2644113814f0fa61a641208db30caa1a8c33786710b86207c2e087bc8b8718e440e85c28977176c25d4991844e0e4427a814f08b62f3a454ca6513222d1c58889dd09762a823c5c78b1ea622a2487c90f0b6a1a8a6d9c6790c6a19b40a78227047a090432a8391103e3dc43514db18bc20902279c2c30c7e125e27984ec892b1a3c04d42c3892e12520c8c2c30321275e1e483bb13ad30ae231845d07e92c9e0fe906893e72c9c07989f28a4b14948278c2a818702a40a385bb00ca030a0a2c345028934d64098d34927f00cc49f402f805e48c248cc5311231097e01d825e9b5f00a488e475b8dd61d6a6a3c6451a8d0bf63fe82fc804f1b9c0134dab880e446a6cfc161245d361618e90fe93330c344cc452d867214b230dc3a30c3525f6204897c9a3b1d347c7448988821222603c147180d2536375894c9a070b247d94ce5873a4852585c04119c92a4e1a0916a8ebb0d3c87940b981721d724aac69112a927561cc882b0d8e44020e9c64703a5014616e80509233190c48c49a98d1a470227bc1e905bd01a627b829f00d23c1a4d2cd5913470d74043499b8e8e1d9e479893b0ecd097e37790c904bd064602f81908c4f0e94313499986ca029c89449978066161409480d093232d1c2ed89dc8a471a4429149638be634742fb4943863a) (ReplayFast.packedGroup 6 0x1ac63f894d0a8632040b18c2880d70004058867b0cee180c30380430186318c128805f01ba4032024c00500920002002c0b1060a00dc0138c830dc61044131888d105e00040028c7f00d6318c06182d90141030e0138c830e120a9c0008043111a20bc05882570c0231dc9118bf3018614ac2ad81938f6e3202061c6c50df616e41ab40a1804e320c38482a701422fcc02c9223050e2e1463b40a18002010c050406b8002010c163805f06020252002c0b1060a00dc0138c830dc61044131889511e6224c433888d105e000412b86050c02181c305828b129a27d42a0806b05420b641638c7718c61c249118bf30186409c01e8bdf0192064c0028173200231e421983f7082a0d4a061c001058e0b64013825709ee30a2035c57d0c02030c4fa4027800202c4182860105ba3eec63f803b0dde01ac01f8c0d004e0204644860b13ea1044131889511e620ec145894d0afa1504061c09d106a072c0ca80c921862f7a040c427063d00fe000803f09e9009e035800105ba009c640856306020272013c06b004e00043008fbb18fe02c412b8605010231dc1a980c317e604bc4fa860b1912200c3f040c3800200f403582dd01430c048cd40818b9602c418280010c023eec63f803b0dde31ec2058263112a23cc428806b0cee19b404080a117be167c10285831386177428a40a18cee19b401e83490152167407340818b9631fc18286770c6619b45f985c501022f7c1a48c850b3a160428a85410b69020609480a3245101ae000806b0c023eec63f8c2904ae02c40008081181a2f7c091803b060a058c0b0814919020d5c1a98bf30b062d1c0518c8901a23c4414540818c02181c0f291e080d71f4c000402780021bc401387d3000202c412b83570093058461440278de632243788c85000218047dd8c7f0dde00ec16e80b1060a009c2b1809d106a07946068e670c16225447989350a322f7c2be90c2804f1bcc64486f1190a1b1400086011f7631fc16e80b1060a095c0138bf30b720d5c3b88c29181a07a403585410139009e00086011f7631fc37886f30cda19dc2ce8c85190216044f88c8905ba02c4182812917be30a40f48497013a30342a0806a800300040508048800302840408c811786077c5f9812d000231dc01382db0186273a050c08119022f0c0ef8bf3025a015401680a10a82090c89d84068487009c3158633010202842b386f50162000463b83cd0cee077c2e282db178619e430286010c6a0a9463187151a06446414d882100161e3c79587690ebd0286058800118ee0f340408c811786077c5f9812d00aa18cc33b85c5004e0c1433c8635014231fc2a29139054a318c68182c510421bc43c78c850f2e321a050c027000231dc16d873f1006322437681df17e62f0c01686010dea02841628aa5009a318c3878c0d054a321c2088db483bf000463b83af1786009c0008c770d56318c152802d080e223441783451a6d02060008c77004e0b6c5e1802d0102054c3558c63054a101c446882f068a0f5a040cbc317e60154013800118ee0b6c061802d01620c1433d86770c6618dc0ef83d7009230a420388951092095463f80810a8217e42fb85c9072608cc6d84081805a19ec33b86330c6e020412f81cb0afa090c2fa82330726172212ac6770c66156437a83e50bee1c3c2e441df8002145c63b40499786000463b802705b60d1c1eb402781862f0c0168c830566101c44a8849004e048c02485410a92057c03b8c8117be36bc1308bf3190a1e4c2fb85bb190d020e3cd8c868093320c0138123178600b41598407112a2124061804917e601540408c2903960912024c00118ee320c0138123178600b41598407112e2374446882f0dc60d141eb82c118c61c243934027978600b41598407112a2124428800118ee030c0588305004e32043cd8c87009201fc02a805717e6318c160871b1a9501265e1854102be2f7c024857d01a2028c5f98153211101262a085170bf1009e2a4807f00aa015c5f98c630582189c3ce8c868003077c64080010f4a321a000c1df190200043db8c8280032f0c0ef8c81026e00b41578407112a2124300870f000227a4128801118c6015c03f85410a8a028463f40019786077c640802d055e101c44a884911e60ecc06180b104ae1804319862b190a0d5c0138c7f0dea0124000852b0106072c07082451851077e5e1802d055e101c44988a7076613cc2a081df0e662474641870f04a91cce5e183b309e6077c64185410f42321a279cbc3005a0abc203889510920ecc058825711522fcc2798bdf06ae04c403f805718c6419c4ee44f397860abc0168407112a21244548bf30186051c27990c513b913ce05883051541077e058825702be09841ab40c39786077c0618c8305931ed463b40c398ee13cc01682af080e2254424888d105e19e44c888a917e61ccc64386a518c60b2438a8065053a0a6c8df80c30be227445ef813113a5274601682af080e22344178733190e1a9463182c90e2a225442488a917e6019412884f30c06181c0548025008a274460640c398ee00b41578407111a20bc3528c630e2a0b2444a884911522fcc47980b104ae3df41aa8357018630a2399c2af005a101c44a884911522fcc27988f301620c1438785bb13de318c02b807f0102048c09881cb17be125c60689d10e6616d4550c57d0b2e)) (q (ReplayFast.packedGroup 6 0x1f32024cc8301060d3402440839906020c0008c4f0006108c5e186330c563ca463f856b0a8e02fc5a3918d1912025460640bf98fe2f7c0138c770cee19b464285a5064a2be204acbc30002313c00184231e5231fc2a3802718ee0ad4300860b1a922b6457d88eb057a20bc63183b5124d020e0138c770002313c0018423214201263d58c848007000462780490852009c63b8c7b010632141918c0d0002313c0018047009219ec33c8601082e10ac63c84a11912021c13280c3017e12ac614875b03d2055463f80951f76017c6418c6301ab0aac52240bf981a020c642802718ee31ec19180490002313c20b8c790cf219ec250842b1912021c13280c300062f0c05f8c83095600046278047004e31dc300875b18fe40ec17680e1190204dc4e440c3804e31dc1e38ad4817f2f0c0138c770002313c39182b502be050456d4083981a000c0248c7b0002313c33d86790c021d741ef8c7f082e10ac16982d518f212846448bc3190605043ad860b0a8e12ac5b7406b84ca021a001c02718ee31ec5ef8321009200046278003001609bc020826b15862f0c15a82a909f2320c6318c7d088e44ca001c6010c0e000c0d2806a80fb05248cd406b98f62f7c60682050092009c63b8001189e180420b842b18f232243ad8c7f10d201ac7dd855b0326320a035c6010002313c63d8c0d0cf62f7c1028049082e31e433c84a1085632243ad8c7f207615f443487c102e609340188003004e31dc19083fd049e2f0c09880d5109a212c45c83eb24ba11d42198c7d00fa01ac614407d804e31dc5ef8bc302622fcc02a80a30b0e257c2f6816c80d7180c3038227047a04142764003804e31dc63d8bdf064201241fe8001189e19ec33c86370c56072c0358c0d0062081420b842b08ae31e42508c8902e649343e0886310ce05c4427884707d620fc23a8bf318fa0c045e181ef0262089c91484ed00060e8403e82a918c501ae0008c4f0852012630386050cf219ec024806b0941012663d802718ee012427c8c7c8093181430383f918f231ec0138c770002313c024843301622f7c190844718c6020c020804b178630341548205080229241338a3a81072f7c0138c770002313c91f819505a6320c5e181310052020a058c001189e42846428047004e31dc0ca87ab19050126302860707f231e463d8001189e18040588bdf008e030c20084030092303405f8c888187181430383f918f202c45ef80c30002313c0238191032b0b5491d4191978600046278c8302be2d0c0a0c6010c6618ac2b5856d0b2e40ea061cc7b01860004627860105a62c2c0028f3d191230342268c7e8187000462782d3009102c60138001189e02f40588bc300820b4c91f40b1817a181430383f918f231ec0138001189e02c463180c3057a05040a5c04b241623c20a0c001189e0af40138c7718f60c8405e8c0d040a292451d920b056a002c8998c828197180430392028187000462782bd009102c6014802718ee04c463d80bd0c0a181c1fc8c790002313c30080b10802100c0248c0d1912012c05fc1a908ce4202058c02718ee0aa40378001189e1804319862b016202fc81d88691e5248dc2b640bf99061c240138c770552015c63f854700fe2114614882f0c7102c60008c4f0c021bdc05882d5063e46b463f8acb180e3222058c0270002313c12786050c06180481d88691e523cf4396876906b1020e0138c770552015c0008c4f0c024004450884900fe15042a3886918fd009e0008c4f059a009a01ec54110d1009e0008c4f007a0cfc33d86790c0a181c013841707f201ae1fb8441093d009e0008c4f007a0d0c19f8c7b06822f7c0138bc30cf619e433b86010cda31e4250806b085210ac6068c89040a29bc3ad847518fe31f481d88690b86168c2f689c880d70004627803d067e31ec63c80490cf219ec2508343190a0d045ef86770cda3cf463f85a50b122cd433686771e7a16942558a608093000462784010806303459e8c88807b0004627803d098200041668c4e807b00046278c89007a0b3400088f1189d00f60008c4f181a0b3478e8c7f007a320c37b914910521dd45ef841718f631e401fc2050eb500f66068001189e0b3478e8c7f0c16009c5e1802b0c6618dc31587230a8e15ac01e81cb03de00fc5ef80470eba09d464283fd082e197463c403f8c022bec33b866d017a00fc5c3859f02ce0f6201fc0cb14e900f6319862b004e1c8c2b58bc318fe151c33b86010cda02fc614815b02ce2f7c640859f0b062e1a013c001189e0104167867b0cf218049138c89000a303401389211e3a108c20b8c7f18f631e4250860b0eb600de2558b7a804f00046278005181a01041679227191219dc300866d06820cfc1a18bdf18f60814541860b18fe40ec434855b0b45001602086010c0e10a40f281a88003000401f8c0c800330a40358bf3006e009c6418001000a0b640b0803d18c60a9c3848059080e22344178b85050d00f60008027190606440414005800207a40358bf3000a322401b8027190602c412b8c7700920ac401e8155080e223441780a118c60b1c8a740a18e12488a035c0051912009c64182c90002095c058806b004e320c16c83d7072a020a035c14b028201261a98b4706ad00160008005009205246144049800a02c41828037004e320c371841104c6225447980010092) (ReplayFast.packedGroup 6 0x2046098c15084e307c3768263111a3c8442a8003183a030c60582a306c209745f583a70485030e052861b07461c6c22382c701860a7c2768bbb17d6014c109813106ca03fa040c09500660c2c052824b07fa05cc0408003115622bc78d88b904b6098c15082b105461abc35886ed07d220e4219805304aa109c103425598ce44cc65a420799b61f3463a408182e60254041847b08e60c2c1fe86790c6a097c0408cb9198631cc21382a319c210ec12e888d180205c492e8433188e089c12a408188f611cc13583fd0102095c17083b3017a081c013c353004d081e18583fd08762234790882f084e081c63a8cc51892300c1b090fb044e0e9c35984ed08660a12103c033061602941fe843b111a05c4790817304964974219820706c22c3c87d86b70b0e015c1398bf9186e33045e581e90f6a32fc16e8351002201f2139c243074e2ffc5dc8273050f1ed45fe42738c020b747dd835117f6182c4bc4243958e118c596420798d22fc41218c24810305cc019830b05620a8c6378c6718d22fc404083a718ea1bb4131888d02e24974219820684d700cc18583fd0c0209ac15882af054631bc5e08c6701023eec63a8c6b0f821bb430582631126229c3e7426b86160ff421d825d1126319c45384271b5631d212fc173012a00cc041847b06160ff4128826b198632bc2138cc50dda098c4468f2102e24974219825f133233041a887b5197d09ae0b980950066020c18583fd0cee09cc1d1828908760a1c44a884910a20e8c18580a504961804223861b01860b1c1358bb90016014c098883900fe034428285410afa149c5fd42898542186a143c36501de1c6c019830b014a092c21d888d1e4205c417487430d6e1ad42c383e90f1a014c219919c84e705cc01984730616029412583fd1972111c2138ce10dda098c4468f21188e09cc600836505d21adc2c380530f9a1ed466c427387423cb2135c71b07460a7a133c6050c0641b2130c2bf2241097e5fc82111985081e7968c24812b0c2c0528095040e097c3a48003115622bc428830b014a0b8412583b3017a0ff4300842308560af46098cbb006205cc1308cb120763c742be835901a2165409a8cb284c31f0445c85050dd620e449787050e0d097e041847b08460af4657861b1971081e04a808308f611cc62a82071a061ed462d420798aa111c18580a506be0e8c1d08c5f17de000c09388af10b2064c278821301fe014c3e681df8f3e316a0c9c6790ca10256041847b08e60c2c05286790c6a064c6268c53181231541b0842702e631840ef820718be000c45788591842025412ac81f09e1081e3e0817300620d8423d8c55176a11f423f8473061602941fe85fb04aa22ac45788b910a221641f484371842025427683a717de049c02c8101107e034407f82072376085a04ac213044e02545f7425580620d8418580a5049644a487d8c5d0e861adc359825511361ed462d86f10e1e097c1d38bef00b2488c2c382a1055223ac39d8bbf0a82157c4a68c5684bf1c3c302898084ab00c4052824b0afe01646108bef04870e9c79641df86c20c2c05283fd0866115422c925d106e227c4569129000643ec62e8c5f0d6645d414281a98556316a0c9c08308f611cc18580a507fa108c2158c1318ce32ec0b98361032610cc22a845924ba20dc44f88ad2252000c87d8cb719721acc8ba8285055632d20c9c42318ce0d84657830b014a0b841d981930eee000c45588af113a216435280e9186a010416981e900fa0eb45fb84ed024e01641444193849e0b841d980bd1972009c1ac819186a21ed465a415f84e2021a04ac12700b203fa041c30b014a0254041815f084610ac6098c6719760d844be8f2f05c9057e6268c5318120d8421382e518c222ac45c897c81070c2c05283fd04ae00cc05f81730105025604a830b014a0ff4041803102e602fc0af8c531156109c45c897d18c1057e172909b06be2fbc061800318bd030e38d91fd105502fe17f8ded05d5020e18580a507fa304c60484270066307c3768263111a3c8404180031839025604a84231825025618580a5049600c40b98095117a20dc45682eb05ca1adc1af83631072014c9098423088e32ba04ac17300620f6c18580a505c2092c05e83fd07d622ec35c86b505d622ac4188053017e0af405e82e10866014c04a8251061619ec33c86030c0e18d414b83a1104e128c061810515ae0f144f340e988462f22061c26f15ed02fe128867b0cee180c30380bb004a09bc043409584a219ec33b86030c0e1c6c108829d017640e2041cf2102e20bac172909b0d6a0d841f383eb086605cc5f582111815012605e866d0a1e19dc2d2860117aa05145dd40278616021a001c367221d00060008c4f0006012401384231b01009e0008c4f00920104001802718ee19dc30286010c0e19b4641808318fe02545ef8b0b191203a421182d3181a467c3058c850b4a162456e8b45055610246318c7908860fda058c04105a643e204ac001189e000c21180b08107000462780030e06020c1a58272810718040008c4f10d201242ad903b000619dc33685a3069a108c79440498006009c63b8001189e01240008c4f0006108c5e1802718ee19dc300866d0dee020416a8195191225fc7c88f3d235a002c5ef834d18fe16946068c850b12182c56e8b45055210246318c790886))))) (q (q (q (ReplayFast.packedGroup 6 0x286252875904a60ecc302860317e21c6c03f86d906ba1be421884f901da2fe2040c321094a00f4001800104a60ecc05e80810006000401e80110642094c05083fd0546096c3bb889510a22234417885500b20a1a050c321076602f45f7883f109a227406a8c5b0556028206ac4a501030d444d14053807a0044001800100a6020406a8c5306761ebc62e40d5860a1ddc1fe82a304b6223444a882f10aa214402c8bf706761ebc5ff40598146049c1b48059244620fc068828301fe04043868ed30ae2173c80e85aa8103014c182803d0022000c00083b3017a020419d84b70eb2105421380c3189a31d46328bf118e2028c0938e67111a225442a817110a221244be80d1132e15f42c48c6d18d60354006804306062f041af839d00aa31a426580fe81ab18047c0852718de15042ad82b111522f02061c71b07361e4400a910905350206182875904a60ff4302860318a6319c1ae871b07360d4436c8267196a00cc37d843119762254658844311e6352414c82c71791014e01e80030002014c03f8943189901fe38d839b210e169c00a91d480a700f400880030002094c05e86770c0219b402982a305520aac6298c5b177e109c1a88fbb18c20e4403f8c5c80a71d6412980530102250c6294081817a19dc30286030c0219b4213894318c2316c38783510db20e4462e86f500ff16940a28c5680a70ff43848053082a109c03f8bef17ea300c18e825b02e622340b8897d24ba11cc26390e5073a2fe203fc0810e12488c44d888f116e36146288c6102e625f4121847318aa0e74872405398a62fdc18e825b19f2488a01ec00300021d641298207082e10ac21180c3073a09ac06a8c9d1976304c65a8c67049a05cc01882ab0e1200f45fb80a306d20164911889b116e15fc4be897708e60994872403d8062094c3ac8207196a180c3008607016643f4368826f08e600944be805300b622f407488f3109204c46a4807f007a32c206ac0c30006000412e80d504a61d64103825f8f6a306206ac321073a10ac20b82530eb2081c10280d5010e099452282ab17fa0da452f40d5840a094c3ac820707fa43f4368826508e6097c06a8cda84bf081412f80d51949097e102832104bd097619080c304d6000c000839d0856105c1fe8c7518163194102825d0da211cc12fc8d712f90976102832104ba11cc12f426b857a186a12fc03118ea31945f8897d107e214445e425d840a43941328a5f076e2912061c4230856105c001800104a61d6410383fd0cf619e424e86d104be097406184f918d1030e19084f917f232fc06182ab238a028212ecc9d1976304c65a8caf17ee0974633425f8eb2094c30286030e360e6c36c827121c909760b98243886a0aac050893724b9081e30286030e1e033637b86d8818732bc60a88b517f1026e60d8589182d025618e832118a5020e302860320ed00ce8ed82630dda336a008c03300623022001c003082a0042040c6e30dbe318200dc58300350046001830b017a021c17083b3082e0d4a001c00301020c2c17083b3017a30440088c9d040a020c6518095010e0d4c12783510f6e329204acca3017a19dc3368ca706b2168c89e4083810230440018011193a13e464f820500620c2c05282e1076602f40419229109a025449c8c1105c2026c06185ed0afa1654650828b19561be40668ca50b422f1c0b18c30819b1c3c39b84631ef9030e17083b3018632941a8824f06a646a2061c89d1e360ff406191db18a1030e3a686050c06093c37e91df0db21c6c63283610556028451c83a717e9026e3a683b30c0a180c4dc895d06a6099413883510db226dc652871b05563192041c123024e2fd461883a7044e3dc2008c03106160294061889510a2004441f80d3019a2fd42be8123026a04c46518bc70b7617cc2b187b5194900461858031014a030c44a88510c0218cc31580830136328c09a80d10afa161465392072392004402183510ad9026e041830b084602f410382430df6026a121c2e107662072103c30b05c20ecc05e85951039020e185842318a200c41fe8ca10dde098c446889511e6212404184271955020e2828c3100621804305828b0192160c4fa8ca302c605445e38bf5055e1f440bf8dae8007081c21182070106020418580a5048632a46088c9d18ca000c0188205115622bc44e88510d4a48a441f8bc71862048c5fa805b0161090e20b82078106020418582e1076602f41fe8207082a243a103c30b014a32a46328c5100060a8c8a240838486020c040830b014a0ff40188207082e106c20a8cb918a632ec00186ed225d0956210841d1975081e18580a51952327400188ab1e36030e1fe8423084e31441038caa8107020418580a509f2090c0188205018632a464f8c31000622bc4289229107e04c45fa8bc703d2020a061c205006213e4252827f06160b841d980bd07fa095466180c3188e113c239841708360d4c62f8ce114961bb421c8891119a30047ae8227240228b212ac205006213e4252830b014a0b841d980bd07fa0d9c00188ab115e3c6c4289229107e0f1421d841718aa0d4c5f783a1148d090e040830b014a0ff46088c1d0006105c20d88ab1812307c78d9126840f1bb41314149882e3022061c6050c0e32a48cb8cc2812b0d640434083844e052411e408189fe0c2c05283fd010611cc23d80950066) (q (ReplayFast.packedGroup 6 0x16940408205183a1e6460d4081947e0994527405f996e1e6465c403f800600ce29680008023000c0008033007e010c00840538676021a008c011054600f43d18c5e807f0044151803d00be014c00882ab007a105c21580c3017a19b433b80ed0b4a020460d8ca719be00fc665408181021e6460e4081840a29ec03fc5890f323332029c0110556092401e80bd0846304c65b8cb9196a105c21587450e1603b464e8cbb19621f04372860b0a0a1aec479893480670c8419280330722108c65b403386420c1400882a90542000c0008033010201263788f38806743d40744011802200cc02483210846319a024c011009231c401e879918e5012601980030002010e19c80868067004401e8c730542000c0008601189a0c7415882af18de2f047dd8c6b0f3231c43a980330afa346a019c3fd189a302c01886ef04c6225447986010a2a0a2c2a08c7510061cf2008c2a1007a000c00083fd0c0200440188049008600cc173871500a60e4403f82af012a0b2c7dd84330142248c3cc88951802333442880a3024e162406840a187fa332c20a84270dde329c8018cde812b2f5c3cc8bd480ff1c54029805f98be1e6462e405384a61814301805280670efc02480a100be010c0088031054200f4001800104a618143018033053a10cc03f86d90db605141fe82b104c6223420a842702e232948968cda80ff012405082a100664484021800300020be417984be806701240508043002200c4150803d000600041fe867b0cf218d431b807f056210542138ca50066336c0b9888d02e225f492e84730866282488f8397104e32fc119808480ff1b1c05082a118be30840f4807f0526111c62a836d012a02cc4ea84b70605025662a86350cf2209c62f867b0cee18cc31b85c917de08cc11e816318b22ba42d484b716f22a5a03fc1e90cf618dc3368a09223e11bc1cb8233047a08fc0b1901080870124008803d000600041fe809500fe1af438a8101040a028401882a10cf218d407f911f072e209c021814583be317a021c2a11412447c302860705622ff441f8a55109a0a5478d804304c61bbc664410198a60ac465a40ff81fe111c27c8c5481ff0ac422384f9197d028605082b1055e2f4a050cbbf056a316a03fc049054201fc890829901fe13e4223810080ff012404a80bd00220a8401e800300020ecc33c8635072e209c03f829d00be028452a820501ff03fc62940a18c0a181c17780a11a1d040662a82af179501fe0018001072e00f431a8679104e01240088fb7017a0ecc050845900fe0c841028a5481ff0abc5e440a184a6181430182f31a9e0d7203fc6050c02314c1588f0b1969012600882a10006000412980bd0cee1804336807f01aa0284024826102020bc492c8f1d0e0216942118cb7197632c4192814480930284001800100fe0354150842b01fe2f245ea8bd9066a0c9478e8049179903fe050842b0006000403f80d500220a8415a8423006202f465b8cbb196a105c17380ed193a2fdc658824d02e6028c02a85050c16161c47589348143000c000807f00220a8401e80ff0856081419082530c0a180c0af86d924b204045eb8bd901420bcc4158a5f06de2ee2080c6030c0e010488540ff81aa0a8415a842b040a0c8401880bd01fe336c20b82e701da32ac6018ccf049a05cc0518055107e141468a40ff817a030c17380ed040a180420b80ff226a328207fc205006209340b9875b06422fec0518055107e25bc68a40ed8cee1804336903b10d215642d140c38186336206ac2530c0a180c3a986fd0db101fe00882a1007a000c00086010e2a01fc15a8cd90856108c66d8cb50642081406183391e3a29443058cc881871e6466b407f8e2a0044150803d0006000403f8bd717a603a4190820508562f6405083390f262f52050c6011e3a29443058bcc80ff1c5435e82a1007a000c00083b3008209e419c8e8d0e2a016601e8d7c80230a8401e800300020ff460e801100b21af438a8c19056a2eec020827906721e4c60d405987fa000c000801104ae00f460e82a104a61814301805917760ad40a48c190846304417386f718262fac36c832106de021c17b82f31a062c8c23a8c1480b3094c05e86790cee180c30386350cda0104130805f004a0e5c1789259104e3c7437e8c1b013616941928b0280230a8412986050c0618040088c09063a0ac41578c1917760b9c38a8fbb17d6305c05181270dde098c44a885101a2026c029c7531fa900f60018001007a014c604805905420a8c1578c0b17761c6c1cd912080b3000c000803d0022014c604831d01422fac3bb8253076602f41fe86790c6a096c4468895105e2154428805918161c6c1cd807f018612dc17a835d04ce1e2c2188ce51041028601e80530006000412983b321fa02f436884b706ba0d4412f4053807a000c000805309fe094c1d990fd017a1b4425b819106b9020615181a880a700f4001800100a6129419082050102028415080d517de2fc4157871b073644845dc40d5807a00440018001076602f41fe80a3024e20fc4268f1b01aa0d7403f8c4d127e31c206ac2a104a60d4406a82670e3631341588c6e81ab0ff42188033189a110c87840a181020c84252803d0022000c000875904a60ecc05e83fd0c0a180c050883f109a3c6c21d8c4d0e3601fc36c835d0df210c427c80ed18a9) (ReplayFast.packedGroup 6 0xb6c03b8eb3164902863fe86790d36114c08082c1014211ec27e8e82814313f47484095804601842748681038a08cc3fe807f007a204c00d84bd101e204433c869b06be13249218b7d046e08e450c89e5030a0ee404a845302020b046dd8e83034e0de48b88e9e812b05dc6dc8371088636da011c06109d21a040e282330ffa47fc03f803d1026006c25e880f102219c406a80a101d2025477281770046371c0c2818d144a288c11c86491e0a185430992490a76433204ac813097a006c01e807f00c2035405080e9102213a434081c50466490c3fe86790d36114c07f8239012a040638f865308e103fe25e8e89144a2df4122818505c6050c0a78dc7010e0d4c15e814a81d313a40e287fd0cf21a6c11b823513ee0ee4074845303d6116c38f40e990262df440483db093623444708ef681ab01842748681038a08cc3fe807f007a204c00d84bd1012016406a823708b62df44fb8ae3078a140474a88df071a233c582845281ab1a0403084e900b20714119803d1026006c25e880f01a205dc6e38185136a0f240408e9481a31ff422983a52329028603084e9038a1ff403f803d1026006c25e880f0cf21a6c5958237047228440c28dc702ee069c22986490e3e025616091e91d29018603f803d1026006c25e880f10120fd403084c5103613ac050809516462cac7d3823711a6284443788cb0187424c30f8afc812b02545be8237047228644f281b3030a0ee428088e111c621e443782091a0e03245b88ee916e502561ee80951d5d028658c80a1142e08dc5b440a190262d740fa818516d208e44f083b90a022384471887910de20047f281cd16ce2d8c8c185eb1e610186409880f07ea01fc01e801b097a20440308cfb131a263c0508a1708da11a481e8b690fe6263c4c681f5101e08e42cd89e106621f2c48b8b670fb230cc061905f16323c145b284c901ee088c6cb40a1846e204c40783f519f62da2030c81300fe018411b8b7c80c3204c01e801b1432061405088131326265440783f510221a0423684690fe640f4030817b034e193433a8825018719343f986810ce21a6c38c8d1e80c311b43f9846910262d744c98995097a20443388061164613346e381a70c9a1f1c3ec86751f361c6408440619022203c81e87f30d0208cc338850b091a410c32988250cea1a8c1088f7b072a1e14030826d05bd0286234803d102628640c28b5d101e0fd400d84bd08da02840d38b7b1b8e370c7f084350f9636dc15e840c814301fc11181bf0c7a18c401e8813143206144c98995003612f440786710f8e1f64050882511c2238c7bd887910de2c8c10481cd099a2df46cb8239024a2792050c8131326265440787d9104a3dec59183bb1f8901fe01e8813003612f440788110d0219c4818807f132a264c050822d219618c431d81b9143206146d2846d08d2069c0d1903d12ae01347148d051c4e15ac2a38b7081431a0481888111026206c2758b231c5a02841158d8703720dbc1be84691c1a0b046f540a1a48637f41ba83671bd63834160912280ff204c407868120620fd400d84bd0ce2385c1ee8b691e063ed4236403d9026006c25e880f14de00f41fa8a6b098e0f74754881b1d5e01fc51b84eb14be385c04ac4c707ba3aa41138d9506de0dec2808481119e237a03fc81314de0f74263801b101207dc2428aed11a900f6409801b097a19c401e8a5f150e025454286531e061a8c22f823d02a217a403f8a80812b204c537803d14be006c26484e9097a204434081c5046640c43fe9195150a08dc8b88a01034e2a0c0c48dc680ff204c53784c90d02202403f84e9103628dc0fb80fd1b32111c6c7907106ea3fda03fcd9701fa28dc0e2823280a70dd4243403d807a291422e8a86807b1ff4273880f102600f44b6897114de006c25e86811012014c4e483c500fe28dc0e2822d0466114c08a8ee502ee003c04a8e731b76026c05881951a420ab474d409b8542203c72a821f08223a6c75090511d6e1bcc3f1409589ce1ff44048813097a29bc4e483c500fe28dc0e28681046602061ca919480ff084c26581f70a02389446f823d119e06f424283db08a5014e1508a6f003612f402c8a37099601241e6808704b2397c13b805280b307140868232809339ec74a82a305560aa472f8eb51b0234a201ec4e7102629bc00d84bd0d020a341498a450896110c01e8a370996012402c83c71d2901661e68383010e096472f805384ea19840238d648093204c537868109ce0a34149844b088600f451b84cb148a27241e28a911d2900f652282331a9604341cc89c9078a3a54748847b1d05006e25391ce8023006c08c8cd28007000c01e84ff0f4632e2001c0110006000402987af007a1e8c66e403f8dea0e12008c0110006000418283910092004401e831d02890046211803f002200f400180010cf619e430086330c6a18ac03f8059060a0c840408f1d182632d437e80d5196209e4390800d008224948d18bc924960e5c2a3849d15b2182c12a405980fe00fc008803d000600041d98ac306723a3401f805880ff108c132807f010e02061908325196d01fe01f803d00060004319863501aa0af4390405f9836337c3058cca807f108c05e803f01da004401e805f0102026c102807f1996180416a8a430c1610ac66f4081807a004401f805f064202f4336867701da))) (q (q (ReplayFast.packedGroup 6 0x34405084cb01fe479c74a40a194322b545b88b77030a06c403d872503a5025603080491026006c25e86711e06025427380d11c4a132c5be4095809600f401180610fe6204c00d84bd101e1a6c1fa84691c2e431c0c28da50042069c32681c9012a0344712809b8996133c5ae40959022203c81e8e2910361e6c716404b80c2204c04a804b098a034426584cf08be2d7204ac80f102603a2025c061007a008c40988090096117c2338ad3151a025456a404b8542018432d87f30092204c00d84bd101e204433c86710d36117c02581e303ba07a43de9137105a028404d8e7d1a320acc40380cd1c91026e150803d00c2204c00d84bd0ce2035415682ab054e348467b8d110136063479e81f30ac245a45b340d585421fcc40786711a5e0a944038e63019b3cf4380922a8143200c84b840d049e0332025c2a10fe619e4712881b1c5a0354706838b1bd60394714880301420cf4025923a81cb1c8c15682a7100e34145858dd481ab0a8434d80d51bd623bc38a879f1c51035615482ab054634147148d811ba9034601188131562006c25e880f01a20fd467d8aa881a3018401180d108ba2a32068c02301a2281c0308813003612f433883c7157a3c0c329823d0d463fe40b3816302022ad2068c45f00c3008c0308abf0996204c5bf40618092008c01e881310122afc5bf806109ce2dac04acf751da501864098b7f007a12f400d8023157e203c3388e2500c20454407867103c602546e3818d17510186513823f047a06140728b3e80a71a2c5b940498046204c02480d109da117455f80491026008c06884ed08ba116c223881b098a00f400d84bd101207cc0308e2d1bd6014c508836b06fa1f12029c1f3216a220c5968b7f11a2014a030c0491026008c06884ed08ba116c2208447103600f400d84bd101e204411f80d50c5a192478486a1034e1f94009840d049e0b3416982d5051e1b64030886481ab08fc338823d1ff2204c00d86a30bde289c07f8b7e81a30124011803d1026006c25e880f0ce20344040811308ba30ac23380d51d5207cc8638e25030a42647e3823f047a1904323868b0d463fe42f78b888227204c5bf8813101e12f400d8113022b0fd467d8b6a8227012422d803d03ea204c0118671101e12f400d80d10102389411f823d157e289c0c2909901cb191c7fc8b8e81a32cb4591845d185633ec58c408189a213245584049807a204c00d80490766034408980811646286426888892169020608984690ffa00f406881f300920ecc0118813003612f440486790d36132c3e2850111be0484467809f1ed2126c2438a11035e0f6c040881b088e0392089c03d01a207cc02483b30046204c00d84bd101219e434d811308be196c2768945234e39ec3e285610a022d7458c88df06e64602089c81316fe11ac0de87fd007a03440f980490766008c409801b097a202433c869b09961f1428088df119e126c24383db0102206c2238b2d01cb0dcc1bd8e7e8103114c0408e2481a301240118813003612f44078ab11536132404d80d101aa117c55f40d595620fd455484ed19f5034633884711e062af204dc03d0046204c55881f50766006c40788090ce2140446f88e1119e21e47d3880115522aec04a823f047a059c798409583d6078c22f8f368093008c01e8813003612f440786790d36025406880d503d2078c08a811312e625d454d8a8d09920edc0248dbb1ce6039474884ed0136102422f917d1d41044e08a81f5101e204c265811315ca117c1fa84ed19f62b4a089c8130092206c276845f165a0edc3e281131ce504564098b2315aa2ac426883b703e601243e28e731036044e1be8e9e81ab0344011803d1026006c25e8671047e08f423886530d463fe42f485ef02c603540898b2314322dcc55884d10ec1044e0fa8113140e284451084cb10e9044e07f8a9b156a0edc080c07b1a4103fe0c284cb1f8e2cfc34586471711035656a8a8d158e282c56d8adf03620472068c69b0cf2204c25e801b007a008c04a867101a211c47818ac51c190346068880f102619c47068deb01aa079468282a915aa2a3456384cb0cbe206c71240d59b4a063406a86150c263cf437f90b10fc603a622f83f481ab2b841db8b2881a307b432781e71c1a34146d28deb031a0aa457040958e3e020404a865b0c9e079c23587e50886028670b8da5081238ba04ac08108d2111c44c40818e3e07ac080823e80ff0d4c852808680c31bf4868405986aa215c043402380c213a434081c5046601fc01e8813003612f401180950142016427481c501a101663408813097a006c01e807f00c2008c04a80a109a6004c27481c5046601643fe91ff0886035424689f708b607a457183c501020396772800f1026203c0bb8dbb1a4239cc156809b032a3a6a06acee5001e1a04269801300c213a40e28233022601643fe91ff00fe204c25e880f0ce208dc06a84710ca619d435191951e6a17ac3688f7b072a039c0ce920b247e356404340d580c213a43fe844310261a042698013038a08cc089805923fe117404080d50da2465206acee5001e204c40784bd07563dec07280d5010d0396134835306aa1dac07340d5860a039485286fd0782122a050c4e90d020714119880f1022204c9218b23165608dc11c8a1113b606140508ee502ee005c007924923d236ec6cf83d719ee) (ReplayFast.packedGroup 6 0x458a07dc4a711d23ef2060c2bd140e0af4512821701f6030207fc45909d903ee26883bb143212ac07d845923de22247b440fb943212ac0f98609034e12f4509818d1002057c6dd8da510ee28740a781211de2260a060c2bd144a194c3f9869b142209b40e48a25142209b410b81f30d2a15f43f986890bfa28644b3896912ca47bc50b80ff09563da48ac85710b9e3d6444188871116284c3348181031621e448688091016203414c82af1042410480f80c10eee1e143c0839d01f6173478c8f7910722874299859b115e17c435d8d1b05d21d8c7474217944a16bc5088d23098a1a6c32987f31b3648747a881f312ce47bc50b8217043a45644428a21142623ec46587830efe3de42cd917308c61c8c82f8a0b0e5e0a040578a1d1f92188c7ec42bd857a0afc160826d153602061dd808115623e8c25588e885832ac45a08aa884db139c13642bf857a16bc54d869b0fe62af43298d9b1a46131490e8f511026061c3228689077625cc55481b3213e3d94421886b10de1f2c55a88c711c6166c01e85010ff61cd43978673094a2a3423483f105021d6421c83db102d0af60f981b1057a348c262908f1fbd03fe5128a1114421e1c07f867d20810af60f986890c8a061c6ce8d8d1b4e0ad6258821f08b22d72159c4b1142501262758fb10ce6012209cc07702710ac603b85d502790abe0fa84ab041d0ab62598086807b00f481642aba366407428142a79b4613a40e287fd0bd61a847668a530d02252c33a42a3a1be0d52150c00b19e90a7626b84ba85371fcc0ce9154853307d4257429781ea14c42ea9056852b08247e8813e82e305c417d90a4852708d46d1428f801a0c0a146c46500450a260119040850f03f43f5428589622d3a141c3ed10260dda13fcf51175d037e0d884d1042d036606c80de84f33b4c55d4277818e082213ac6cb1db109ce40980b484df13a4136c45903a502d60fe869d09c6409405a8eea84d707cc0c28d3a84d309a41358e63065a3572135c329065635ca134cd7b1cda0c9c760426586ba0d4c21f876c84c302e4161425f9e4610ba12ec64700f61b5212dcba50efa2cba12cc48f01721a0a0f7c655046e06e40f7425780ee217c09f4255932612ac4b6424987ee1032121c0472475087e53384ab1675084633984a0840f021c42b820704220c241918e528423396418b8e4e840f215c85483291d5907b60f6808683ef1a1c30641ed891607b40fb830b092507de0f68e8b0642359a0f6c323064a0c346b141eba08615ba0d1c3070345079e05b822a8347068c0f3832b1279079e6ab83131ac107960fb8ff7206d077e380906e82eb0ecc09b812b1a85028605081752165076625d8b6283a71fcc0118820835749240d541bd8d163d620d4c8130945068e1838e591d0a0c446b64191819221fc483858d1fc90626064868b1871060e3738767029105fe0bf84b1094e29b20bfca6509562ce20bbc9ed154e131c5574171a34e470a05ac6350169058e692891b0a71057e258818d10023be44bd414b89c62c9a0a4c6e7006a14520a2c6fd068634342ca834310d23c74168856c823b201c08cc46323e904561298ce50f91044e326863e80c718fc031841e8213004c3c690cf0f1104063ef861281ff17a42e340f19a4a148428e85f281d3203c4088f7b02110396005902281ab061457540cd967a0332068cdeb01ca38a2050c00d202d025632680950fb2201a04ac6f50de63e32034c45f131901862848e4d03b245a2016c0f7077a3642011c02316a2008c01689df0ce2018411c8f0316a50186011802d13be204c59d8a67101219c455184cb0d2a07d42558989130a3eac7fc8a13168612e48a08b4f1106221c798887911a2240c48685cb0bde17a42438b4916961a2c2b885cd0a621dec7c3820f123e16b4289874902fe060c05185ff01f64012016c02314ce204c59d84ab005a01842758aa309ce2ccc769812111be13141e4850080c300b40118a6710262cec0fa84ab00c22a8c2658b5307920cc43c384d5169501860118a67005a2d4c269812310262cec4c3898b101e19c41988f7b16a23ec43298a130d4601845a185f300ee25547f48b4e80c3204c59d81f5130e262c3388eb71dd240ac2cd8b49169e1f2c308402d80462d4c016802314ce204c59d84ab162613245a883b9024607d43388f0300c2245411e406189d208dc5998a130366140447088e310f221bc7f28d0716923ba45a1402d8046299c4098b3b09562c4c2648b510772048c4c3898b1312261425e880f1022389474a83d507ae0c141508b53185640f4233845d059a0b647548eb5047a2ccc72f8d2907c2018401686e31d920154078901480c319c432986a31e061fcc40886790d360cc46cb82230b7616fc31f40538e3a01a2025c7190a7d01260dc8237045900f67fc823c8047204c0508023098a026c0684023809602842348813101e0fd40118095047a08fc03086530ce21a8c2f4801302a217bc0b38ff9009200f400d84bd1022202406a881b11b240f42cd87cb00a6431c757879b1d55014e0c2805315622aa47d388c308250356409880f01420fd4011804b012a08fc11e80610ca619c435185ef1ff200f400d84bd01a23aa4863805381fe014c7e340a18046012c04a823f047a018432986710d4617bc0b385e90b963fe4024803d1026006c25e84e708ba)) (q (ReplayFast.packedGroup 6 0x2daa172cb6b16822dfa141c1c50506136a171c2451b4508c63448fa91ec6351a116c4150205089e26484c7162d07ae27582272196004c0f5422789d6142c08b863d046101e6317863100f108662718eea840f2094411863d24a9079e0168bac83c74094271863d2031040e27181fd094501b60818efb00d907663c886d103cd047e1aa91b106b103161aa820680f32084340822c805b00b403c811f018a11940e986090092245425e82bd0792074c26287f30046207c13683a707261e1c6c881d901ea2d2c8ac8b6483b30af455882271545047e0168079018a11940e98609009224540168079018a119425e82bd023e1fcc011881f03a609b41c9878105ca114411d8e0d0f6a1ebc7148d1b1c55047e06287f308ca008c40f81d30c12012448a878713962a8c55c84510476063455b90b712322ad2062c0c503e60b8c1e481231ea216bc23281d3098a1824024865b03b215f4876868f023e27cc16e8f03043246f409088df08ce078c28083d7040a35fa0ecc2e722b20762173cb1309762d220ecc1d91631031617185af0fe61194011881f0eee074c26286090092196c1e4829915362a8c0c6818b0a02199446f88e1121221e410480c9156e43b455c82dd01890b8e7a885af08ca074c26282e305ca114411d8a4d216e0b9c5998b6316ca2d840c6891885cf07cc0da915916262d2410e8b4a85cb277c8ac89e085c716bc3f984650046207c304804905ca119c17142e58fe6008c40f86bd0d7e1e3452689ca85c7272c1718a4d058b1b2416242e38cb61fcc4e587e9184e08ec2cd90b70e750b762e585d71e1a2e4a163c78700263dea160c4bb16ca2d8c14b8ee916c1012632d87f30d3606e43f3823700921ce47d892530bca19b4339863f0456155423281ab03dd0ad67cd904084ab1194160407980f200b412a845f056a0b1c164c0231d990b1e625821713ee2df45a88b69079207d4263818a858313ac0e942bf89562df215ec4b1043d0a4e339822a80f300b403c8255057a074c10b84bd16a2063448a8b5116fa2cac32d8467052634045718b6907ba0a0473c8f891b6d0af63f88f51056b2af45b4915916a10956232802c81831fec33c909680f300b403c85af04aa12ac25880c084ab11940e984c508be09540f982b503162cc215ac1f303a613142b04255840611940e984c50b5e2ab454f822783ea062a060c465166d01e6016845f00f20f1c232846715a24564566408188ce2b8a03cc3c70406119c545402d8102030412a802d047a2c5478184c50d1e01e45038a11136a12ec50f4079847a3c0c3389041162a0e4c1d3878700f2360c50389b501ea288203cc3c9136900b612a82b5136209bc6258a11057e285c50c82c1005a0634509402d84aa09bc15a89b11422285c26682bd189628640fa896b136a259c15f86530fe61a2403c87db0fae0b1c40f86711f363c0c11382250cea14ec231842714420f5c01642c7899a25ac4b3877720be288407b85d1143e3ba450e87ef1b1101e6266859b08c61c8c2808c391416238c06482811146287c15c8ee900f22872160c4cd058d0af650b87f303a6209423183d7224a39d450542b584de312c12a86530fe61a24275850b03a6209441080130f0a1e04338867d0d460afc15a8967142e28640748f79098e07d40ce859b18721cbc37a82c0856b118c4d7425584aa08f4781868f162a131415e8aef156d095613782551896061c32291e9056a0b7426282c9095612c410f8b2316ba3f8484f87cb10e2166c45284630e462b54140907285930b248ab8b5c85bb09548f4826f18961fcc0e9882505ba12ac27d8b2316ba118c1eb91251cea2b5216ec7f31042204441282c916ba263c16e81f50e1e245c3e5859a8593061c32281b3213e16c44378b2311c63f1212acc4b0fe613ac136850b104a1e143c086530fe6208433886a30b96004c0e981870c8a0b740d9909f05923f8c2d8887104aa1f2c5bb88fd0b36118c75b8ad504ba2dc216ec7f31042074c5ae898d1ef2166c7f48eb723050b2632987f3104219c4351867d002620940c386450366427c7f185b110da1f2c4c988790b36042410486f51d6e1bc4160c0bd0b4a17ca15ac9e516822782060c0c11449062e47488008183020415a818b01823d441608d8d15de134458f42c195322ab426482c0818303040c58d23098a2bbc55e42b58b5e062c0c387f30d120b7421984e7104a0ad43c382c91b1a2af216ec5af01810ad625582b485932ab44f18b7503e606c47ab9064831709143f990251b460302040c6890102062c6258653047206ec92982af0d522c5478185cb09d613a433890410eee0b245108a1d143e173429886430a22242c48088fb0f4e152a16cd0410b36118c3fd82cba1b21cea164cf030ce241043bb8b15098a19140c382c91f4612ac43d887910de238484f91e50a010b265bb8b711a722dca0c5c08103162892163c68911fd0b16367878c831709bc3f9902501832df45a08b68810303040c58653055e020455b8653055e287c6c68d9d15de349c5ab40818ca60abc1368f51058a280c0408a94858b194c1578a1f1b1a2bbc2688b1a8317062c55e42c1955a2a647d184ab077623a20c5c18b14490afe2558a18855f17bc786429989622a8a0c5c18b08b236745b4418b8316085e2588b50831706c40f981870d12308c106418191d2) (ReplayFast.packedGroup 6 0x1fec39d8f950aa2147c3c68f01037e1b4c03640298c9a1fcc3ee8807021a13ac41082070ce21a04408880f012a184c1178d1b058e10942148253030e0f340ad801e804300b44ad8bb112b61a743f990250316180432689550d220afc014802303a612f4766881f09d600840dc8467046a014c04681d904f61a740dc863f0e3208d40fd846712b6041c70683d301c20d6c374810f0bc6177c734816b0e7607e4068808e80430f443f9902500463b345b484bd057e1a445128b7d00423e4c91a805d030a2d4202ec99f16a100860e984c502fa00843e58b510826230446288c710e6030a010c02100463b343f990251f12207c32686010d3a201c3e38f9908d207e43ab402992aa193430087f30d3a0ff467e87dd15ea118c0cc851b100e0f4421484250e761b3484b870f0e2a05a40e1805d044a08a406c8e2d1a0a38bc6f58dd51b0e353401486ed0911062e4ad8ba6830f094412983a8830312c45aa40df8ea21dba016c0df005a2eca082c013020905c62558b8282bf471c571413f89560602083c4671589037e09f80df020e00b40af89fb030e05c425581f50792131c0c58196830f00b409f8b8282bf00b44fd815f095628a40e78b6d08ba2c1c573415f805a2e0a09fc13f01be041c01689fb0ca618242328b55031a057c560915902e3117c5b6415f96aa12c46bb8711046e03bc0a38b9d0d5a1e3c12d81ab1b5904fe0168a29005a041c06f813f030e194c4fd819b0792136c22c80ef16aa12c40a38b9d1dd243b45c88ba500ee217c158413f81be041c016865314522db44fd81871dba06cc0b883c910d621b44388231121221e447e88610a1e079c0e784a509622d5410a8b2f043a2e740af80c90bb63b6c09f80f700de14d45d2421d965e15f48768ee9174a096c16e907d172108560fe89ad135628a426f82ef21ae05fc24c867d07de085423180db15ce167c2e585e10bd608665d2825d172108565148b9d08c603242ed917f15cd073e76e886d10f206cc0c38653041203245ce90ed1dd22e9416e81cf1721079e1568277010d036e06d80e3201e41120bfc1fd09be4252083c02d020e037c22f817f03cd083623284bc83cf2b045b69159032d05fe23281b908ce06ec109823b08a22e745d28ae703ce2d542e7810d045619cc3a08b910e4a2c22083c0df0ca605fc0168689170628a46c68fa30c8a2b0443d860f037608e44378ba51f3e3b745ce8b6d0a22173c6d08b910f1e096c0834203878e2b8a0f3cb6d15822e7459781bb09de119c1dd84cd174a096c0778ae715660a0448888b3070105fe0bf845f005a037c0bf8da9033728a4560819b08b22d520cdc1f30c8a12c4141417f81be194c01682af16da05fc11d8a4d216e2e745d28b91123206340cbc46516a905fe0b8925302bf2e74514815f172105c65148d9d1581057e0d98842820f17c471f40df976200b60168107033605fc0cb80df03e6200443b812102be008c0b891dd03ce30bc4fc41e7805a2cb20b8d159005a2daa06fc15f005a041c0cd817f03ce008c06f84bd157e08dc0b889f9079213a4814866b1c1a0e5490f4171833600b40cb810702fe12f40f380df16fe080c1068b6b02e22cb2101c23709d638945bf84c716d5057e0cb802d0336079c06f845104762dfc5cc81f502be42dc5c7419b832e037c0f3822d005a066c8ac8f5116d5066e0168abe832f041c0168b5282e30f740fa84b11259051e0648cf31db5041e06f845701be079c32a802d020e0b245b58813045a087455f89f903e63b4c0da8885028e2e64769888710c206d476d829d042a03bc5968ba309c234220a3c6950bfa3ba48768b8f1746190c298883d052d041e0168b6b05d2079c0168107028e05dc0a9c9f9157e0f24578414781be00b40dc82371f6219cc347822b01de2dfc4fc8b9903ea3f947e88eda820f079c06f802d08a208ec5268fab07f642dc009866d0ce6172c0838689157e2e645d18b8f1da615c432185110a62220c10c8884820f08ec32a869b0372080c083822b03f6051c0a9814d03de065c0cd842508521184012873f234205c2174c1e7005a2dac06f822d005a08744fc8abf07923b4c2678888843b037c11684510476293485b802d0bfa2afc5cc8ba3171e1a540f98ed3036a133c2988643111608743148b2d0fda120a172c5e10bd62e8c0f18b8e859312ac5bf42878ed64412116c2371fdd089e1ab842306b108361138b5b099a2c820a5c3bb0792276209cc0fd0a62174c82b40df805a289c0a5802d027208b40bf82c9041a21dc090828701be2afa143c1390296008c8ee4283951e3e0c4004139805a04e4175822d9ea2052a06fcd8d01be2c82106c1870d123e8c10681f3155d04e6322814b03ce00b434484e9038a08b45bf8fa30c1e21f42878861050627e41e48ecd0ce219f4340823301de3b6c5cc82a71dd2167c5c780bd02710a0e11c8da2845b13a43fe81c523fe0fb414190bf0aad052e016814b08d9086648188fb0a961e9c2c5414b805a052c51341e38ba60a1a0a5c14b005a0ba20a5c02d05ca061c32281e7005a08b41768275204a08640f182390fda2bcc25b8b6b165a052c0d9909f099a0f6c21e42ed84320e540f1422d89c6061c0f3802d04ea08e41168b6b165a47a42668dbd084a10640a5422d83c60864409839f045a2aaa175cabf1b1a2dfa174cabf1b3a)))) (q (q (ReplayFast.packedGroup 6 0x283c56087f303a6008c01b809509da207c6198162806f3cc44ac823d0bd2194c157868d007a1fcc0e9921d098a1ddc2d7829915360eec55b8ab510822ae2018c027001200843ee853903423494346865312b23cc401e823d055e05740b3825f20ba10944d2402780120084016802708be00c422c828480632aec3298a23175609b40638f51006e253c22c8030806f132c2688b1c804f00840168027175600dc2328284806f2aec2328b670fe6008c40f877700e207cc0da8ed31106221444388d11196243401b85af0f0e2dec5a78b9f0ac23e9c76b87b90cc646da01bc1f300522ca2013c0090ca600840168053175601c401380c7050a0204018c06d1445009e0f986530d2e1fcc0e48071004e12ac259803716ce09e44ce8a23102616bc90e8885110e2ca43bb88a310de232c45883bb00621f5c3ed905f173e04e415580d880630ff42cd872308c62b8405782810c3e0dfc1c0843905720adc84f80f902e601cc05f402796ce023c3ed87d7011a01c432980c701021a5c3f981c907fa07cc7698883024221e446f820f017a00c42808b7b07662674213842b0836200c06a84ed058e410440481e505c2009a06ac695104232b47548e5f1d6a20247cd83c3123e09341f186e304c6079438285070e9624ca047cb6708c6166c04680710ca6031c040817d0fe607cc7698883024221e446f820f0a0202f41d9800316f6023c27680d50ce21a3c40f8b95073a030c7e78227010d0356769812111be14041d980c703e6220c43c820f017a00f4353823d055e2e547e7808701aa202440881e51a360b8411340d5903e1fec1ce8f7f0e761bdc1ab408f8fe6194c34b8b150662208411e870f0ce2202440888ef0d4607942f4815105c24642046c653018e01c43f9808d16ce1f6c04740c78d0a1a2c35386a31fd62e52047c1f31da6220c090887911be083c05e850107660f244fa82af172a45547e78087096e10ac1ae408d8fe64874691881300e2194c34b81c90b361fec04686850d1e2e540618b6703e63b4c441812110f2237c7e7820f0a02021c05e83b3011d030e3f98653033a1252047c4b706ba0d6413882f505ee0452046c5af1026194c01e86a70d461efc16c40819eb2253c50a4071898a132c2678d2316b1014e010802d1575012624c81ff093d002602480090042085c5d88abd03a607cc26280530ac2117c5b44053878e0202024cbb10042002411f8217157a012425e8a2516fa2d4404f84cb030a12b40908e2516d2237c22e84e7158a1402024cabd03e6085c3f981d31ea2120c2628b69165600a61dd8560801302343ee864d00422ec455e84590fe62da4403846308ca133c769823f144a048446f80090b5e0afc101850080133b4c44288cb099e2b145958ae31e260a0430f8439001205f459f4021805200b4010823712b201245d54021805a00840148053011e031c32980fb00e2117422c82bd170628a45738b5503ea01d406a8185039a1a2c4388b9d1e6223f48768ee90b960862038c0c701f605c45c18a2916da07d41e481b3098e140446f88e111c6231c43c886f01863f946838b55173a01c45c840fb93f6031e19980c70d1a180434e87f31e0603ec01181d3103e088411287550b7a1a0a07dc68d0fe6025478186010ca61a743ee84630b3628343669097044a05a2063c4eb03a60cc43ee84630f0a28342cd408f805a0084014805313ea288c0478b2916f613241dc80c716f607d401b81b30a022384471887910de3f9468380d9972a3ba45c5408f9446023c063cb6704de2eaa047c3c916f607d401b86530366131c5d585010fe613ac47088e3104221e443786711fca341c3518b950bd62e2a02ed2491dbd014e6258053046e25645d54053989628a4029808f06663cc42e58c4b079201745ce868b0192031c5aa84b1030a051c104825701de21dc43d887d1722136c778890910de24145b68ba5213e15c42c740c798962e740648f310b961f7429c8d2502fa143c105886d08c6073403a8ae680bb0f2462589ab1e62172c346860103fa194c34e89551dd201748768b91174a01dc32385310a9a2d542588185052a0734063886b10e2021c48488fd10c2087412e854f027a137c1778ae70e4603bc77783cb100e0ea438d8952811f312c4fd405398962eaa014c029011a2ec40108053011e11940118ecd16d103467cc82c6811f0b8c5b44053857e014c2328255020e2df45958b51098e0f7428088df118e10e4140808080a7023c15f802101a2275c5be8a2503ea131c0d9850111be238447188c710f221bc7f280531a0e2e5c5a88071171903460108245011e0afc3f984eb0a16004c5be89a11742131c0f585d71c4a002c0068e31160212f2047c02113ed02360168ba680bb1fd47ce8815038d00a66258bb0804300a411c8959005a00840148bab047206ec6258b1524a62564275805d172901b60c28b4e80bb1fcc7818671103e1ddc58a84c512b200dc5c58b9f165217341dd87ee805300a45d84053898e030a014c021005a1fcc8129245174e180432680290046074c76684eb16d2131425e82bf0d3a2df402e8a250372119c11a805302be37aa02ecb2b16a20eec07d40298c9a1fcc3ee846308b2201c5b480291a02180481282bf248a1a745be8ac503ea131c61c8501017a238443c8f8702fa184c30c866f0ce2142429486f5103e) (q (ReplayFast.packedGroup 6 0x1b2438b8463184d041e3648c2682071a746c54101a01e08ca064c0c91b0d01a611b806881f7000c5f140f781ee33a40938cf081f30d640f640f7825604c46a040f18856008a074ccbb1962182c60940c98256341202bc165072a0f5a01dc6ef00760a9402b854511da441a02dc05b0191031e2b180c681b307a412240d58dfa0d0c68640cf806a251c28a40c9829a0262063c70f05ae3fc205fc6dd0b12033a05eca5914f203f45194077936e27f403b8a3c816b191454740af860a0f62047c6730ce213ac04740ab87760f244dd408fa05e2082034c1b900d102364db89fd1482254451e408181e603d452d407f946628c42888a3480e7021c3b28a7a80430c1401086490d1a3cc44ac82af02ba059c1828d59214a10fc78f402d8c0200b2038cd21024a364202ec41524820172037c23909d60434809406d847209d2034c2931f61019e00d821e80bb204c08140538b12052201ec06f153900de2658832806333b44a4812b161900b6055904680433ca409d4009804200b40048ba8804300dc00480310042256401e823702ee08ec164815316d500f60108959007a048c11e8009006e0b2479885cb0d1a19240188b7f16d6131c236805317320f240334053934e2ecc3248ee921da01c400980490246052c28088e510c22cb45138ba30ef22e3a024c4eb004d00f6004803700422564798868d0c9200c45bf8b6b03ea27e411c85ef0be2059c0ae8a05157e3da4441887908da097c5cc868b1f9e3e1c043817d00d2099201bc03700122eca01bc05d024600240108031006e1294156803d1e62172c0298b6b165a08b455f81f31da627ac44380c9121a0b945cc403d90262564346864909c2120c01e817f05de3bac8fc87f9024608f402482c7033e0402033c68b019201b42804037806e0174091802100620024029822d0012048c018814b16d62afc9078af080a7204c4ac868d047a014c05a403780ba00c40108009006e35dc55f81f316d6133c254405d80ba00844ac823b001227e202ec009004200c401e8f3112b21a3402e8273047a2afc2f480731da6221c4868b2d174646cc5cc405d92b23cc42f78053047900f64ac8037047627e201bc4e11dd61e1c009881312b23cc434686490c021a5c01b8273047a00f40b3815102ba061c69a843f08da097c3338087034609646ac403792b23cc42f780370479014e0fe868d0c02204c2718e6900ba11b434b868d0c0207f440986830aea15dc27189b30a1a1924029900f004a40640338f0521ee01c63ef8520806f137c0fe868d102614344d984df1aee07f434686490c021a5c40980370d06014c2bb900f208a06640384073806200245b5407187de401a01bcecb006d01862128068806f204c27081a91e9e1272018c02d00122ea40108061001200dc01840538342148a018c03100421924030800912b20abc11e8053176501a62138538806300840308031001200de5d986490d1a1a8c6d084e5038a1ff401b8ecd1aa647fc01180270fbe03c201bc7fd0a1500c6004806900620084030803712b208f403880538ffa139c029882080e3002401b89f9157e07cc5c08b9b0792132c0c4406d91c2239c43c81910ffe082201bc0210d1a19243518ff91f5617a4004803700d33d445d94037801201845cc8a27006e2e8c5c78bb3110e139c36b919480c300240168ba900122cb40108061001201a2030c06100421a343248009157e07cc35182af05ca27e4488888b185d01860048b2d004200240308069838a2ecc3fe84e91d9a294c340881122e208ca030c0210d1a19240048abf1732134425d89f90d463eac2f48a2705562e8a02cd01d03c5014e22b8022806f2dfc04f8abe806300241644029879e021a013c0e91f5d00865d680098052117c0108009004e00a401880530fb21f543ee80370fee1a344ac8f31047a05742f781670bd2018422e8f5122aa033425e82bd00b20d7417e4061965e28a45ce82ab1749014e13687dd006e07cc3468b55030228a40c289591e6200f411e85ef17222e74323868b1b4d00c60138009004200c4014404d8892311201bc45f0d1a116401b8a0715462a6c0c283bb1582074c7a88f031e621314558823d0bde04fc3458ab6806f09b456040318fee194c29c8d25009a25647988807047a17bc7c040298012009c0108029006200dc5b681f30d1a185c3f981d300463c0c0308a1b103e02547d58069098a1f54619905f13c20b0458c4037806e133c0f9868d0c2e014c5aa84b10ac20f244fd40538d1a3eaa01bced3110e243426781f30d1a185c3f980231e06018450d881f012a3eac3ea803700a612c415e898713be16bc82f82e716262d2c77481e31685014e2678560806f0f248f48961186500c65608a1b0faa1fcc34686170046207c3bb81d3098a0a647d580951e0601844b989cb1866417c1e48a9b157214042e880f711be2adc4848ee91b122ad2014c009004e008401b80310d1a00a45b68ed3110a21bc01e8b5514520614029402986661a3430086530d2e1fcc0e980231e060254798803d098a207c11e85e902ba0abc0b38a0f22aa058c61984ed04c200a45998a1704d62d82014c02900da05f48a98f2306ae130c03f406d9da622144378693056606f450f402983e62d0c59284b10051014e5148693172100de018802700120ccc34686530042256401e823d055e) (ReplayFast.packedGroup 6 0x29ca094c00102520c2418b8c96825332341868cb681a7034c0b78135025233ba079c3b901e5034e09680d280cb02a40328024826b04d40ba816e8303324c64a8682826b05d409a41398e1e04e209bc5b30af504be0f08244825304bc0948ce6825b04b410d40d39a8604dc0c040c18d3611042248f990182072201ac035051623d4429800901a5088e34c85b6843b002425a421b82ea350c0928d6a838f103c10f41858dce2f42089c1c7022504561828184810f045404340ff81fe021a090c121010d073e0e78086818f031c04340ef81de021a10cc3050c41085e182912a8393072404340db81b6021a06fc30501bd05fe0bf8086823f047c04341df860a077a10ac3051f21084e1828f28841f0c14414420d860a43aa105c3051e2d037606e808684130c1489f4207860a4522101c3052105080618290e483ff0c1482641fd860a24820fdc3051e3907e63b4808683eb0d3c04341f38686021a0f6c30504f907ae19f808683cf0d2c04341e5866e021a0f1c341010d038e071808683b30cbc04341d5860a0f5206bc0d7010d03860708086835326f41ee89be82731d640d44121827204820e7c1390aa503be09c80ee820304e408041cd82720ad2024c1390091072609c828681b704e406d41c782723e72047c139011d009e09c802682d304e40b441c582723ada06ec13901b9070609c81c0838704e481e41bf8272417a0dec1391ef106de09c8952836b04e47cd41a982721b62012c1390049060e8e58a7a828f051c0c18329065a356a081c1390c7e040c1118efa8323323c7fa8c0e830f0d0415d9146830b04e4498876f0da61d3415a41839cd60c9c6bc41778272342c0a2c00912d904ee35e90d8827300244b8412b8b323c32090c2531a7904460048a38807b00f40db8ceb1a2504160888104823b1b9c09d4115a1ba434c1ae40ff825639da05ac657016903be8fc8200818f0a8c1ae40b58fea3fea050c39d02ed020631a8080804300dc010409f80c210c204dd2390141023e3ac8114810318ac08e40798632266a039c145207501b62c481828027045c009904280c3002401b8a8480bb3704751860b1d4d00de0048061006e065c0118081094a12f40398a8703a641042d784c50eee01b453d8a6714be0eec03c8a011f56293409c868d00ba29dc3928467148901e6280865911c606e443785e91e6202d4541406d806e12f40cb806100da28da030c9c9032e00dc25e8061094a01cc51b8a8703a616bc26280ab0a02237c090907514bd01ce0cb8037097a3d44535406198962a1a01bc1b500c2256401b90b7032e2a1c0d48723201217a4781867120821ddc02eca8314ee2a0432185310b9a23dc7ec403780e6018402e8197150e06a42328f030ce2410458a90090ca6256410980370f0e03fa01bc9630e6a29bc54189c9140200dc5224073810212dc0398773032e018454385af01560612030c05d094a018411d8a8700f211645008a6f0136027c09088df0a020f1c0634079832e2a1c0d4872301021fcc030823b00ba06d42528f51096e16bc691921d00e613143bb8a0114d6297c0c385010cb2237c47281b90242250490487bb01de17647788a7680c30174109823d08ca2a1a02ec05d150e018451b90090bd242dc0cb81a90fe63c0c338881f0ff601e43c686bf08c61cea030ca8700ba28dc0cb827508ca018203cc4eb011e01e4353405d80ba08e451b405d950e017451b823700c3065c03081a9094a27245378a83140219141e4845914d6131c0c8850114ee238c39a886f03aa291202ec4b7032e01740d541b5810229ea0cfc465047904e62f883fa81eb2edc0018bc4818f118c52240818012067c040820d0319020654481bd0d1e067c32a86a30b9643b47d58ee91ea2204c04089c1138a271c4de87f30b5e06d4063813901fa06fa040ca891ea206f40cf865521da129407a8a7f14d216bc1e481b5099e0204444821a81eb2a240de868f033e195435185cb1dd203d44098f51031a1fcc53b8a6b036a0a5c0dfc665203d06f6347819f1f6228da0cfc19f055e194c0c641b980122a020d5c009146d06a6213859a83470ef43be8290833f0024500819f034300244e4419f831a065c34786530d461a9c11e82a71dd2312c25283c90336067c0c8800914d5067e0048a6e8337002453b4199801228020cbc009151106460d984c7048d06360048a8681e703cc6c1418b801228c20c4c009138104ce6488bc502662f820c3c00907860eec523418587aa384a09ac12f026a338a0c0c1331a7d01160078045049105e6302880f02ee2082017c373005d04f63c3801304a604f20bbc69b103602da04bc17907e5005600a809682e30b4c8cf40fb81f632320b5c4630045058e22e84ec81ef0cdc8a5407181ee01c20afc0ad02aa430a098c0ad066e423205bc683058602dc3c840c981923832063c009137502660988e9c80b7010406385630bee026402d853c82a71fcc8208393104105460048a84829b1bdc767414b82963ae42a48d2a819f0294067414b8a861514697414988ca1fa2089c6010225007e1ad801e828f3af4730832b1ae104fe0ae86710d4504f61ce8026817f291452f828114d5028e0518125017d04ee2c480ce82631e9c74d407180e235a2095d189051e047a093c5e90595048e1e38a44811b0234515410fa39a0ee41db89b6821b))) (q (q (ReplayFast.packedGroup 6 0x11c0198bd9082e00043038cab02e600d4601806518ea0aa45af40358496029c4cc80550c9500ce0038013199e004401d80011936018465d830903ea337c3738c1f0072150412785b91806266445589390a2a160466a85630066336a003c011000e18cc3158a9303c615ac0ab885c802700342a08013191e303c1fe80ea80270044030801301d200d4015815d186900ae12786070c6618ac2b38565041200aa01ac6010069004e008803b00020034127830900d6004c7b586070c6618ac015856702ba089a01dc0071c8d004e006806b002500d61e489f48057022406e40138c0200248ec4011802218040048a82802318ac31980110ad61bdc00680070a8200ec0098541000e00343158633002215ac37b8567006a0644168806101d20ff4020802b00be076400080570e8e02940b3806d07ae305c5e6835f040a44a44e488ad024a236c5fd821d003211dc65e403b806a064403080e917d20104015803b00bd01068b081f3062a000201ac3b300810046006801101aa002401a8191008301040018be880a3018407d40418322000c009401180121804541800d00c200ac2a0805f0076004c003805f14f600442c485630f4e332201dcccf17d2014c3738589000601e40c881d9000100ae004803501d2017c015832d17d100d63008a82805703a402f832d00272f6c3058be4801b01840098b0b002601040b8803b001a032c04280131b0200d40288091011602c401540518c56004c6c08635100e0b4c238402b8f56310a009c0610c5618cc2b586f723ea032c009862b0c6615ac006803b0c02021416a8009044e4762009c02b0c5618cc2b586f70ace032c01d80128057018431586330ad6032c003802b00860142042c601181e32345f081911936103c1028a6280a30c7c68d80850cf619e430286070e9e4594250402b8c5618cc2b5831f00c2032c006803b01f200ac02880858c0e18141fc811680a3181437b82d502421ca4238846b00a208ec7b5405188be09fa009c1ed00a20852006c6010c0e480c01d8007049e19ec33c86050c0e18cc31a86370c56004c2b585670dee083c16881eb03b207cc13d80010016003402b816707ae02ec18f80ef0482179408d811d093e009c1fc812f071e114c0428caf182a071c662412f831e1c541d8411d863e0e4c0c7872908d6110426c811783c2019c0c440ef8cf619dc31b81ef0bea045c8bd8393046502ee0b383d70cf619e411e817f01763ff423440bb8c0a181c1fc86350c6e1aac00c845308d1015e2a08bdd188630ec61a8c05014a081408e40138082360416780130c6a18ac52e847080270104167827b0d7a19ec0fe81d90cee00ec12786070116009405d8d4b0c6618ac6c0856500ae018433c81650c0a18d431b83d7179e004c077882707f2114c0428caf182a327c200821e807718cc315881900762a4c0f181fd0ad500ee02386330c5600ec0ca856a80770b4c01d40cf848a310c61687ab188100ee319862b1b0215940ac800710ba079c8d88f6b005718046078c8d032200aa01ac601196a306466d8cc9081e1132019c7ab19bd00ae64d840f169d001e00381870bda19dc319866d0c5600d42d286fd005615ac16982168057018401d802b006500d60308007030e17b42cc8035040e0b440674035830e166403080070bda18cc315856b006a033e0988128806b0b3c057402b80562f8c1848be080570c541858c8c800f001c06586770cda00ac2d286010c0a001c6c980cf008600042be8bdd1876312460280a50069001e33b866d0056169412786050392061c2f585ed0a8218cc3158bad08ca1ca4003856a819f19dc336802b0b4a093c30281c9030e17ac2f686330c56033c097856b0e522eb2067c1870bda17ac12281cb048219dc336802b0b4a07cc30280610afa19e43008607019e364c0c28009015607840bf83f9003606266098cbb081232720c2cc0f191e326c6468be1081e081442d40cf80b60912015c1870bd6093c30386330c56011c0e7802b011615ac0ca805b88ca2eb2015c1e5000207d40c385eb0bda15f42a086010c0e09148fb8007188630ec6028bbd0dce00ac28a88f312760612003c245187615f412786010c0e010402d81a51882301437080390a2a23ac7908007019e07d409881e30b72310c0008c2d13322fb2067cc3b0afa19dc33685a517ba01840218c35000208140674007800e018401741878cee18cc336862b0b3a167c2b38565041207d2017c6010c6618ac5ee8c35065a0c541908c43000230b437e80731a5a0e1c5de8bed024a00bc01dc2d1015d00be5de8c3b0c6618ac620856b0a8e0622003c60110ba15f401d80470262001c0ff800107be1bf45f68c3b00c230d41848c2d152603540c38c41177a00bc612403b80c230840eb8219186a000418d803b1859086610d8c3483af08a4003c131000e310a01dc85d0b3218041ef857d0cf619e433b866d03ae02b41c4835f070608645de8c3f18763084623803b1849025e402863f088a025a114cc4318420ca461a4227987630143058c4884370c3c61041e18012299a096c00903c204b2022c0470089084687480c48287050c30e406584a2019209cc253027101161fe8044816f0e7405b41798ff205e202dc2d700b5041e38b810683c3144453e41758ce2084209ac68d006e454c4d491a51e463564043412d8012) (ReplayFast.packedGroup 6 0x4432982af0fe600dc2e585f10a4a00747818671146e06c40148a57001a00bc9048a7100b229e2017d18f025900a670784ff1c4d007632982af0536004400380370d3e05744d280f9017210ac003920d004605e48204017831629d444089fe8023194c157829b000e194c00e8f3120121a8c0b0814f02b608e433786711f2e41040a980110bce0b1409d87e9006e200c22c842b08c642e4276801f0c4a14dc09040118ca6007435186711f2e41043429009047205841fd8f31055e001c3e581450fe600dc2928803002e00a421582cd08d2137400480110336019c0a5401183c205bc0cd819900f6004452140179e62194c351867120821e0c00b4029806e40240ad801f0eb2200c0b083fb1e6206f4014861b034e00240f08a45007a1eb43d98ec11cda102c6e540298052051c3d98268803b17a40b38f030ce241044ac85f1002f001c3bb8653055e1f2c0048a7b0012066c54181f7122624242e681b8800f051432980370b36005c157829b003a001c017867120821fec0a980330d5242dc0934033805e19c400381530b361a343378037028a005c32982af053600743f981610476059c0a782390066179c004819914f628dc5408a5f030615c40d881ac806734c4004819b140200245228a7b23d601ec2ec8d32805f001c00b865315923c0a003c037028a166c00b8653055e0a6c00e87f3000e410433881c500463c0c3518d1702ba00fc4d286f7235a002454180090246002402e879523d63a92003c037028a166c00b8653055e0a6c00e802f018a03e40a686f7000e494c7fc816908b2105c0ba80d109d900be2cd870f006e051400b8653055e0a6c00e87f3005e053437b81c5007605a2017c653002e0abc14d8037134a00bc58a813f1f2d00be2cd8145006e194c00b82af05362694056802f0e5e1d6400e870f141a1c8c40d839d19ca01443c684e31ea229342f4846920121a8c04f81430cde1a140be85c50a5e002401c8033145e00d45414033944600cc4ff4039801229ea01ac0090c8a07444368efd23d63f9a019c5d911f100be38787f302d206d4047401d8fe6118c16a82db0e561cc401181d3134a031401981cc802f166c0a287f30ca600dc34d8035005e00e423182d50e561cc422e8169036a073402681c3008a18147cc83f3012e005c00e853f011e43b4020404d8eb21d3406240458b5e05142cd80390e561cc40e6816905aa00bc329803703861e347cc90ed0922010614d80c4807300bc01a859b0ca600dc01c846508be0a3482087fb00a23b3c7bf814d0b5e1afc36089a5018a1e3410190ed018e01140f04039805e00d42cd87f30ca600dc01c8f9720821fec0288ecf1efe05342d78f510d7e1b044d280c50f1a05dc056849121da3b1c04f4039805e00d42cd81450ca600dc33886790d02204c4088f030d4600e432986711e06204440986810cf200bc01a859b028a00dc34d881b00a60154020804c80ab1a6c14d86f101be3df40609097044a13b2029c6711e0613ac11e4051806e3e5c8208ecf1efe053435f80c5073a0842027c2250479013610884ed0dee0132020c69b09d6089410890970dee073201cc3311efe05344d280c504220e7c10580ad0f0e17cc0718101047900be01a859b0fe6194c16d8039033a1bd401786710cfa1a041468f0307ae02bc11e86530d46051427584d3066217cc1ca85a51dbe036a01cc59b05b600d40a287f30ca605a455283d70ff61c4c27586710cea3c0c0ee823c806b166c0a281c50e6a00bc3f9859b0e5e1ca40a281c502d2073401d87350c36194c774829b006e031407c80070072116420b8f0301a205d401a403b873a3c0404780b30af100e62cd8145038a1cd43978169005e1ca40e6861b0ca63ba414d87f3006e00cc062800708b2119420b80d1047a312c01ac009021e29bc00480bf19fd00ce056808e805f054c1eb402b82560a6a009cc9d18a610146094011a03606c40d5400d801202f403f8a5701fa04b2003d1b10486166a002c0090f9625b45008a6b150606f40d9901b03c1000e38091f480030184003804f000615640ca82d50852105c0fd8039000200146458c8d00120032002c601000e40ec00182d503f6013c0ca8429082e000407082d51ed5000600381fb002600042ac80390c023eec0278703049e181c076805106a200140b6810523c6322c6078be119321d24495400580a23dac6078be1026608144e44003800e180481d86330c56000c10981fb08c20b4c00881410ada00bc2f582448007001c300802b0ab600e41698f3d000a00cc01a8c9319a2000c3d88be707be335a01ac601000e40ec169804f0ab600d403e8039049e19ec303803b07be010c7dc802501123ba406c403b80761eac3db8cd2807732443d48c968073180481d86770c6619b4315807303c6168a01ac6010c6618ac61e8c410f6e1ea46168073188500ce33681e908ca47445d6402b800e1c0c300903b0c6618ac0a0856d0bda17ac0158f3d235a016c1228c05177a2f7461a8205148a272403a8a008057001c300903b0c6618ac2b685eb0bda16541668bad08ce033a009c1e5008603b2008c6330c5617b4049400d8cf619e40f28001094211e45374007801a10a4006842b0022001c0098033005605746244033800e004c008803b0002326c006806119760c240fa8cdf00d6333c2828c1f0072)) (q (ReplayFast.packedGroup 6 0x3400083d702d64104162813b1f2e075400387f3006e1a6c0058019001e00440348009044a000c336868f0d1a007431f810d0fd2012c780806b0542007a008c16307ad003e003800d00020f5c0b5904102760b140058c4b0049002e4ac84630fd1002632980070fe61a6c7cb9041044a088409d8119117d000e006823d00020f5c00381450d361cd423181d300460054110904102760b1404087e9016a1a340db4001801a001c0a28653006e002c000866d0ce21a3c82080030fae1f6c16381bf08561fcc34d89a5018a013410880ad05423c046258f5101ce1c64007846522b9000e000867120823e5c346866d0016003400387f30ca600dc34d810700222c2c001820d2362047c1ce8f010036005c0d040038012000a00bc0d30d3e00c2001c00b000219c4820868d0ca6041c01b800301f23e5c1ce8f010d361fcc006866d00361a3c008903b000e02ac00b8c4b00420096233823c804306ac52f80f31391006e1ce85c10166018a00bc1e101f21b444018b0b0036348400b8d6880070004346800b000e00446a287010ce21a3c339800d028a00dc023813101ce1284054800316161174233802123d2019c04c4021804a0784004801b019206a470b40118016000433890410d1a194c0838f970d1e00340038037134a031402680ad21863b1c1508ce5073a08447a8829f100624a416f91e900562b3a000c00b000e051432980370d46000400889a5018a02b40148021009a03144d2869b0fae1f6c0df82c7005d00860168137004100be1088d2304c2164c161402d8052002c01b8011018a269400086530d46164c010402b91921e9c6df8e5708163a6a014c00b006e004406289a5015a3c0c00687f3104a48748208811060613ac013c19f00450046003842b0512001c32987f3085600043518f03001a004411181dd0029004600680010022002c01b8007004e03e40a28f030e0210ac8d88467004a194c003842b001600dc00680010022009c07c87010d360b143f480230059009e21580b9004302840e94011800e10ac38080011e06002c0068145006e1a6c00880f90eb204f4162878d0fd2033438c8467002a044a00bce9d1d3636440518e96802b013c0e94011800e10ac32986a31e06003434d91b10b26119c0e980230d06088411e40039006001a000c00b000e051401b86050326000c3798083027247d4026812900d600040a64003800e00442158002802319e433d8677001600440c087a7192d00460c9800b006e031400686791f2e0e748f4400b8022002c329802a8023194c876829a8017005c329801d0d46004401b869b0016243c14d8591002a1194146802103a500563298007003a005c005829b1dd2200c351800d0d36005404e8009004e00a438f846912520a9c0464029813a200c22c8d01125227f40888a3d136e068c5204027803a3c0c32987f3033a00340a28024802b194c00e86a3028a001c00b80370022002c487829b0b223ba44018f030fe606740068463002a0096024823c802b003401283311a4615743c8801505bd00960508288804302dc820400b8016007633880c32081002e003842b0022010c00b8653001a3c0c351800b0faa437414d80cd1dd216542c884670d8608f478181450fe6194c34d810300460394025903e80173c0c32986a3000e2c2c215801700221fcc0ce800d0f96051401b869b0536364c77481f90b221b244078683039a1e3408481f104420e9c2d784c5004a14fc005919f08ce00742d7800d0fe600dc01040258b5e003400387cb0fe600dc34d87bd003a00864ef80711696273414b8b42803b008400e89b500e2129c50c402193ea01c42538b7a803b22044e589cd00e1005e00386010c0a005c215920c802f064c3298007028a099c00687f3033a19b4781871b06a20a6c329866d0d463ba48fa8081085a11947b080f51252002403b40118ca61fcc0ce8114801b003432982af0536004400380370d361a3479887dd1ff23eac00e85e90046008409a80f92082021c3ac809a801b194c157829b0022001c01b800d189608e403781bb1e0619c482082c502761fa4215804d0421003632982af0536004401b800d002e2694062801d0ce23e5c1ce9040803b194c781815d0d45005e0068007028a1c040138017073a03c48204017800e194c157829b002200dc07c842b000e46c4233801d0be205740ac800d028a001c3808027098a194c157903b0b5e00443e58037100600240338e2903c219fc0148547002d00760068145000e1c0401391b1098a194c157903b0b5e0a6c00887cb006e40240aa85690012078403380171006052c75e8e990f563aea006c653055e0a6c0088007028a00dc00e800d149a17a4351866f0ce219cc08590410f061dfc0de81a7005e13b41088d45006603e402381df01ae00940e0817a8067084407b86d1040205b416980fe805f051400686530bd21a8c33890410f06001c3bf81bd0cde042c342866d20122934157829b00221f2c3f980370d363d4414f880308d200bc6a28b0b02ea391c0b685c10c7e06bc00481e11402406c541402f934a03140af82de801b007400387f3001a117c276921d058a04ec0a4400d80120074262800d1401007632982af0536004400380371f2e348c0e9881108560842006c653055e00343518671146e1fcc0d88a7b0372297c0c19090801b) (ReplayFast.packedGroup 3 0x151031a065c000800d000e051400583d7000605ac820877f0f0606f4004800503c1002600381450fe61a3404a87d5037d0016006800100160f5c22e81450006194c0b590410efe001c3c181bd1f2e1fcc00280090ae61f0c0ed822280130014006800100160f5c23381450006194c0b590410efe001c3c181bd034e1fcc16680370012088c00a90b0800b002c0018653000200341eb800708ce11740b590410efe1e0c35186850009002e000800d000e05140a9867100463c0c3ed8049004d002600980091822102c628400988020ffc60440038ca6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27658 : (runProg 6 (evenMask 217) (s27658,get4 s27658 0) p27658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h32 h56 h64 h78 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have good : Claims4 f s27658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z3087 92),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1313,Z6158,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z165,Z3460,Z165,Z165⟩,⟨Z941,(R (R (R Z5176 u62 62) u78 78) u126 126),Z941,Z941⟩,⟨Z1487,Z6426,Z1487,Z1487⟩,⟨(R u109 Z2327 109),Z7552,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z323,Z3671,Z323,Z323⟩,⟨Z1093,(R (R Z5486 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u32 (R (R Z1646 u16 16) u28 28) 32),(R Z6767 u16 16),(R u32 (R (R Z1646 u16 16) u28 28) 32),(R u32 (R (R Z1646 u16 16) u28 28) 32)⟩,(R u113 Z2557 113)⟩,⟨⟨Z466,(R (R Z4414 u62 62) u126 126),Z466,Z466⟩,⟨Z1173,(R (R Z5751 u60 60) u63 63),Z1173,Z1173⟩,⟨Z1955,(R Z7053 u16 16),Z1955,Z1955⟩,Z2828⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z753,(R (R Z5040 u62 62) u126 126),Z753,Z753⟩,⟨Z1342,(R Z6234 u16 16),Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R Z7350 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z194,Z3505,Z194,Z194⟩,⟨Z989,(R Z5244 u60 60),Z989,Z989⟩,⟨Z1517,Z6506,Z1517,Z1517⟩,⟨Z2479,Z7658,Z2479,Z2479⟩⟩,⟨⟨Z351,Z3724,Z351,Z351⟩,⟨Z1109,(R Z5539 u60 60),Z1109,Z1109⟩,⟨Z1774,Z6820,Z1774,Z1774⟩,Z2626⟩,⟨⟨Z505,(R (R (R Z4702 u48 48) u62 62) u126 126),Z505,Z505⟩,⟨Z1191,(R (R (R Z5845 u48 48) u62 62) u126 126),Z1191,Z1191⟩,⟨Z1992,(R Z7176 u16 16),Z1992,Z1992⟩,(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5081 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u92 Z1387 92),(R Z6274 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2242,(R Z7386 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z256,Z3563,Z256,Z256⟩,⟨(R u92 Z1020 92),(R (R (R Z5312 u62 62) u63 63) u126 126),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6614,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2508 113),Z7787,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1133,Z5619,Z1133,Z1133⟩,⟨Z1837,Z6892,Z1837,Z1837⟩,(R Z2680 u120 120)⟩,⟨⟨(R u107 Z554 107),(R Z4759 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1215 32),Z5974,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2041,Z7234,Z2041,Z2041⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,(R Z5119 u78 78),Z907,Z907⟩,⟨(R u92 Z1453 92),Z6342,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2301 45),Z7455,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨Z1042,(R (R Z5406 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1613,Z6702,Z1613,Z1613⟩,(R u49 Z2525 49)⟩,⟨⟨Z396,(R (R Z4042 u62 62) u126 126),Z396,Z396⟩,⟨Z1149,(R (R Z5678 u62 62) u126 126),Z1149,Z1149⟩,⟨Z1880,Z6959,Z1880,Z1880⟩,Z2734⟩,⟨⟨Z602,(R (R Z4847 u62 62) u126 126),Z602,Z602⟩,⟨Z1266,Z6054,Z1266,Z1266⟩,⟨Z2077,(R Z7304 u16 16),Z2077,Z2077⟩,(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3105,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4946,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1317,Z6174,Z1317,Z1317⟩,⟨Z2155,(R Z7330 u16 16),Z2155,Z2155⟩⟩,⟨⟨Z174,Z3465,Z174,Z174⟩,⟨Z960,(R (R (R (R Z5192 u62 62) u63 63) u78 78) u126 126),Z960,Z960⟩,⟨Z1493,Z6442,Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z7597,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z332,Z3680,Z332,Z332⟩,⟨Z1097,(R (R (R Z5501 u48 48) u62 62) u126 126),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6775 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2579 49)⟩,⟨⟨Z475,(R (R Z4463 u62 62) u126 126),Z475,Z475⟩,⟨Z1178,(R (R Z5794 u62 62) u126 126),Z1178,Z1178⟩,⟨Z1962,(R Z7060 u16 16),Z1962,Z1962⟩,(R Z2834 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,(R (R (R Z5056 u62 62) u63 63) u126 126),Z767,Z767⟩,⟨(R u92 Z1347 92),(R Z6242 u16 16),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2225 43),(R Z7365 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3519,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z995,(R (R Z5256 u62 62) u126 126),Z995,Z995⟩,⟨(R u32 Z1521 32),Z6522,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2486 u128 128),Z7697,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z357,Z3763,Z357,Z357⟩,⟨Z1113,(R (R Z5575 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1780,Z6848,Z1780,Z1780⟩,Z2662⟩,⟨⟨Z509,(R (R (R Z4724 u60 60) u62 62) u126 126),Z509,Z509⟩,⟨Z1195,(R (R (R Z5860 u60 60) u62 62) u126 126),Z1195,Z1195⟩,⟨Z2006,(R Z7182 u16 16),Z2006,Z2006⟩,(R u56 Z2852 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5089 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1392 92),(R Z6286 u16 16),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2269 107),Z7402,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z262,Z3574,Z262,Z262⟩,⟨(R u92 Z1024 92),Z5344,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u32 Z1574 32),Z6634,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2512 113)⟩,⟨⟨Z384,Z3847,Z384,Z384⟩,⟨Z1137,(R (R Z5630 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1856,(R Z6919 u16 16),Z1856,Z1856⟩,(R u49 Z2694 49)⟩,⟨⟨Z559,(R (R (R Z4766 u62 62) u78 78) u126 126),Z559,Z559⟩,⟨(R u56 (R u32 Z1221 32) 56),Z5994,(R u56 (R u32 Z1221 32) 56),(R u56 (R u32 Z1221 32) 56)⟩,⟨Z2048,Z7263,Z2048,Z2048⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,(R Z5131 u78 78),Z922,Z922⟩,⟨(R (R u92 Z1460 92) u96 96),Z6370,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2312 45),Z7474,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3620,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1065,(R (R Z5429 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1617,Z6722,Z1617,Z1617⟩,(R u49 Z2529 49)⟩,⟨⟨Z400,(R (R Z4115 u62 62) u126 126),Z400,Z400⟩,⟨Z1154,(R (R (R Z5700 u48 48) u62 62) u126 126),Z1154,Z1154⟩,⟨Z1886,Z6973,Z1886,Z1886⟩,Z2770⟩,⟨⟨(R u92 Z608 92),Z4868,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1278,Z6094,Z1278,Z1278⟩,⟨Z2084,(R Z7309 u16 16),Z2084,Z2084⟩,(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3145 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z697 u16 16),(R (R Z4977 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1327,Z6190,Z1327,Z1327⟩,⟨Z2178,(R Z7338 u16 16),Z2178,Z2178⟩⟩,⟨⟨Z185,Z3491,Z185,Z185⟩,⟨Z979,Z5223,Z979,Z979⟩,⟨Z1503,Z6470,Z1503,Z1503⟩,⟨(R u109 Z2360 109),Z7634,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z336,Z3688,Z336,Z336⟩,⟨Z1101,(R Z5518 u60 60),Z1101,Z1101⟩,⟨Z1742,Z6784,Z1742,Z1742⟩,(R u113 Z2603 113)⟩,⟨⟨Z483,(R Z4512 u63 63),Z483,Z483⟩,⟨Z1182,(R (R (R Z5816 u62 62) u63 63) u126 126),Z1182,Z1182⟩,⟨Z1972,Z7109,Z1972,Z1972⟩,(R Z2838 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z775,(R Z5064 u78 78),Z775,Z775⟩,⟨Z1358,(R Z6250 u16 16),Z1358,Z1358⟩,⟨(R u107 Z2230 107),(R Z7371 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3540,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1002,(R (R Z5266 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u32 Z1531 32),Z6574,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2493 49),Z7703,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z365,Z3773,Z365,Z365⟩,⟨Z1124,(R Z5593 u48 48),Z1124,Z1124⟩,⟨(R u43 Z1789 43),Z6857,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2669⟩,⟨⟨(R u43 Z519 43),Z4737,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1200,(R (R (R (R Z5868 u48 48) u62 62) u63 63) u126 126),Z1200,Z1200⟩,⟨Z2021,Z7191,Z2021,Z2021⟩,(R u56 Z2856 56)⟩⟩,⟨⟨⟨Z87,Z3378,Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1398,Z6306,Z1398,Z1398⟩,⟨(R u107 Z2273 107),Z7414,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z270,Z3591,Z270,Z270⟩,⟨Z1028,(R Z5358 u48 48),Z1028,Z1028⟩,⟨(R u32 Z1580 32),Z6654,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2516 113)⟩,⟨⟨Z388,Z3861,Z388,Z388⟩,⟨Z1141,(R (R (R Z5645 u48 48) u62 62) u126 126),Z1141,Z1141⟩,⟨Z1866,(R Z6927 u16 16),Z1866,Z1866⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4797 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1248 u96 96),Z6007,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2053,(R Z7295 u16 16),Z2053,Z2053⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨Z148,Z3436,Z148,Z148⟩,⟨Z927,(R Z5157 u78 78),Z927,Z927⟩,⟨(R (R u92 Z1465 92) u96 96),Z6386,(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u109 Z2316 109),Z7501,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z303,Z3637,Z303,Z303⟩,⟨Z1071,(R (R Z5441 u62 62) u126 126),Z1071,Z1071⟩,⟨(R Z1621 u96 96),Z6739,(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1159,(R (R Z5723 u62 62) u126 126),Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z7003,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2783 u120 120)⟩,⟨⟨Z618,(R (R Z4881 u62 62) u126 126),Z618,Z618⟩,⟨Z1287,Z6114,Z1287,Z1287⟩,⟨Z2093,(R Z7314 u16 16),Z2093,Z2093⟩,(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z5010 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1336 92),Z6214,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2205,(R Z7345 u16 16),Z2205,Z2205⟩⟩,⟨⟨Z190,Z3498,Z190,Z190⟩,⟨Z984,(R Z5230 u48 48),Z984,Z984⟩,⟨Z1513,Z6482,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7654,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z347,Z3712,Z347,Z347⟩,⟨Z1105,(R (R Z5530 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1756,Z6797,Z1756,Z1756⟩,(R u113 Z2613 113)⟩,⟨⟨Z495,(R (R Z4644 u62 62) u126 126),Z495,Z495⟩,⟨Z1186,(R (R (R Z5835 u60 60) u62 62) u126 126),Z1186,Z1186⟩,⟨Z1985,Z7142,Z1985,Z1985⟩,(R u56 Z2844 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z812,(R Z5074 u78 78),Z812,Z812⟩,⟨(R Z1381 u28 28),(R Z6264 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2238 107),(R Z7379 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3557,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1014 u28 28),(R (R Z5296 u62 62) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6590,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2502 49),Z7777,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3813,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1128,(R Z5605 u60 60),Z1128,Z1128⟩,⟨(R u107 Z1819 107),Z6871,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2676 u120 120)⟩,⟨⟨(R u107 Z545 107),(R Z4753 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1209 32),Z5958,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,Z7218,Z2029,Z2029⟩,(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R Z5107 u78 78),Z894,Z894⟩,⟨(R u92 Z1443 92),Z6326,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2277 107),Z7430,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z277,Z3601,Z277,Z277⟩,⟨(R u92 Z1032 92),Z5384,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1609,Z6678,Z1609,Z1609⟩,(R u113 Z2521 113)⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨Z1145,Z5657,Z1145,Z1145⟩,⟨Z1875,Z6937,Z1875,Z1875⟩,(R u113 Z2720 113)⟩,⟨⟨Z592,(R Z4823 u60 60),Z592,Z592⟩,⟨(R (R Z1253 u96 96) u120 120),Z6022,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2061 56),(R Z7300 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2986⟩⟩,⟨⟨⟨Z160,Z3452,Z160,Z160⟩,⟨Z932,(R Z5165 u78 78),Z932,Z932⟩,⟨Z1471,Z6406,Z1471,Z1471⟩,⟨(R u109 Z2323 109),Z7513,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z314,Z3653,Z314,Z314⟩,⟨Z1083,Z5473,Z1083,Z1083⟩,⟨(R u32 Z1627 32),Z6758,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z446 65),Z4290,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1163,(R Z5737 u63 63),Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z7023,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2790 56)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4901 u60 60) u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1305,Z6138,Z1305,Z1305⟩,⟨(R Z2101 u120 120),(R Z7320 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 Z3093 92),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),Z4929,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1314,Z6162,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z166,Z3462,Z166,Z166⟩,⟨Z957,(R (R (R Z5181 u62 62) u78 78) u126 126),Z957,Z957⟩,⟨Z1488,Z6430,Z1488,Z1488⟩,⟨(R u109 Z2328 109),Z7569,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z328,Z3672,Z328,Z328⟩,⟨Z1094,(R Z5487 u63 63),Z1094,Z1094⟩,⟨Z1678,(R Z6768 u16 16),Z1678,Z1678⟩,(R u113 Z2558 113)⟩,⟨⟨Z470,(R (R Z4416 u62 62) u126 126),Z470,Z470⟩,⟨Z1175,(R (R (R Z5752 u62 62) u63 63) u126 126),Z1175,Z1175⟩,⟨Z1956,(R Z7056 u16 16),Z1956,Z1956⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3261 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z755,(R (R Z5045 u62 62) u126 126),Z755,Z755⟩,⟨(R u92 Z1344 92),(R Z6236 u16 16),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2222 43),(R Z7351 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3510,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z990,(R (R Z5245 u62 62) u126 126),Z990,Z990⟩,⟨Z1518,Z6510,Z1518,Z1518⟩,⟨(R Z2482 u128 128),Z7669,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨Z1110,(R (R Z5540 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1775,Z6823,Z1775,Z1775⟩,Z2628⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4704 u48 48) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1192,(R (R (R Z5850 u60 60) u62 62) u126 126),Z1192,Z1192⟩,⟨Z1993,(R Z7177 u16 16),Z1993,Z1993⟩,(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z828 u96 96),(R Z5082 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u92 Z1388 92),(R Z6278 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2244 43),(R Z7392 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z257,Z3566,Z257,Z257⟩,⟨Z1021,(R (R Z5325 u62 62) u126 126),Z1021,Z1021⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6618,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2509 113),Z7788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z381,Z3830,Z381,Z381⟩,⟨Z1134,(R (R Z5623 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1849,Z6895,Z1849,Z1849⟩,Z2681⟩,⟨⟨(R u107 Z556 107),(R Z4760 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u56 (R u32 Z1216 32) 56),Z5978,(R u56 (R u32 Z1216 32) 56),(R u56 (R u32 Z1216 32) 56)⟩,⟨Z2043,Z7239,Z2043,Z2043⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R Z5121 u78 78),Z908,Z908⟩,⟨(R u92 Z1454 92),Z6350,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2309 45),Z7456,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z292,Z3616,Z292,Z292⟩,⟨Z1044,(R (R (R Z5410 u48 48) u62 62) u126 126),Z1044,Z1044⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,(R u49 Z2526 49)⟩,⟨⟨Z397,(R (R Z4044 u62 62) u126 126),Z397,Z397⟩,⟨Z1150,(R (R Z5685 u62 62) u126 126),Z1150,Z1150⟩,⟨Z1882,Z6962,Z1882,Z1882⟩,(R u56 Z2746 56)⟩,⟨⟨(R u92 Z603 92),(R Z4854 u48 48),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1267,Z6066,Z1267,Z1267⟩,⟨Z2079,(R Z7305 u16 16),Z2079,Z2079⟩,(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3124 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z693 u16 16),(R (R Z4950 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1324,Z6178,Z1324,Z1324⟩,⟨Z2175,(R Z7332 u16 16),Z2175,Z2175⟩⟩,⟨⟨Z176,Z3467,Z176,Z176⟩,⟨Z962,(R Z5203 u48 48),Z962,Z962⟩,⟨Z1495,Z6450,Z1495,Z1495⟩,⟨(R u45 Z2338 45),Z7601,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z333,Z3683,Z333,Z333⟩,⟨Z1098,(R (R (R Z5506 u60 60) u62 62) u126 126),Z1098,Z1098⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6777 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49)⟩,⟨⟨Z477,(R (R Z4464 u62 62) u126 126),Z477,Z477⟩,⟨Z1179,(R (R Z5805 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1964,(R Z7064 u16 16),Z1964,Z1964⟩,(R Z2835 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z772,(R Z5057 u78 78),Z772,Z772⟩,⟨(R u92 Z1348 92),(R Z6244 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2226 107),(R Z7366 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3521,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z996,(R Z5257 u63 63),Z996,Z996⟩,⟨(R u32 Z1522 32),Z6526,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2490 49),Z7700,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3765,Z359,Z359⟩,⟨Z1114,(R (R (R Z5579 u48 48) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1781,Z6849,Z1781,Z1781⟩,Z2663⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4730 u62 62) u63 63) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1196,(R (R (R Z5862 u62 62) u63 63) u126 126),Z1196,Z1196⟩,⟨Z2017,(R Z7184 u16 16),Z2017,Z2017⟩,(R u56 Z2853 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1394 92),(R Z6288 u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2270 107),Z7405,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z267,Z3575,Z267,Z267⟩,⟨Z1025,Z5346,Z1025,Z1025⟩,⟨(R u32 Z1575 32),Z6638,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2513 113)⟩,⟨⟨Z385,Z3848,Z385,Z385⟩,⟨Z1138,(R (R Z5636 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1858,(R Z6920 u16 16),Z1858,Z1858⟩,(R u49 Z2700 49)⟩,⟨⟨Z565,(R (R Z4782 u62 62) u126 126),Z565,Z565⟩,⟨Z1228,Z5998,Z1228,Z1228⟩,⟨Z2049,Z7283,Z2049,Z2049⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,(R (R (R Z5136 u62 62) u78 78) u126 126),Z923,Z923⟩,⟨(R (R u92 Z1461 92) u96 96),Z6374,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u109 Z2313 109),Z7475,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3632,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1067,Z5434,Z1067,Z1067⟩,⟨Z1618,Z6725,Z1618,Z1618⟩,(R u49 Z2530 49)⟩,⟨⟨Z401,(R (R Z4116 u62 62) u126 126),Z401,Z401⟩,⟨Z1155,(R (R (R Z5705 u60 60) u62 62) u126 126),Z1155,Z1155⟩,⟨Z1887,Z6976,Z1887,Z1887⟩,Z2779⟩,⟨⟨(R u92 Z610 92),Z4869,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1279,Z6102,Z1279,Z1279⟩,⟨Z2086,(R Z7311 u16 16),Z2086,Z2086⟩,(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3147 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,(R (R Z4989 u62 62) u126 126),Z724,Z724⟩,⟨(R Z1330 u28 28),Z6198,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2202,(R Z7339 u16 16),Z2202,Z2202⟩⟩,⟨⟨Z186,Z3493,Z186,Z186⟩,⟨Z980,Z5224,Z980,Z980⟩,⟨Z1504,Z6474,Z1504,Z1504⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7639,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z340,Z3707,Z340,Z340⟩,⟨Z1102,(R (R Z5519 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,(R u113 Z2604 113)⟩,⟨⟨Z484,(R (R Z4546 u62 62) u126 126),Z484,Z484⟩,⟨Z1183,(R (R Z5821 u62 62) u126 126),Z1183,Z1183⟩,⟨Z1973,Z7112,Z1973,Z1973⟩,(R u56 Z2841 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,(R Z5065 u78 78),Z776,Z776⟩,⟨Z1360,(R Z6252 u16 16),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z7373 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,(R Z5267 u63 63),Z1005,Z1005⟩,⟨(R u32 Z1533 32),Z6578,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2495 49),Z7708,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3774,Z366,Z366⟩,⟨Z1125,(R (R Z5596 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u43 Z1801 43),Z6863,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2670⟩,⟨⟨(R u43 Z522 43),Z4745,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1201,(R (R (R (R Z5872 u60 60) u62 62) u63 63) u126 126),Z1201,Z1201⟩,⟨Z2025,Z7193,Z2025,Z2025⟩,(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1412,Z6314,Z1412,Z1412⟩,⟨(R u107 Z2274 107),Z7419,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z272,Z3593,Z272,Z272⟩,⟨(R u92 Z1029 92),(R (R Z5361 u62 62) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1584,Z6658,Z1584,Z1584⟩,(R u113 Z2517 113)⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨Z1142,(R (R (R Z5650 u60 60) u62 62) u126 126),Z1142,Z1142⟩,⟨Z1869,(R Z6928 u16 16),Z1869,Z1869⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z589 u28 28),(R Z4798 u63 63),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1249 u96 96) u120 120),Z6010,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u56 Z2055 56),(R Z7296 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨Z155,Z3437,Z155,Z155⟩,⟨Z929,(R Z5158 u78 78),Z929,Z929⟩,⟨Z1466,Z6390,Z1466,Z1466⟩,⟨(R u109 Z2317 109),Z7503,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z308,Z3639,Z308,Z308⟩,⟨Z1072,(R (R Z5452 u62 62) u126 126),Z1072,Z1072⟩,⟨(R Z1622 u96 96),Z6742,(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4246 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1160,(R (R Z5730 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u109 Z1918 109),Z7004,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u45 Z622 45),(R (R Z4887 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1301,Z6118,Z1301,Z1301⟩,⟨(R Z2098 u120 120),(R Z7316 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),Z5023,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1337 92),Z6218,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2206,(R Z7346 u16 16),Z2206,Z2206⟩⟩,⟨⟨Z191,Z3500,Z191,Z191⟩,⟨Z985,(R (R Z5233 u62 62) u126 126),Z985,Z985⟩,⟨Z1514,Z6486,Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7655,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z348,Z3715,Z348,Z348⟩,⟨Z1106,Z5534,Z1106,Z1106⟩,⟨Z1768,Z6800,Z1768,Z1768⟩,(R u113 Z2614 113)⟩,⟨⟨Z499,(R (R Z4668 u62 62) u126 126),Z499,Z499⟩,⟨Z1187,(R (R Z5836 u60 60) u63 63),Z1187,Z1187⟩,⟨Z1988,(R Z7173 u16 16),Z1988,Z1988⟩,(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,(R Z5075 u78 78),Z821,Z821⟩,⟨(R Z1382 u28 28),(R Z6266 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2239 107),(R Z7381 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z244,Z3559,Z244,Z244⟩,⟨Z1016,(R (R Z5301 u62 62) u126 126),Z1016,Z1016⟩,⟨(R (R Z1567 u96 96) u126 126),Z6594,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u49 Z2505 49),Z7782,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3816,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1130,(R (R Z5606 u62 62) u126 126),Z1130,Z1130⟩,⟨(R u107 Z1827 107),Z6872,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2677 u120 120)⟩,⟨⟨(R u107 Z547 107),(R Z4754 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u56 (R u32 Z1210 32) 56),Z5962,(R u56 (R u32 Z1210 32) 56),(R u56 (R u32 Z1210 32) 56)⟩,⟨Z2032,Z7229,Z2032,Z2032⟩,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R Z5108 u78 78),Z904,Z904⟩,⟨(R u92 Z1447 92),Z6330,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2278 107),Z7435,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z283,Z3602,Z283,Z283⟩,⟨(R u92 Z1033 92),(R (R Z5388 u62 62) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1610,Z6682,Z1610,Z1610⟩,Z2522⟩,⟨⟨Z393,(R (R Z3966 u62 62) u126 126),Z393,Z393⟩,⟨Z1146,(R Z5660 u60 60),Z1146,Z1146⟩,⟨Z1876,Z6940,Z1876,Z1876⟩,(R u113 Z2725 113)⟩,⟨⟨Z593,(R (R Z4824 u62 62) u126 126),Z593,Z593⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨(R u56 Z2065 56),(R Z7301 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2987⟩⟩,⟨⟨⟨Z161,Z3454,Z161,Z161⟩,⟨Z933,(R (R (R Z5170 u62 62) u78 78) u126 126),Z933,Z933⟩,⟨Z1477,Z6414,Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z7531,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z318,Z3654,Z318,Z318⟩,⟨Z1089,Z5475,Z1089,Z1089⟩,⟨(R u64 (R u32 Z1629 32) 64),(R Z6764 u16 16),(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,(R u113 Z2554 113)⟩,⟨⟨Z455,(R Z4294 u48 48),Z455,Z455⟩,⟨Z1164,(R (R Z5741 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1939,Z7027,Z1939,Z1939⟩,(R u56 Z2793 56)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4903 u62 62) u63 63) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1306,Z6142,Z1306,Z1306⟩,⟨Z2102,(R Z7321 u16 16),Z2102,Z2102⟩,(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z3098 92),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z688,(R Z4934 u60 60),Z688,Z688⟩,⟨Z1315,(R Z6170 u16 16),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z167,Z3463,Z167,Z167⟩,⟨Z958,(R (R (R (R Z5185 u48 48) u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1489,Z6434,Z1489,Z1489⟩,⟨Z2329,Z7574,Z2329,Z2329⟩⟩,⟨⟨Z329,Z3675,Z329,Z329⟩,⟨Z1095,(R (R Z5492 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6770 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575⟩,⟨⟨Z471,(R (R Z4461 u62 62) u126 126),Z471,Z471⟩,⟨Z1176,Z5789,Z1176,Z1176⟩,⟨Z1959,(R Z7057 u16 16),Z1959,Z1959⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3262 u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z756,(R (R (R Z5049 u48 48) u62 62) u126 126),Z756,Z756⟩,⟨(R u92 Z1345 92),(R Z6238 u16 16),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2223 43),(R Z7362 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3512,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z992,Z5247,Z992,Z992⟩,⟨Z1519,Z6514,Z1519,Z1519⟩,⟨Z2483,Z7670,Z2483,Z2483⟩⟩,⟨⟨Z354,Z3741,Z354,Z354⟩,⟨Z1111,(R (R Z5557 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1778,Z6824,Z1778,Z1778⟩,(R u56 Z2647 56)⟩,⟨⟨(R Z507 u78 78),(R (R Z4708 u48 48) u63 63),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1193,(R (R (R Z5852 u62 62) u63 63) u126 126),Z1193,Z1193⟩,⟨Z1994,(R Z7179 u16 16),Z1994,Z1994⟩,(R u56 Z2850 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R Z5086 u62 62) u78 78) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u92 Z1389 92),(R Z6280 u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2246 43),(R Z7393 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z258,Z3569,Z258,Z258⟩,⟨Z1022,(R Z5335 u48 48),Z1022,Z1022⟩,⟨Z1572,Z6622,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z7791,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z382,Z3842,Z382,Z382⟩,⟨Z1135,Z5626,Z1135,Z1135⟩,⟨Z1850,(R Z6917 u16 16),Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨(R u107 Z557 107),(R Z4761 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1218 32),Z5982,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2044,Z7246,Z2044,Z2044⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,(R (R Z5124 u60 60) u78 78),Z920,Z920⟩,⟨(R u92 Z1455 92),Z6358,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2310 45),Z7457,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3617,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1063,(R (R (R Z5415 u60 60) u62 62) u126 126),Z1063,Z1063⟩,⟨Z1615,(R Z6715 u16 16),Z1615,Z1615⟩,(R u49 Z2527 49)⟩,⟨⟨Z398,(R (R Z4113 u62 62) u126 126),Z398,Z398⟩,⟨Z1151,(R (R Z5691 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1884,Z6963,Z1884,Z1884⟩,(R u56 Z2750 56)⟩,⟨⟨(R u92 Z605 92),(R (R Z4857 u62 62) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1275,Z6074,Z1275,Z1275⟩,⟨Z2080,(R Z7307 u16 16),Z2080,Z2080⟩,(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3125 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z4953,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1325,Z6182,Z1325,Z1325⟩,⟨Z2176,(R Z7334 u16 16),Z2176,Z2176⟩⟩,⟨⟨Z178,Z3488,Z178,Z178⟩,⟨Z967,(R (R Z5206 u62 62) u126 126),Z967,Z967⟩,⟨Z1497,Z6458,Z1497,Z1497⟩,⟨(R u109 Z2356 109),Z7608,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z334,Z3684,Z334,Z334⟩,⟨Z1099,(R (R (R Z5508 u62 62) u63 63) u126 126),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6779,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨Z478,(R (R Z4506 u62 62) u126 126),Z478,Z478⟩,⟨Z1180,(R (R (R Z5809 u48 48) u62 62) u126 126),Z1180,Z1180⟩,⟨Z1965,(R Z7066 u16 16),Z1965,Z1965⟩,(R Z2836 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z773,(R Z5058 u78 78),Z773,Z773⟩,⟨(R u92 Z1349 92),(R Z6246 u16 16),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2228 107),(R Z7367 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3522,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z999,(R Z5263 u48 48),Z999,Z999⟩,⟨Z1525,Z6569,Z1525,Z1525⟩,⟨(R u49 Z2491 49),Z7701,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3767,Z360,Z360⟩,⟨Z1115,(R (R (R Z5584 u60 60) u62 62) u126 126),Z1115,Z1115⟩,⟨Z1782,Z6850,Z1782,Z1782⟩,Z2664⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4732 u62 62) u63 63) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1197,(R (R (R (R Z5866 u48 48) u60 60) u62 62) u126 126),Z1197,Z1197⟩,⟨Z2018,(R Z7185 u16 16),Z2018,Z2018⟩,(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5091 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1395 92),Z6294,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2271 107),Z7406,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z268,Z3578,Z268,Z268⟩,⟨(R u92 Z1026 92),(R Z5347 u48 48),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u32 Z1577 32),Z6642,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2514 113)⟩,⟨⟨Z386,Z3849,Z386,Z386⟩,⟨Z1139,(R Z5638 u48 48),Z1139,Z1139⟩,⟨Z1859,(R Z6923 u16 16),Z1859,Z1859⟩,(R u113 Z2708 113)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4793,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1230,Z6002,Z1230,Z1230⟩,⟨Z2050,(R Z7293 u16 16),Z2050,Z2050⟩,(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨Z925,(R (R Z5145 u60 60) u78 78),Z925,Z925⟩,⟨(R (R u92 Z1462 92) u96 96),Z6378,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u109 Z2314 109),Z7479,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3633,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1068,Z5435,Z1068,Z1068⟩,⟨(R Z1619 u96 96),(R Z6732 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u49 Z2531 49)⟩,⟨⟨Z402,(R (R (R Z4182 u62 62) u78 78) u126 126),Z402,Z402⟩,⟨Z1157,(R (R (R Z5707 u62 62) u63 63) u126 126),Z1157,Z1157⟩,⟨Z1888,Z6978,Z1888,Z1888⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u92 Z611 92),Z4870,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1281,(R Z6106 u16 16),Z1281,Z1281⟩,⟨Z2088,(R Z7312 u16 16),Z2088,Z2088⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3150 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z4996,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1334 92),Z6202,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2203,(R Z7341 u16 16),Z2203,Z2203⟩⟩,⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z981,Z5227,Z981,Z981⟩,⟨Z1506,Z6476,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7652,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨Z1103,Z5521,Z1103,Z1103⟩,⟨Z1754,Z6788,Z1754,Z1754⟩,(R u113 Z2605 113)⟩,⟨⟨Z485,(R (R Z4548 u62 62) u126 126),Z485,Z485⟩,⟨Z1184,(R (R Z5826 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1981,Z7119,Z1981,Z1981⟩,(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z808,(R Z5067 u78 78),Z808,Z808⟩,⟨Z1371,(R Z6258 u16 16),Z1371,Z1371⟩,⟨(R u107 Z2233 107),(R Z7374 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1008,(R (R Z5283 u62 62) u126 126),Z1008,Z1008⟩,⟨(R Z1544 u62 62),Z6582,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u49 Z2499 49),Z7771,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z369,Z3800,Z369,Z369⟩,⟨Z1126,Z5600,Z1126,Z1126⟩,⟨(R u107 Z1815 107),Z6869,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2674⟩,⟨⟨(R u43 Z531 43),(R (R Z4749 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1203 32),Z5895,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,Z7200,Z2026,Z2026⟩,(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5101 u63 63) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1441 92),Z6318,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2275 107),Z7425,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z273,Z3595,Z273,Z273⟩,⟨(R u92 Z1030 92),(R (R Z5371 u62 62) u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1586,Z6666,Z1586,Z1586⟩,(R u113 Z2518 113)⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨Z1143,(R (R (R Z5652 u62 62) u63 63) u126 126),Z1143,Z1143⟩,⟨Z1870,Z6933,Z1870,Z1870⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4811 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1251 u96 96) u120 120),Z6014,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2056,(R Z7298 u16 16),Z2056,Z2056⟩,Z2975⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z930,(R Z5159 u78 78),Z930,Z930⟩,⟨Z1467,Z6394,Z1467,Z1467⟩,⟨(R u109 Z2320 109),Z7504,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z309,Z3641,Z309,Z309⟩,⟨Z1076,(R (R Z5462 u62 62) u126 126),Z1076,Z1076⟩,⟨(R Z1623 u96 96),(R Z6748 u16 16),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z4248 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1161,(R Z5733 u48 48),Z1161,Z1161⟩,⟨(R u109 Z1924 109),Z7005,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u45 Z628 45),(R (R Z4892 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1302,Z6126,Z1302,Z1302⟩,⟨(R Z2099 u120 120),(R Z7317 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R (R Z5027 u62 62) u126 126),Z750,Z750⟩,⟨Z1338,Z6222,Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R Z7347 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z192,Z3501,Z192,Z192⟩,⟨Z986,Z5236,Z986,Z986⟩,⟨Z1515,Z6498,Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7656,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z349,Z3716,Z349,Z349⟩,⟨Z1107,Z5536,Z1107,Z1107⟩,⟨Z1771,Z6801,Z1771,Z1771⟩,(R u113 Z2616 113)⟩,⟨⟨Z500,(R (R Z4686 u62 62) u126 126),Z500,Z500⟩,⟨Z1189,(R (R (R Z5837 u62 62) u63 63) u126 126),Z1189,Z1189⟩,⟨Z1990,(R Z7174 u16 16),Z1990,Z1990⟩,(R u56 Z2846 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5079 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1383 u28 28),(R Z6270 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2240 107),(R Z7384 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z247,Z3560,Z247,Z247⟩,⟨(R u92 Z1017 92),(R (R (R Z5305 u48 48) u62 62) u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6602,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),Z7783,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3817,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1131,(R Z5607 u63 63),Z1131,Z1131⟩,⟨(R u107 Z1828 107),(R Z6885 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2678⟩,⟨⟨(R u107 Z548 107),(R Z4756 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u56 Z1211 56),(R Z5966 u16 16),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2034,Z7230,Z2034,Z2034⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,(R Z5109 u78 78),Z905,Z905⟩,⟨(R u92 Z1448 92),Z6334,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2299 45),Z7442,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨(R u92 Z1035 92),Z5391,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1611,Z6690,Z1611,Z1611⟩,(R u49 Z2523 49)⟩,⟨⟨Z394,(R Z3978 u78 78),Z394,Z394⟩,⟨Z1147,(R (R Z5661 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1877,Z6941,Z1877,Z1877⟩,(R u113 Z2726 113)⟩,⟨⟨(R u92 Z597 92),(R Z4835 u60 60),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1255,(R Z6038 u16 16),Z1255,Z1255⟩,⟨(R u56 Z2068 56),(R Z7302 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2988⟩⟩,⟨⟨⟨Z162,Z3455,Z162,Z162⟩,⟨Z934,(R Z5172 u78 78),Z934,Z934⟩,⟨Z1483,Z6418,Z1483,Z1483⟩,⟨(R u109 Z2325 109),Z7534,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z320,Z3656,Z320,Z320⟩,⟨Z1090,(R (R Z5479 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 (R u32 Z1634 32) 64),(R Z6765 u16 16),(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,(R u113 Z2555 113)⟩,⟨⟨Z459,(R Z4296 u48 48),Z459,Z459⟩,⟨Z1167,(R (R (R Z5745 u48 48) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1943,(R Z7037 u16 16),Z1943,Z1943⟩,(R u56 Z2797 56)⟩,⟨⟨(R u109 Z660 109),(R Z4905 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1307,Z6150,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7323 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3099 u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z689,(R (R Z4935 u62 62) u126 126),Z689,Z689⟩,⟨Z1316,(R Z6172 u16 16),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z172,Z3464,Z172,Z172⟩,⟨Z959,(R (R (R (R Z5190 u60 60) u62 62) u78 78) u126 126),Z959,Z959⟩,⟨Z1490,Z6438,Z1490,Z1490⟩,⟨(R u45 Z2334 45),Z7584,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z331,Z3677,Z331,Z331⟩,⟨Z1096,(R (R Z5497 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6774 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2576 49)⟩,⟨⟨Z472,(R (R Z4462 u62 62) u126 126),Z472,Z472⟩,⟨Z1177,Z5790,Z1177,Z1177⟩,⟨Z1961,(R Z7059 u16 16),Z1961,Z1961⟩,Z2833⟩⟩,⟨⟨⟨Z35,Z3263,Z35,Z35⟩,⟨Z758,(R (R (R Z5054 u60 60) u62 62) u126 126),Z758,Z758⟩,⟨(R u92 Z1346 92),(R Z6240 u16 16),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2224 43),(R Z7363 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3517,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z993,(R Z5255 u60 60),Z993,Z993⟩,⟨(R u32 Z1520 32),Z6518,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2484 u128 128),Z7683,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z356,Z3756,Z356,Z356⟩,⟨Z1112,(R (R Z5570 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1779,Z6833,Z1779,Z1779⟩,(R Z2652 u60 60)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4722 u60 60) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1194,(R (R (R Z5855 u48 48) u62 62) u126 126),Z1194,Z1194⟩,⟨Z1995,(R Z7180 u16 16),Z1995,Z1995⟩,(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5088 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1391 92),(R Z6282 u16 16),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2251 43),Z7399,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z261,Z3572,Z261,Z261⟩,⟨(R u92 Z1023 92),(R (R Z5338 u62 62) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u32 Z1573 32),Z6630,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2511 113)⟩,⟨⟨Z383,Z3845,Z383,Z383⟩,⟨Z1136,(R Z5629 u60 60),Z1136,Z1136⟩,⟨Z1853,(R Z6918 u16 16),Z1853,Z1853⟩,(R u49 Z2688 49)⟩,⟨⟨(R u107 Z558 107),(R (R Z4765 u60 60) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u56 (R u32 Z1219 32) 56),Z5986,(R u56 (R u32 Z1219 32) 56),(R u56 (R u32 Z1219 32) 56)⟩,⟨Z2046,Z7257,Z2046,Z2046⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z921,(R (R (R Z5125 u62 62) u78 78) u126 126),Z921,Z921⟩,⟨(R u92 Z1459 92),Z6366,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2311 45),Z7459,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3618,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1064,(R (R (R Z5417 u62 62) u63 63) u126 126),Z1064,Z1064⟩,⟨Z1616,Z6719,Z1616,Z1616⟩,(R u49 Z2528 49)⟩,⟨⟨Z399,(R (R Z4114 u62 62) u126 126),Z399,Z399⟩,⟨Z1152,(R (R Z5696 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1885,Z6967,Z1885,Z1885⟩,(R Z2759 u62 62)⟩,⟨⟨(R u92 Z607 92),(R Z4858 u63 63),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1276,Z6082,Z1276,Z1276⟩,⟨Z2082,(R Z7308 u16 16),Z2082,Z2082⟩,Z2996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3143 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),(R (R Z4964 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1326,Z6186,Z1326,Z1326⟩,⟨Z2177,(R Z7336 u16 16),Z2177,Z2177⟩⟩,⟨⟨Z184,Z3489,Z184,Z184⟩,⟨Z971,(R (R Z5220 u62 62) u126 126),Z971,Z971⟩,⟨Z1500,Z6466,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z7619,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z335,Z3686,Z335,Z335⟩,⟨Z1100,Z5510,Z1100,Z1100⟩,⟨Z1731,Z6781,Z1731,Z1731⟩,(R u113 Z2602 113)⟩,⟨⟨Z480,(R (R Z4508 u62 62) u126 126),Z480,Z480⟩,⟨Z1181,(R (R (R Z5814 u60 60) u62 62) u126 126),Z1181,Z1181⟩,⟨Z1967,Z7086,Z1967,Z1967⟩,(R Z2837 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z774,(R Z5061 u78 78),Z774,Z774⟩,⟨Z1353,(R Z6248 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z7368 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,(R Z5265 u60 60),Z1001,Z1001⟩,⟨Z1527,Z6570,Z1527,Z1527⟩,⟨(R u49 Z2492 49),Z7702,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z363,Z3769,Z363,Z363⟩,⟨Z1122,(R (R (R Z5586 u62 62) u63 63) u126 126),Z1122,Z1122⟩,⟨Z1784,Z6851,Z1784,Z1784⟩,Z2668⟩,⟨⟨Z512,Z4735,Z512,Z512⟩,⟨Z1198,(R (R (R Z5867 u48 48) u60 60) u63 63),Z1198,Z1198⟩,⟨Z2020,(R Z7186 u16 16),Z2020,Z2020⟩,(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5094 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1397,Z6298,Z1397,Z1397⟩,⟨(R u107 Z2272 107),Z7411,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z269,Z3589,Z269,Z269⟩,⟨Z1027,(R (R Z5350 u62 62) u126 126),Z1027,Z1027⟩,⟨(R u32 Z1578 32),Z6646,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2515 113)⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨Z1140,(R (R Z5641 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1862,(R Z6925 u16 16),Z1862,Z1862⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z587 u16 16),(R Z4794 u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1239,Z6005,Z1239,Z1239⟩,⟨(R u56 Z2052 56),(R Z7294 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨Z926,(R (R (R Z5146 u62 62) u78 78) u126 126),Z926,Z926⟩,⟨(R (R u92 Z1464 92) u96 96),Z6382,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u109 Z2315 109),Z7489,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1070,Z5437,Z1070,Z1070⟩,⟨(R Z1620 u96 96),Z6736,(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1158,Z5719,Z1158,Z1158⟩,⟨Z1889,Z7001,Z1889,Z1889⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z613,Z4876,Z613,Z613⟩,⟨Z1286,Z6110,Z1286,Z1286⟩,⟨Z2090,(R Z7313 u16 16),Z2090,Z2090⟩,(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3151 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z5000 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1335 92),Z6206,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2204,(R Z7344 u16 16),Z2204,Z2204⟩⟩,⟨⟨Z189,Z3496,Z189,Z189⟩,⟨Z983,Z5228,Z983,Z983⟩,⟨Z1507,Z6478,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7653,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z346,Z3710,Z346,Z346⟩,⟨Z1104,(R Z5529 u60 60),Z1104,Z1104⟩,⟨Z1755,Z6794,Z1755,Z1755⟩,(R u113 Z2612 113)⟩,⟨⟨Z488,(R (R Z4616 u62 62) u126 126),Z488,Z488⟩,⟨Z1185,(R (R (R Z5830 u48 48) u62 62) u126 126),Z1185,Z1185⟩,⟨Z1982,Z7137,Z1982,Z1982⟩,(R u56 Z2843 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,(R (R (R Z5071 u62 62) u78 78) u126 126),Z810,Z810⟩,⟨Z1374,(R Z6262 u16 16),Z1374,Z1374⟩,⟨(R u107 Z2234 107),(R Z7375 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3555,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1011 u28 28),(R (R Z5290 u62 62) u126 126),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1550,Z6586,Z1550,Z1550⟩,⟨(R u49 Z2500 49),Z7772,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z372,Z3810,Z372,Z372⟩,⟨Z1127,(R Z5603 u48 48),Z1127,Z1127⟩,⟨(R u107 Z1818 107),Z6870,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2675 u120 120)⟩,⟨⟨(R u107 Z542 107),(R Z4752 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1206 32),Z5954,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,Z7206,Z2028,Z2028⟩,(R u56 Z2859 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R Z5106 u78 78),Z883,Z883⟩,⟨(R u92 Z1442 92),Z6322,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2276 107),Z7429,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z276,Z3598,Z276,Z276⟩,⟨Z1031,(R Z5372 u63 63),Z1031,Z1031⟩,⟨Z1589,Z6674,Z1589,Z1589⟩,(R u113 Z2520 113)⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨Z1144,Z5655,Z1144,Z1144⟩,⟨Z1873,Z6934,Z1873,Z1873⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4821 u48 48),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1252 u96 96) u120 120),Z6018,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u56 Z2059 56),(R Z7299 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2976⟩⟩,⟨⟨⟨Z159,Z3451,Z159,Z159⟩,⟨Z931,(R (R (R Z5163 u62 62) u78 78) u126 126),Z931,Z931⟩,⟨Z1468,Z6402,Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z7507,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3652,Z310,Z310⟩,⟨Z1077,(R Z5463 u63 63),Z1077,Z1077⟩,⟨Z1624,Z6755,Z1624,Z1624⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z440 65),Z4259,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1162,(R (R Z5736 u62 62) u126 126),Z1162,Z1162⟩,⟨(R u109 Z1925 109),Z7012,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2787⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4896 u48 48) u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1304,Z6134,Z1304,Z1304⟩,⟨(R Z2100 u120 120),(R Z7318 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3258 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,(R (R Z5034 u62 62) u126 126),Z752,Z752⟩,⟨Z1341,Z6226,Z1341,Z1341⟩,⟨(R u43 Z2213 43),(R Z7349 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z193,Z3503,Z193,Z193⟩,⟨Z988,(R Z5242 u48 48),Z988,Z988⟩,⟨Z1516,Z6502,Z1516,Z1516⟩,⟨Z2476,Z7657,Z2476,Z2476⟩⟩,⟨⟨Z350,Z3719,Z350,Z350⟩,⟨Z1108,(R Z5537 u48 48),Z1108,Z1108⟩,⟨Z1772,Z6812,Z1772,Z1772⟩,(R u113 Z2617 113)⟩,⟨⟨Z501,(R (R Z4688 u62 62) u126 126),Z501,Z501⟩,⟨Z1190,(R (R Z5841 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1991,(R Z7175 u16 16),Z1991,Z1991⟩,(R u56 Z2847 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5080 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1385 u28 28),(R Z6272 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2241 107),(R Z7385 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z255,Z3561,Z255,Z255⟩,⟨Z1018,(R (R (R Z5310 u60 60) u62 62) u126 126),Z1018,Z1018⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6610,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2507 113),Z7784,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3823,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1132,Z5617,Z1132,Z1132⟩,⟨Z1833,Z6889,Z1833,Z1833⟩,(R Z2679 u120 120)⟩,⟨⟨(R u107 Z551 107),(R Z4757 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u56 Z1214 56),Z5970,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2038,Z7233,Z2038,Z2038⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R (R (R Z5113 u62 62) u78 78) u126 126),Z906,Z906⟩,⟨(R u92 Z1449 92),Z6338,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2300 45),Z7453,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z286,Z3614,Z286,Z286⟩,⟨Z1038,(R (R Z5401 u62 62) u126 126),Z1038,Z1038⟩,⟨Z1612,Z6694,Z1612,Z1612⟩,(R u49 Z2524 49)⟩,⟨⟨Z395,(R Z3979 u78 78),Z395,Z395⟩,⟨Z1148,(R Z5662 u63 63),Z1148,Z1148⟩,⟨Z1879,Z6942,Z1879,Z1879⟩,Z2731⟩,⟨⟨(R u92 Z599 92),(R (R Z4836 u62 62) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1261,Z6050,Z1261,Z1261⟩,⟨Z2076,(R Z7303 u16 16),Z2076,Z2076⟩,Z2992⟩⟩,⟨⟨⟨Z164,Z3456,Z164,Z164⟩,⟨Z936,(R (R Z5175 u60 60) u78 78),Z936,Z936⟩,⟨Z1484,Z6422,Z1484,Z1484⟩,⟨(R u109 Z2326 109),Z7536,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z321,Z3660,Z321,Z321⟩,⟨Z1091,Z5482,Z1091,Z1091⟩,⟨(R u64 (R u32 Z1640 32) 64),(R Z6766 u16 16),(R u64 (R u32 Z1640 32) 64),(R u64 (R u32 Z1640 32) 64)⟩,(R u113 Z2556 113)⟩,⟨⟨Z460,Z4338,Z460,Z460⟩,⟨Z1170,(R (R (R Z5750 u60 60) u62 62) u126 126),Z1170,Z1170⟩,⟨Z1950,Z7041,Z1950,Z1950⟩,Z2827⟩,⟨⟨(R u109 Z663 109),(R Z4912 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1312,Z6154,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7324 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3045 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27658 ok27658)
