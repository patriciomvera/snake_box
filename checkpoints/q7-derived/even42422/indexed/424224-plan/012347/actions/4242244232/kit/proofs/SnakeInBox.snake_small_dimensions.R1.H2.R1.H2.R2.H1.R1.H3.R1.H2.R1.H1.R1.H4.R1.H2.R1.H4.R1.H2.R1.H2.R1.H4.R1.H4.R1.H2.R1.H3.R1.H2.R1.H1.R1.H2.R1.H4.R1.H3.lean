import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s24921 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 24470383660) (lf 3589) (lf 3589)) (node (lf 32662973107) (lf 26862442524) (lf 32662973107) (lf 32662973107)) (node (lf 29718055573) (lf 15349713500174) (lf 29718055573) (lf 29718055573)) (node (lf 33484296408) (lf 6626363338413070) (lf 33484296408) (lf 33484296408))) (node (node (lf 26879528068) (lf 23580) (lf 26879528068) (lf 26879528068)) (node (lf 7664849433) (lf 6556683935967262) (lf 7664849433) (lf 7664849433)) (node (lf 128715) (lf 16246163167282) (lf 128715) (lf 128715)) (node (lf 204069) (lf 12254388970534) (lf 204069) (lf 204069))) (node (node (lf 48049811) (lf 25012237366) (lf 48049811) (lf 48049811)) (node (lf 66944699) (lf 27669322796) (lf 66944699) (lf 66944699)) (node (lf 64346853) (lf 15964429144072) (lf 64346853) (lf 64346853)) (node (lf 215387) (lf 16239836557348) (lf 215387) (lf 215387))) (node (node (lf 24202527876) (lf 12527360038936) (lf 24202527876) (lf 24202527876)) (node (lf 54368971) (lf 8952247865622580) (lf 54368971) (lf 54368971)) (node (lf 62773969) (lf 16239308101644) (lf 62773969) (lf 62773969)) (node (lf 21917356056) (lf 15968178829368) (lf 21917356056) (lf 21917356056)))) (node (node (node (lf 83603) (lf 33337176110) (lf 83603) (lf 83603)) (node (lf 15717393957) (lf 13768073439260) (lf 15717393957) (lf 15717393957)) (node (lf 111255) (lf 29973626916) (lf 111255) (lf 111255)) (node (lf 130687) (lf 11703824700436) (lf 130687) (lf 130687))) (node (node (lf 10346576397) (lf 25005945886) (lf 10346576397) (lf 10346576397)) (node (lf 5660817894048293914) (lf 8739489411272734) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59095757) (lf 15972898492476) (lf 59095757) (lf 59095757)) (node (lf 208179) (lf 23932727346) (lf 208179) (lf 208179))) (node (node (lf 14863981684872) (lf 30117249096) (lf 14863981684872) (lf 14863981684872)) (node (lf 104131) (lf 14592978742316) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 7330049980126216) (lf 62770855) (lf 62770855)) (node (lf 205711) (lf 8174478943081510) (lf 205711) (lf 205711))) (node (node (lf 7661178405) (lf 6415945641256984) (lf 7661178405) (lf 7661178405)) (node (lf 31864494789) (lf 8741142436823098) (lf 31864494789) (lf 31864494789)) (node (lf 8813030826419378) (lf 6696456936770572) (lf 8813030826419378) (lf 8813030826419378)) (node (lf 26213891100) (lf 8317830725410876) (lf 26213891100) (lf 26213891100)))) (node (node (node (lf 43324037) (lf 15419383005238) (lf 43324037) (lf 43324037)) (node (lf 25414690453) (lf 17482160576540) (lf 25414690453) (lf 25414690453)) (node (lf 31765065) (lf 15972892200996) (lf 31765065) (lf 31765065)) (node (lf 203659) (lf 11702189970452) (lf 203659) (lf 203659))) (node (node (lf 75283) (lf 65073192) (lf 75283) (lf 75283)) (node (lf 8809175004832938) (lf 33317477416) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 15491736383648) (lf 16799283079276) (lf 15491736383648) (lf 15491736383648)) (node (lf 205119) (lf 14319999819844) (lf 205119) (lf 205119))) (node (node (lf 9998691925767180) (lf 34150087776) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8036632797480068) (lf 17072526508076) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65393353) (lf 7331424369671176) (lf 65393353) (lf 65393353)) (node (lf 213375) (lf 8319477040074790) (lf 213375) (lf 213375))) (node (node (lf 25009407114) (lf 7894101596861464) (lf 25009407114) (lf 25009407114)) (node (lf 6020121941324106766) (lf 29966233608) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17075377121460) (lf 12938067865612) (lf 17075377121460) (lf 17075377121460)) (lf 21918928926))) (node (node (node (lf 43851399) (lf 39866392) (lf 43851399) (lf 43851399)) (node (lf 7664854567) (lf 21218482206) (lf 7664854567) (lf 7664854567)) (node (lf 47643) (lf 29975146538) (lf 47643) (lf 47643)) (node (lf 220441) (lf 8598063384919060) (lf 220441) (lf 220441))) (node (node (lf 28635900549) (lf 52465710) (lf 28635900549) (lf 28635900549)) (node (lf 49641141) (lf 17067426214952) (lf 49641141) (lf 49641141)) (node (lf 120483) (lf 5991119685426184) (lf 120483) (lf 120483)) (node (lf 213327) (lf 6274522567693348) (lf 213327) (lf 213327))) (node (node (lf 59064985) (lf 7047752515075096) (lf 59064985) (lf 59064985)) (node (lf 5912387943877871624) (lf 15420568410158) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28613165) (lf 8383657542163468) (lf 28613165) (lf 28613165)) (node (lf 51213370) (lf 8316591358901290) (lf 51213370) (lf 51213370))) (node (node (lf 8468059687) (lf 13765120637980) (lf 8468059687) (lf 8468059687)) (node (lf 30253882057) (lf 28356669452) (lf 30253882057) (lf 30253882057)) (node (lf 8953906156129462) (lf 7331424906542092) (lf 8953906156129462) (lf 8953906156129462)) (lf 15415081746462)))) (node (node (node (node (lf 69253) (lf 27423184940) (lf 69253) (lf 69253)) (node (lf 8527149196461202) (lf 30089959452) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 7755433910044820) (lf 16247764342798) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33355323) (lf 6697969033705486) (lf 33355323) (lf 33355323))) (node (node (lf 11278859) (lf 52465692) (lf 11278859) (lf 11278859)) (node (lf 16255314473) (lf 6556821374921758) (lf 16255314473) (lf 16255314473)) (node (lf 113245) (lf 25523158072) (lf 113245) (lf 113245)) (node (lf 200999) (lf 15965240741926) (lf 200999) (lf 200999))) (node (node (lf 6414433838244998) (lf 30112530486) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684700831) (lf 12805997094956) (lf 25684700831) (lf 25684700831)) (node (lf 64342693) (lf 5992631513925640) (lf 64342693) (lf 64342693)) (node (lf 211297) (lf 7331290688813092) (lf 211297) (lf 211297))) (node (node (lf 15692243223684) (lf 14176633772056) (lf 15692243223684) (lf 15692243223684)) (node (lf 8247326714725514) (lf 8949636793922614) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122577) (lf 5992632050796556) (lf 122577) (lf 122577)) (node (lf 26212326424) (lf 13494536666168) (lf 26212326424) (lf 26212326424)))) (node (node (node (lf 3412485) (lf 13770115026996) (lf 3412485) (lf 3412485)) (node (lf 15719494197) (lf 12806265531420) (lf 15719494197) (lf 15719494197)) (node (lf 126687) (lf 58540088) (lf 126687) (lf 126687)) (node (lf 34291441343) (lf 13490531108884) (lf 34291441343) (lf 34291441343))) (node (node (lf 27417449604) (lf 30106239006) (lf 27417449604) (lf 27417449604)) (node (lf 25685227179) (lf 8740314044999710) (lf 25685227179) (lf 25685227179)) (node (lf 48719) (lf 16795921606716) (lf 48719) (lf 48719)) (node (lf 213303) (lf 16791485081650) (lf 213303) (lf 213303))) (node (node (lf 15481371) (lf 28507678796) (lf 15481371) (lf 15481371)) (node (lf 5840188786643076100) (lf 13768878748716) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119401) (lf 12937530994696) (lf 119401) (lf 119401)) (node (lf 207221) (lf 12941557526566) (lf 207221) (lf 207221))) (node (node (lf 14107824679) (lf 7893689279997976) (lf 14107824679) (lf 14107824679)) (node (lf 31863442061) (lf 8739769926326344) (lf 31863442061) (lf 31863442061)) (node (lf 16271059509) (lf 11701116228620) (lf 16271059509) (lf 16271059509)) (node (lf 24201947164) (lf 8390123615475772) (lf 24201947164) (lf 24201947164)))) (node (node (node (lf 51714693) (lf 14594750326842) (lf 51714693) (lf 51714693)) (node (lf 32930883221) (lf 17072526508060) (lf 32930883221) (lf 32930883221)) (node (lf 56994505) (lf 14522670142502) (lf 56994505) (lf 56994505)) (node (lf 222127) (lf 6626913899537428) (lf 222127) (lf 222127))) (node (node (lf 76309) (lf 47737900) (lf 76309) (lf 76309)) (node (lf 8809174868251802) (lf 15417347172392) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 58983) (lf 5779876012365832) (lf 58983) (lf 58983)) (node (lf 200005) (lf 16793901000772) (lf 200005) (lf 200005))) (node (node (lf 10069194215795726) (lf 20412643352) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 60658375) (lf 14592710305838) (lf 60658375) (lf 60658375)) (node (lf 29152811) (lf 8388192490790920) (lf 29152811) (lf 29152811)) (node (lf 203137) (lf 8597241703982122) (lf 203137) (lf 203137))) (node (node (lf 16105366963338) (lf 7895063669542936) (lf 16105366963338) (lf 16105366963338)) (node (lf 7825252091006094) (lf 15352396292104) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 126583) (lf 15961736376332) (lf 126583) (lf 126583)) (lf 21918931998))) (node (node (node (lf 6977933276680327) (lf 24467500056) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5588619561984091174) (lf 13765120645150) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6237280849675981850) (lf 15349989276714) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 217373) (lf 11704364717092) (lf 217373) (lf 217373))) (node (node (lf 7471476828873860) (lf 58769454) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8471211551) (lf 17069842143272) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 8172550771186696) (lf 117349) (lf 117349)) (node (lf 206161) (lf 8174478674646052) (lf 206161) (lf 206161))) (node (node (lf 22051) (lf 8736602387921944) (lf 22051) (lf 22051)) (node (lf 31325522569) (lf 17484844941358) (lf 31325522569) (lf 31325522569)) (node (lf 31871060172) (lf 6624851241478156) (lf 31871060172) (lf 31871060172)) (node (lf 54101582) (lf 8601227433662506) (lf 54101582) (lf 54101582))) (node (node (lf 14914706987) (lf 17063668104220) (lf 14914706987) (lf 14914706987)) (node (lf 15421268400328) (lf 15349981412364) (lf 15421268400328) (lf 15421268400328)) (node (lf 31779433) (lf 8176262159829004) (lf 31779433) (lf 31779433)) (lf 24201947176)))) (node (node (node (node (lf 99973) (lf 33328787500) (lf 99973) (lf 99973)) (node (lf 8202250803) (lf 26862443548) (lf 8202250803) (lf 8202250803)) (node (lf 61017) (lf 14525081352212) (lf 61017) (lf 61017)) (node (lf 65922747) (lf 8175850111400974) (lf 65922747) (lf 65922747))) (node (node (lf 44898955) (lf 58769436) (lf 44898955) (lf 44898955)) (node (lf 10985778093516824) (lf 8738252460682270) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 25475613) (lf 31730751544) (lf 25475613) (lf 25475613)) (node (lf 203051) (lf 12942120613930) (lf 203051) (lf 203051))) (node (node (lf 9857679021583380) (lf 27429214266) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 97981) (lf 14592710305836) (lf 97981) (lf 97981)) (node (lf 29151847) (lf 8174062599686152) (lf 29151847) (lf 29151847)) (node (lf 209251) (lf 8597928093448228) (lf 209251) (lf 209251))) (node (node (lf 5299825683971458054) (lf 17475181238296) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14651005453) (lf 8740317266225206) (lf 14651005453) (lf 14651005453)) (node (lf 119505) (lf 6696319497816076) (lf 119505) (lf 119505)) (node (lf 12803740038168) (lf 16386939738168) (lf 12803740038168) (lf 12803740038168)))) (node (node (node (lf 5511685) (lf 17066632212532) (lf 5511685) (lf 5511685)) (node (lf 8201194005) (lf 17066889341980) (lf 8201194005) (lf 8201194005)) (node (lf 126615) (lf 31733923948) (lf 126615) (lf 126615)) (node (lf 17556546632894) (lf 6274108103346196) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 73231) (lf 23592) (lf 73231) (lf 73231)) (node (lf 25416259227) (lf 12081192) (lf 25416259227) (lf 25416259227)) (node (lf 114383) (lf 16385215880254) (lf 114383) (lf 114383)) (node (lf 202041) (lf 31180509240) (lf 202041) (lf 202041))) (node (node (lf 49102491) (lf 28508203086) (lf 49102491) (lf 49102491)) (node (lf 30789702341) (lf 17479744648236) (lf 30789702341) (lf 30789702341)) (node (lf 6489412817325690920) (lf 16236078460936) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 201607) (lf 16240104992806) (lf 201607) (lf 201607))) (node (node (lf 14103628297) (lf 7190139271932952) (lf 14103628297) (lf 14103628297)) (node (lf 8317833031813260) (lf 15343269451784) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 33484564149) (lf 7330050516997132) (lf 33484564149) (lf 33484564149)) (node (lf 25007256604) (lf 8601230118017086) (lf 25007256604) (lf 25007256604)))) (node (node (node (lf 69127) (lf 14045667956808) (lf 69127) (lf 69127)) (node (lf 32930876053) (lf 12390725865502) (lf 32930876053) (lf 32930876053)) (node (lf 65389273) (lf 15349719791654) (lf 65389273) (lf 65389273)) (node (lf 203021) (lf 12939141607444) (lf 203021) (lf 203021))) (node (node (lf 11422415381) (lf 54041644) (lf 11422415381) (lf 11422415381)) (node (lf 8202770973) (lf 14043220831272) (lf 8202770973) (lf 8202770973)) (node (lf 124645) (lf 9638995040264) (lf 124645) (lf 124645)) (node (lf 209221) (lf 16386952846444) (lf 209221) (lf 209221))) (node (node (lf 7821947101064334) (lf 12802238986264) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8106588688450694) (lf 14592978742318) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248619) (lf 11014211902476) (lf 62248619) (lf 62248619)) (node (lf 51199006) (lf 16240641863722) (lf 51199006) (lf 51199006))) (node (node (lf 8199099917) (lf 8739900922829848) (lf 8199099917) (lf 8199099917)) (node (lf 10892384841) (lf 16385201724424) (lf 10892384841) (lf 10892384841)) (node (lf 66974455) (lf 6697968765270028) (lf 66974455) (lf 66974455)) (lf 13424767036446))) (node (node (node (lf 9293625257364484) (lf 27688737816) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 13081309170838) (lf 17475986544670) (lf 13081309170838) (lf 13081309170838)) (node (lf 128733) (lf 16246161070122) (lf 128733) (lf 128733)) (node (lf 213279) (lf 13078754262052) (lf 213279) (lf 213279))) (node (node (lf 8139287) (lf 25011713076) (lf 8139287) (lf 8139287)) (node (lf 17062196767) (lf 17483234322472) (lf 17062196767) (lf 17062196767)) (node (lf 28625477) (lf 11291504691208) (lf 28625477) (lf 28625477)) (node (lf 217429) (lf 12254093272100) (lf 217429) (lf 217429))) (node (node (lf 87715) (lf 12527360036888) (lf 87715) (lf 87715)) (node (lf 8177645701663940) (lf 7893830477048884) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12885122300288046) (lf 11703822603276) (lf 12885122300288046) (lf 12885122300288046)) (node (lf 58820192) (lf 16241715605554) (lf 58820192) (lf 58820192))) (node (node (lf 14910508559) (lf 24441802780) (lf 14910508559) (lf 14910508559)) (node (lf 124627) (lf 16247763818508) (lf 124627) (lf 124627)) (node (lf 31773241) (lf 8600948529221644) (lf 31773241) (lf 31773241)) (lf 26221245480)))) (node (node (node (node (lf 99975) (lf 26220194862) (lf 99975) (lf 99975)) (node (lf 8201201189) (lf 30089960476) (lf 8201201189) (lf 8201201189)) (node (lf 111315) (lf 16795911120916) (lf 111315) (lf 111315)) (node (lf 59965) (lf 8600948797657102) (lf 59965) (lf 59965))) (node (node (lf 53288587) (lf 41441310) (lf 53288587) (lf 53288587)) (node (lf 8471737907) (lf 7894102402167838) (lf 8471737907) (lf 8471737907)) (node (lf 47693) (lf 32804497464) (lf 47693) (lf 47693)) (node (lf 197939) (lf 15965777612842) (lf 197939) (lf 197939))) (node (node (lf 21649238665) (lf 34140126266) (lf 21649238665) (lf 21649238665)) (node (lf 49903776) (lf 12806265531436) (lf 49903776) (lf 49903776)) (node (lf 62771943) (lf 7329775102217224) (lf 62771943) (lf 62771943)) (node (lf 207209) (lf 8600951750447140) (lf 207209) (lf 207209))) (node (node (lf 30917873314) (lf 14039194295320) (lf 30917873314) (lf 30917873314)) (node (lf 5984586550283113484) (lf 8739493169369146) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65923827) (lf 8596275604768780) (lf 65923827) (lf 65923827)) (node (lf 14594741413912) (lf 7331843665856572) (lf 14594741413912) (lf 14594741413912)))) (node (node (node (lf 18098693) (lf 14043243649078) (lf 18098693) (lf 18098693)) (node (lf 5552520258781471764) (lf 15418152481820) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 23374409) (lf 29973573668) (lf 23374409) (lf 23374409)) (node (lf 62049) (lf 8596276678510612) (lf 62049) (lf 62049))) (node (node (lf 27686409350) (lf 52465704) (lf 27686409350) (lf 27686409350)) (node (lf 33738815147) (lf 24441805864) (lf 33738815147) (lf 33738815147)) (node (lf 12391577405141072) (lf 16386432490600) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 215355) (lf 15968193531964) (lf 215355) (lf 215355))) (node (node (lf 3899402765) (lf 30120394836) (lf 3899402765) (lf 3899402765)) (node (lf 8036632798268098) (lf 17482160576556) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33481412297) (lf 8175711867140104) (lf 33481412297) (lf 33481412297)) (node (lf 215421) (lf 8175715893671974) (lf 215421) (lf 215421))) (node (node (lf 5372023466279846922) (lf 8949357889481752) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 106063) (lf 14522662278152) (lf 106063) (lf 106063)) (node (lf 33484548789) (lf 12250872046604) (lf 33484548789) (lf 33484548789)) (lf 30107549724))) (node (node (node (lf 37556871) (lf 17483252431956) (lf 37556871) (lf 37556871)) (node (lf 16791892478100) (lf 14589757509662) (lf 16791892478100) (lf 16791892478100)) (node (lf 65385113) (lf 16247770634278) (lf 65385113) (lf 65385113)) (node (lf 211225) (lf 16787446984724) (lf 211225) (lf 211225))) (node (node (lf 28628560531) (lf 66649132) (lf 28628560531) (lf 28628560531)) (node (lf 16017965) (lf 17066889341992) (lf 16017965) (lf 16017965)) (node (lf 124647) (lf 8172413332232200) (lf 124647) (lf 124647)) (node (lf 212301) (lf 6626091413294116) (lf 212301) (lf 212301))) (node (node (lf 7824008685366414) (lf 10878089968664) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14112033289) (lf 17067426214958) (lf 14112033289) (lf 14112033289)) (node (lf 65918635) (lf 6624438924614668) (lf 65918635) (lf 65918635)) (node (lf 47269428) (lf 8175716430542890) (lf 47269428) (lf 47269428))) (node (node (lf 14645746213) (lf 21216902172) (lf 14645746213) (lf 14645746213)) (node (lf 23100636305480) (lf 15346491738124) (lf 23100636305480) (lf 23100636305480)) (node (lf 64874167) (lf 8316449893414924) (lf 64874167) (lf 64874167)) (lf 13770109259806))) (node (node (node (lf 9293627408781828) (lf 34131213336) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 16930540702870) (lf 13765120646174) (lf 16930540702870) (lf 16930540702870)) (node (lf 114331) (lf 16795916888106) (lf 114331) (lf 114331)) (node (lf 220447) (lf 16239850215460) (lf 220447) (lf 220447))) (node (node (lf 41759383) (lf 28501387316) (lf 41759383) (lf 41759383)) (node (lf 17062190623) (lf 24172846124) (lf 17062190623) (lf 17062190623)) (node (lf 62247653) (lf 12940772145160) (lf 62247653) (lf 62247653)) (node (lf 214359) (lf 12941289091108) (lf 214359) (lf 214359))) (node (node (lf 6050564613) (lf 15413589069848) (lf 6050564613) (lf 6050564613)) (node (lf 8177645701663880) (lf 8949636525487156) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770895) (lf 13078212148236) (lf 62770895) (lf 62770895)) (node (lf 66684542) (lf 8601228507404338) (lf 66684542) (lf 66684542))) (node (node (lf 5514450355327091730) (lf 34124353564) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523140) (lf 15346492262414) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484826856) (lf 6625951021549582) (lf 33484826856) (lf 33484826856)) (lf 34134096936))))) (node (node (node (node (node (lf 9733) (lf 26220194860) (lf 9733) (lf 9733)) (node (lf 32664022707) (lf 27400362012) (lf 32664022707) (lf 32664022707)) (node (lf 32941386389) (lf 15349981936654) (lf 32941386389) (lf 32941386389)) (node (lf 128635) (lf 12938336301070) (lf 128635) (lf 128635))) (node (node (lf 13764332424324) (lf 47212572) (lf 13764332424324) (lf 13764332424324)) (node (lf 16255315497) (lf 7471477617092638) (lf 16255315497) (lf 16255315497)) (node (lf 104091) (lf 25254721592) (lf 104091) (lf 104091)) (node (lf 207141) (lf 22322114598) (lf 207141) (lf 207141))) (node (node (lf 41758343) (lf 26891292726) (lf 41758343) (lf 41758343)) (node (lf 50163359) (lf 33317477420) (lf 50163359) (lf 50163359)) (node (lf 62245573) (lf 16239307053064) (lf 62245573) (lf 62245573)) (node (lf 218459) (lf 16789594468388) (lf 218459) (lf 218459))) (node (node (lf 30648912546) (lf 12802238994456) (lf 30648912546) (lf 30648912546)) (node (lf 61709003) (lf 8953897133076532) (lf 61709003) (lf 61709003)) (node (lf 122605) (lf 16376747056140) (lf 122605) (lf 122605)) (node (lf 21917358104) (lf 16243057784888) (lf 21917358104) (lf 21917358104)))) (node (node (node (lf 99987) (lf 34142485550) (lf 99987) (lf 99987)) (node (lf 15717393941) (lf 15417347172380) (lf 15717393941) (lf 15717393941)) (node (lf 108231) (lf 28364587050) (lf 108231) (lf 108231)) (node (lf 33355327) (lf 12253580518420) (lf 33355327) (lf 33355327))) (node (node (lf 4830535840238408708) (lf 26885001246) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 5660817894048289818) (lf 8950870523287582) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58043085) (lf 16246165788732) (lf 58043085) (lf 58043085)) (node (lf 211253) (lf 13080633310258) (lf 211253) (lf 211253))) (node (node (lf 14864921996424) (lf 33338486856) (lf 14864921996424) (lf 14864921996424)) (node (lf 100933) (lf 15417615608876) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 8174474916549640) (lf 64868007) (lf 64868007)) (node (lf 218023) (lf 12254361707558) (lf 218023) (lf 218023))) (node (node (lf 5513169417) (lf 7049264343574552) (lf 5513169417) (lf 5513169417)) (node (lf 28105345677) (lf 8952248670928954) (lf 28105345677) (lf 28105345677)) (node (lf 125557) (lf 7329775639088140) (lf 125557) (lf 125557)) (node (lf 42749980) (lf 8319479992864828) (lf 42749980) (lf 42749980)))) (node (node (node (lf 51712645) (lf 17066900647990) (lf 51712645) (lf 51712645)) (node (lf 32932981427) (lf 15420836846620) (lf 32932981427) (lf 32932981427)) (node (lf 23368217) (lf 16246159497252) (lf 23368217) (lf 23368217)) (node (lf 205711) (lf 6626364143719444) (lf 205711) (lf 205711))) (node (node (lf 13380115) (lf 66649128) (lf 13380115) (lf 13380115)) (node (lf 8809175004832922) (lf 34124356648) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 15491736379552) (lf 16799286225004) (lf 15491736379552) (lf 15491736379552)) (node (lf 209815) (lf 15969267273796) (lf 209815) (lf 209815))) (node (node (lf 5119330265992800268) (lf 34156379256) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 101959) (lf 17484844941356) (lf 101959) (lf 101959)) (node (lf 17073763371208) (lf 7331836686534664) (lf 17073763371208) (lf 17073763371208)) (node (lf 215423) (lf 8601226896791590) (lf 215423) (lf 215423))) (node (node (lf 31455794850) (lf 8738526533284888) (lf 31455794850) (lf 31455794850)) (node (lf 6020685853485730830) (lf 14525078206472) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8742593090398388) (lf 13075507343372) (lf 8742593090398388) (lf 8742593090398388)) (lf 26213896222))) (node (node (node (lf 52240007) (lf 39868440) (lf 52240007) (lf 52240007)) (node (lf 8470687271) (lf 12390725867550) (lf 8470687271) (lf 8470687271)) (node (lf 42571) (lf 14525087119402) (lf 42571) (lf 42571)) (node (lf 211229) (lf 8598475701782548) (lf 211229) (lf 211229))) (node (node (lf 12389946041476) (lf 53516334) (lf 12389946041476) (lf 12389946041476)) (node (lf 49640628) (lf 17479744648232) (lf 49640628) (lf 49640628)) (node (lf 124611) (lf 9776433994760) (lf 124611) (lf 124611)) (node (lf 215375) (lf 11704337454116) (lf 215375) (lf 215375))) (node (node (lf 30107057304) (lf 7258858749180952) (lf 30107057304) (lf 30107057304)) (node (lf 31325523593) (lf 17482160576558) (lf 31325523593) (lf 31325523593)) (node (lf 12814616116631596) (lf 11015017211916) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 52528712) (lf 8386960103603242) (lf 52528712) (lf 52528712))) (node (node (lf 6319525391) (lf 14177439071260) (lf 6319525391) (lf 6319525391)) (node (lf 54893257) (lf 29967282188) (lf 54893257) (lf 54893257)) (node (lf 127609) (lf 8316587332369420) (lf 127609) (lf 127609)) (lf 15419376713758)))) (node (node (node (node (lf 71301) (lf 27431573548) (lf 71301) (lf 71301)) (node (lf 8527424074368146) (lf 34124355612) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600134121530516) (lf 14522128550932) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975475) (lf 8175712672446478) (lf 66975475) (lf 66975475))) (node (node (lf 11279883) (lf 53516316) (lf 11279883) (lf 11279883)) (node (lf 16255314457) (lf 7049402587835422) (lf 16255314457) (lf 16255314457)) (node (lf 25475669) (lf 28371355704) (lf 25475669) (lf 25475669)) (node (lf 204071) (lf 16240118650918) (lf 204071) (lf 204071))) (node (node (lf 78361) (lf 33333768246) (lf 78361) (lf 78361)) (node (lf 34275686071) (lf 13768073439276) (lf 34275686071) (lf 34275686071)) (node (lf 60132005) (lf 11288262494216) (lf 60132005) (lf 60132005)) (node (lf 213345) (lf 8175715625236516) (lf 213345) (lf 213345))) (node (node (lf 85543) (lf 14588952205336) (lf 85543) (lf 85543)) (node (lf 105037) (lf 7191380249055286) (lf 105037) (lf 105037)) (node (lf 62247633) (lf 6274107029604364) (lf 62247633) (lf 62247633)) (node (lf 12391423174680) (lf 14319173532728) (lf 12391423174680) (lf 12391423174680)))) (node (node (node (lf 5509637) (lf 14044992935988) (lf 5509637) (lf 5509637)) (node (lf 7664323093) (lf 13768341875740) (lf 7664323093) (lf 7664323093)) (node (lf 114327) (lf 28369305660) (lf 114327) (lf 114327)) (node (lf 17557085609182) (lf 15964432289812) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 53549706) (lf 33327476766) (lf 53549706) (lf 53549706)) (node (lf 25416263339) (lf 8741138678726686) (lf 25416263339) (lf 25416263339)) (node (lf 65119) (lf 16797532219452) (lf 65119) (lf 65119)) (node (lf 214327) (lf 25274906680) (lf 214327) (lf 214327))) (node (node (lf 15482395) (lf 30118297676) (lf 15482395) (lf 15482395)) (node (lf 5840189336398889988) (lf 14181197181996) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408839240) (lf 13074970472456) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 203659) (lf 13078997004326) (lf 203659) (lf 203659))) (node (node (lf 14103629321) (lf 8738114216421400) (lf 14103629321) (lf 14103629321)) (node (lf 31867640461) (lf 8950876160432200) (lf 31867640461) (lf 31867640461)) (node (lf 30714421) (lf 6626363069977612) (lf 30714421) (lf 30714421)) (node (lf 26219669532) (lf 8601229849581628) (lf 26219669532) (lf 26219669532)))) (node (node (node (lf 43330181) (lf 15418170064954) (lf 43330181) (lf 43330181)) (node (lf 25414683285) (lf 17484844941340) (lf 25414683285) (lf 25414683285)) (node (lf 65385173) (lf 15347303863334) (lf 65385173) (lf 65385173)) (node (lf 206089) (lf 7330601346556948) (lf 206089) (lf 206089))) (node (node (lf 7121154581) (lf 48788524) (lf 7121154581) (lf 7121154581)) (node (lf 96829) (lf 17478939338792) (lf 96829) (lf 96829)) (node (lf 6381115388755739682) (lf 5850244757067784) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 202053) (lf 16245755795536) (lf 202053) (lf 202053))) (node (node (lf 10069198377858070) (lf 20413167640) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 52792967) (lf 15417347172398) (lf 52792967) (lf 52792967)) (node (lf 62773995) (lf 8599298724896776) (lf 62773995) (lf 62773995)) (node (lf 42807320) (lf 12942094397482) (lf 42807320) (lf 42807320))) (node (node (lf 8199099941) (lf 8739488605966360) (lf 8199099941) (lf 8199099941)) (node (lf 8389164252632206) (lf 15972884860936) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 31780407) (lf 16236615331852) (lf 31780407) (lf 31780407)) (lf 26213899294))) (node (node (node (lf 70153) (lf 25004373016) (lf 70153) (lf 70153)) (node (lf 5588619561984091158) (lf 14039999600670) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114397) (lf 14526160865322) (lf 114397) (lf 114397)) (node (lf 218397) (lf 12254120535076) (lf 218397) (lf 218397))) (node (node (lf 14592727393412) (lf 65073198) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062196791) (lf 17482160576552) (lf 17062196791) (lf 17062196791)) (node (lf 28627557) (lf 11015016163336) (lf 28627557) (lf 28627557)) (node (lf 211285) (lf 8315216164049956) (lf 211285) (lf 211285))) (node (node (lf 26147) (lf 8947708622027800) (lf 26147) (lf 26147)) (node (lf 29180138121) (lf 17488066179118) (lf 29180138121) (lf 29180138121)) (node (lf 122479) (lf 8595176093132812) (lf 122479) (lf 122479)) (node (lf 55658068) (lf 12943168139314) (lf 55658068) (lf 55658068))) (node (node (lf 14910510607) (lf 17475986537500) (lf 14910510607) (lf 14910510607)) (node (lf 43603) (lf 14526153000972) (lf 43603) (lf 43603)) (node (lf 31779385) (lf 8316999649232908) (lf 31779385) (lf 31779385)) (lf 24470383656)))) (node (node (node (node (lf 71303) (lf 33337176108) (lf 71303) (lf 71303)) (node (lf 7664330277) (lf 27400363036) (lf 7664330277) (lf 7664330277)) (node (lf 45591) (lf 14526155098132) (lf 45591) (lf 45591)) (node (lf 65918651) (lf 8386956345506830) (lf 65918651) (lf 65918651))) (node (node (lf 53287563) (lf 65073180) (lf 53287563) (lf 53287563)) (node (lf 5624718383880622104) (lf 8949358694788126) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 24422989) (lf 31733897272) (lf 24422989) (lf 24422989)) (node (lf 204075) (lf 13079559568426) (lf 204075) (lf 204075))) (node (node (lf 9857679021583368) (lf 28502960186) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50166433) (lf 15417347172396) (lf 50166433) (lf 50166433)) (node (lf 27577895) (lf 8314800089090056) (lf 27577895) (lf 27577895)) (node (lf 199017) (lf 8316590553594916) (lf 199017) (lf 199017))) (node (node (lf 5299825684776764422) (lf 12389920562200) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 14649952781) (lf 8741141899952182) (lf 14649952781) (lf 14649952781)) (node (lf 32005804240) (lf 8174063136557068) (lf 32005804240) (lf 32005804240)) (node (lf 13425302336536) (lf 16799258171448) (lf 13425302336536) (lf 13425302336536)))) (node (node (node (lf 9705989) (lf 17478949076020) (lf 9705989) (lf 9705989)) (node (lf 15719492133) (lf 17479207775260) (lf 15719492133) (lf 15719492133)) (node (lf 8670640303869078) (lf 15346766466084) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65145) (lf 11289873106964) (lf 65145) (lf 65145))) (node (node (lf 10615537167) (lf 47212584) (lf 10615537167) (lf 10615537167)) (node (lf 33738290859) (lf 24172845096) (lf 33738290859) (lf 33738290859)) (node (lf 130783) (lf 16246167885892) (lf 130783) (lf 130783)) (node (lf 205113) (lf 31717382200) (lf 205113) (lf 205113))) (node (node (lf 49100435) (lf 30118821966) (lf 49100435) (lf 49100435)) (node (lf 30791801541) (lf 17481623703596) (lf 30791801541) (lf 30791801541)) (node (lf 12674634408824872) (lf 6697968228399112) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 211325) (lf 6697972254930982) (lf 211325) (lf 211325))) (node (node (lf 14107824649) (lf 7471614250740760) (lf 14107824649) (lf 14107824649)) (node (lf 8318658068976780) (lf 15343537888264) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32947153589) (lf 8174475453420556) (lf 32947153589) (lf 32947153589)) (node (lf 26221245468) (lf 8390124689217604) (lf 26221245468) (lf 26221245468)))) (node (node (node (lf 3936775) (lf 17481641819208) (lf 3936775) (lf 3936775)) (node (lf 12943601780884) (lf 12528165343262) (lf 12943601780884) (lf 12943601780884)) (node (lf 59093657) (lf 15349988228134) (lf 59093657) (lf 59093657)) (node (lf 206095) (lf 13076581085204) (lf 206095) (lf 206095))) (node (node (lf 4974933052512019460) (lf 55617580) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16021037) (lf 14180660309032) (lf 16021037) (lf 16021037)) (node (lf 117443) (lf 6624300948789256) (lf 117443) (lf 117443)) (node (lf 213321) (lf 16799269709932) (lf 213321) (lf 213321))) (node (node (lf 7824008820896918) (lf 15413589063704) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 102985) (lf 17066889341998) (lf 102985) (lf 102985)) (node (lf 65920747) (lf 5780013988191244) (lf 65920747) (lf 65920747)) (node (lf 83500) (lf 16790399774762) (lf 83500) (lf 83500))) (node (node (lf 14645746219) (lf 8740313239693336) (lf 14645746219) (lf 14645746219)) (node (lf 13040393805) (lf 15343538936844) (lf 13040393805) (lf 13040393805)) (node (lf 65400551) (lf 6909074999375884) (lf 65400551) (lf 65400551)) (lf 12803741611038))) (node (node (node (lf 9293627404848132) (lf 28494047256) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 16930540709030) (lf 12390725868574) (lf 16930540709030) (lf 16930540709030)) (node (lf 113307) (lf 16247771682858) (lf 113307) (lf 113307)) (node (lf 215327) (lf 13491071125540) (lf 215327) (lf 215327))) (node (node (lf 14430743) (lf 26890768436) (lf 14430743) (lf 14430743)) (node (lf 8470158879) (lf 17072526508072) (lf 8470158879) (lf 8470158879)) (node (lf 28625445) (lf 11703821554696) (lf 28625445) (lf 28625445)) (node (lf 218453) (lf 6626916047021092) (lf 218453) (lf 218453))) (node (node (lf 91811) (lf 12802238992408) (lf 91811) (lf 91811)) (node (lf 7614145052117128) (lf 8738255413472308) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66969323) (lf 12253578421260) (lf 66969323) (lf 66969323)) (node (lf 65095288) (lf 16791473516594) (lf 65095288) (lf 65095288))) (node (node (lf 14914706959) (lf 24979722268) (lf 14914706959) (lf 14914706959)) (node (lf 108179) (lf 16385202773004) (lf 108179) (lf 108179)) (node (lf 33485089513) (lf 8601223407130636) (lf 33485089513) (lf 33485089513)) (lf 30107549736)))) (node (node (node (node (lf 75403) (lf 25007256622) (lf 75403) (lf 75403)) (node (lf 8201201173) (lf 33317477404) (lf 8201201173) (lf 8201201173)) (node (lf 114393) (lf 22053692964) (lf 114393) (lf 114393)) (node (lf 55869) (lf 8601223675566094) (lf 55869) (lf 55869))) (node (node (lf 44906123) (lf 41442334) (lf 44906123) (lf 44906123)) (node (lf 8471737899) (lf 8738527338591262) (lf 8471737899) (lf 8471737899)) (node (lf 24418845) (lf 15349993995324) (lf 24418845) (lf 24418845)) (node (lf 202035) (lf 16240655521834) (lf 202035) (lf 202035))) (node (node (lf 11015690987656) (lf 27432884296) (lf 11015690987656) (lf 11015690987656)) (node (lf 35395) (lf 13768341875756) (lf 35395) (lf 35395)) (node (lf 64869095) (lf 8174200038640648) (lf 64869095) (lf 64869095)) (node (lf 209257) (lf 8390120394250276) (lf 209257) (lf 209257))) (node (node (lf 30913938566) (lf 14588952206360) (lf 30913938566) (lf 30913938566)) (node (lf 5984586549879670796) (lf 8739768047278138) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 64349875) (lf 5992769489751052) (lf 64349875) (lf 64349875)) (node (lf 15419375140888) (lf 8176268602279996) (lf 15419375140888) (lf 15419375140888)))) (node (node (node (lf 18106885) (lf 14180682603574) (lf 18106885) (lf 18106885)) (node (lf 5552520258378024980) (lf 17067426214940) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 31765077) (lf 14525085546532) (lf 31765077) (lf 31765077)) (node (lf 51572699232) (lf 6274245542300692) (lf 51572699232) (lf 51572699232))) (node (node (lf 27690344074) (lf 53516328) (lf 27690344074) (lf 27690344074)) (node (lf 25145726619) (lf 24979725352) (lf 25145726619) (lf 25145726619)) (node (lf 30257029793) (lf 16798746208360) (lf 30257029793) (lf 30257029793)) (node (lf 219451) (lf 16243071440956) (lf 219451) (lf 219451))) (node (node (lf 8194894349) (lf 33341632596) (lf 8194894349) (lf 8194894349)) (node (lf 7473132551373956) (lf 17070110579756) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65393381) (lf 8316449356544008) (lf 65393381) (lf 65393381)) (node (lf 219517) (lf 8316453383075878) (lf 219517) (lf 219517))) (node (node (lf 5372024290913567754) (lf 7049676660438040) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14919441935) (lf 15347295998984) (lf 14919441935) (lf 14919441935)) (node (lf 32943483573) (lf 6626912825795596) (lf 32943483573) (lf 32943483573)) (lf 30115938332))) (node (node (node (lf 39654023) (lf 17484863044704) (lf 39654023) (lf 39654023)) (node (lf 16792832788628) (lf 15414394376222) (lf 16792832788628) (lf 16792832788628)) (node (lf 8741146621743256) (lf 16385209588774) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 213273) (lf 7331288541329428) (lf 213273) (lf 213273))) (node (node (lf 24333593221) (lf 47212590) (lf 24333593221) (lf 24333593221)) (node (lf 16017949) (lf 17479207775272) (lf 16017949) (lf 16017949)) (node (lf 118467) (lf 8313150821636104) (lf 118467) (lf 118467)) (node (lf 216397) (lf 6696460157996068) (lf 216397) (lf 216397))) (node (node (lf 42286745) (lf 6344065068055576) (lf 42286745) (lf 42286745)) (node (lf 14114132489) (lf 17479744648238) (lf 14114132489) (lf 14114132489)) (node (lf 61707947) (lf 6694807669316620) (lf 61707947) (lf 61707947)) (node (lf 51210292) (lf 8316453919946794) (lf 51210292) (lf 51210292))) (node (node (lf 14641547789) (lf 21218475036) (lf 14641547789) (lf 14641547789)) (node (lf 54894285) (lf 14522126453772) (lf 54894285) (lf 54894285)) (node (lf 66973415) (lf 8386818638116876) (lf 66973415) (lf 66973415)) (lf 14044987168798))) (node (node (node (lf 27017941639) (lf 41434140) (lf 27017941639) (lf 27017941639)) (node (lf 7664855593) (lf 15414394379294) (lf 7664855593) (lf 7664855593)) (node (lf 108235) (lf 14525089216562) (lf 108235) (lf 108235)) (node (lf 198949) (lf 16377289169956) (lf 198949) (lf 198949))) (node (node (lf 40185479) (lf 30112006196) (lf 40185479) (lf 40185479)) (node (lf 11197297449266222) (lf 24441805868) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 64344805) (lf 13078211099656) (lf 64344805) (lf 64344805)) (node (lf 221527) (lf 13078728568868) (lf 221527) (lf 221527))) (node (node (lf 5263726380768838660) (lf 17062862802968) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8177645701662856) (lf 7262023603230772) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66969295) (lf 13490529011724) (lf 66969295) (lf 66969295)) (node (lf 26212317208) (lf 13081949796408) (lf 26212317208) (lf 26212317208))) (node (node (lf 5516420955310679586) (lf 12081180) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6128138514200037396) (lf 15346760698894) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484826840) (lf 8314800894396430) (lf 33484826840) (lf 33484826840)) (lf 51141676))))) (node (node (node (node (node (lf 9735) (lf 26221245484) (lf 9735) (lf 9735)) (node (lf 6556824359486610) (lf 27669321756) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 32939281045) (lf 15972886433806) (lf 32939281045) (lf 32939281045)) (node (lf 65147) (lf 13488094212110) (lf 65147) (lf 65147))) (node (node (lf 26883461766) (lf 47737884) (lf 26883461766) (lf 26883461766)) (node (lf 16255315481) (lf 7893690085304350) (lf 16255315481) (lf 16255315481)) (node (lf 128667) (lf 28369254456) (lf 128667) (lf 128667)) (node (lf 208165) (lf 12941583743014) (lf 208165) (lf 208165))) (node (node (lf 48053911) (lf 27428165686) (lf 48053911) (lf 48053911)) (node (lf 66944695) (lf 34124356652) (lf 66944695) (lf 66944695)) (node (lf 62245541) (lf 16789062871048) (lf 62245541) (lf 62245541)) (node (lf 221531) (lf 6697971986495524) (lf 221531) (lf 221531))) (node (node (lf 30644978820) (lf 13764315338776) (lf 30644978820) (lf 30644978820)) (node (lf 53843595) (lf 7190418176373814) (lf 53843595) (lf 53843595)) (node (lf 62771921) (lf 16789063919628) (lf 62771921) (lf 62771921)) (node (lf 26212325400) (lf 16380497262648) (lf 26212325400) (lf 26212325400)))) (node (node (node (lf 6836920372497540) (lf 12531146714164) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8202250789) (lf 17066620905500) (lf 8202250789) (lf 8202250789)) (node (lf 126675) (lf 29975199786) (lf 126675) (lf 126675)) (node (lf 33349183) (lf 21513662484) (lf 33349183) (lf 33349183))) (node (node (lf 37033092) (lf 27421874206) (lf 37033092) (lf 37033092)) (node (lf 5660817756472759322) (lf 8739901728136222) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 30122813644) (lf 16247776401468) (lf 30122813644) (lf 30122813644)) (node (lf 219445) (lf 15966851354674) (lf 219445) (lf 219445))) (node (node (lf 14864921995400) (lf 34143796296) (lf 14864921995400) (lf 14864921995400)) (node (lf 11428729413) (lf 17066889341996) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 6626912288924680) (lf 60657319) (lf 60657319)) (node (lf 199029) (lf 6626916315456550) (lf 199029) (lf 199029))) (node (node (lf 14103629349) (lf 7190001832978456) (lf 14103629349) (lf 14103629349)) (node (lf 29717011085) (lf 8953897938382906) (lf 29717011085) (lf 29717011085)) (node (lf 31779413) (lf 8174200575511564) (lf 31779413) (lf 31779413)) (node (lf 51138588) (lf 8389848737566780) (lf 51138588) (lf 51138588)))) (node (node (node (lf 39131781) (lf 13768902611002) (lf 39131781) (lf 39131781)) (node (lf 24340417173) (lf 15421642156060) (lf 24340417173) (lf 24340417173)) (node (lf 31765017) (lf 16247770109988) (lf 31765017) (lf 31765017)) (node (lf 207763) (lf 8596688995374100) (lf 207763) (lf 207763))) (node (node (lf 40708755) (lf 23596) (lf 40708755) (lf 40708755)) (node (lf 8809175004828826) (lf 12531118139432) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 15491735330976) (lf 5005819820644360) (lf 15491735330976) (lf 15491735330976)) (node (lf 222127) (lf 16244145182788) (lf 222127) (lf 222127))) (node (node (lf 9998691925764108) (lf 10878086297624) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 20746823) (lf 17488066179116) (lf 20746823) (lf 20746823)) (node (lf 120427) (lf 8177086256685064) (lf 120427) (lf 120427)) (node (lf 217471) (lf 12254898578474) (lf 217471) (lf 217471))) (node (node (lf 31451858058) (lf 8949632767390744) (lf 31451858058) (lf 31451858058)) (node (lf 6020685853350202382) (lf 15349711927304) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16868812368052) (lf 13487825776652) (lf 16868812368052) (lf 16868812368052)) (lf 21918930974))) (node (node (node (lf 43855495) (lf 39869464) (lf 43855495) (lf 43855495)) (node (lf 8470160935) (lf 12528165345310) (lf 8470160935) (lf 8470160935)) (node (lf 38427) (lf 15349720840234) (lf 38427) (lf 38427)) (node (lf 212253) (lf 8601224480872468) (lf 212253) (lf 212253))) (node (node (lf 14588969297028) (lf 54041646) (lf 14588969297028) (lf 14588969297028)) (node (lf 97855) (lf 17069305270312) (lf 97855) (lf 97855)) (node (lf 124579) (lf 6624438387743752) (lf 124579) (lf 124579)) (node (lf 216399) (lf 6626366291203108) (lf 216399) (lf 216399))) (node (node (lf 18979) (lf 7469964983286808) (lf 18979) (lf 18979)) (node (lf 31327621829) (lf 15421642156078) (lf 31327621829) (lf 31327621829)) (node (lf 62248653) (lf 6273007517968396) (lf 62248653) (lf 62248653)) (node (lf 53560908) (lf 8317003675764778) (lf 53560908) (lf 53560908))) (node (node (lf 14910510631) (lf 14589757504540) (lf 14910510631) (lf 14910510631)) (node (lf 59089613) (lf 14525079255052) (lf 59089613) (lf 59089613)) (node (lf 16271600185) (lf 8386956077071372) (lf 16271600185) (lf 16271600185)) (lf 17480961031198)))) (node (node (node (node (lf 75397) (lf 27700010028) (lf 75397) (lf 75397)) (node (lf 8527424342803602) (lf 24441805852) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8599858840176788) (lf 14522665423892) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975467) (lf 8316450161850382) (lf 66975467) (lf 66975467))) (node (node (lf 37558923) (lf 54041628) (lf 37558923) (lf 37558923)) (node (lf 16255308313) (lf 7471615056047134) (lf 16255308313) (lf 16255308313)) (node (lf 25475661) (lf 31193878584) (lf 25475661) (lf 25475661)) (node (lf 208167) (lf 12254925841450) (lf 208167) (lf 208167))) (node (node (lf 7656974857) (lf 34139077686) (lf 7656974857) (lf 7656974857)) (node (lf 34275686047) (lf 14042952394796) (lf 34275686047) (lf 34275686047)) (node (lf 8601235784829092) (lf 6625950216243208) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 220075) (lf 8316453114640420) (lf 220075) (lf 220075))) (node (node (lf 7394316839) (lf 15413589071896) (lf 7394316839) (lf 7394316839)) (node (lf 14651005509) (lf 7895342573983798) (lf 14651005509) (lf 14651005509)) (node (lf 121577) (lf 11288799365132) (lf 121577) (lf 121577)) (node (lf 12528862129176) (lf 16243326221368) (lf 12528862129176) (lf 12528862129176)))) (node (node (node (lf 9703941) (lf 15417364758580) (lf 9703941) (lf 9703941)) (node (lf 15718443557) (lf 14043220831260) (lf 15718443557) (lf 15718443557)) (node (lf 126663) (lf 29979918396) (lf 126663) (lf 126663)) (node (lf 17557085600958) (lf 16239310198804) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 27417449604) (lf 34132786206) (lf 27417449604) (lf 27417449604)) (node (lf 25416263323) (lf 8952244912832542) (lf 25416263323) (lf 25416263323)) (node (lf 48671) (lf 15352410447934) (lf 48671) (lf 48671)) (node (lf 219447) (lf 25543343160) (lf 219447) (lf 219447))) (node (node (lf 41760403) (lf 33339535436) (lf 41760403) (lf 41760403)) (node (lf 5840189336935760900) (lf 15418152481836) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408839208) (lf 14311925772296) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 215971) (lf 14315952304166) (lf 215971) (lf 215971))) (node (node (lf 7661177353) (lf 8949220450527256) (lf 7661177353) (lf 7661177353)) (node (lf 8318658068976836) (lf 8739907365280840) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6705586425683814452) (lf 6696731814679564) (lf 6705586425683814452) (lf 6705586425683814452)) (node (lf 24470383644) (lf 8598481338927166) (lf 24470383644) (lf 24470383644)))) (node (node (node (lf 51718789) (lf 15419384053818) (lf 51718789) (lf 51718789)) (node (lf 32932981413) (lf 17488066179100) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 29974097958) (lf 56994457) (lf 56994457)) (node (lf 208137) (lf 8315763772384276) (lf 208137) (lf 208137))) (node (node (lf 11416121877) (lf 52465708) (lf 11416121877) (lf 11416121877)) (node (lf 8202775069) (lf 12806265531432) (lf 8202775069) (lf 8202775069)) (node (lf 118501) (lf 5990982246471688) (lf 118501) (lf 118501)) (node (lf 204101) (lf 16248977021032) (lf 204101) (lf 204101))) (node (node (lf 5155429569463331854) (lf 12389920552984) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 60661447) (lf 17066620905518) (lf 60661447) (lf 60661447)) (node (lf 65919723) (lf 8319473013542920) (lf 65919723) (lf 65919723)) (node (lf 51195928) (lf 13491852308522) (lf 51195928) (lf 51195928))) (node (node (lf 6051088909) (lf 7262019845134360) (lf 6051088909) (lf 6051088909)) (node (lf 8389164117101710) (lf 16246152157192) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33353271) (lf 16374054809612) (lf 33353271) (lf 33353271)) (lf 12391424747550))) (node (node (node (lf 9808654857) (lf 26883428376) (lf 9808654857) (lf 9808654857)) (node (lf 5588619561984085014) (lf 14177439078430) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 113363) (lf 15971283161130) (lf 113363) (lf 113363)) (node (lf 220445) (lf 22053679140) (lf 220445) (lf 220445))) (node (node (lf 14592728181380) (lf 66649134) (lf 14592728181380) (lf 14592728181380)) (node (lf 8471207455) (lf 15421642156072) (lf 8471207455) (lf 8471207455)) (node (lf 27576901) (lf 10188750858248) (lf 27576901) (lf 27576901)) (node (lf 212309) (lf 8385584908751908) (lf 212309) (lf 212309))) (node (node (lf 84643) (lf 20413173784) (lf 84643) (lf 84643)) (node (lf 31327621769) (lf 6556824327711796) (lf 31327621769) (lf 31327621769)) (node (lf 17074789935) (lf 11291505739788) (lf 17074789935) (lf 17074789935)) (node (lf 55674452) (lf 13080607617074) (lf 55674452) (lf 55674452))) (node (node (lf 8468057615) (lf 12079132) (lf 8468057615) (lf 8468057615)) (node (lf 109267) (lf 15972885909516) (lf 109267) (lf 109267)) (node (lf 16271069753) (lf 8598474628040716) (lf 16271069753) (lf 16271069753)) (lf 26220194856)))) (node (node (node (node (lf 75399) (lf 24201947182) (lf 75399) (lf 75399)) (node (lf 7664330261) (lf 27669322780) (lf 7664330261) (lf 7664330261)) (node (lf 60951) (lf 15971277393940) (lf 60951) (lf 60951)) (node (lf 17488499299514) (lf 8598062579612686) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 40705675) (lf 66649116) (lf 40705675) (lf 40705675)) (node (lf 10985778093510680) (lf 7049677465744414) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 47701) (lf 32002333752) (lf 47701) (lf 47701)) (node (lf 207147) (lf 13491876431914) (lf 207147) (lf 207147))) (node (node (lf 21649239701) (lf 30113579066) (lf 21649239701) (lf 21649239701)) (node (lf 97953) (lf 17066620905516) (lf 97953) (lf 97953)) (node (lf 29150759) (lf 6626087655197704) (lf 29150759) (lf 29150759)) (node (lf 201065) (lf 8317002870458404) (lf 201065) (lf 201065))) (node (node (lf 31052353159) (lf 12527360039960) (lf 31052353159) (lf 31052353159)) (node (lf 5984586550283113540) (lf 8952248134058038) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 124531) (lf 8314800625960972) (lf 124531) (lf 124531)) (node (lf 13765812719640) (lf 8316593774820412) (lf 13765812719640) (lf 13765812719640)))) (node (node (node (lf 18094597) (lf 12806293058614) (lf 18094597) (lf 18094597)) (node (lf 15719492117) (lf 13768878748700) (lf 15719492117) (lf 15719492117)) (node (lf 111193) (lf 14522669618212) (lf 111193) (lf 111193)) (node (lf 65121) (lf 6625951826855956) (lf 65121) (lf 65121))) (node (node (lf 9505146761122822) (lf 47737896) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 25684698795) (lf 24979724328) (lf 25684698795) (lf 25684698795)) (node (lf 114335) (lf 16248990390376) (lf 114335) (lf 114335)) (node (lf 210235) (lf 32791128120) (lf 210235) (lf 210235))) (node (node (lf 49100427) (lf 33340059726) (lf 49100427) (lf 49100427)) (node (lf 28642216581) (lf 14183613110316) (lf 28642216581) (lf 28642216581)) (node (lf 12674634408300584) (lf 6909074462504968) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 212349) (lf 6909078489036838) (lf 212349) (lf 212349))) (node (node (lf 7931189803) (lf 7893826718952472) (lf 7931189803) (lf 7931189803)) (node (lf 8318657665534092) (lf 14519709476872) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 33484557013) (lf 8315212942824460) (lf 33484557013) (lf 33484557013)) (node (lf 27431573532) (lf 8601235755161704) (lf 27431573532) (lf 27431573532)))) (node (node (node (lf 10228231) (lf 14595960645708) (lf 10228231) (lf 10228231)) (node (lf 16792832795812) (lf 12803044298782) (lf 16792832795812) (lf 16792832795812)) (node (lf 65385161) (lf 15972892725286) (lf 65385161) (lf 65385161)) (node (lf 205077) (lf 14313536385044) (lf 205077) (lf 205077))) (node (node (lf 4974933053048890372) (lf 58769452) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 16021021) (lf 14592978742312) (lf 16021021) (lf 16021021)) (node (lf 117411) (lf 6694669693491208) (lf 117411) (lf 117411)) (node (lf 216393) (lf 5992772710976548) (lf 216393) (lf 216393))) (node (node (lf 7824008820896910) (lf 17062862796824) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 14114132549) (lf 17479207775278) (lf 14114132549) (lf 14114132549)) (node (lf 62772939) (lf 5991120222297100) (lf 62772939) (lf 62772939)) (node (lf 99884) (lf 6697972791801898) (lf 99884) (lf 99884))) (node (node (lf 14641550861) (lf 8951419473799192) (lf 14641550861) (lf 14641550861)) (node (lf 13040393801) (lf 14519710525452) (lf 13040393801) (lf 13040393801)) (node (lf 65400503) (lf 7331287467587596) (lf 65400503) (lf 65400503)) (lf 13425303909406))) (node (node (node (lf 4758337233296296964) (lf 30104666136) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16930540709014) (lf 12528165346334) (lf 16930540709014) (lf 16930540709014)) (node (lf 114379) (lf 16383600024618) (lf 114379) (lf 114379)) (node (lf 217375) (lf 14315704852516) (lf 217375) (lf 217375))) (node (node (lf 14433815) (lf 27427641396) (lf 14433815) (lf 14433815)) (node (lf 17062194735) (lf 17484844941352) (lf 17062194735) (lf 17062194735)) (node (lf 30722629) (lf 12253577372680) (lf 30722629) (lf 30722629)) (node (lf 221525) (lf 7330603494040612) (lf 221525) (lf 221525))) (node (node (lf 84517) (lf 14039194292248) (lf 84517) (lf 84517)) (node (lf 8177095005538440) (lf 7894105354957876) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772943) (lf 21511565324) (lf 62772943) (lf 62772943)) (node (lf 65111672) (lf 6697973865543730) (lf 65111672) (lf 65111672))) (node (node (lf 91699) (lf 30089957404) (lf 91699) (lf 91699)) (node (lf 109141) (lf 16795909023756) (lf 109141) (lf 109141)) (node (lf 33484559065) (lf 11291506264078) (lf 33484559065) (lf 33484559065)) (lf 30115938344)))) (node (node (node (node (lf 83595) (lf 30107549742) (lf 83595) (lf 83595)) (node (lf 15719492147) (lf 34124356636) (lf 15719492147) (lf 15719492147)) (node (lf 111303) (lf 28363014180) (lf 111303) (lf 111303)) (node (lf 30726717) (lf 11291507836948) (lf 30726717) (lf 30726717))) (node (node (lf 53302923) (lf 24200636446) (lf 53302923) (lf 53302923)) (node (lf 8202774059) (lf 8949633572697118) (lf 8202774059) (lf 8202774059)) (node (lf 47645) (lf 14526165583932) (lf 47645) (lf 47645)) (node (lf 205107) (lf 16378094476330) (lf 205107) (lf 205107))) (node (node (lf 7610840062175368) (lf 27701320776) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 101059) (lf 14043220831276) (lf 101059) (lf 101059)) (node (lf 61198023) (lf 8314937528044552) (lf 61198023) (lf 61198023)) (node (lf 199021) (lf 8601226628356132) (lf 199021) (lf 199021))) (node (node (lf 15829951136902) (lf 15413589072920) (lf 15829951136902) (lf 15829951136902)) (node (lf 5984586550283110412) (lf 7895892866672698) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65924851) (lf 11426238319628) (lf 65924851) (lf 65924851)) (node (lf 17480959458328) (lf 8317006091683900) (lf 17480959458328) (lf 17480959458328)))) (node (node (node (lf 37032581) (lf 14592999467062) (lf 37032581) (lf 37032581)) (node (lf 5552520258781464596) (lf 17479744648220) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 23374361) (lf 15349719267364) (lf 23374361) (lf 23374361)) (node (lf 197891) (lf 6626089265810452) (lf 197891) (lf 197891))) (node (node (lf 27690344070) (lf 55617576) (lf 27690344070) (lf 27690344070)) (node (lf 33737762475) (lf 28476202024) (lf 33737762475) (lf 33737762475)) (node (lf 30255981217) (lf 16386966215788) (lf 30255981217) (lf 30255981217)) (node (lf 220475) (lf 16380510395452) (lf 220475) (lf 220475))) (node (node (lf 9996488740972556) (lf 34146942036) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8036082504795268) (lf 15421642156076) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197001) (lf 8386818101245960) (lf 61197001) (lf 61197001)) (node (lf 221565) (lf 8386822127777830) (lf 221565) (lf 221565))) (node (node (lf 5372024291182003210) (lf 7190414149841944) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14918915599) (lf 14523736024072) (lf 14918915599) (lf 14918915599)) (node (lf 17075377129684) (lf 7330600272815116) (lf 17075377129684) (lf 17075377129684)) (lf 34134096924))) (node (node (node (lf 43848327) (lf 39860248) (lf 43848327) (lf 43848327)) (node (lf 93751) (lf 17063668109342) (lf 93751) (lf 93751)) (node (lf 47691) (lf 14523744937002) (lf 47691) (lf 47691)) (node (lf 214297) (lf 8316450967156756) (lf 214297) (lf 214297))) (node (node (lf 28628560517) (lf 47737902) (lf 28628560517) (lf 28628560517)) (node (lf 16013853) (lf 14593515615272) (lf 16013853) (lf 16013853)) (node (lf 124651) (lf 11014210853896) (lf 124651) (lf 124651)) (node (lf 218445) (lf 8174203796737060) (lf 218445) (lf 218445))) (node (node (lf 30241275545) (lf 6414433812757528) (lf 30241275545) (lf 30241275545)) (node (lf 5912387943877872708) (lf 17069305270318) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8812479994762410) (lf 8172551308057612) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 47793718) (lf 8386822664648746) (lf 47793718) (lf 47793718))) (node (node (lf 14645746189) (lf 12528165338140) (lf 14645746189) (lf 14645746189)) (node (lf 54894281) (lf 14522663326732) (lf 54894281) (lf 54894281)) (node (lf 66973367) (lf 8597924872222732) (lf 66973367) (lf 66973367)) (lf 14178131155998))) (node (node (node (lf 20437077124) (lf 20508) (lf 20437077124) (lf 20437077124)) (node (lf 7664855577) (lf 17475986545694) (lf 7664855577) (lf 7664855577)) (node (lf 128723) (lf 14526162962482) (lf 128723) (lf 128723)) (node (lf 199973) (lf 16789606033444) (lf 199973) (lf 199973))) (node (node (lf 48050839) (lf 33333243956) (lf 48050839) (lf 48050839)) (node (lf 50165431) (lf 24979725356) (lf 50165431) (lf 50165431)) (node (lf 61196997) (lf 13490527963144) (lf 61196997) (lf 61196997)) (node (lf 210267) (lf 14315683868708) (lf 210267) (lf 210267))) (node (node (lf 5263726381305709572) (lf 17475181236248) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 104011) (lf 8740316997789748) (lf 104011) (lf 104011)) (node (lf 17486886587598) (lf 14315162738700) (lf 17486886587598) (lf 17486886587598)) (node (lf 11222520970264) (lf 13494268229688) (lf 11222520970264) (lf 11222520970264))) (node (node (lf 5516420680164066322) (lf 24172845084) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128983214411523092) (lf 15347297571854) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17144231350488) (lf 6626088460504078) (lf 17144231350488) (lf 17144231350488)) (lf 24201947180))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26894700588) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8527424343074466) (lf 28476200988) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8600134121530564) (lf 16246153730062) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 63035) (lf 15962004811790) (lf 63035) (lf 63035))) (node (node (lf 26883461764) (lf 48788508) (lf 26883461764) (lf 26883461764)) (node (lf 7664325145) (lf 8738115021727774) (lf 7664325145) (lf 7664325145)) (node (lf 8811378329097370) (lf 29979867192) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 197927) (lf 13079022697510) (lf 197927) (lf 197927))) (node (node (lf 48049799) (lf 28501911606) (lf 48049799) (lf 48049799)) (node (lf 66944671) (lf 12531118139436) (lf 66944671) (lf 66944671)) (node (lf 64342725) (lf 5851894024521736) (lf 64342725) (lf 64342725)) (node (lf 207763) (lf 6909078220601380) (lf 207763) (lf 207763))) (node (node (lf 15692243223684) (lf 14039194294296) (lf 15692243223684) (lf 15692243223684)) (node (lf 61710027) (lf 7894105623393334) (lf 61710027) (lf 61710027)) (node (lf 122601) (lf 5851894561392652) (lf 122601) (lf 122601)) (node (lf 21917359128) (lf 16792815695928) (lf 21917359128) (lf 21917359128)))) (node (node (node (lf 68101) (lf 12806024623156) (lf 68101) (lf 68101)) (node (lf 8202250773) (lf 17478939338780) (lf 8202250773) (lf 8202250773)) (node (lf 108183) (lf 29977296946) (lf 108183) (lf 108183)) (node (lf 6885977045520137278) (lf 12940775290900) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 27417449604) (lf 28495620126) (lf 27417449604) (lf 27417449604)) (node (lf 25685227187) (lf 7895889108576286) (lf 25685227187) (lf 25685227187)) (node (lf 49759) (lf 16385215355964) (lf 49759) (lf 49759)) (node (lf 220469) (lf 16241729263666) (lf 220469) (lf 220469))) (node (node (lf 8141339) (lf 27702369356) (lf 8141339) (lf 8141339)) (node (lf 5840189336936548930) (lf 17479207775276) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 8671741968485542) (lf 7330599735944200) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 205173) (lf 6697285060158502) (lf 205173) (lf 205173))) (node (node (lf 7661178377) (lf 7471476811786264) (lf 7661178377) (lf 7661178377)) (node (lf 29715958413) (lf 7895344989902920) (lf 29715958413) (lf 29715958413)) (node (lf 31779381) (lf 6274519346467852) (lf 31779381) (lf 31779381)) (node (lf 42753052) (lf 8600954971672636) (lf 42753052) (lf 42753052)))) (node (node (node (lf 43326085) (lf 14593536337978) (lf 43326085) (lf 43326085)) (node (lf 32930883237) (lf 17070915889180) (lf 32930883237) (lf 32930883237)) (node (lf 59093717) (lf 16385209064484) (lf 59093717) (lf 59093717)) (node (lf 209815) (lf 12251945788436) (lf 209815) (lf 209815))) (node (node (lf 47000211) (lf 47212588) (lf 47000211) (lf 47000211)) (node (lf 8809037429298330) (lf 12805997094952) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 52837) (lf 11013942417416) (lf 52837) (lf 52837)) (node (lf 198981) (lf 16381584137284) (lf 198981) (lf 198981))) (node (node (lf 81439) (lf 20411594776) (lf 81439) (lf 81439)) (node (lf 54366919) (lf 12531118139438) (lf 54366919) (lf 54366919)) (node (lf 28628523) (lf 8317823746088968) (lf 28628523) (lf 28628523)) (node (lf 199041) (lf 6626916852327466) (lf 199041) (lf 199041))) (node (node (lf 16105366963338) (lf 7191376222523416) (lf 16105366963338) (lf 16105366963338)) (node (lf 8389164252632262) (lf 14527762571272) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17075373451444) (lf 14312462643212) (lf 17075373451444) (lf 17075373451444)) (lf 26213898270))) (node (node (node (lf 52252295) (lf 24199063576) (lf 52252295) (lf 52252295)) (node (lf 5586648824694721558) (lf 12803044300830) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 63003) (lf 14525355555882) (lf 63003) (lf 63003)) (node (lf 215325) (lf 11429486808100) (lf 215325) (lf 215325))) (node (node (lf 14592728181394) (lf 55617582) (lf 14592728181394) (lf 14592728181394)) (node (lf 8471211567) (lf 15420568410152) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 7328125834763272) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203089) (lf 6696735035905060) (lf 203089) (lf 203089))) (node (node (lf 20003) (lf 7892177451498520) (lf 20003) (lf 20003)) (node (lf 29178038921) (lf 17072526508078) (lf 29178038921) (lf 29178038921)) (node (lf 62245581) (lf 10189287729164) (lf 62245581) (lf 62245581)) (node (lf 53577292) (lf 8319477576945706) (lf 53577292) (lf 53577292))) (node (node (lf 8468059663) (lf 15414394371100) (lf 8468059663) (lf 8468059663)) (node (lf 59089609) (lf 15349712975884) (lf 59089609) (lf 59089609)) (node (lf 31780457) (lf 8598062311177228) (lf 31780457) (lf 31780457)) (lf 42753064)))) (node (node (node (node (lf 83589) (lf 28505319468) (lf 83589) (lf 83589)) (node (lf 92725) (lf 24979725340) (lf 92725) (lf 92725)) (node (lf 8600133718083732) (lf 28358766612) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975419) (lf 8386818906552334) (lf 66975419) (lf 66975419))) (node (node (lf 40704651) (lf 55617564) (lf 40704651) (lf 40704651)) (node (lf 10985778093516840) (lf 7893827524258846) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 49757) (lf 31197024312) (lf 49757) (lf 49757)) (node (lf 197931) (lf 22858985514) (lf 197931) (lf 197931))) (node (node (lf 9857674860046344) (lf 26892341306) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17480431529118) (lf 14180391872556) (lf 17480431529118) (lf 17480431529118)) (node (lf 118375) (lf 7329637663262728) (lf 118375) (lf 118375)) (node (lf 207203) (lf 8386821859342372) (lf 207203) (lf 207203))) (node (node (lf 5299825134215644166) (lf 17062862805016) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 10891856397) (lf 8950873744513078) (lf 10891856397) (lf 10891856397)) (node (lf 121553) (lf 6625950753114124) (lf 121553) (lf 121553)) (node (lf 13424765463576) (lf 16244131530808) (lf 13424765463576) (lf 13424765463576)))) (node (node (node (lf 18092549) (lf 15419382480948) (lf 18092549) (lf 18092549)) (node (lf 15718443541) (lf 15417615608860) (lf 15718443541) (lf 15718443541)) (node (lf 102039) (lf 31730778220) (lf 102039) (lf 102039)) (node (lf 17557083503806) (lf 16789066016788) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 53549700) (lf 22568) (lf 53549700) (lf 53549700)) (node (lf 33738290867) (lf 8953894180286494) (lf 33738290867) (lf 33738290867)) (node (lf 115423) (lf 16247776925758) (lf 115423) (lf 115423)) (node (lf 198969) (lf 26348652600) (lf 198969) (lf 198969))) (node (node (lf 41760395) (lf 34144844876) (lf 41760395) (lf 41760395)) (node (lf 28642218693) (lf 17067426214956) (lf 28642218693) (lf 28642218693)) (node (lf 12673603213496360) (lf 15961199505416) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 199555) (lf 15965226037286) (lf 199555) (lf 199555))) (node (node (lf 14107824677) (lf 7049401782529048) (lf 14107824677) (lf 14107824677)) (node (lf 7754883078391948) (lf 14518635730952) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 33484564181) (lf 6907838048785420) (lf 33484564181) (lf 33484564181)) (node (lf 26220194844) (lf 8600955240108094) (lf 26220194844) (lf 26220194844)))) (node (node (node (lf 51726981) (lf 17480968371258) (lf 51726981) (lf 51726981)) (node (lf 32932981397) (lf 21218480158) (lf 32932981397) (lf 32932981397)) (node (lf 59093705) (lf 14525086070822) (lf 59093705) (lf 59093705)) (node (lf 198925) (lf 8597238751192084) (lf 198925) (lf 198925))) (node (node (lf 11422413333) (lf 53516332) (lf 11422413333) (lf 11422413333)) (node (lf 16021045) (lf 13768341875752) (lf 16021045) (lf 16021045)) (node (lf 120549) (lf 6272457225279496) (lf 120549) (lf 120549)) (node (lf 206149) (lf 16798732839016) (lf 206149) (lf 206149))) (node (node (lf 21650814607) (lf 12527360030744) (lf 21650814607) (lf 21650814607)) (node (lf 54365831) (lf 12806265531438) (lf 54365831) (lf 54365831)) (node (lf 62248651) (lf 8601222870259720) (lf 62248651) (lf 62248651)) (node (lf 99868) (lf 15965762908202) (lf 99868) (lf 99868))) (node (node (lf 14641550885) (lf 7473126079240216) (lf 14641550885) (lf 14641550885)) (node (lf 107089) (lf 16247762769928) (lf 107089) (lf 107089)) (node (lf 65400563) (lf 16786373242892) (lf 65400563) (lf 65400563)) (lf 12528863702046))) (node (node (node (lf 9291426234108932) (lf 27420301336) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 25683650215) (lf 17063668111390) (lf 25683650215) (lf 25683650215)) (node (lf 113355) (lf 15972893773866) (lf 113355) (lf 113355)) (node (lf 210207) (lf 12941315307556) (lf 210207) (lf 210207))) (node (node (lf 77335) (lf 24474840116) (lf 77335) (lf 77335)) (node (lf 17062196783) (lf 17070915889192) (lf 17062196783) (lf 17062196783)) (node (lf 27576869) (lf 7328538151626760) (lf 27576869) (lf 27576869)) (node (lf 214357) (lf 8596691142857764) (lf 214357) (lf 214357))) (node (node (lf 85667) (lf 12389920559128) (lf 85667) (lf 85667)) (node (lf 31329718921) (lf 7190143030029364) (lf 31329718921) (lf 31329718921)) (node (lf 12886153764588590) (lf 11428944694284) (lf 12886153764588590) (lf 12886153764588590)) (node (lf 58803808) (lf 14317562916914) (lf 58803808) (lf 58803808))) (node (node (lf 14914706983) (lf 24172843036) (lf 14914706983) (lf 14914706983)) (node (lf 108227) (lf 16246153205772) (lf 108227) (lf 108227)) (node (lf 16271061561) (lf 8319473550413836) (lf 16271061561) (lf 16271061561)) (lf 25007256616)))) (node (node (node (node (lf 83591) (lf 24470383662) (lf 83591) (lf 83591)) (node (lf 15718443571) (lf 28476202012) (lf 15718443571) (lf 15718443571)) (node (lf 6165082517612825622) (lf 16246155302932) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 60013) (lf 8316999917668366) (lf 60013) (lf 60013))) (node (node (lf 44899979) (lf 41439262) (lf 44899979) (lf 44899979)) (node (lf 95803) (lf 7190414955148318) (lf 95803) (lf 95803)) (node (lf 24422941) (lf 32779576888) (lf 24422941) (lf 24422941)) (node (lf 216365) (lf 14316510158890) (lf 216365) (lf 216365))) (node (node (lf 20574972553) (lf 33334816826) (lf 20574972553) (lf 20574972553)) (node (lf 96929) (lf 17478939338796) (lf 96929) (lf 96929)) (node (lf 27037223) (lf 6696456399899656) (lf 27037223) (lf 27037223)) (node (lf 204137) (lf 8319476771639332) (lf 204137) (lf 204137))) (node (node (lf 24471487622) (lf 12802238995480) (lf 24471487622) (lf 24471487622)) (node (lf 5984022775292528652) (lf 8953897401511990) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 30729779) (lf 8385169370662924) (lf 30729779) (lf 30729779)) (node (lf 14178129583128) (lf 8386962519522364) (lf 14178129583128) (lf 14178129583128)))) (node (node (node (lf 9710085) (lf 13768365740086) (lf 9710085) (lf 9710085)) (node (lf 15717386773) (lf 14593515615260) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 15347303339044) (lf 25473621) (lf 25473621)) (node (lf 33354337) (lf 7329639273875476) (lf 33354337) (lf 33354337))) (node (node (lf 21243958406) (lf 48788520) (lf 21243958406) (lf 21243958406)) (node (lf 25684694683) (lf 24172846120) (lf 25684694683) (lf 25684694683)) (node (lf 115297) (lf 16248993536104) (lf 115297) (lf 115297)) (node (lf 212283) (lf 13494292351036) (lf 212283) (lf 212283))) (node (node (lf 12803069781130) (lf 34145369166) (lf 12803069781130) (lf 12803069781130)) (node (lf 30789700229) (lf 17069842143276) (lf 30789700229) (lf 30789700229)) (node (lf 65393383) (lf 7331286930716680) (lf 65393383) (lf 65393383)) (node (lf 213919) (lf 7331290957248550) (lf 213919) (lf 213919))) (node (node (lf 5370334616419582986) (lf 8738251655375896) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8318658068973708) (lf 15346490689544) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 33484556981) (lf 8385581687526412) (lf 33484556981) (lf 33484556981)) (lf 28505319452))) (node (node (node (lf 10231303) (lf 15421668114516) (lf 10231303) (lf 10231303)) (node (lf 16792832795796) (lf 13765120643102) (lf 16792832795796) (lf 16792832795796)) (node (lf 56988313) (lf 16246160021542) (lf 56988313) (lf 56988313)) (node (lf 206101) (lf 16237689073684) (lf 206101) (lf 206101))) (node (node (lf 4974933053049678340) (lf 65073196) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8201198109) (lf 15417615608872) (lf 8201198109) (lf 8201198109)) (node (lf 120551) (lf 7327988395808776) (lf 120551) (lf 120551)) (node (lf 211277) (lf 11429459545124) (lf 211277) (lf 211277))) (node (node (lf 7824008820894862) (lf 10878088920088) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 10890807817) (lf 15418152481838) (lf 10890807817) (lf 10890807817)) (node (lf 62772907) (lf 9776970865676) (lf 62772907) (lf 62772907)) (node (lf 99886) (lf 6909079025907754) (lf 99886) (lf 99886))) (node (node (lf 8199096845) (lf 8741137873420312) (lf 8199096845) (lf 8199096845)) (node (lf 13040392777) (lf 29972568076) (lf 13040392777) (lf 13040392777)) (node (lf 66973427) (lf 8175712404011020) (lf 66973427) (lf 66973427)) (lf 13765814292510))) (node (node (node (lf 9293627408781830) (lf 33325903896) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 16929599868054) (lf 12803044301854) (lf 16929599868054) (lf 16929599868054)) (node (lf 128735) (lf 16385210637354) (lf 128735) (lf 128735)) (node (lf 218399) (lf 15964972306468) (lf 218399) (lf 218399))) (node (node (lf 40185491) (lf 27696077876) (lf 40185491) (lf 40185491)) (node (lf 17062194719) (lf 17488066179112) (lf 17062194719) (lf 17062194719)) (node (lf 26511909) (lf 21510516744) (lf 26511909) (lf 26511909)) (node (lf 210263) (lf 8597240898675748) (lf 210263) (lf 210263))) (node (node (lf 7125357093) (lf 14588952203288) (lf 7125357093) (lf 7125357093)) (node (lf 8177644761352328) (lf 8738530291381300) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66969319) (lf 12940773193740) (lf 66969319) (lf 66969319)) (node (lf 66668158) (lf 8597929972496434) (lf 66668158) (lf 66668158))) (node (node (lf 7933291059) (lf 33317474332) (lf 7933291059) (lf 7933291059)) (node (lf 15725791765) (lf 29972569102) (lf 15725791765) (lf 15725791765)) (node (lf 17144231350488) (lf 11703823127566) (lf 17144231350488) (lf 17144231350488)) (lf 33328787496)))) (node (node (node (node (lf 99979) (lf 30115938350) (lf 99979) (lf 99979)) (node (lf 7126927893) (lf 12805997094940) (lf 7126927893) (lf 7126927893)) (node (lf 126681) (lf 22053699108) (lf 126681) (lf 126681)) (node (lf 13378460767533116) (lf 11428946791444) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 72205) (lf 24469072926) (lf 72205) (lf 72205)) (node (lf 8471209515) (lf 7261745772531742) (lf 8471209515) (lf 8471209515)) (node (lf 59095765) (lf 15971287879740) (lf 59095765) (lf 59095765)) (node (lf 207155) (lf 16790411339818) (lf 207155) (lf 207155))) (node (node (lf 14864921996436) (lf 28506630216) (lf 14864921996436) (lf 14864921996436)) (node (lf 102083) (lf 14180660309036) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 6626362533106696) (lf 61197991) (lf 61197991)) (node (lf 197999) (lf 6626366559638566) (lf 197999) (lf 197999))) (node (node (lf 15829951136902) (lf 17062862806040) (lf 15829951136902) (lf 15829951136902)) (node (lf 31863445133) (lf 8740317803096122) (lf 31863445133) (lf 31863445133)) (node (lf 65922739) (lf 6626088192068620) (lf 65922739) (lf 65922739)) (node (lf 21918923804) (lf 8177093236006972) (lf 21918923804) (lf 21918923804)))) (node (node (node (lf 39129733) (lf 15417633194038) (lf 39129733) (lf 39129733)) (node (lf 25414690469) (lf 15420568410140) (lf 25414690469) (lf 25414690469)) (node (lf 25473561) (lf 15349987703844) (lf 25473561) (lf 25473561)) (node (lf 199555) (lf 6274520420209684) (lf 199555) (lf 199555))) (node (node (lf 14177456166022) (lf 58769448) (lf 14177456166022) (lf 14177456166022)) (node (lf 6697975103968410) (lf 30089960488) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 15491736383696) (lf 16386969361516) (lf 15491736383696) (lf 15491736383696)) (node (lf 198973) (lf 16792827258940) (lf 198973) (lf 198973))) (node (node (lf 9998691925767188) (lf 33344778336) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8036632260609156) (lf 17483234322476) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481411273) (lf 8597924335351816) (lf 33481411273) (lf 33481411273)) (node (lf 211867) (lf 8597928361883686) (lf 211867) (lf 211867))) (node (node (lf 31590274699) (lf 7471889128649752) (lf 31590274699) (lf 31590274699)) (node (lf 6020685853485732934) (lf 28355620872) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075377129652) (lf 8597237677450252) (lf 17075377129652) (lf 17075377129652)) (lf 34142485532))) (node (node (node (lf 52236935) (lf 21246262296) (lf 52236935) (lf 52236935)) (node (lf 8470687283) (lf 17475986542622) (lf 8470687283) (lf 8470687283)) (node (lf 63069) (lf 28364533802) (lf 63069) (lf 63069)) (node (lf 217369) (lf 8597925945964564) (lf 217369) (lf 217369))) (node (node (lf 28635902613) (lf 48788526) (lf 28635902613) (lf 28635902613)) (node (lf 11122461266434076) (lf 15418152481832) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 120515) (lf 5850382196022280) (lf 120515) (lf 120515)) (node (lf 210255) (lf 8314941286140964) (lf 210255) (lf 210255))) (node (node (lf 59064991) (lf 6555171302161432) (lf 59064991) (lf 59064991)) (node (lf 5912387943877872648) (lf 17481623703598) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 121453) (lf 8313288797461516) (lf 121453) (lf 121453)) (node (lf 51211318) (lf 8597928898754602) (lf 51211318) (lf 51211318))) (node (node (lf 10562741395015692) (lf 12803044293660) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 59089615) (lf 14523737072652) (lf 59089615) (lf 59089615)) (node (lf 64868023) (lf 6909212438330380) (lf 64868023) (lf 64868023)) (lf 14594742986782))) (node (node (node (lf 13764332424324) (lf 22556) (lf 13764332424324) (lf 13764332424324)) (node (lf 16255315509) (lf 6415946446563358) (lf 16255315509) (lf 16255315509)) (node (lf 108187) (lf 15971285258290) (lf 108187) (lf 108187)) (node (lf 202021) (lf 11704633152550) (lf 202021) (lf 202021))) (node (node (lf 41758355) (lf 34138553396) (lf 41758355) (lf 41758355)) (node (lf 50165407) (lf 27400363052) (lf 50165407) (lf 50165407)) (node (lf 61196965) (lf 14315161690120) (lf 61196965) (lf 61196965)) (node (lf 212315) (lf 15964957601828) (lf 212315) (lf 212315))) (node (node (lf 30783392389) (lf 12389920561176) (lf 30783392389) (lf 30783392389)) (node (lf 20748875) (lf 8741141631516724) (lf 20748875) (lf 20748875)) (node (lf 62773993) (lf 15964430192652) (lf 62773993) (lf 62773993)) (node (lf 13421544225816) (lf 14318905096248) (lf 13421544225816) (lf 13421544225816))) (node (node (lf 25146780339) (lf 24441804828) (lf 25146780339) (lf 25146780339)) (node (lf 6128983214008076308) (lf 29967806478) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33484820696) (lf 6696457205206030) (lf 33484820696) (lf 33484820696)) (lf 26219669548))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31f8c8634c8caa3938ac60fe4d371428b592b1cb5a14281a50c0c2da0238301044ca8e0b481121c98ac5343ca3e6a24ac72b18371323c2da7f84c833978d0d16fc2da0278a160c344df2658c8e38843777fa9a410caca9a2a7890d0bfc9ce012832a273804a2ef820e13c40c7031841e0bf40c759a99de69682da03194d66a182fe80d9ffe69085be6a08e4a0c280120cd832e28f84ba1379a8a69389da061837614e9a6e1269a961fb8bda2cb9fe60fe43770319ffe69085be6a082da392830a00483362909a922a4832e1379a4e02399ae04484ba80d82fe59a99de5868e3a1268d3669b8c820e88d220dd45bf031a03616f82fd392d66a6778a126a580c653589fe1baa0266969a8a2f689d22669ffe690a0360bf9a8601c86360b683320cd80a203099ce045a0128079a821379a4e0618b2e0038b5a3928c79804c4ba59a99de2849a9603194d627f86ea8099a5a6a28bda274a0360bf85be6a084de8045fff0b6a02e0c2899a2679ffd80dc2fe0b682d20b59a42693a02e0c2899a26783320ff838580bc012005833626b8389807c53614fa01d0bfd4d66a182da0c182fe0c0601f693847e69b60136938b2e38e9fe72d68d32392ce5e39245bf59a85be6a5a01e586c4ae35fc62e67f45bf59a99de69682da284830a0c18016023848e12699ae6939a6e09d818614c84be0fc8d3231f8d7e16f83ba0e89a8e69093f72a88389031c2da7f99a9628480c669b849a0c14e3b06183f1051c3c238e9a41031da320318146690966a677961a66b82764fd9fe66a58a12803c2da8034d3b3218d394fdc2da6a08e3a0e28aa26a383ba4fd4e3b0f783da38e561b7f99a96328ca120dbc2da0db4c9f0e28aae6a441470319a8268c9fe66a58a120b3966a67782da0f0853605199ae0dbc08e0c2414709d81120e885be0db8d1e35f40c77f99a9668c82ce59a99de696a0126a3a02e69b80c669083a680d804e023809e66b9a861d8827604489e21c9961a32881466938c9e06184c214e8c7e34c83f180ddfe66a58a1280cc2da0c240c77f99a96804a02e69b8a1268c82da0c29a8e0b68016023809e0e299ae6a187622ab87260ee80c66a4602f6a38a120b6849a0c48016023809e66b9a861d8872658683aa69085520e06013804862269b601380b9fe66a58a1268c9a5a0b68b1a6a283522f8a0328049a4180cdfe66a58a1268c82ce59a99de69682da0e899ae02383121239a4e06184c214e83f21478d5f34c8e5e357602f7f99a962849a326968b1a2c19a8a6a483528069a420f29561806c2da804caa20e2a00f00583097f9da32804a00e69384ba69684c66a0a01a0b6847e7f9602b18e809e2858679809c7ea1fb9a86808c63a0278a1619f60138049a31807c47e806cc3269b60172258819804da5a5359a8627aa0126a28bda69683522898a5a38b8c86359851d32bc1a6322cc8a32b601359a99de535a00e69382da27f830a0c1808e11f99ae69b82768044d1f3978d1d804da6e66b9a862c69a8e1d887260ee9405803c2ce59a99de69681862cb84c20fe8d3231f8e4a5359a8627a87ee802cbd62d6566b0b6809659a9a8e282831212584a269b8c326a546f70b5835213086f5801dfde800cd0e31f8e2629646f71bd800a0fe5fff0cd80260e2566b7fe966a1259a6d7fec0967fcc2da0c0476f21084f11d8c76e237876159ac4a259a4ca301a8636122848e6779a9609d87ee051865a3288d973958d9559acc3a6a555ff2cd84150bfc096677808e66b804e00586360b6899e2748a0a28482fe6a39a961c987ee1968d8e3658c7e3208d1e328838a69082d22a381120ea8376051852e09d85c669b54d70b6809e2858309404c62a67f40c757f90120f283e269099ce031812e0e040c72ab9a922ad97920df95fe5359ffa68c83de6a0856a6939ffe58e86167fc96720318ada1e396697ffc4c26965ffb2ab8ab657f94d626b90127fdc0c20cd5ff3184816d535da925e499ce1e583e659a9a822b6816659c861a53542fb279806e0be5fef2ad813a0e35feb1559a6d38ed9ce6a4812e2ab83892b1cac63478e5e38e5fe71539fe3102840e00689a20c45fdf0b480ae0f1831d05ece7e337417705d802605e4b872cd848e2e15fdb47e8b5649d5fd702a8a260c75fd304e890d7f3cb3627d8b797f2c95e25e8c56240878d36ace4636a5fc725788a22605fc304881490e4c56a10689ba0e45fbf2ac83892cec8662438b3a2738c1a2f04c233098c222735fbb7e182b27edc25e01246f728983211bac6f620e86e97ecc63a2028a0e1a04aab2aa8aa62435faf22b824529ace6e3764a6729a898e2995fab3778e5a3335fa73328e6e3855fa31bf872d7e7cc1e31747c325787c2250897d7e6c7021d65f973078b3e1055f933378e7e32c5f8f22c8245160c2521668541092cab62434237092884208d457f160890a15f5f8b2888a922b85f8707f825a0ac5f8309882a57dfc3ee1355f7b07a82957ddc11e049890d7dcc18e1045f6f022814d) (ReplayFast.packedGroup 6 0xa9c96a0a942ab25a82a9316c9663164c632598c61184c612838607f2eba07d807c2de8075fef0b89fed1f0c89e1f05f8725a9f85859cc1a3058aee5e3a06a2fc42b325a82b11a4c69221961630a488ca1e0615f01e80f95e4cbb65e4615b24fa0b1855c45e11b9df1854cb5e5e3614f35b8ce1852c6c6219614708284e9850c5020799a5969bc95e22a9a6d84fcba22ff612f24e825216a827d39dcb5684b4dbb39d8e1a36e613b2d18bf1827c95e8274da73698db184dc1fa09061332e88bf62ff8b625e360d3222893a834612f24e85b6844612b25681e20a560970b6a095336cd8a33661270369199848cbaa2ff611f30485d616047f71f587f51afc68a1af59df24b99dd846c8b22fd61170b684a9844c1a2677610f2e88bf5355c1a209f430b12a830a12b44db3398d56136610b07882217dec95a17b9f79185c966185430b0258309841c95a1799f79379ce1a3794dbf39f8dbd840c07a05253f70b893f583fc7d621d81a22d4892e1fe480f1f6880d343c7da34360fb21088622fd60f72598ba231660af21ea0ad83cc31a13660ef066827d83ac93a065a09a839df9208860d31f5819a83460e325a820a09882b1837c252166819609f4c9f068892e2d499dd139c5fa2578c9d138c4e221884e5836c1fa226823d835c8e22398585834cb4a1fe5a8b25a9a89833c93a2228b4a81960bb257a0b9832c8ae08f60c7135a0c31508d533548d6f39b8d6d82fc7d619287f182ec8a62604def39f8dee20b60b72eb8bb627360b325787ce227897d3a2ce8a372ce4637260af06682217dfcb9613f9f7d82ac50a24b819a829cb4a69645830fb8581828cbaa2fd609f25087ca25f609b06585b609f609727f83057e0c96a7e0609321488627e0c5fe7e05feb1f69fe933ccd8a33c608f7559d7e1169cdd355ce5a3554cbb3968cb9822cb5669660872e98b9e2736047259860e0a9890a3166043253825625c8e1239f81e2176a041337e04633760833068c16273607f1f88c162d060171f6a015205c7da251881581ec7da205480f197880d81dc7da2036073063840981bc27e7e4ccca32d556709381e25598295043df92088410b0428012043578f29d978d81acb622db89cd819c19a677c7d667760632ff89f62e2605f25988a22628ba226088e22c48c55816c3fe15f60570ff8585814cae6813caee273604b22c823d811ce7e3846043337829580fc96a181820a0a9566b22c9669696c87a1f59a5980dcbaa6a5c8aa2a08bfd6a3c3fe13a5a8b184820a7e046171858c9d6a1c256303895a07a83ee174854235b8e6e338829539ace6e39a5a830fb847169bc7ce26246c31b08ddb3768da739b8da566bc8b266b4ddf3968ddd696c7fa0889a433768e6e32d5a333078ba2687c9661808c59677c7fa673cdde3968cce09f59af0ad81f208f579328c8c555e3cba22598a6e2738c1a2b98c5559ac1fa08f561b1f68b6a2aa89cd33bce1a33b4ccb39b8cc955ac1fa2ee84e9559c27e558ccde39f8cc5404cba235fcb72348c8962fd4d0f251865e2044cff2928a462194c9f3078bba316433b0b78a4a0ce473f27089ae02e8335156ccc233d43772808ad1051d012051415f04d890d051c146327837666b80c6687978e5e4815e69b8556157855a690839e6a3873e055415f32780c668783966908146327837666b82e60319a1e155812269b83b24fd9a8d055c156005815d327da5a0319a1e327844a3484c9f0518cfe0ff95660518cfe0ff9a8269682e60319a1e0d0835e68c9a8a80799ce69680c6687834268c82e634395f200983ce0f98c9e6904cff4579a5a0b980c668783420d79a3280d9a890dcc8b209042fb2a88385051da8269682e60319a1e05183420d78cfe68c9a8a690a01e67383ce0be9a6e0dc853657e42fb69680c6687835e6a282fa58641476a082e60519a42348837214d9569051c2e66a0814659a8d2335f9a6d051c2e655883820e1814600989ae0cd9a3133fda5a0b980c668783420d79a326a28a3e81043730319a8668742fb0319a1e6a59a5a0b982ca0d09a3228fa01e673a03e8109a422a381160f383723488e5633f82fa677848217160430e080260cd603f0319a1e0e783b669099ae80ec1220e05a9769680c6687845611699de8049a9580dca3e0cc60130b9a011809ca0e2df601f28f9ff5343da5a0b980c6687835e34383357f2c83a20f9fc9804c18e12495fd7fac93e2055fe704b83897f8c6361c98659367ce0e36743770319a1e0e683ae0dd47573208cf51cfc73e1d5890d7ecc18e6a4c08a0714adf3128add59ac0c668783ae0ec966a66b5a870eb83960ec99ae690966b6a381222a8838d1a5c696012465718d87ee195561b2c69a8d0cec0ce0ce4c030269fb12fccbf220f8c0131ec26a0998049003cc7a0034e4f0b384c20fd468318e87521a04d3318d89ea1fb86590c4c2da02584960c44cc33978d31324cc923304e4b2408765388c63a1a04c873668c7f3908e4d2b1c1862cb82d63638d9a)) (q (ReplayFast.packedGroup 6 0x409ccda84b50230668c728969022409894e24b87d62ee86161828c5a31888e230189023058af65979676814825284b8cc63338cca37e8dde38586fe1fd897259b86461e78ace1d6614346c8baa1828c5a318890a2bb82c608282b27fd84f1400d0fe400819a24ba13a5919682829c1e6142a0a558cd632581613b31c91ad58cc19a24b824e179a2ad400d0fe4c582c6066a14240090065939a322e8860e58c8c5a09485aa30599de5e3a139850c19a079a292850a28a8a06143066892e2e8860e3188b0e4578bf22d1a1418acd78e2fc629368c91b1822c0ba28f833d58be292822962d8abe10686dce423388c3286d62ab00580fd818cbba1828c5a30588a281862a7228a0a18a7d1ae46c9a328a762a346ca0ce13985aa465629f093887a066892e2288baa2fd8bfe2d189f61fe8dd637a817a336a12a8a085ca3168c623a98eaa88e629b2d1a10d86ec87a066892e68c8ba28a6a1ba2fd627f46491b268ca27e465629b37a8cda84b91958a5c08e052629358b84fa593565b336a12e596628f18185c209886120ff857e161812e7ef628b3338cba82b850245762872ab83898a0e12e598627f16a85d2390627b866877d89dc4fa696627313e822189bc1220e2626b1ed8795857c0ba85762672c68bf1898c086388625f2848b79896cc7231a9689895c1660a4625331c931d893cba26a5624b2458971891caf61e360632eea23e818a10d890cc6a873932268c930588fcbaa843860a2ff8c5a3188b6e88eca3282062373168c628438bfe3068c1628c89f627362338208c5588bc84220f85fa6a3622b023830d265c996367865186fc60a8208c5959ec25686f531788a931621f967988ac87a21b9319889ca0619e6223229a09d7dec24e7de618309382951cec7f28608739887c9267e8a1821fc621b3038df9885cb822d581a216d9cbd884c9b22df620f2838671882c1f604062070468149880c1fa09161ff1a3878d87ec24e09f61f71bf8df92d0cb9e2d061f3218823d819c68a81961ef19f8a061d961eb2f69d657e6c7b67e661e72e88c55878ca1638861df1299fce12d61db2188245875c1f209161d31fe8a6a3858971873c5d2095a169586c88e58661cb22787ce26261c72509fc5870c1e6142a0ad1b0c64a24986c21fd61bf178a12986ecb461fe61b729a87f986cc8620a95a4369087f986bc92a0678b561fe61ab1cc8db633461a7186a19d868c0fe00a81c5867cc1e316619b3728ce9865c08a0524aeb2ec84022d048cb273870f1c38aea1e347372328735864c0360714e5b26c8b79376cdda1fc4dc73398dc6396618f2838e21862c08619d61871c1890d3a2c8a225f42f73a282f5860cdb63784da71ae8da61ca617f2948bf985eca0e19e4b8f1c0878d2e0cb8e2688b8185dc8a2262617337b8dd5858c81e80a84b5855cbba316611327e8679690da42087609b24f888e25f60671bf82f5810c922848602f0ff84e1070e07681e81c219e5fe32168bfd7f5c09a19e5fbb27e8671586c93e260556701f80862044e7f08380bf02f886539bc66681d4e630258819397cb5e5864e5b254a161395c8b284c4e4724ba111390c95a5594e3f24ba0652b1c42e2b14e3b25a9fb938dc87e8104e1f24ea0992b7ca222b741130ea81110e4c2e60e44e1b11aa1550bec2e20be4e0f2789fe1382c2d638e4d8b0d59fd5313c2e280b43870b783850fec2d60fe43f70b583f50fcc2d60fc431f0b3831d0c9c2ce0c9437b0b48379194c636194464f18d864d196c636196478325487811fec7d61fe47f31f587f11ffc7d61ff429b25682990a4c95a0a4478b2558c4d1e1c9521e2477f25487850bdc9521df42cb0b282f535ecd8a35e4d4f3628d4d37fce1a37f4cd73868cd5358ce563584d933988d9133ece6233e4db73918db534bce4634b4df33968df137dce6e37d4db339b8db137ece7e37e4d6b39f8d69361cd8638d4da33618da1374ce0e3744ca73838ca5325ce0e3254d833908d81359ce423594cab3908ca9003ce5e0034e073978e3d265ce1e26548d338288d1380ce022344dff38188d137ecdfa2344df737f88d120bcdf620b4df337c882d85bca260c8c2ce0c8616b07a82972568295848c87e25cc94e25c480f224894620357932599791838c8b284860730b9a07134cc07234c5fe70b89fe57fdc2de7fd4b872848b8557fc2e657f5fbf0b89fbd7e7c9667e75f970b99f950c3c2da0c3467318e867119fc63a19f4b431f88b410c1c2da0c1433f0b7833d0e0c2e20e049872578985260c95e260497f257897d0cdc2de0cd43330b783310cbc2de0cb481f1f6881d204c7da204481b1f688191c4c6421c4467718e867519ec63a19e47932588791262c95e26246a318f86a1693c2e20e1438f0b8838d0e2c2e20e2479725887951e3c9621e3479b2588799315c9663154c5f2598c5d051c14669344170b98415106c2e610644130b98411102c2e6102440f0b9840d7dcc2e67dc5f8f07e9f8d0abc96a0ab42a325a82a1) (ReplayFast.packedGroup 6 0x8e1d87a30d98898e0c3320cb8a3e02e97958dfc0ba0cb579f30d979d8dec0ba661ca3e0cd5957661995630b9949649cc36649598730d8c3266163776288c3662c637331b93e98dbe36e52f85e656d636f17c85ea529634f259a34e8db85f217695c58dbc96625a94be17794a98dad5e631a95ed8d0d3f231a93e91d5c7568d063676188c3661663630cd8032273635f02ea35b29083358d5c96225a81758d0c0ae0f8a341657cc36657635317496b58d3c96625aa34b55d9586178949d8d1d8e630d98c98d0ca2a0c7631725991d9544c96625a95117a3c9622598aae2908af9797c9622598aae28c8af977ecbfe2fd8a6e81a5deb4618c6a45f5dd72979dc33618d1976eca427fd5cc322c8bfd72ac44e1159e2120ac5de17c94cd134c1a273044cf134882a1335c9703380c21e45c8f2a89fe510dc4367238462778443710d843271944d713e84d571bcc0e174893a093a16a3388cca35b8e6a0a085460ea8c3d697c8a60b0823d2bccb36104473b1ce9caa77e843e7b7473b1ce9c961159de91cec42610a9c6d1a6caf21a6878d021c6d227e808619f418b21c873904ac18a04a8049393cb2e393467b02189fa1b4867968dc51213f85164b85a2368d9dfe76e834e6885a3769783420d69a35697da5e0d19e5d6ddc01e00e81496d3caae89b5b176c59b767a383ae6d35b770e5839a6dd5b177709de60e89b156dac4b606384196c7db6a7759b560e79b1d775c3aa8c55b6b6ec9e1a0e69eb56cadb2a0e883ae7755b2b6da83966ca633f0058036072633b004802a072429f0a7812a05b415b00f802205663378cda33a7b083a26f1633b0e983ba6d663377ca9eaa0ea9ba18ccca0a80c61d321ba1d18cbcbe26e0632b0ad82a5337c86e337632728483058c8d10e05092215bacb525ba631f6b883966b6631b05092098c5c3b6772565f58a83ee59754e717485ce5395e9b1fb9e998c4df76865630f21d8e455bae0fe0688dea35384795a5d6960da96e98c2caae69363070e79c59743c5ce0c69d0d8c0c4f60c69d058bfc36a1769d25756dd5a1099ce18a4d50e8a495215bfd6fe5d083ee5c962fb079a0e721fa0e58bdc03607562f37dd9fb605262ef8bba2f277b845e71862f3116845672762ef7b99c8e11b9de1327c87632762eb2828305230c08a075428b24d81420a1427b09e88c20a248bb22e89718b9cc5e3188bb682048c72318df18b8c09620762df025809e20462db2808b7d8b4c88e24fa0768b4a0798b5c2620b162d302681c58b3c8e22398589343c89234362cb22486f10bdc5ea0bd5fb7022809220442f72b6868a1bf82f61e2420707f82ae0aa82067ed62c782d8c618b0c5e670a62bf0468171687cc1e68762bb3618d098adc9021d662af17f826216162a3210885e1bb629f4e285d24dc5a871679a8507fc25a07f82a58a4c3ee54d549731994958a2c5fe0aa447383f81a216683ee11c6283297a2430398c9638c60e70658922839a0dd696da5a890a1cd379c19e379627f1ef8af61e389023174267099841189ec1e607894fd89dcb565b9627307a868a179a21d896c1e607893b986ce1b2260a25320f884281161b323988e2183a1b2892c60e31656072509605696c1ea6964d7b35e882d3c1c19e3c1624333b8d59887c16689e8299730cb56730473b249864a1ce5f7f31c951d696c5d27df4de724a9a5911ccde611c61bb2388c5986dcde635461673198c725d16143025a0ab284830d544d4ee53ad4ea17c85de54454eb53a85e25a754ef54e85d617b94ed54ec5e617385ea54e410f078810e84a4e230268e2128dca3a28d8865829c9161fe539321b887a21c9391818c64a1fd5a831619fbe15f566f0058389596c87a86b8ac23778e7230f4f0724a8f0558cc64a887562f1ef8985379cde635256071f28985354c59e6a044d707983ee1758b9a8478d52135531b094893a16a8281139c4e646953172a09a962fc885a2db86f289886e1253c19689c44e7431894e0af90fe13993164c6960631994dd581c19a24b81e25819a5a46b851a45756072d291ad4c6e2a62ea8b466a5915e44c887a066892e078a126690531744c824e21e819a24b930686da1294c1c5ee17c95f5139c19a24b930613993168a794e23e28f8e81844e74c1931a06694e283484e637a9026533531b4c1824e8a853175a294de139965e16a8e4217696054c1d3164c188a24c6962e5388f8a3e3a13158bc19a24ba27d4c6c19a24b931a5328f06531531b066892e078a1ba58b5317066892e4c5a0a6532531746481e282a530759294de21e96314acccd635d4cdf337a249076c51672c41cf076801a073494f3c2894d400c8aa2a086e13c2cc6a46a4f070798b5689d494f4c590fe400931a4c8a2523c28f0624b87d668c8ba24c182523038e764bfa1326a5883a4c2902218392b2253860a8909301253c94e338817a37d8e121be89721e787aa8919311408cba2316a16631850034c590fe400a14206690225a0968683486165968de9))) (q (q (ReplayFast.packedGroup 6 0x1e64e232818e21637c0ba04058d32848b7d630c9663079fd216258b781e889285858b30b684a562ac36a151423b5598239629c012005816d628e19a1e0588f7b49f560e59e39622c63e1f7886561fc99e26b8a8561ec83e87c4df70b982de13b4ddb02c807a04046bb1f5892637d40f337686b903bc0ee00080f161cc256886586f12d84a62cd8419619c926818585b0b7a361604e3224654de72d58de5253c1e625346c321c86c1393c42e3934917245a1d153bc45e72a54eb53a8c4253b5807248a1f95f3c9665f348f328388f1600c1f28ca57fb0209ff15fdc8a284357f321ea1ad383c06a38357db07c97d9258c88e25857ef0afa1b15f9c4a285057e30b096195f6c2b67e04bb72ed8bae820a05231757d312d84a62cd8b795f3c7de18f88b22e8886540cc5d217690315f1c88e24fa0755ebc94226057a72e89cc15e8c63a27189a6226881281d81be2df4c2b30a890d5e5e2ee72c842671c578b00889a680c57778a89fad5dbc2ea6c783b26ca576715b890d5a2cbe277456773368285538c9661f7863e2ee94e1598dbda2f49bd1593c64218fa245400c63a18f9001580c25223b553b2258811544c8b21f7863e2ea94e307e8865530e0427e9a0dd337ccde0a551bf22ca10d38fc1220e34aa73088585258c93e20448f3202867d23bc87a38f48eb28c8aa627348d72288ba288d482b468816646246830248a061a0453748c85d2486440323a88f223b88d6172858a258a39a8d582de214885613a840220aa34e530976614d98c261b835a62a835e5dd98de1cf89f28d8453723c88ee172858a8d383ce53880ba0cd8a3e544853646f551364399420d79879538d76e53883965e2835a64354e361e83a62c69889530c8ea23c88ee23585ca162a34e258a39a214885613a882a582848e530a0322829955530c08e02094c253895120d9990e0e897c5544d7620e89789538d7da0e89941530d77663783666304963259896a544a3525f3953a176971123ac8ea530862a258896a05d97ed530c96225a817660148eb53888d623a94c258083d65fe98d1530c8ea53888d62c198aa8d183c659383a662894c261e564f2c198b25309889580d8ee65383a20e583a65f9988e8ee997d23ad4e2235960223b88ea214895e20da3922fd8bfe29b89f62d88b1a62a8aba8c5a38631a82da40f89cd580c85220d8b0e2ffa391538c8d646281622588852259883653896020f597f6630964e2ff98de2f896762b69689593ca3e5828336457986e02e835a5dd560363b83c662d9602582988e5e8915d582ca3e27fa0320048335580d92a258885225a883665c8bfe2f8967605994dd538cb062c3915e58094e20f198c20d498dd580d8668d7976d538e376530c9622598a420cd8afa004a3b5235c8d65309c8e2a88b06693838a5e5802600581228cc94e261f993660199625f483ae58083e20cb98a5580cb06658896258087762c79959538d4c22a888d60e280168cc8122723882a538960a5fc83ae5e9560b5308b062a8838a04888d6005a33220a94e258283e6593560b5f983ae62354e32c19c8e600994e582964d530c85220d94c28d594e2600960a8e48bfe797994e593cc4a8c5560b0f983da6539e8e62854e38d594c22358c3660494e20f983da65f9e8e62c54e320a8852259883616ea3922ff9e5e65f8c4a50e54c3235995e64d53072ab9fe520ac96625a882a530960a4c185e25e595f920ac96625a964e53897ae5e58829593c96617c85da17996625e5964d5f3c96625aa35254e951254957b312285855ebc96625a94e253085ea532579f0e09a4e005a3b5235c62a5e788d60be8aa20e2802617e832d5e7c8d67ffa3865eb915e649a3820d685fa5e7873e69357af2359ffe61648d78d988d62a8838a00598728cc97ae45757835e097ce5ec83b25f848d70b8a03a15a885220d88d62ffa3ae63948d723581220e289ba26782e280e856a20d830a2de9fb680c82e280e856a639c4a60229fc1632c1224fd585b61698620ec984162ad8aa632839e65258ab0e583b2639589b2ae89cd296ca222964d8b0b38d89620c9ae0e258732c6a332619d87261998820d098a9619c3520d7986561cd89a647834a61c63bb023a3318edc99e80c63b304883818ebc9fe0db57af5eb98420eb9859156c55a0b263ab1278bf58e9c25684a639f27fa2bb020a0315e0e39e0ed83ae652576f5db978261c4a5b296a2ba0b263a33818e255e0d7820d8991d8e7d87a0ee9889625cc6e44841132788111602c0ba0cf57ff29083315fec62a61257a364a835e0d699728de97a15d9d7fe5fc835e0d6980a8de97655fdd7f60f883ca5fe57f75fd83d6625639b214885613c6397030832d8d4c96625a951253ea3525aa5f8b1dd9f898e4c966257a05781596d25b5cc725b5605731a8c665b3579723c88ee815576f5db83660d698815dbd7960d7976d8e3c07e040636328fa3615e7d79e5e2638b02e83358e0e3868e09927649990d8e0c35e0d0835a8e0a375) (ReplayFast.packedGroup 6 0x1a680ca22d469b31a927a0968eda3b5911e248869a84c88b51a6c83e1a69a9622dcc7249d469b20e90e631a927a25b825a4898eda3b5923e22d9022473860e4538e361eaa3ed135c102090425b09684d62ea9226847914e082860644784f257f90e647ca03648f893a70a9272530879e1eb87aa49492621c09c961a68335847d1ce135825a2ea91f248985da167a0e643981fa22ca11a7308a6e29d8b8a2cd84ee0cd801200a80ba0758241839d11e24ea3d957fcbaa07ea11a73084f213a8a6e0cd802a57f5c2b2eaa2a62288bfe29d8b8a2cd9bd1135c25a47c922649d84d64538b822d38c6649e860a6508af6473926205d85da70a425b839914e0969276135cc7249c97ee3199279096c4d6839914e07c82b603288b2812824649e807e075825a0a8a41a31a92721efa42d839d20e48985d207a825613591f24479a5a0a5927633880ca35ba11e49e44d748391f248984d66a1914d135d20e43991f2489911e07984fa83984d649c97ee49e58ab09485a262a645730385a662a645330385aa0948541861e1862735a8f2ea9a8d033c0ce0cd644f2c4897d912c8a284f64475e38c1687963ef1eb92628919251032c8b23b68ed65e991be27d80ca483a23e86f89b22e240cb12e97a646f89f668c922622c8eda3b58ba22598e565e38a6e47ca3d645e80ca2cda3ee4734223079850a08864434948cca874643f21388320905bdb2b389cd559c93e5599bd990ec9f22fc499718d899590dcba2318589b1f787e223d88fa626467f27e867d90cc71a1ab865190bc8a62624c871fb86563218b5990adbea73883ce73464271dd87b1032c33a0cf80ca21964235608c7255f47571d582c96cac02600581016c7cc72319928134ac02600580f9329db1e6ca83ba0e99b110fecb2e0fe416b05a8ca634a641f27782c91a5c3420b240f722b869601280f61b9626b3759865829ca6a064a0a582ec2c282e620b08fa20a08d41a7069a26a19644931249f71906c02a00d817159dd67637a549b31a9499905cc7253d641318682628679f9e21893060ac640f0ad81f22e8a045902c9fe0c357033198c725c0640704b8381900c7e61f681d58ffd91a2f5997508ec89a06e82398fec25607a85d20a65f831289f818fdc0a601480e58fcc9da36286523648d117bbe0fe0689e2337a8cda09e57b312597b177bcab20e3443310c9dee7bb844a7b9443310c9e221099f0d10cc42210c9e058fbc4f60c683ee79162371828bba225a2358fac78e1e5869e05b63e700983352dfcb8a54e8b7d719dc661119e058f8dcfa70e87ee73963df2ac9a4d8f6c19639063d71f687e22e260f32e5850683c63d301489d61c9a37b1ac8651804dca272c8466719566b22c81fa7e3966a2eaa0e2828a0128de84ed2adcab60e2625f89784ad8f3df963165bd313889b22ec9bd18f2c20e13a63c70668e4129fc1fa2ea8df529cca7e29ca08139bcb6a39b502f0b982de138902d39bc89639b60a721ba0a5619c87261962f31f6a2f14c5c8aa4c55c6f16e9c6d0bdcb9a0bd61bf2eea1bd690c87a69047071c18ab98f0c48e8efcb362e25fe320e9fe18e6cc1e87963932d591ed8e1c19e245454f15384f18e0ca022e263771f987e2104636722588158d8c03200f863e05b87918d5ca762fc625f89784a539fce7e04058b30b998b189accaa3664e131c0a26919ac66a20448bb3648e291e0ccea05e8dca38488ba1e063532ee860a31862471c087b689155a3146850a568616b179824e85a61db20fa1d98d3c19a1fe63470078042071632b168a1d18c5e07a207889280a4bb72ed8c598a8c39e748621b01689e60b248f302688f1516c64a51662130b982e215f60f307a85e683c44db07a85e6841831a13661fb02281c987cc6fe61c61ef8538545878e1ee1d761d324d81420a04caf382818632b4dff2dd86662074d3f37f8d7532bccae34f61b3030816d86bd62e2bd87be23788e21e3885a31560671e8a065866da5a5175c2b0599c29863c192677617b0788de5809c812809a079858c64a21d89261fc47131c4890d1a4cbbe1a4615728186711c4cc1e630858a2ad87117ccdf321c99ba97fac84a3155fcb2239fe91a5c63e1a5562f2bd87be58b9fca25f57d312d8a025f4614326a89ca2df61130368225818c99a88444637c38462781443710d9df27b5843e728603b26989c62df4c2b33f833d2f0c9b62718bc2622468727189be1908c29058c6860585fd3027a1e17edc6fe1a28e0337c8e017e0c0960c35b6b6da84a97a3c18e1055e5f80a97c572ac32e0cc80ca33f5bdb2239fea85e89616f4c33603284e965fc3ea15259731b2a111658ca160c4520326789ba2df453714d85e217b9201657c60a85559576559d65656c99e26e8b79655dc5a0869a05080c4e213c8202105594f86386e9650cbba31859372cd98d161cc95a61c592b64a85e217c96ad64ad74617696d1649ca022de591f1809f9d643c5da8e9476f20f876d63bc60218c58e71828631058c162)) (q (ReplayFast.packedGroup 6 0x8d9c51027c892035809e4e79792748995674f97e671082369279c5309d821a42e59574e79d1e027939e2c69d322f6a4895e4dfd274a8b1a74c8a0a03583125e49c4208d9d1e74f87ee0868bda4e9539f0278b1a28288927f480d60e899564e79d6e7649d860c49c5208d9d5e0868bda43b59572c69792922a48e75c5793282a4a54e7c09e2828892658939e7179c4a2f5a4894e7c0d691e823675a8b87086830f437814242e409f2249fd29268b8602784960c383aa7699d8a91e9c590c3c0d608d9d367109d3e7479d2a08687261fb939d027c8922e1a0960278a167fe80d608d9791027e09692680d60c4830e08d809e5e4d7920ea9c4274f9d32747821a2f6845e4d5579308da1ea76999567629c5a1fb93a52e1e49a03597e62e1849a91da096027823692a97920ea99567599c5a753842a4d55793035823674d9c427479d2a746821a1c9842a4d248932249792922a4a2926849a825a4ab92a83aa74c8be274764ab7668be275964a3284a4a2929c49a48064a32c6a4a2923cbe292757932848b720c152034808ad1224c8925e4a49a922889691ca3332829963025a0315e4c892658a48a05082da225979224f8e9e231927284f596349688965e4893e4958c6a843925d5e4e316658a075224c8920259792923a33292664a374c83a275c649f74783a2755648f0c489fe282a1e95e4c3aa5e49d3e0c489fe92348938c588e222461eb769a1ea766649b5e49d360e89d755e4c3ba0ea9d21224dfca2f19b1e92589fe5e494d62248a85925e49275a8be276764932f58bd2758648f7478bda74c648b49681424496487126a325920ca0a2b4647f26e8ad191ec7ee0324b3f2cf841591dc49a82a6473535881989fc2c289f646f8078bf136fcdbe61962e3027a2e128ec7da225886613c8bfe28e9ff591acbba13c646723ea1e5918c31a3f4645f06687f5916c5de62a4dbf3758dbe819644324ba34d8fbcb728d963cf22882be262489322488198dec2be58661a72e8a1a58b0c17a86060e72fca11a294a0e558cc8822d296318a2c8e2317627f17098ed853e14e9154c131778ada30487891bcc8aa1bc623f88f85da17794bd88fd4aa17c95c57e0ca127e0857e8b3848e2cd85be2df622f0b982de138621f0f78c4a561617f276a379847c262307861a162600326483210c7e0020c74dcb251865e1d6452710b852533ad28631a927d231d12231a91291e1ccea3728ce6256868a05988c61e160f32ea88b28388bf627da3bd839d87a876819203586c1804c02e00e81716a3d5526a35fdb07e84f2091823e02ea38d7e3d50e554cb4e2d5955170acda232680e16a3cb4a54140bf07d80bd690dfda5a7cb4a0324dab14f83c2132969d32fcbaa35f46bf1a2895222187d6066892e690821e2d18cb232f8dee36a8b9285f86bd69bccda20b4e7f7e381fa812807e2ea88a62579fc669b88da39f527b18592778f7a30a31552732c3a445498c01a106523f742834e67c517b2f89179483c35a0d39db1386de6e0d09e11118e012386846147cc466778443b10e8431473d1ce10b845a77951cf77c84427b5517b2f59f4d453c60a2eea3ce55a511f73089f646f4d5724b8d55357cb0a91145271498d5e0fe4e2f3598e2d439c5561054d5b0afa28931bcbaa13a40cb22d91f248f9276032967a49e86022d38b82687885a185920e31c927289f97ee473926205d914e059a2c122dc0ca22d860259e927922dc0ca170863231b90e6032923e49d88b649c82be447914e093967a49e8616687920e2e4850a356917959ed23e319927522dd23e22d4c6f032923e49d97da453917a447824e31b927a1859a1e4838b921418d5b13691cd31bc0ca1708d5a31b8631356d17a03297da453923e49d85fa18091ce483927a83c8d5a33b967931bd23e49d82c231b92712a9c5fa6a381fa80b8baa0ffa22e170a0a218c8bfe2dba2d628f8aa559edf7a44752532668a3e2e28bf948fc69a49c80ca68c8c6a49e469b447869a0af914e0b090e648f91f20329a3249e85b683985f2473469b44788a22608942494923e47c85b60329a3249e8c0a1a691a548fc0ca68c927a170911e228a09e473925248f82be0b0914e439824e17ca12a3388cca46995ff16ea1d148fe09e494911e26291a60558b1e050922716e8dbb2b09bb1096c68a88740cb44780ca49c825a49d8c6649e97ee453922630391a636e88a643991ce3b5c5da643a14e62a4dbb032927282791a649481422b0815624e922603292720969276319927a5fb914e09585a6303a1d23318cda05e8e7a8738c3e4838bd62f4860a6509b922bf9b95096d1a6032927209692263b68ed6228911e36e82be453923e49e97f688f8b4671b920d48fc0ca49c8dba0b090e60af914e489911e09488a246985a659e8ce2827a44136ec0ca49c911e48988a246985a6303898225092521a6c1562b081426c091a644788a2260894249481422b0898a1e7893a1ef8b164988bf21bf8b461cc8dba30f40cb31a927a) (ReplayFast.packedGroup 6 0x8eba0322009ae2025849a1c99c4274f80de34c40e70019cd204a80965f99ff274f8496039412b01a99e60019cd25359d2a1ac805e2788abe710812a2009ae28f480de8c99d3e71099e67478236086845e4d140df1269d3e1fb80dd04ad4d674a89e20238ca27fc9d3e1fb865603780e730e9d21037c47e7468ac6747406b0019cd28e79d3227580822af97fa8ae8a122859d3e74a87562009ae211f849601a40070e783b66b880de679807a6128abe0c780a20ba889204a841e060800601d806e0bc81aa710849e1208156052832a746802600d8b2e0b280e62f69b2a1a9880e1b38a660728e26085822e3208cc214986f612e8c2a73f42cb1b49b29060c12a10782ea224839e0ed9ae203799e601e984a2798abe0c783fa710814a00982ca74c9b2a34a86de060822e28d8d9e34186960cd9cfd0b2cabe028812a0e783fa710849e0ca83b66b880de679807a052841e0ba8892279835e2f682ca3428d8629986a66ca43fb04a841e0ba88920e780de67983b66b889e62af81922968d0a36183fa039835e20286a61568a5d23cc026052480b01e87576ca81490fec9e60e783b66b880de67982ea224812a1078a5a3418d9e01e81820408dda02e9bee73f83421d58b0e74e41830e780de67989e60ba8abe1a986d21b689d274b871a194415301e810a34a86a61b481522748716194412b0ba88920e783b66b880de679807a2798abe0c780a2060812a01b84560fe9d2e20288f2274871a2968d06367865a19487ea1a986aa2e09d322faa20a0424a5b01e82ca1a5835e73f9d3282280ba85781fa04086de08f48f3115806e23c82ca1a5835e73f9d32822a15e836808523cc45601e984a33d8cc2055814a171874e7dd862214b855e7499d1a12f8e09202cabe30b8329156ca1e289a38a73f43fb04a806e01e984a0c780a20ba83fa0ca815605287161d1874a00d9f7627487ee34c8ac6746855e2cf43fb01e812a115806e612831e028815605287461d29f762cc85c62df862214b855e27d9d2674680e612f835e1568e09060c39e0ed9ae203799e601e984a2798abe0c780a20ba8156052871600d81d607187ea25182167dd81821d189d201d865a1718d9a188a0ba307855e3599d2674684be109970214841830e783b66b880de679807a2af814a055870a3729b29037c39e0ed9ae22798abe0ba80d601680de27488920d681822969c4202283fa74ba4323678d06055814a0b280361c2845a075875a2019d3d0fec08a055814a1c5874a00d81d607187ea226865a091a07636781fa3418af20b2842674641830ba88920d68abe03789d2016839e0ed9ae2279841e8868d06367a43274b8b5a85f8b2274c40df2af839e30080de060812a0869d1d060cabe028839e0ed9ae230080de024805a03589e60ba88f20b28cf63408c7e224818274f849e20241833308216060848274683fa1fa81ca322c03605243fb2cba009060c21607381c61fa81820639d1a2cb8d360fe40df0e783b66b8809201680d62798abe3229c4203788f3107880a0ca845a747480b024880a23c81d607381ee7eb4c8b0e783b66b889e6322841e2964c8b024805a037c0de0b24c030d69d1d037cd063258c020374a5b0ba8a59300c0a68819bed2d6c7160554a5b224821a115835a06480d608d92dd274c1aa7394893736839e74740eb3688c9a03a48039269aee6b883a66c0473f7349cf20e99cdd0cadd3e0e79da50c7d8460e7985d06add8a0e79d2904ae30671040e774c839e76640a302883b28a840a374d839675d4067289831d018c062028839a2e1805267983b674d80660399d3e7478bd6116a26647e40e728092022b48b1a2c18a9a74c9d3a87986227479d261cf835e8879cfd019c062028839a0ed9d36019841e2c69d322779d1e2c1835e2f88a5a74e40630148062926812a020a39e5fea2ba91d94d6107849611f89d203983aa74f9d2a01adc427469d1e1fb806a2b18e0d039dd8a7699c5a7539d6687a806a039412b68183aa67940630148a0a8ae99e60e899f267b83126758062535830667e841e126847e68299ea27a8bd6039c7ee2cb81862b18b5a1968e520508c8a06a40a32e19cd20ea9cf20288b1a73b40a30ea9cf22c19cda2f8809f73d862273883d231291d690d91d9014c09e22483aa0e69cf22c69cee2c79cea73686b6610983a0148be20d98a6638a8e323648c9603980ee8fd80a202a821a6fa9cce70e82de3009ce618e8a060268e222b4812a2008329300c0521c7a17d224c0d63009c422249d1d300c09e73483b674d80d64e78c0274a8b1a2c79d321ba9d2e1ac97931c792354e7dd3e0279cd20ed9d367478bd62c68bf29224b872e19cd20eb9d212e1c3a20e69cdd027c09e9268a0a658939e0e8809e0359c4e927889308d8b85027d39e027889265597928998a0a1268ad2714c9ba2e2579392183aa7169fd2762a47a769539f4e79792655c4967fe57934e788927f49d2a710a48691e9d3d4e7e49a28299629279d220359c42)))) (q (q (q (ReplayFast.packedGroup 6 0x657411b31991b1045e3268b89ff1043c92e8f140ef066962103ac24e078a0e9039c24e04340e3208a0c502dcb5e8144073238a1e501ac19e065940d015c91a25c400f46491a63c1918d001cabe001806a0ea800e039873e2249ce60159ada024984260e8a8e88180e217180b673a852e1888d26738a42a3608156052874e7dd855e73584be17d8c4a73d8b0e73b8c6601c409f04583d61dd816a0de4057107800601a83aa0399ada0039ce602488922af873e610983a0278bc6055814a1d39f761889ce22f88bd673b9cfa27e82ca1218b321278b7a6789cd670e87ea086805612f853e32b409f039800601a83aa6b688920039ce60389cea0279cee01cc9d6024984260ea206055814a6fa874e009803600e811e7dd807267880ee03a9b2a73d86a628883d6295a3a27e240ef289835280140eb8d69ccd01cc716275863a610983a1ad836601c8a667338e323258dd203ba4261ec82160869cf61dc9c3a2908aaa0728afa199a081027c00601a80e62af873e0ea9ada0039ce603a809218e984260e89fa055814a1d3803a7dd83fa12c8b3223a809d03ac48604640e7003806a0ea80e65359af6023a47630b9d91039c00e01a83a65359d6d038c74605540df2888a5e3898c820f28d8901cca260d58a5e7709fdd003c00e039800601c889273b80de70e821a03a9cce8079bea0388127029805e27886ae70aa43103adc3a086805e27880aa0d38b2273a86ae03aa431038cb2273a40df039800601c9cee01a800e0ea9ada022a2066fa8c8a055814a0498b22029805e27886462af9cea1d686ae90c894636881ca326821603840b76fa8116171862206a407300380e6037806a0ea80b66bf8072125830101cc08e91d9d9e758805e03586467158236086845e1fb8072752847e925852501cc7ee278807102dc00e01780de278806a0ea89fe0c4a3ae6ba9ac6825821a107849a11f9b0a6b987ee01cc1862b081a5003c0e6037806a0ea800e01c998e8eb9a0101ce39e0209afe758a4765fe9d9e125847e715812a752400f001806a0ea9ada678807a88180060399cee01a8a8e27880de0ea9ada20286da73a871a1a9807a224983660f864618d82d26fa811605481de02d80fa085822e07e81ee70ea08a01c9cce19480ae0f18d8e3668d1e0038caa0de818614b9cd61028486106841e73ea3e22ca81ae32189964c68bca2f78a2e69b432b01e8d2a0524153039800673b806a2a389e203783aa6b6880a1b7983a1b198422198a366fa86da73a807a2af8b0e73d87760f5852a70e987a0ca8072733815228a8d8e3818ae114acabe055814a00d812637281d60fec49e046cc2e73e40e7037864601a83aa001811a1a986b21aa80e60fe9ada678808a1d543fb12597e602597fa66399fe055814a1d2803607581c6226a075039c11a1ac86a6037806a0ea80060399c3a6759c4a6b180825fe8ca20428102882847e717987a02e81f622c9c462f69c3e13b835213095b1039c11a1ac86a601a83aa00180e66b6880a67840e704686b2191806a0ea80e68c983fa1fb83fa29497fa66399ee2f6845e14a8bf25be452b207894605545274d5a0164d343fb5fe9a09039c11a1ac86a6037806a0ea849a0399a0a0fe9b09039c11a1ac86a601a83aa03999ee6ba83fb0208755039c7ee037847e01c811a1ac86a6278806a0ea80e66b98ac62b08659039cbda1fb808e04a99ea040810a88280ba07da04a22680e6740412b1fb80722788ac62d68659046c0de01a812a046432b02ea15e0cf810207ea0c904ac3aa0ca83fa04a9ff25fe8306004998e26683366b781830d5818104ac41e125849a6b19b0a04a9ae90fec32a3288a529258bf2475432b29483aa0da832a0c08ca2170a4962fc922d04acbda04a432b0ca86226bc432b0f083d20f39ade6c19dba6a8431f0d59d05046c06a0ea80066b681561c5811906ae42a14b8379046cabe0378a52001806a0ea9ada06a9cce04689e22a386222249ce290a8be20c7814a00983362878a422959cf63898e062b7431f004804e022807a0cb865270e99e212e8d9a08683663598529046c11a030817276e8b261ed815506ac006289832a0c799e20d581a90c7c00601a9cda0ea9ada01e8a260d4831e7f7a2066fa432b289800601a83aa6b680de278804e01c9c3a055814a881871600d9bea22483527f78d123468d92361864e29887ea2f681d61279cf90c7c9e277542f301ea20506ac0aa89089e2297418328986b22789dd636240df2af80061cf8802037806904ac072278812a3218d9e2648e3229540e70d495dd037c3a63288c2e75f406b74780e674a89e201a86a60019cd22af81aa74f81820379ff20c1809602089fe71099e65dd9d32117836608692dd060cabe0019cd201a86a60399d2a278818206ae32628480de80c808e20041837488c3a74f412b01c8655037c0de125807271040e700194d673440df125849a7109d3e037865501ac06a67980067348abe5359d2a278805e0399d3227fa096) (ReplayFast.packedGroup 6 0x375872a30b87f1298c3ee7244a5b1f390011e9ca363b340571e9805528dc8a2827452b18e8022011896214a97c528bcb720bd4a2324f97a10bdc89a0bd49d30fb9ee51cfe2ee5e5842a10f9e05028c0a21cf499703699d9264cbaa25a820a622491b21c8b5639149132d28151232c92253048b7222851603a482b8b7a4091dccc7242d4757050925d1ccdb9e1b3cbe26f846bf284a3c103bc9521bf8dfa03b46a72d1a0e5196c142440430b8458309101cc6a5b542cf0b38a2a13743132ec840613a42f706f8819077c1be8fb411b7569d4503bcdae1cc40d71ef8989003c00e03b8119003c31246b81de22880d6827811e003865a85d89821e787be2398c0a80f918a1a9930e4c293120bd93011a9c1f20a8a04a09180b28e3465b0af81dd003c6a608581de228a09e04780d619684e68f388e61e787be462a03e0039406500940a4ff8c0a0bd400f07787be1e788a2827811e46681de22886ce46481e600391a21af88b51a9e37a077431346b831244c465b077898282e84e50c4c31207788a2827919d0c4c1de1c5811e03589560c4865a43182c282e967a43f919a85d8e7e24487d609388721ef919230291a22e681ea7ed465b0c481de1c5811e03589562288216139a17626087be59e90fe46689124688c0a1f5819a09386fe37ea2690c4c1de03597e243f90c619682ca46382d32dc87562fc411f228a0b21f38a826a5893e2fc885a1dc40f31efa17503bc1de04780f22bd80ee0b088c9047c1de04782c20b49199047c1de872919903cc1de5fb91321a9811e07797ee03c88a60b097e282780ca4678312192817620a9c0903cd1a21a28992220811e07797ee03c84e643f90c682680ea078879e1f2918e46786fe265891a2e48b962f39a1e46491961829942462817620a8b0a1769c21265c1de82687ca467879e43f893a223893e2648882047899681d992e1918c2e2f48da5265cea63aa90fe0478b762d982268149192647919617485aa6448626641491b2568df220a8dc503cc95a1a2899222081de586960643180ca46781e21f589262d280f28588bce85c40ef2bd80ed0c4c3128628235047c1de457891a586a1ca58189922f88bd6141811e8d488ca590963658e889258f411f457891a26485060778b12261811e464499331080d646b491b077915e31080d60b084e68268b128d4891a59285024c7491b8d4919214290c503bc1de58b80ee232d62e1ef88e2262883e315489324c80f1208cbe22f59c311ece2de82a477f24ba0ed1dcc6e21bc8a0e89846db2168b9e23240f321c864a1e8868a03c40d703591b207782c285d97a682e88e22c2a1e5035c1de22880d685d898223891b22e8a1e61b0cb0a2ff415309388ed035c1de13980d62dc82be46c9a323aa8ea64639132465a2366a19191035c1de5fd88a22fc8a52505a0fa457875659f81520b0a0ba697a1760918942064879e03586da59c86c2599415359f81de2289322139a176260879e250967205482d259947578269fca5f1809a1f299710a5c24e60195620a5474f2e7a119092c24a164474b76b843e79144932cd84911cec8e22ae46f7744835e73346df07ea38a09146d32e98a6e2ff46cf036915d1b1df9208741df0778f0a46c465b17c9189195c4fa8be441710584e9194c07e86844732d484fe11c45f70739ca5156c05e85f41df46a81de84e422718299422bba1bd077c1de089855a17d860e193cb0e90d45f73e28f8e49c455b2e88bfe22584e68949131089c1de08990c6182a4360a38ba26a58b0e2bd915e042a1262ff882a05d889613999b9089c1de08985ca90d90c60a38ba26a58af62c3915e5ff810a849817620a99d2671835266f422768c81de43182268e99195089c1de46a90c6078a24e3398cba21f915e8498226140919114acb72071452700c80460849889133cb5606797f213ea1b512fc60a13c449b2e888aa29c8bfd125d78e2ff43fb68c85c50ded20e68a425b12e831a13d83ee0fe9e45077d1aa31c91ae0778ea609641df2e8a40e84688b268c803226d94e25f38ff63e3900a40c833e40181de6a58256457900e0c6837a2dc901e337879e1ea964e406437b401900a3ff85c60de425b2e8a11a2d1911e90388b25e99a32125860a1728e5611f9a965e38d5e45783fa8c98ad62bd8b5e2cd825a53294ce53694c653487aa126425b096960e57d963e58d9642059868a1ea877e1cea0a6370425b09695fa5959612594831a13d87aa796425b0969a8658787aa585425b09581ea12695f2587825a585449b0fb84f67b744972e8a43688e8c5911fcba29119cc111bc5e60b243fb25997fe9199ca90dec3ee1679e4a103a0723238b3671e9db211b9e7d069c31a069431302686750b4e1ca82c80ef24f84e501ac0ee01a93f90b2c93a16da3d90aae0c2133420733ba1cd06bc2ae0aa8862242a24906ac3328e5832e26d801208141a71739e4d061c7ba87f416b0938e75054c0da06686c104ac9f62de89b22a140ef06580ed047c8e2)) (q (ReplayFast.packedGroup 6 0x5b443b1188bde53b9c6a1169cbd10cc43a473843110ec43a2994bdf11894ee112845271c4bcf15c9765271c9c61ab8d96373a4252f0dbb678783b67d44b5b06381c91dcc77240f8b5a31c90412d6c046190863e00f80322d690462bd879a90d860e05b4b5b1dc8c6a40f477301187be1dc8b592ecc0461ef87730af87712d9cb4a8584b5b01187be86b904685d8c664104b2b017a3f1088c88a08841af18381ad2adc1fa91a4a5b21ea45d288c88e55949e32ee9279271c9e290c49b72e8911d264c87a9104773190877104ec13a2ad49332518e6d22fd64e01147a77fd89ae7f942ff88b82fd1e0c26a63047738d880451d4cba628f9cc11cbc5da853469b921a4711a0c0921a087528b2a22519addfe2f49e05132c2ee6859dfe0d59dad10fc94619a440b1329de10e3c99e71442bb765872676041ff6b39ad610b9ac9076c81a25241c756481a731a959505fc43e24c414f22c82b687540e707f840a75140e316683ee174825607a84fa8f680e622f80e101cc332069404705380461dc8b66180861626d80720a38ed200f80321cb908205f833e40f81661799bfe0c68fe9011c9c6269814e2f180462de8a2201c8e9e3b487821a6a09a1e78e9a3b386fe3b18eae1a281666288b59011c69a18e97c63a78b66053802201181c60b081da31990b289f9a1e0759879076c14e01c8b663a781c618e81da21d82c20938b4a39d9d9219282ba88890550aec2c23a78b661709d7e16e878240541db21d824e39d905289f8c6642941c73b181c61e08ecd071c63a5f1969e032802218e97c601181ca1929cc60668e9901cc1c601c814e3a8872e42697ee319909d071c38e1cb8f760ae8f363a8814e2f18022271804626981c642b8b7a0728b4a066a0d237a8c9287090828a381da41741c71cb82ba0e3814e3a88bc618e802201185fe264a03a1e981c6319881e20fa1ba42d49933a8814e1cb838e17f82621708c6642d8c1e2ca438f2ec8ea10aecea25f68ea21cb814e01c909a25a88a60ae8bc60e388e682e481381d84a220447a718e802201181c680e88191cbcc7205346bb2d29be51a6c89e18e802218f803287287ce1b982c203e414f01c8ed23ba8bc2264814e3ea9a323f28f4228d8a5a1e98fb63ec8c0a14a8fbe09c8ada3e5452b5f8852909ce0663708db224d86fe254864a36f86ba09c872d053c14e2d98eea68c8ef1053cb661a6814e23988e218b862a2cac9be00f838a162414f264869a008803e250814e3108ed22ca8ada3ab4b2b26f89a62f38ad22ca4bcf26f89b62be4b2b18e9da27639b061c98ecd1e9c8a218e802218f80321e7a1760b08b2a3b387a23b1469b3ba899282e852a1a68e9e2648eea3b487a682e8e9a21e81e224b824e1f589521bf8bce3389f7a8608ebe8a98b468d38dd63118df92f3cc0a1ae4bcb3cea1a63c94bc326480723b08bb300f803205c8b3d264c9923b84b7f22a86ed264ceea2d99a322644b6701c8ec12d6c1e2093a2552cfc26235640ff2b685ea709407301c80fe3ba47df248a0ed1caccd684b438f1ca815b183980103fc0fe31c8ee103fc0fe0b097e2581a1ca056838e032472b80f8b3d0e3e0ba23982c290b8ed21e787de3a886fe1ca8ec5056d7e23da90a242a825222085aa2d2a18e0b088a6008a20903fc0fe1e0802200f814e14b89be269862e0e3a0322b48ac63aa40ff14b802226f804600f8032581a1ca58681ca05680fe0e38eda3a680520668e9d014d9d66b18052003415b58181591dccc661dc4b3f07c8bc12cdc6fe1e88936874814286a4b3325197a12cac0fa1b94b1725897e65f14783008864200f894282787c21f2888e052a1e101ccb1601c8ef109bc0220118b2a40481c501cced209b80721e04b2b2e8896618e889620488e2316a24a18285251e0cba218e80220118e9a3b88e9e21f82521e0a24a2388b2a3ad81c639d953a0324b2b16a825221f9012032819a677a12e2d18cca8438e1622aa0421ea8ec51e0ce9a3b88ea22e8887e6a58eae3b1990e059868a1ea87811cfc73e8bb842e1109c652c5c26e31a8ee101cc07209b8ee2264cc6a3bc4073008803e052852e26f838e5e9899201c978a2b8c00e2b1d76e329407318e864226f89a62b48b162bf80721d74aab5e986221934993264862e14b802200c85c6127987a08d9cc22a3ca82040499383e8bf218b899129cc8522fd4a6710c8a6647c91cd299c43211491cd264c8b200880322a0810209149331159d41234cc6a3df426f09ba0ba2508ece3b4826e0b0a0ba23987de234895e5448ea209586fe2548c0e1ae8ce28738ebd234d7e21a647df00f803207c81720a8426f14a80ca3b4826e1e987de3a78c0e24987d61bf8952094819a40988d11f7c6fe14a88a22548f323bd8efe09497ee2648c0e3ce8f1e1ae8b9a3a08c123c4426f3b4826e14a86fe2968ec603286871e8872909bcece250828e228895e14b87de011803e09b852a3a78e9a032868616aa29a054472b24c87d6192887261c8dae) (ReplayFast.packedGroup 6 0x3e98c564af459f01c854216780ca06585b624e8c1e2408c062388b565fc8f068e1815237a8dde1e78cda39c827a30f813e2af87221d9952e3449709167cc0631c85b624e8c1e24088e21678b56068886e1fe891639d8dea377879e0938cda39c827a30f813e2af87221d9952e5cda40e4de459f3058c1e5cf90924238c564df454330791e1149c5ca23544cf3c8906a0b285e640d449b3418b6a2fb422b307922d01ccc1e01c84ce08a92a251c8c1e3d98f623058c72315947508ac4ce3058c1e242852608a840e167815a23a854222c849a3d68f4e0968f4523acf5e6a18f41150c8ea1508c726a193d123ad49286693cd167c07214984ce4a9822a4a78c724aa859e90d860e6a19289167c22a01c929e149929617383ee3078c16103859e31486c31719ee908ac07242e860a08a86c11dcc60a1b0ccfa8d44527133944634280724a68f563d4849908acc16149822a3d48f56315822a1338d0a51145435188c72517422b14985426a1822a133847f4498c72448422b30588e246f97a627d8b8a08a847e23a8a7e3d6447f23891be30597a627d8b8a08a860a3148f5a11f4543242852605684ce30593ce3cf8f4231c8c564f4452701c90b9133c072238a0ba42e449b3058c5501cd10601c8ba20858c1630788e2259849a1dc859e150840e133860e1b09fc622886261498bfe2638f5a5e3498f13e898d1b0d45e13e83ee1889ed5133c07290d854201c910612687722e888e225984ce22886c225f44cf3dd8f725178d021339489150c49a01c852a50c860a01c8ba28d48c163078202290849a14a91061dc854234493cd14ac60a88b8c168a988d632b852a2e24cb318288d51dccc1e443449b307910e01c91062e88c163078cb2182a35288b8202290849a1508d12182a22e8d48ba230589663d0978e80d8af63408bf24f093c64f28b46347449b2e889661dc8d021268af650b942250a8b56347c7aa8e14543095860a88b859e2e8821630185da6438ce235b8a6a15097f20fa8d1e31b88428204cb3441910a16784fa0fb8cb1347c26e3db4cb33078c1610389d330785c67b540734418d1e3058c1e32c97ee52494722d3851601c8d1210389d2517407332c97ee1838d1e3058c1e242a06234980722ee820a0ac9ff608040734fa9472103945e0fb8071349cd1e32c97ee50c4cb33478c1e32c94924f394720789a5a5178c1e51c82568d494322bd85da52181660a68ce235ba4565044cb33078cb2349947651b93be145a179349ccb22e082160738d2634c8b524f24d3314581e237980c9349ccb252393d25fc8dd605e990e50d4cb344990f62388c163228192145888a8428cb205e8c1e443990e4404d1f31c9125344e3522bd860a2ee890a082a1460aca41a7e54d0b31c94492d4c5160678b5272c4997143899532accaa82848432108caa83e48eb305a4365e989b623a4d0727e89f681d420717482061604d0324288e22258d222ff8a32397422b18e97ce08a953933ecab6453956a0638cf78d78235337c85a3184cc33c08c165e34caf2e888a25fd8cab27d8bfd329ca128204c9b813a2c5325e12e4aca45127bc9ee79c4c8f4b48c724b34c8b223a025321c89a8094c832d38b565c84c7f0948d568379365315c8b2311d78e84f4b2b0f183d679e4a5f2828a0210e42070818d7527bc36276c49e722ca0a1263c3ee7b548bb303825234f85451a5d58617b949d0fdc3f665a453360b99821fb99650fdd9822f699210fccc3a65d407723e9fe901bc8ba297404f16e800d000c06e5dc800261a884e20c804e5f9981a9218ca263197ba09d98be090821a4a3834e0d9989258298d9013c06e63c804e000986a02598f25dc88462128832535a03263598be27f98da2fe86ee2f6836601d404f62f806e606884e20c824201b9772086800261a82da1f694d663587ee4bb834e0d9989263689fe28f804d01bc00261a806e5f998f28ae995628298c630e98e101bd81a62f800261a87da21288328aea39e535899a28498da63598f22fe87ee2f695de0d4a38a624404f2c68b0e626400b1ac8b29000d8be00098ea01b8b0601398c5000c00a2b5800262488fa212883231583f28e28a3e6368bfe0d78be257b43f32b588fa2128c565dc835a461400b312800a63343172c88bfd01dc6b2572406f18b9845016c08a900404f30d98e1000c002002c62a611400300089e627798e22c698d9000c0023448cfa212884e0c584f20fc8696013805a01b97726068c466114003212884e0c584f20fc98ce13183421f6800a3308cf6000a16e0c898da263869601d805a63580865dc40030d087da00080aa1a5a41e5dc89ee636808663543f310784268dd98b9002d846002862e631400b63384c6212884e0c584f20d088fe23e87e21f98596112858a10698ba14c83f20fd800a8004c471f687e608c81c930acc2a62183a661a4c2b0ec83966384c03608821a5e149c71c689c52f7e02a5f9a07500cc03200f816d299c87282f44631ab979104bc12e))) (q (q (ReplayFast.packedGroup 6 0xf09039039cf0e3c685ce0fb80e618b9ee908acc1e171806a183a4362c4825a2388ba23058af6011a05212581ce0808d125fb807204185aa301822a0a0819613e850e72d9a9656795ae1ea95a508ac5aa09482aa11b82290aad3364d982aa4bb420301a860e90d8af60118ba20968c163068c1e24288e2080978e81484961d28b0669386322108bf213982b2284820e2b142833078c1a693806a1838c16344840e01c810616a89d27bd853e7a5420f88180128af420301a860e344807204185aa307904a40a85ce17182de9189e6501ac25a01c81063058902080820e00c806a22584da145a27a0a08f9a311428316a825224e8c0623884728608e4233881923328d6e39aa07a0a085462d18c3e0ea800d145c90200c8c163c58c45136c20e01a88962408032080825a01c810616a825214588e20838ba201a849624080321d28c1e3058202103807204185aa150898e225890200c8c163e78c4501ac74a3078c16080840e096807204185aa09481ce01a84da0659c920fb852a0b28e1e1768cce5a88dde5fc44db16a84da4b292ba0688a61136c5aa094893a6a193664ca8c7e39d85da105ccc6209a2c108ad36a4ce82aa4bc406b080825a041807201a92b611c9326094872a3388d6e91592fd01ac20e080807204185aa094893a08a84720438e4284a96923388d6e915806908ac90200c82523058f9a1059505083c202096810601c822a073820d08ac74a3078c16080840e096807204188e2136a0b2322a09a1f2819209b822a055a12e77b8cc6333817a32e859e1ca882a53f8222543482b87391dd1cad2b68739341167c59e42f9a86434459f84b8cce32e882a44f83ee0889b1653744db1d2820209680720418c1630784da16781961ca882b22d80e20b285da5a9472b1ca859e10385aa26344db136882a5b98c725b8482b16a82523078c06174a1ce3388d6e914854620a965e915969920acc725a596251d2cc1e171472b7df9521167cc8e6a1936e31c9369150c19603882ca17285da90d902e8144517145a13d14ad51a2d588ed145cc16301978e3308f0e3c682ab13d83ee0aa447317485da5a344175e38bf22d188ed083cb82083841653f95064ad950e1428b4a0669cb1105c5aa43384165b996fa174810d105c5aa094a0ce032420f16a8c1e305840e2e0873e0ba820e11c8416696936668d96e911cc5aa094819622d80e25c88c8223b44174db93a60fb81a22d59c9d083cb82554820e4b492ca11c92b9083c1967279cb2145a291080e3523058bba1058c1e0838aee1828336080451331c9355105c60a2ee8c1630784162ee860a3058c1e080859e8d4447b0da9c01096c72a144847a242815a01c81063058c1e103854214a8c7209691550aac5ce0c682a9096c90a0568c1624097a622c80325e38f820968f9114ac542242815a3058f9e3e88c5614a4543242815a2408c060818c7200c9216301820630597a63ae978d144c072041890a056847a144872a1508c725434543144825215085d28738c723388d6e5a6a45658a472b182a3524538ab6167caee00a8335150cc725b94513242815a305890246f97a600c8b465e38a7e3e6904a71b8ff911ec8e282e91f6238810601c8c1611e8192068851232180c9144c8e282e890a0568c1624097a622c854200c978e0b9903a0968fe511ec8e282e890a056810601c8c1611e8fc63f08c56238a0ba242815a16a82523058c1e55585125478bba18281fa13a9e8e3218c9e55345132d388e282e890a0568c0613f8d523518d6a16085ce905447b0419a86238a0ba01c810616a825224e8c16307854211e8bba18281fa13a83ea7a38c8609f8c9633385da37796ce83f96c911ec542238a0ba01c810616a97262d3872a167847a14495ad167c8e282e859e56b472b1ca8d49167c8e282e82ee5914543238a0ba242815a30589025e980325e38a7e41f452b31c9521149cc7247e44db5438c7254244cf22c86d1126c9ee68a446f21b8e7509bc016864422b6349e5d041cc1e238810682e90d608a88e20419fc62ec852a82e97ee150807230791420b284ce149410708a8ba2041854201c8c1630788e2425909a5ab978e730938209b970e11b9532183a4368148f065ce8497225849909bcc1e2e8909a30590965e39cc24e085b688d8d125ce95322d5815108ac10601c8542307826e08a88b648a8c1e5fb914109bcc1e09b90d62d385b6307890a238815a82e953209384968c39739125cc1e242815a238a0ba54c8c1632181b2453970e2e584fe09396ae13695bd09bcc1e238938682e9741041c10631c8229041c59e01c854216d8c163078ba2225874a085819609b849608588968d18bfe007802e0858a823f7810626590891d2c8e22e888961268c163068c1e240891623a8abe5e9985a20a80325e382e640d8a7e3f7906a0c684f607a85e61d2829500cc63e01180322bd87992afcba22258c163078f223c98495245cc163078c42183a40e2f2a4363c8a05123acc163078faa) (ReplayFast.packedGroup 3 0x103822a08882824db933e0fb85ce1b04283088822a01a8d1203997ee01c810630781960a082ab19592150a0d6ce5bf97261738c95088c22a307810601c825a01a860e5fb8d12305840e3018c720a0819608842834da933a0fb85ce13f9ed9088cc7284b8cc63338d6a32e82224da933a1738581088c222484422b01a80e65fb91fa31c91f5080cc163068c99039c06a5fb860e096807204185aa0948c163078c0690d8d122bd840e080822a8d180e63878cc63338cca35a8dde38597f20a0907a41f907621f88ca01587aa41c8d0e41b428306582e20b783ee195858271d9c7e)) (ReplayFast.packedGroup 1 0x88c2ba6be4107539847253f40e710e9e8e10c407369f8c2e69d406b039806a183825a01c810616a8c163078d12))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,22859012653),(2,3699591022661129),(3,44),(12,34278573726),(17,105667),(19,31261),(20,3680929654206697492),(21,24202298039885),(22,28367202957),(24,14041632233997),(25,2165429058339360262),(26,66975412),(27,11442150190387240),(28,8601229854799880),(29,66968787),(33,31328406153),(39,2003333352067440134),(40,8316453934678061),(45,2356454091252603126946),(47,4439367835569164935),(49,14315832778760),(50,108628),(51,60395175),(53,30255718048),(55,1025689331325168799241),(56,1064788298824954388),(57,4404040798632495157),(58,3100080156195353),(59,577126495305366597022732),(60,33479302816),(61,984109663875323186975876),(63,2198590285407066021390),(65,6415946448926260),(66,52506761),(67,2994940296313369),(68,7499696068109),(69,29583829157),(70,6697284817419317),(71,33479301321),(73,3840672102620681),(74,17075374762184),(75,22992723590),(78,104107),(81,14311925769224),(83,33461973640),(84,4087236379032089),(85,104589),(86,34267280537),(87,4511425704497862283),(88,16383071522319),(90,6058736369181),(93,54082703),(94,211743),(95,12253555608085),(96,3842321375841801),(97,31998186697),(98,2093475991198667276),(105,17478931736616),(106,6697560098554015),(107,34267545230),(112,2254617815286635663541),(113,17484859074600),(115,28501422229),(118,4403409751710468244),(119,17139791915673),(127,4401786243832358924),(128,8989294123908258),(129,4296555239849501),(131,54075021),(136,4258729888161243213),(137,17554119159458),(141,21515020424),(142,7755220623109253),(146,1182763120097559780877466),(153,8527493062551195),(155,24199113355),(156,1127235968512134779421),(158,19524392069132),(162,5118802502559740948),(164,19657937923086),(165,1749582213826227220),(166,10066995192540174),(167,21649759878),(168,11016497343630),(169,13078217176214),(170,2290679114467082779161),(171,13078217174158),(178,4267729238553),(179,7335878853892539431),(180,33479305909),(188,37558921),(189,16796192172697),(190,62223531),(191,1144975072032787807147140),(192,47270541),(193,59861157),(194,16798203341490),(195,14039186157581),(196,16724383329942),(197,33484812497),(199,5851614990586377),(200,10351222039006726),(201,10351222040579590),(202,39918217),(203,47795846),(204,60386471),(205,60378758),(206,52260007),(207,30917873286),(219,59853453),(220,17131724417160),(221,32945591500),(222,1736990112672211292710),(224,48846474),(225,31455794855),(226,61429386),(227,32945055924),(228,6732746083607690),(252,8600958056845373),(253,8601235780072044),(254,34290891444),(256,58554549),(257,34156364334),(258,3212337508568026660),(259,16655125670067),(260,16654588274322),(261,19597012516381),(262,16655125669522),(268,16792832002101),(269,6626916070092853),(270,16792828323893),(271,14872049166469),(280,7191366691199497),(283,6677211658778),(286,1737061390987246197262),(287,65126428),(292,32931145365),(294,2143214871364120891942),(303,17556532186262),(306,2142818482293283510825),(307,65392281),(308,4402208448917826077),(309,3898157486717340804),(311,7335878509758284834),(312,25549431974),(313,28496441388),(324,8738114210392088),(329,33333232180),(332,4403831274281687125),(333,17479759330847),(339,4438204754808360086),(342,22279223282185),(351,13081982624938),(367,51734693),(381,3825749904630247444),(388,25146769038),(389,66942647),(403,34290913982),(404,13768094460553),(405,3416945937627673),(406,10346846733),(410,8600951751733284),(412,15696548434117),(413,14595962014340),(414,31326309001),(415,16040144767620),(416,4277589541349825160),(417,1534008740051973663),(420,4169151857939541654),(421,8947696658045992),(422,14872044980884),(424,15833181032070),(425,2299507332198894180937),(430,4403826385122011660),(431,32939009701),(433,10033596720490504),(435,4403685647635739148),(436,65392344),(438,2301077301710274004130),(439,8107273593110681),(442,15970888681608),(444,8776879538801800),(445,4185192351450550822),(449,8812479994763946),(451,31595798214),(452,316280223325870615567883400858),(459,10101975558667802),(460,8600948530538508),(461,5984586549878076940),(462,8390129952855210),(463,16791486146613),(467,33484301977),(468,33480855193),(469,8950866207062541),(472,16245767637132),(475,29175148198),(476,17548075679897),(479,9998210889430041),(480,4601426638418310795),(481,1356409523169436475604502),(482,13449173917031486),(483,16383207118022),(484,14321487285390),(485,16383207117966),(486,16383071587470),(489,44912271),(492,8635318493604005),(496,59087561),(503,5119507910001701913),(508,11970670340647492),(509,11969020535539732),(510,11970670340647444),(511,11970670339852308),(512,8316453933619245),(514,52501129),(515,32805067465),(516,7755433906367141),(517,16796599294612),(518,16796599290004),(519,16797136160916),(520,8600948798943758),(523,7786378383466204182),(548,4088545417140809),(558,444752479405727277667357),(559,66953411),(560,14592727393421),(561,66699292),(564,34142470684),(565,8989156282301602),(571,4087236378506265),(572,37031556),(580,4263158239476249),(582,2995696216324634),(588,33480354509),(595,9857678894709273),(600,30254925972),(604,24202299093072),(607,30256771280),(608,30256771232),(609,30256767136),(610,30255718560),(612,23380213643801),(621,34290911897),(625,2003438906652758532),(632,66940587),(633,33484271257),(648,7931148401453193),(651,17139789556377),(653,65389261),(654,2301059004803573427343),(662,11969020128410137),(663,16317301205045),(665,11970670339856969),(666,213845),(668,33484291800),(675,17142458420356),(681,4493479884934179490),(682,34290891417),(695,12885122301066798),(696,16243074091148),(698,17212682104501),(700,16860746704530),(709,30254925989),(714,4294052922707957263),(716,17071072446105),(717,997550031683802380826),(718,41280851924197894279029089185571615894),(719,30248091278),(720,17213353486002),(724,8595173534886425),(726,14592593963652),(729,23380884757065),(735,8776878598490248),(736,33350330548),(737,6626366317419021),(739,16383207119558),(749,8989225404431522),(752,2199420568770440624173),(755,4006951489216804523),(759,3970782161138698901),(764,65399016),(768,3807662936205324825),(772,13449173369910831),(776,8847113526539938),(778,8318034482592301),(787,44912261),(790,34291182782),(791,34291178686),(792,34290130110),(795,17136699139222),(798,6838640511356036),(804,221977),(805,4268539525652),(808,64309901),(809,4602519764505021090),(810,17144227410103),(812,8989156282298018),(814,215833),(815,33476144821),(818,213789),(821,219933),(822,221981),(823,34288012990),(826,34156429432),(827,219935),(828,221983),(829,16446411322004),(831,8142874722520726),(833,16042431721685),(835,28642218644),(840,33484826837),(842,39917193),(843,217901),(846,204595),(851,222005),(853,9998210895723034),(856,203577),(858,211771),(859,213819),(862,5678693757856812054),(863,33484810933),(874,6556808622396967),(877,217933),(878,4258022341267708428),(882,8318177032639689),(887,215893),(889,5848685621782),(891,7444104811786046486),(892,7588219999861902358),(893,33065617046),(895,8072368135432852),(896,295536007888346133676176406),(897,199535),(900,31998188174),(902,1921853942472090087977),(907,185145),(909,1750639123141246489),(910,1792762621681473227908),(911,31455794829),(912,1659510221278818836),(914,8847524773337740),(915,10774465837557287),(917,8989152118129817),(918,17075374246100),(920,8599858836490885),(925,6058736368154),(927,17141396750489),(930,33479309520),(949,2199835731973388825),(961,11422951961),(1028,34290903733),(1032,8989152120498850),(1033,58131757588),(1081,8527630232802962),(1118,8600954972960825),(1135,34290919577),(1155,3392558803611570697),(1161,4258022341263768076),(1167,3392558538935005737),(1172,2301059709731463063719),(1176,16655125669509),(1180,17556947960994),(1181,34290103467),(1196,161565),(1217,62740111),(1221,8775505150055093),(1252,15420046226005),(1277,62215818),(1302,3681346702626024476),(1317,17484843630620),(1318,17488064594460),(1333,101029),(1338,12806291783231),(1370,17549015999641),(1384,7190135111184921),(1407,19526677969434),(1408,4087236386372121),(1409,59087520),(1410,61165221),(1414,59091616),(1420,2182738399456432652),(1430,577200282387005836646937),(1432,4403689498477889548),(1434,17136162259097),(1435,61429381),(1437,6146150981033273356),(1442,4185333083704415268),(1504,8318861532272685),(1507,8989158574228642),(1511,48846501),(1513,34290913433),(1515,30255717024),(1516,4510297532946265237),(1521,32808217284),(1524,4475924120346118292),(1526,49102489),(1528,59091609),(1529,64309909),(1531,66962079),(1532,45656336921),(1533,34290919649),(1534,47270537),(1535,62745767),(1536,25543128217),(1538,30917873289),(1540,27429205005),(1561,23376050819604),(1563,3393263744272378002),(1566,33193800340),(1567,33347719880),(1568,60642954),(1571,2254760801407108962349),(1573,30098125340),(1577,41492101),(1578,5660817893910927901),(1580,25280464532),(1581,4403268462851484308),(1586,62215821),(1591,26887393924),(1593,34274897568),(1595,34274899616),(1603,19661701529113),(1607,66968763),(1609,17075377134292),(1610,8952248663047711),(1613,17075360851621),(1616,34288008375),(1619,2263912962891587063940),(1621,49629845),(1622,33350342356),(1623,66974903),(1624,59853461),(1631,5662827526425957402),(1633,61165190),(1643,33461973652),(1651,12004201134830612),(1671,66972859),(1672,8174203805159465),(1676,66974395),(1680,33341663349),(1683,61437099),(1686,8322989976095),(1696,6697975103960202),(1697,7933291039),(1698,25146769567),(1699,4475042307978357278),(1700,12389946041485),(1701,65400009),(1735,66699385),(1738,52500105),(1747,62740109),(1754,4404040798633028260),(1757,83597),(1780,32664809138),(1782,4367839246761165986),(1819,4085449005219357),(1827,62215823),(1829,14321487269511),(1834,15284770008231),(1840,33484820633),(1859,3428587325617888809),(1902,62738063),(1914,66699304),(1915,33737496202),(1918,4494256693794400930),(1928,23441402243084),(1958,3536811502715556885),(1979,4263158245243404),(1996,1921998830070982023740),(2011,27419548298),(2012,16654588274325),(2013,8811378329066123),(2014,19670830431773),(2016,8633253144384677),(2017,25543124622),(2019,4475042307978095134),(2022,16247378778820),(2023,34288008379),(2024,5984022775561750540),(2025,181021),(2026,174877),(2028,12393570708109),(2030,16040145817797),(2031,65885834),(2032,44898948),(2033,33479309472),(2035,17075374762163),(2036,28507736741),(2037,15695473642133),(2038,4439155627148525721),(2040,65392839),(2041,61429391),(2043,53310635),(2044,47270532),(2045,60378767),(2046,47270549),(2047,44912293),(2051,59853451),(2052,54085263),(2054,31869458085),(2055,61165199),(2056,28506688165),(2058,27432946341),(2059,13081847360166),(2060,59853444),(2061,65376951),(2065,17556526153366),(2066,17132664728724),(2069,34156429358),(2070,6697975105284778),(2071,34290909856),(2074,4494221511301360290),(2075,9893138809500692),(2077,16797136956100),(2079,34289608370),(2080,8989294401258658),(2081,8777913827689634),(2083,8597928104982581),(2084,33200881823),(2085,61171877),(2086,59091664),(2087,59093197),(2088,33484288183),(2090,32930613892),(2091,9857472864203286),(2092,59095241),(2093,8989020060222626),(2094,59095193),(2097,295535712162958065967576086),(2099,4263158238950425),(2100,23380884732441),(2101,15212555105970),(2104,33481125529),(2105,2301020790438196451913),(2108,8775501788309145),(2109,34291184318),(2110,65398935),(2111,23380884744733),(2112,37033097),(2113,19661164658202),(2115,34290919640),(2116,5047132831447527958),(2118,33484826777),(2119,17548748608671),(2120,24202299088921),(2123,38133316116),(2124,8989155074337442),(2125,14868009003144),(2127,34290913496),(2128,33350314147),(2130,2273154701721233337481),(2132,4602449396168492194),(2133,16315023724741),(2134,59091657),(2137,17484860682810),(2138,19661164658205),(2141,33479303328),(2145,310071218169265385156247110810),(2149,39131786),(2151,34290105531),(2155,66962127),(2156,22455852682),(2161,33479301792),(2162,59085472),(2163,38401764895),(2164,9997661137811994),(2166,33193800328),(2167,4475783382857762964),(2168,2032968233056112547972),(2169,34291184366),(2171,5174429134292276250),(2172,7443189192268740127),(2173,3811453721503374023194),(2174,14588969297037),(2176,14868010840712),(2177,37558916),(2178,7613589781555332),(2179,16864779538629),(2180,25550747299),(2181,2291221944675339627037),(2183,17469661794343),(2184,59087513),(2186,30648912525),(2187,49901219),(2188,4602343361617167522),(2191,8949633556176424),(2193,34279889606),(2194,34291182751),(2198,12528158519831),(2199,4476100042206569620),(2201,65399021),(2203,61429389),(2204,1016014860524095028762),(2205,4473986771714353718),(2208,970295055908100901892),(2209,62740106),(2210,34288024254),(2213,43326090),(2215,2346093589501885300248),(2217,33484292791),(2218,13764332950150),(2219,17205151229087),(2220,8989158845023394),(2221,8847524773337796),(2222,59853449),(2223,27686410886),(2227,15212555105962),(2228,8600477307580562),(2229,15418303788696),(2230,17075377134260),(2231,15147331832453),(2233,8988400770710690),(2234,62220453),(2236,8811378330675853),(2237,14592727389828),(2239,3428728063104145951),(2240,5851608278916649),(2242,62747819),(2244,8811378329070221),(2245,8600133716494996),(2246,7190126110456333),(2247,3068228997557279244),(2248,14043752978957),(2249,64317605),(2250,9997661003594266),(2251,6624298947344396),(2252,62212757),(2253,4258096021049998381),(2254,28494080647),(2255,28494080651),(2256,34150043676),(2258,8949633556175912),(2260,66968759),(2261,65399013),(2262,62738054),(2263,62738057),(2265,17143954774676),(2266,17488091869224),(2267,8949358678269480),(2268,15410240180252),(2270,59091615),(2271,47795849),(2272,16868814727348),(2274,60378761),(2275,26882675334),(2276,14180402113102),(2277,47795855),(2278,34290916539),(2279,61164169),(2281,19662107328025),(2282,8777842682063509),(2283,61164173),(2284,48846477),(2285,61688452),(2286,62212749),(2287,16866929109171),(2290,16930540708999),(2291,33479303327),(2293,32943220404),(2294,1659510224232135193),(2295,65893547),(2297,60378763),(2298,8388202044406922),(2299,17139791915668),(2302,19661703626254),(2303,16798746210920),(2304,28367202948),(2305,48846479),(2308,34274629279),(2310,54077071),(2312,33344740392),(2315,30253596825),(2317,34290916542),(2318,33484298981),(2319,28360124552),(2321,8989158037357730),(2322,34290913505),(2323,32137132248),(2324,21586252686365),(2325,11052161374640666),(2326,5660997938939976221),(2331,33484263055),(2333,32932973188),(2335,32677152972),(2336,31871047845),(2337,64322213),(2338,17069842127373),(2340,31180518005),(2341,32810025081)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24921,get4 s24921 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24921 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33fd74233f96cd357dac66bd87ee6c24d5b8ad87621d688f68c44d530019c59352c00675d4d476e09df20e69e95219dd762199cdd34fdb8234dddf20ed9f0534cc1426ec4d275fe9ff20258235330e3263309ff1347c9a291f48c306388c110fde1e6ed839a7ae40f710f80f5346cac20624d13064819a8d980c9220dd7a0f29d211e1c8821e14d0f05589468bc4a230058a21342d35e1929361315c19a31542cf0b38d19288c70a87846531948a212adcab67e349c701789c532acbaa32a469b6558699164cc1e1644d071239935296c92e296443f226843d2bbcaee2b98af601189cd28ecbaa28e49b326c9251037c35603746db2e986d909cc7a209c491b16d891906ac2de06a4d031e896312adcbc66a3465f16f8b1503dc7c603d8dc9190cb4671b41b30bb9ad903dc70a343865e1f181b203d463f18f86422ad4cff0da968128bdf0a7a583d670141df2dc81dd10fc1ba10f426715f826616241df83e81dd070ca2e0704cfb9069f8528bcd062fc41df2dc81de06f8a2e0dc867a2fc49331f689322518c228614cf75b0971a0c695cd330c5be3984caf5d196d20da9685327d8aa4ac8771315c92e3154c9b254a1f5323c24e09495351dec77a1e24c8b8219df9321e20e8d58671320c142096c19a0964c7f0509255219c3b66bb425b0968279047ca3604740cf2198cfe0334c5767398652b1cbaa07e8ac519bc66e1d64c538038389186dc4e75b87ee75f4593186826216441276949f067be9efe0499c05311cb0e84f403319080312bacbf229b8a765e3a0822ba44b30b9801e01082da07284b1305c2c218c4c07050800d2fbc90224185852f7c06a6574773094a329120c4821dc432b1988a7a1d8832a1ba4bb70da8545080c2022ed4bcb8f7a1e512fc8e2240875d120c1fa2ee84be182956a65098e61208cf51ecc52e00382a20da87b12ece07e8ac4b5b17398a92d3caca6f64ac783c84e92afc9fe2848bf92adc79a0114a930b1863129fe0866a5431740881c50a9c2a62188315298c8a284c49ef29889ed299ca6629f9e160ee9b2529fc3b20ed9bad299dbde78b83ae7d14a6380a881127be2de2f7a0aa8c549d3258874682649b70d29e51265dad272e83aa721499331a9065263c8e616340ab02a8a268a0491718f86421e3804523ac78e4c1813a1e448cb2498a65027ca9202748b7007804207298b11fdc7f664a94f61779559038c19603848430078042075482b068892e59da0fd209c00675947f764a95311ecc00674d42a30e0a40604d82a11d2c1a206593a91cac72a7209ea61119e891cac72a722842a7a4472b117842e71f46f71eca0751b0c5e204346972eaa0fa13c465700d801a05240578749fa6015459f005a2f5160c1fa31b4547095a1ee873454383e8c6d14fc99a396452b14a86f6741452b14a9d620d09ced14ac34a0d49cd9145dd5667c836675c427f1388a4209f44ff06f8235097c0b205d8172097980234a44db31c9181125d61a075446782384961198452736449775a844a73e427f0cc83362eea3c9087cc6a561420788fa349079c1e655c95761759585079c1e617785ce56d41e756685ea57141c72e8806a31641a78db869655c40b702d94b652a93b25298c7206992ae52e88b231a94be0948f863e097a6071a10e528846e85494b1071cf863e08e55069c5aa094891e19581e65288c7252e81a631a94bd069c87e2e88d7e52c819a1f788ee3338cca2d18cba3778e162fd821e1fd897222a86ae52b40b702d81a656f8c7257041a7069828e02d85d207193ea579849608192f28e98ce235b915e095a45655f420716a85d209581ea1458b963038b462d28bd6576a0c606f83ea2268529071c1a6174825602d8c728738ce235b9582915915d069c0b656b8c7256c40b706993e256b8fda3f5959a0938c6a56d8ba2071958a01a846e8798c5a56a85ca0b280b64b841c731a95b616a8fd63f690124088e5656a85ca04392e1069c4da09381a656f8fe23f78c6a57181c640495ba4088e5655d85ca4b9a1060438ce230c8a6a26441c70938c6a5718ba23f78fe2563806a11ba1e631695ba17282ca4b980b746f89b602d41a713681c6150827e13f8c0e08181a509fc5aa174824e24e853e8738ce23328d6e09fa45206483ea2fca0fa12c8a768ae8371150d1be14fcb46145dc6e45744ff6a19591071c1c613f915d071c5aa1748c0e07a851687382060a58c6a33881c606492fa35b810e91495e20fa88962dc852b12b869a12c451716a85d224e92f28e982ca0438e423389592576819235b88962dca3ee206a4522fc83ea2a0a02a12c44ff16a85d2303824e87382063388d6e91592da55b810e4049579136d3e64fa8256174915e136928e8e98ce235ba4564f644db1368f463d28e5631a93f1136da864f744972f1916e45a91664609a5a44b447330785910fbc1ce2d684a909ac38a04e9a4e09a890d0aedf767db42b37a98bd27a7428317f85c218c425b7ea986508ac0066c09d360e69cf1) (ReplayFast.packedGroup 6 0x1d58c6a31f43c73bd8cf631a95d60c6971d0efc3067fc899e59b42eb02194d600287623988ef604f800e3b38cea2df8b0e2fc8aee284a3261238b727e0a2ba4c584e23d086b21c7413f0028086003862a04f821f180820f5e7880104fc62a0028086535876204f979e04e8cea615820e2c98bf22848559083c56a27fa096100830a2f38b72252413f002862a38d4087003800a2b88e5a0218b122f08ec63af8eae0878c4a4764087083800a2b8813a0038e5a1d8813e1d989460ba83be3af821e83d808601942eb083800a1d8863a2b882e20038e5a0ef8ebe087a4228158eae0808b0e8a186626ca8499087c3de0f68bc24c18ec1021ce6a0218379083c00a2b8820e08782ea90d9a328c242eb003800a0878ebe003800a39682ea2f08b0e39a9de9083c00e0028e5a2b883be33a8eae3948b0e08343bf003800a3b142eb8878c4a0f783c65b1421f3b1800d04fc8e239241272b08d31037d272329407b0d48e9d01bc92e21b827a7ea87f9002c00a048814a01ea2963d28b61019c21e55f400b019800e023a0322688ca28819ff2535a3ae0ba813e05586568a58b6e01b80de2c487c62ca991e8d49b2a372a4221068e9a352862a3d084ae064827a3348d2e00283bd037c0668eb94d6023a206328a032003a296055870a2db806e00989a60b6875a2388dd218a83c2316a42220f88622168da20378e3a1b882c66ca82161aa812645e96b9037de6e7bf83527cf406f3cca055019c0de2c3800e01b8ea63bf8066083ce6a90840670038e2a02b83ce277806501bc1561c582f2881849a3c9809201b40df055800e1d18b221ed80de0838b291d1db762458b261d18a82911880a2d8c37a77a47470038b262459b761d18eaa2d88e4601e82020528a7a6ca4eab055a20608380926299f9a183a2892d8cb2a0dea4211d1cf1e00340df0558b261f187462d8880a0374e53394a30a4c18ea922acbfe22a81093d4e35e8d4a37d38dc8020034e1b2478e350f1ce6a0de8b2219e83c63864eab1808eaa3b04e53647a4063944f4b6d3991e8ec4c0330099093d1c07a6374e1b3869efd3d0da3e68a9a6636a9a49103db6a103437b3d0837a7944f433d083464839df13d0da1a0d09a51019cbc639a80653cec2320424eff3bf83c13cdc3ce2c987462d886b23c391713ccce460f04f1f8158b7e3bfc62a0284ca70b68ca501bc3ce38a8b622778a261ac806d39ace6a3bf9f020d09e1538cc99a0cd400b30b8ac27d3800a79f4d7f35f90c9060c0c28af40df0f38e2a06080de1ac9a75060c182389cf1e6864b6338c9f392bbdf467ac83aa6eb471b1aa87191c7c2da389974e2fc8c6a284a3265d58b622bb471b7cd86b669a43c71c69f3a1c6871d0f0c3c20f14da37cd9e6a0d49ef9031c6ea3688e261aa80c67cf46ab1aa86ae69c40c7031835679b4eab0f68ebd277c9d62779e190f3ceaa7d143c30f39bfa0f09c010f3c3da0f39e3d3c9da1a69d8f1f0e79a3d3c5cf12779842a71a4f13109845672443c77049e660f19ea93bfcefe39a4f0f3c39e16686836677c4f0f3c3835a0d79a713c3df020d89a513c2df4a7ac83d67054f037aa9e0a0e79f293bfc3520d29df13bdd6c631a96c13b6dfe6629a3b53b4dff6629899a80c4e1f0cc832e266801280c4da33a68da23879e75220cb7e18a8881398c71a7d08e626ec471f1c79bb13b3df3a6e983aa7ab4da33a68da20d59f461c99bad044de3e79d9b3e0449e693a7de966e09f060449ef9329cba28798bf27f88a4e329449b3a784993b1c62a2194ec37069ab20ed9bf13afde0a7ca8eb70ed9ba1397c32e0cc80266204e533948e5e0ed9f520f89c193abdf9e8f78c5d2f2e39a2f24e5b3969e7538ace2a79d4eab785839e7ac4e9f3a7834a0d59a19037df527d19e1a7ad9a7679d89de0374ea77069bf20e79c013a8da3e69e83d66724e9f7859a720d19e713a6df3669a835679a48832209d092dfce9a2df9e7a0f09eb93a6deaa7cb83ca7994e6f01d89666508c6220f9ca939ade7276c835e7944b7f0f783d278f47d31e68b7e1f44e631c79f39397de1e0f89bf1396db3e0ed9db1394dbb60f89ab11c8de120ed9ba91c6df321c8871a6e94e4718a8d49390d07e31c90852cacb2a79e9e3e0f59bf92cace422ca83ca7074e437ae83e27004e33783839e7ab4e2b76c839e78f49ef22389ed389d74e31c9751388d3ee8dc93f1387c7266cf4e0f2d78d21382cc6644a4b6f8eb9ff280c8b6e2fc4dfb4768c6a4744ddb43c8c6a43a4dd3352800d373c0260e24a8728c89fe2a14dcb50c8c7250d4dc74758c724744dc320e883e293a23136fd47e31a948136ccdb2526949136ccc725254da77f486ca8264da36699a761c99a6933adb1e33a40bf040810a22c80bd367c8a22ff4d9b654993a1fb9821365c2e23089ded156caae314406f01b8559364ca0a8ae4d8f444864a03247133078711362d42650a87a25084d874a5836a4a44d835d1972a17396d135fd1c20369161359d11a0599101)) (q (ReplayFast.packedGroup 6 0x319925e05c80ca826961a1f387be0af924a49b915a093800e0bccac22cd41731a08c66087925e1fa82f2872924a05c88a6035926e3018d0105cd25e4928b6637a8cda1fa90f206686862e0817247f468716585c248c868600342f331986820b082f243c46c719286b70668a5a7ea82891a1c2520a246833829125198d25a43b91fa69080ca2498c0a596465b1bf868518fc62e58643630669e22834433f2ea81fa13b433b8288cbe2d18152032432f31992d5060c24e07881810c7c2be58141330328596455813205485c269042f303285960af8c662449159087c62e581418321e877e06686c505cc1ce2d44133449928645586c248b40c3078824e24b819a81ba0ad029d9ee0c79d61027c006681407749180da43b4067029809d002c06603080768e28a4a8df800a364a35e723a01e3d480ba2c7813200386060bc82ea0e6843e3128d462f8928504cc17686c81321e340c303080760029c8e019a01e0b78b062c789167fda396003899a26b8a4a0898ad22e3818205d843e18182ea3128f0e46140c301980760029ff629289ae282a0320059dba0308ad22c78b8e05c407701d80663d48cea02ee38a29180ba661833e22a407700280760198b1a1968cea087a3523878f0d01dc066002865a0d8863e002a1e62a68902238a39a01d8e6e2598b1a2c782de5e9a352183833a387832e1b58f0e44b868245c916245f916e430871a38643d726686b50d8ddea37e8b1a00386f23a88f0a19883628ee83d51bcc63a3c346db485915648b8c0e2ed46d70f18a7d0cbc33a0cca37e0cb9caa26686f200488968788ad11adc9ae2b443d70f59e1d198cf0a28b83660d78ea2198843e0f5dbf20f59dc91aad35a31a93511a4deae72187ee7af4067019865b2c1800903ecff231a8fe5019c0fa00280662a8991e69340fb002806603e863b282a019186c0268aa40fb019800a18e8ace1868aa20b88b6233a80fa4fd463b00280662a88ad20f18ce903ec03e03e8d290f3c5fa69340df0509175019c3ce01982da18ea4361838032037463b186800a01983ce28282da2c7a0328ba891600480162fc9fe218e81721b6870e293a06918ecb2a37e461b2c68009148dad26e987ee6ee43cf00280662c7891628282da80c801200583ce05b8522183a2e5148c88281543cf2ca8dc50f1ca0290e439b7859bae0e69eb10bade0a7aa839a6e840670ba800a2c788822458b1a0f18bf22808fce0198dc284f43c7220a4210e1cb866bb408707380850bac00a2c68e6903ee086730400b00283c60f382ea7d49946652800a0f18c4e39789e21488b260e19a7602ea38a63780fa29186d607e80cd148c7a67068e5e04e8b226619f4272580261dd838249b85fa3129f290bac00a0f182ea0f3ca428f9a2850bac00a0f1800e3138e5e0ba83ce0e143e7266899e37383350e1c00a0f18e5e2788c4e00387a67ff9fc23b08bc20e1833600983e60e0438700283c60039ffe3139fc22f087a63b08e5e27889ae0e183e717e8cea3afa0e280d83df0f98d7d0badffe7f097820ba80ba8e2810203e88ae07e869261d83b65f243cf0f1800a1e98e5e313800e7ff8b2266180260e0813a1e59fc23b08bc21c885fa1dd8ebe0f991c90f1c3c6002861a2b8960a7d194d60f7a35e2c49a767d086b60f343df002861a2b88e1e0f19eb65828b267d4800e5358ece7d19bb2198a35269d86b20f79c1a0309ff63b4899a181a0328cd80160f48c4a05c87ba5af43df0f5865a47087c647143c7002861a2b883c68d7800e535960a2bb83de3b386b20f3cb121ba8e621d892350f1c61a003800a2b8863a19883de2bb8e1e8d483ce0cd801280c8a122fc83c60d981d90f3c4ba0038ae25358ece1ac89d62668a1e80c8306025841e26583c60f3821a1488e2e29546638ae899a8e2463b1868ae25828009186c4da002a35a18e861a055800e00286622c987c63d18f3669d463b002861a055866218e8a421368335198e2960db802638c463b2c987c63d1800e3cd8e250cfe0e21d4833d186c00a66184db00488f1126c1228a5441b0dc886273043c70f19b810f7d9a60ea9a3d0f3cbe28cb83c70ea9e950bada1a0ed99a50a7c08282a41db8da8c72076421f136917d076cc6657a40bf2f98bea85280bd044e2ba8e780c72848bf1021c61a032407b6cf9b820d399a5002c00a003808653580c62c48b22076821e3aba4362bb8b7e908807a044421f07680c62c88b1202194d6002821e5e7813a0ef8cea18c8bf27f88a12123a0328aea0d600480161da9a820a787d1087d4d60038aee2df811201e8065076c086003800a18a821e18a80c62c8808633a8bf2284a2ba1459de904fca128ae40c702194d60b6800a1d8813e0ba896622f82022678a1227f8b262bd8bf2031979e0ef838a3079a1e04d97b220f884a0768711031c00e02194d60028ece0ba88be04f82da08089fe2c98af6398876247183c209780c645d42eb04f800a02194d639887620038dbe0ba979e0efa02e0f19b3e) (ReplayFast.packedGroup 6 0x380ea05a90ea05ccc7243b416b170859605c81c231c922e05a85ca182860e1b691d505ac2523ba8ee621f892205a820249a821e0629245087cace1f18329070c62e03a927e03a85c248a82523038ede3b8859683380ca070860e4748ed645441c325189660808ace2dd866681d881e20f8d5a3188b0a925418b1ea89723858cca84b87de06480ca2518dfd05cc0ea4968c72495416b2bd8cde8914133188820103bcb4a71b40eb00380ea03b83fa03b80ea04c821e165816a05085c6647818a07081725f882c22e0a42e0558b022b09a426f94173180806a65781720328b82073827e4cf93564db85e6134427f0308152043a27617984fa5a641c3647814207097e20b080ca2e0a42e0558b022b086b9070c24e0508172032882a24490cd05cc172647418b03a97ee455813205a814203a97ee03b821e16585c664781c206297e20b08b822ada42e0558b022b09be5062c1425fb92b67bb8189070c286062416b08782a649680ea04c80ee01a995e86b821e16585c6687991e2e48ad6070827e5f882c2032a1ca90b88761e7829a05a96f50a6c24e0a6882a47a429b093a31a471a27248d427f093806a657a1ae4e6934a4cc936205985e607a829a338878629a938e83fa15a03241c3244818b03281732c4a09903bc0ea86b817218f80ca0ce80ee228a44a09f81c28438a522a082c23ca86823cb40ef04c85e2093833a062863e03287d61708172050893603aa1ae0bc84e622982c2262879e2b0926a093893603b8c0e48b44e74e193a21399395178c33a03a97ee178827e07082c23be45e3062813218f80ca1f585c203a97ee05c814224da1ae54d8c8e0bc954a55084e73038ac21e880ed0cec18a04c863e03287d6170817224d80ea86b8596066833a0938152139828a2d18cc65fd82f25cca1f25d6433b18f80ca03a97ee05ca1ae0ce88a291281c28438a522a08fae1a08fb90cec18a04c863e03285c203a97ee05c859632382f21b19541062c13218f80ca1f585c205c814203aa1ae16582f20a1833a17888a60b0898a1e78ac22d2818a48e824e24d80ee303921d178e1ae05090e234090d90cec0ca0a187d65fb814224da1ae0ce88a60b08482262879e2b08b4a062953e54a951653c89521bf836a17388b90ced2c634092c10bcc62e8724287050836105cc21e05c925a3b281c105cc13218f80ca1f585c203a821e21d82860a99222303895a86b90de49382c2120a1ca48292364718b9607a868a05c42a703a97ee08791490a1c0ea5fb813208785962d2a0d2066815237a902654b41c303aa1ae0118a6104cc13217180ea687883e647862e2c4898904cc13218ba1ca03aa1ae070961a0329112196911909fe05e03a427309fa351096e30a3ab41c343d97ee03a4133087911503ac132096862e58680ca85d879e07080ea0a9859609c915a13991b21a990f109cc21e03a925d096c0ea1989249070d12a03ac6b607080ea04c862e58680ca096827285d879e22880d6302824e003864a1f5893605082f21a1a39109cc6b6096824e04c862e58680ca16581c203a86621f5893647981a22d58c0a03c923a3268cc63758e661c28285096c1320a986621ad81c218b914658680ca85d879e03a913a2d582f244c41c31ad80ea30186b603a813207080ca1f582720938596198825a0ce864a03c8c0a139a1761e789361c4868643844e70938c550cec24e85d879e24d800e05080f248e8c0a2b080ed09cc59604c82a61ad80ea07080ca096a176198914609c879e1c490bd09cc64a0668a5a3788dea36d8cda24d827244c425b04c81c2032821e1988c8617080ea1ad82a622885960b0862605584e6050825a093a1d2331817a7de833a19286c66ef85e2435433b436833a481425b451825a42f40eb1ad86620a9821e48d914a09386c247a80ea586891a03240eb0b090de22180ea14391751b0c21e04c8c0a1ad893a0a9914a093866248d895616585c2070922203286c217887d621c90de0b08e7e03c920a4938b9a07a868a20b8df23808cf23a1877a8fe471304c961a03286b600386a71a982f11adc66225582a604c821e444911643d871242e97e20b08e7e032a17603c910a1f588721e7911a2e681ea839868a37b8b461ad471304c82a643d821e445866244481e218b961a03c80ca446865a1c49105196c5c2196910d1c4cde614390f91c2cc3e1c987fd1b2e09a03242a704c82be2289fc6239a3ce18882a5070cb721b28b7207046f332e850284446d717b810d070c8a2087893e07046cb82697c61b28bf11adcdd623246832d18891198c11e04c42f30508d1909cc1422b087360a2417335e8b5904cc1721a0821e165925a04c80ca826961a24f82be455824e003a0b21ef92460bc926904cc7ea04c81724a18c0a1a0821e496a1ca491866243b88a6035926a09c8ada4754663496924619287ea16582161ad866200346b716585c248b800e09486b504cc1721a082c20af813243b46871e88c9a36b9fa105cc6820878596))) (q (q (ReplayFast.packedGroup 6 0x32846e12b427b17c8df9071c14e68c81c5082c08201f81f1053c47e032814e082824e11b91e1082c06a45041c701a8c6a456415b31c915501bc2e60b681e901ac06a056806d053c96e129406f01a82b609e806e5f6896e07188b205386d2602820a0aa8c6a5ad97128c095c50aacc6a5bc427b01a896e5f684a5082c03210041c725ba166101413331c8c6a5cb406f01a82b618197da06f863101ac47e01b806a04c860e12a413311f806e18381c601a8132657820a31c82aa48b420b31c896e12996ed01bc06e04c8c6a12c849e25b85b60038196098887e25a8cea3bb8ef2486894e3c18cb60328cca09e84861d5406f31a84b2127896e0038cea184820a17f813225a8c6e0fa8a3a16d819624880ca01b97f22d5846e37a8dde2338d4e39c8c3e0ed847512cc47e12bcc6a47f449f11f896e12b85b612744af31a896e5bc84a716a849d04cc13217f847e129806a12ad95e8928c5e2eb8af633e84129048591129c96e376406f16d80ca1d28b5601b4487225827e1b4893104cc47e129860e071848604c44a71218c6a4e24487121896e166849f06f8009121c47e121860e0718511121c96e1aa448316b8009061dcaa0cc87da061447f00c896e100440731a9749100c04e00243fb0238b6d0d8c0326da433b00c986d0cac03262d430b00c83090bcc93e27b42af1128f110a9cda680a429b03a8c150a2c03222d428703a98ed09fcb9e383427300ca059094c032439424b00c84ad07cc03212d41eb00c84a9070c03212941bf00c85c5016c03201641b700c97f906bc0320c041ab00c840102ac35602a41933098249061cba626c416300ca25d03bc0325f440b700ca1dd02cc5ba002409f222851a8444033027803203a81aa4a0409f02781aa03a8c6649f409f03a81aa170922a00381aa02781de032892a1f580b6302895603a859644891d2484825291685de0da8b9a35c8d7635b88ba3358cee3a086fa304878a4998ad6061924221c80b245481ea8fe816237c40b303a912216582b666b80b20648e120a29255027c09e06a81bd027c1aa03a85c248a80ea06a85c200380ee02790ea0b1803216580562fc81b62a0810a1fd861e35f99f5027c1aa17080ea48a81aa06b862e02741b7302a45a1778d763278cd684b8d12495409f16580562fc8a82042a0fa00385c20a88b1a1ec8d7e02741af03a90e903bc5c206a803203a859632f80ca03b87f643a810e45440b717080b659a41ab17081aa00c8c6a48c41ab003862e06a852e00c80ea33a81ae0708a828e79b2a8408b1a0e0822902cc14e66b81c202c81b62a341c37308bf2127987906bc8b2876a3aa08d41ab165803231a81aa0708c0e06b825209c805607c827e331a12e57f8d125518ed65b1427f05e8d6a09f8ed687396a909fd4fa2d6952509ccc72101821e55741f306b8252247805632fa03603287de3318cce3328d6a3778e16296a12207c94fa5af86ae06041f3303836a915854a17283ea15041c331a81c106bd3d6087943906ac1ae31a803203a81c24768cea18b803216581f2015946618893f206a9d0d07ccbf283e8b1a1ec41c300c90f106bc20a31a8c0e00c860606b81c235d81f103bc62e03b41f303a859644a8dfa33a82520da997e31b41c3335803203a859644a8cea32f81c106bc03203a8dd903bc20a1818baa13c8c6e121a46e0ab40b718989e61218581015cb462dc9602032403303b803246f849e0158ba26a588b218ba209015c01e0088e55011de5676d835a68b4033015804600c80b60a6860a121827102dc056011803217080b607c8f2206b41f300c901203285c216581ae3e9906a3d881f240d40b7015804600380b60158596303827e361929e4a285d2151427f00c901206b8efa12c86423c640b702d805506bc62240840b700c901203280ea2e89a964e485c20a1859602d81ae40885ca189827e89682a6087a3a650694221bc8ce50a9d3ba4ed85020da9d1d09fd602066827d06bc4b22d196023cf821e3d34047183a4362bd8046408a01218b81ad0a6cbba2baa0fa37d42878c28bc909fcc962d183ea2ec425f095827d070c1c203241f3179810d070c2521f740ef00380ee170922e03b8056170815a0a19156165921647585d21b640ef03b8c7206fc0ea44840ef015815a31c80ed056c60e05682b607c82ae811890a8768c5e2bd825d03bc0ee03a915103bc0ee17080ea31c922903bcc7201580ea0a1862e48480ee03281be22684fe71b8b469248816070428718b848109fc5da915421f095872e64341c319e881905acc7251d405703a805611f413331c9385015c00e01590ee015816a1c581561708c7203a81c24e0405705a85c204c80ea165927e48b887e09487723038056331926a35a8af68d492162d691d504cc16a050871605585962b0836203281c231c815617080ea426909618b9b0204c8b7627c9b0a2f49afd070cac205089361c585961dc8c0e3368e7a30f8bd62f49aea1899b966e48afe27c818b3178c1a2b4416b) (ReplayFast.packedGroup 6 0x10c81ce063a2d113cc7ca16f83028ba87610fcdc827a69ea50e7cb4a47e42b730a8002651839e61d414b23e88f618983f264f409325087ca04e82b613c8122024814913cc13a25087ca1d993f6827889e2238a2101cc07230c8511035c3561ef82be035435703387021efa09e20e88e904bc85e07d812e1e440d704e88ea20e8989033c6c61efa1ae03a895e003813a055a09a23a80ca20e885e21688461a7868e035897e04b82c21e5a2868c280168cf861a19d862a2c1a0d60339fe213c83561af86ce12a84631188be22f59f5d1b3c156922852216e91250d5c1560d58a6606984622f884cb13293ed1b1c7be04e88ea1a7812e2c387951b0cac2445435768882e61b083460d5836676b46c30d19a22685835268344636e19a567c584627c446bb640842a60b46b75d79762243462765b996a243445b28c8625109c43218b86b6116842675446b710c862e1ad842e73546b710c862e73e46af6109852109984d03ddd6a03d9d411aac45e354454f15384ed12bc0ea12b803247d44af06f84ae68c803214944af00c84ad09ac19209a46a7108979e7cb9bca0e89ec502ac9da1ac80a91a6e412847427317e82711a2c4da05285d20488589101c4064ba468703790f91a0d0d616890b901dc076460467b59886666b387ee6e746672f586cd051c00e35f814636285a260495765ac932e14699a1198d7421689491196d7e6284a2ba08d464f17e82727ffa02d190c2ee0019cf1115c8260019cf21158d5118fd91e2b98389189caae0fb44871698009008c022121461f0088cb1184c0228b9460f0088d95182c02232246070088b4d080c02208042270088225178c02249c45df0088aa5176c02223545d30088c79173c02281a45cb008a0b5171c02230845c30088b390fbc022273404b0088049082c20a36483ee03b44cb16e92f65728c82574435b0ee9e0276f834e68943470ec8346698834268e43470d68346798449f2af9961102c40a0ec99b60d69b95102d9926c3834e6c6434b6a69a720ee83a666ca26e691431b79c9e820ee83a66d2a26e79043130d49b0d0bfc35e0d29b390b9c2e60d789b50b9ddb20d49df104cc132127423b16e82390aac3b20ee9b1905fc2e605f82a90b9dc46712842670e42df6c19ae20f49af10abc83629c410377683ae6db40fb00380470c48865010c44675a403b00e80427b884467c9404300e845e10a9ef100edcca726842e72b402f0ab8f15007c02217080ea27289c20b68042007803a0b789aa00b80fa41686220bf904a2648c724189a322e8904e6a58fd240a81020c685ce01140fb17080fa00889c20108622007803a26a89ca0bf8eb903ec00e17086220b989aa27284ca2e2a14222580ea1028bfe19380f9102c0ea2e880f90b9c2da0b782e60bb84f677d840a76b44cb00889c201085c2188801e00e89aa27282fe03a800e0b682e600b873e17185ca2b48b1a2038bf28e38e421328fee31c8fe5132c2da0b784f613245cb0b685c2007803a18b800e0b8814a08a45c70b682e6210873d170c5c23ac89ca0b882da007803a26a82e610c8b8a826814a2c78ae1170c00e3ac85b200245b7238a2b5110c3ae774403f0d8830a498a031008c9be00f838a008814a00389a616da032110862e08a45b72c78b0624545ab2c7875d110c9be00f838a2b84403656a33e0e243170c59aa60ee9bf50c5c3b20eb9abd0c4c3120ec83ae6c043136b683ba73c423f6c49b520d79b6506cc62e1b7416b0d39add03dc44273640bb02e800e25b860a2ee8bde687a22e00c815a00285a605a8f660c540bb31a800e25b80ba00c84020028db22348f7a1698aa651e40bb003896e02e815a06f823a00240bb31a912a31a8c724a180ba25b806a0b184020538c6a225869a77a91fe00382ee736850e37640bb31a912a31a8c72003896e053840218b889a17ea2025fe80ba03d95ee5c1815692281b102ec1fa2ea80ba13c423b16c85a650f40f725185fa88b87da07e889a349823a2cc831208f80f68b6880d08fc5fa07e8312880823e88b9fda6379b2a2148bbe138a1962d3822a15e857604e890d150d4d620444d316f86f50e1cb868c78385108c54213494510abc4360ab844e1089c61164d4ea8a744ab12a8591166d11601a9255165d12601a927d152cb9e2fd44ab152913617a84a9164d21a45685e647644170938415160c1f206381e9015c0568a942cb45482ca47d44ff36084fe17596ad152c5ee12a40c30309159105ce761058d55151d372319936d150c4d250685de519451330d9a9d13fc5ea36044e716a970d134c4d217385ea51e44d350785d650e4497063849512dc0ca073a21503fd0f6442910244a911a35980fd11dc47643c44b3268841112ad1ba17c913d127c49e5c944a7579806a4fb449f319972911dcc6643b446f1048431101d5a257442b71d698ca1d742ab735842a73641c717e8ac5056c96e06f8401053c14e032815a093846e11f814e149415b01a8159053c1c6093814e68c847e)) (q (ReplayFast.packedGroup 6 0x24800e055a1ca5868bc604a80b604dc37a0bc40ef53586728558676267966e0558ae102dcd1e649407b024800e05582c22f180ea01e8b222c6a09a1b280ee0d683460cb987e7ee80b627fa032314809614883aa1a440b72f1987e03a8ae20e2a33e02d839e04340ef01e8b228268b1a2c3862a024800e05582c22f180ea03b8ae23ab82aa2f581360669b320ec9be5066cb8210080b504dc3ba0eb830e78d9e261468c4a46140ef0b0807a2c8a09a06086ca2c68b0e18a809200381560af80ea0a9960a8e789fe825820280c809662980ee8cd819a80b84e2081848e1a0851a04d83a20fc419b12aa33503be0320258bc65e78c5280b995a03b81360ee9f267c787ee72b41376e59b9a6ab9b8a66889c66e340ef2f18bd603b81a61019bce7d887267d640ef2f1851a141854501ec62a024800e05582be0b080ea01e82e20d5819a03b94d60ef979e2c581368cea33e12280961749fbe16141375358b160ef979e7ffa02e18e817604e82e20248bc6257813680c855a31480120068b2626b89ba656821225d87ce25e81620c586a215da3fe17041375358b165e783be7ff863a04e8bc603a895e26789a2284838a058813634a857a0c5a3fe0d2831a24389761ba8d7e11883da2089c0d0c5cbe22f49f260ee9b9d03bc19a01e809200381560b08bc603a83160de8aa24fd8ad28cf8a5e03b810d0deca662f882ab0aa9b960eb9e010c5c19a0af807a0d5817618a809200381560b080ea24fa09a82c810a2c48b1e29983162f882aa7c89f1a0f79a61066c07a024800e05582c22f180ea0ce832e0ac819a8268b1e0bcca668cb8be234d419b0428f0e0ce800e0558bc60328b8210080ee299a32e2f8830e728819a43e42b328482f26568c5101ec62a024800e05582be0b08bc603a82b20ce832e042837a0b68a123419f820bc8b7a080853e3479bd28cd94ea10881e60cc875601e42b318a809200381560af82c22f1840a5358b1603282b21108d1e8ba8a0a649830a1228679110c4426d483a66e5444311083a62f89bdd110cbe26d942b305583ba0e8830e0ac9ece2f89ea10acd4d60b68bc62c78d1e0f58b068ba8d9228299261ba861280c84620ac80121468336069a02e081440b024800e0558bc603a8ae22c78d1e826992610283ae0e8866a2f59ddd102c6660f043cf2f89b260e59b650f0db520e59b190dec10a0558f0e0e686868cb435b2c8a09a2f1832e04a43470ce8b1a7c18bd67d5432f0248bc603aa0b20cb893e3478b1a649833b45e9f022f49f0d0cbe0b224f88e2003809205582be0b08bc603a862a0cb9bb27c19f2a0c38be22f5851a7d19f562c38a7a7f38c5e2de9bd2069432f1f386ca0038092055a0b203a862a0cb9b820ea83b67a59df20ef979e835848e2d29f0d0cbc62a82c893e238800e02481560af82c22f180ea0ce830e8cb9ba26eb8bd62c38a7a6ee8c5e2de9fce0cb9bd283585910cec62a1f3a0b224f88e2003809205582be0b080ea146850a0cea3368b3820686b8c5e65781765ff83c255c433b146833a8a18b0e0058d2a65391790ceceae2b08c66575415f04ea3de0578381095c2560de431f1109b650b3c3163b042937fc830600684b10a2c28a0e98396789428b77383b27b0410746d810654085e65b6425710283460d641672ea8092228a2a60558caa2ffa3262c8a09a2e2a3be26e8d1e6f483ce2b8410f12b800e043913a05980928de82be47a910605580ca8728142479864a2b085ba6eca1566e94167043913a47d806a441410f09591f602491ea46d800e441815616e8142059a1ae1ef91fe1b285f2319810e47e90ce0b080f1059d1b60a384ae47b81760599ab1095c96e31a91fe0959a32149425700384ae12191e1089c092055421f0b38325039c41e03940ab12e84fd017c05e02a421715084d1068c2e211641830a2801d01bc06e007417b49a915605991d5030c8e2263409305e82162508a361f28092449800e82c86ca0c785ba45580760604093319809228d9286003817a02487ca44a91861b2831e16e851a030417b024894228da0ba11d409f67283a6670409382788a628d809243b8092827883e28d800e68797ee48b915608791d5024c00e024a09e1f2a09a02780ca20f9a1e5fb8b4a16e96020549141024c09e82788a620fa1ae03a90e20039a1e5fb817602490ca16e90d642f816611e409f82788a642e809e5fb90f5027e09e21a883e250a0b286b87ca07886ca687892a2d28d6606886461fc8dd637a817a324829209593e60279469068e09e22981a220f9a1e1f2960682685126dd865687e84f22b382260ce44f316d84f10cee3ba0ce4513250875e24084f318a8c5908ec0d201241a306884f24f78a36512929a00389421f280ea319a09a25f87c25138b82032883e5109a1e2d280da042823a69f44f313c8a361f285128268b810e7c0ea10e89622e041a30038a361f280ea82681ce2e080ca0e785ae0688b5672f439f16e839e06690cd0e7c39e72f451303a843a) (ReplayFast.packedGroup 6 0x574835262741e701e805e128848a09c81e600c994608f81467ff800109cc9fe0c2423f01e805e648848a64098ae130884a21384ee12888322fe83f665a834a56c420b01e805e128803207997ea5f28c3a5f741470e983a25f7405f0518832211805d051c13e05181e70158155051c832211805e3648145063d7de651827660b418b6518c3266041635f28c3a5fa414701e803204ac00e0518d9a14c812a0ee97e9051c7da032412b36685320ee97aa1fb97d5040c10260c844e64c4103114846a60740e35ea97ea11197bd01ec84620c97fa017c6ee2c886e5015c7c621188321b9a39e1b840530178052038800e0b082be015862a2c18b1a2c7807a826a48a06083c622885da7f88ad22ff870e2ea817603f40e3014862e017800e0028b06169a3226478081015c05218b800e02c805e0038142014862a0af82c23b2914a0c380568c680b692285da1d58b1e16e86d61b24057017805200382c20c3814203891ea06382728c8805602da489015c00e1688055038c0e2014862e00385ae00282c21078b1e059a09a12d40e30178052063862e00385ae00282c20c3819605082be452841e18aa31a03884fa8c89ca215f8d1e7dc408302c88c5018cc7e448405f020805e2a58ad1017c102020818e014815618a8b1a062a0320f580120cd805e6db9b666d69b526cd8352887405f00381560638102014862e18a80820628ad280c801201783d60cd8a9e3478b1a5358d922c786ea8cca2ea01883ea341812a051a2ce0ca86ce0324147005803e02e876e84d8cfe0af86ca629a3ea148817a0519ac20f49ab5018c00e15f8162138a09a082800a01886623198cad017c3d60cd8b1a5358d922c786ea8cca2ea899841a7e0848e13881e6017823e1a985ba6ed405f6d9999a0179b5d079db3a6d09b4a6658366079423f0f28d7e66a8daa667420b6d89bc26d18daa6de41cb44091d202e806a12a4103020805218a8b0606280520638156003862e0d68b1a0ac82f20208b06040862a0828c4a0f58ad22a2823e07280ba0cc82e656d423f12e84c60cc9b0e6cf83966cd420b0ba9b5a0e59b21072cc4a31d8e923a38d623818ade0f4823e6c49b56112851d020c00e2818a0227c8a0a266818e014815618b862a2c7a26604a82f20e6808207282c25f186ca073820a0de86ea13241cb0038a9208c837a460408300382be1298082002418f01481562a881ca0af818e0be8ad227ca26604a85950becaa20dd418f2a8800e2b48a0227c8a0a01481560f1a48a18b818d072c1ca03a8aa22b48a0a280839a0728aa22b48a0228197c601482c28cf93f5072c05218b8aa29208aa20149c8e2c68b0618a8eae2c7813a1e593f600981c90b7e48a05e9aba6b09aa66ab9ab6312835e57b41cb055800e0f58ad20cd8a020f1818e05ea48a6a99aba0bf81d9063c33a04a83ae19a8bd62f89e31019c39a160818e10c810d014c0522a88ad22808a0a01981be15584ae03dc42603d406701480662a88ad22c182fa64783e628089f228283c6119810e14aa4960e740670148aa20038ad22818a0205580b658680ca2c793f685da42e005803692281ca357406305691161eb9111014c31a019800e0b781562c68b1e36494d60d3a3321ba80620c480526639ae20868d7e0da90d50c6c00e0b783c1020c2e68e28319019c00e0b781560e18a0a80c82de282a2ea0b683d6171852e0208342123a2ae2c181560038b1e62980626b8998e6a89afa0199b050d0c1560038a0a2b4a2ea0058a9e2c18b1a2c7a2660a098a68fa8062925817a6a842df00c8b06055800e0f38b1a18883d634781be64782de2fca3822258bfe2eaa0920cc852a01883410b7cb0606f991e055862203a800e01882de81543cf00ca2e9040c10210f43c30558385040c1020e883966cb439f388847e579439b07c843a043437b0bc8f0e0c6c37a0d783960c6437b0de83a20d68366664437b0c68366684435b0f09b810d5de266f183ae7ca43470aa8a660d783666648f0e0ee9a250d0c1a66bc43137559d1e0e89ae905add66745816a0d183428e79cf10b9c2e60c483ae0e8831a0d49da90c4c3c20bf83110d3cd928cc82350d2d9220d498ad0cbc34a759416b0cb9d65029c0a68eb834605a834b75583ba6ba416b05a923d0d1dd66745834e68140a714580a605a832f7458352766416b00183ba126816a663423b21388461f982390a2c28a3c0431f16e90f50aac2aa34f42f30e6831e0e882f10c6ddc66d483ae7a540df16e80de6ec431778e9be60eb9f55057c95e1f6893e05742b300382b22f883990acc00e0ac83cd0bcc3966c942b300383ae0e896890a9ceae0968c5a8a1884a1e042130558045081c13a2f3815d066d88e0e983b277740b701e80ea024800e05580b6066a4962c68045066c0b601e819a2c6a495066c07a03a80b6024800e055a1ca2f1a49661f89fe314880104ac12a6f88bd66e4412b2f4873102dc07a03a80920038156872961a2f1812a0ac80b6200412b01e80ea)))) (q (q (q (ReplayFast.packedGroup 6 0x922800e6af9ab20e9805a6aa405f2f88bd67da405b687927500bc02e10d405722880563a288e2311a1e5015cb2284f404b01280565fb90ea01a90b9015c00e42f805e01690ca43580560978d7633b8e9618790ba85a90d1017d0be432805e188862e01890d6096a2fd018d0ea68c8171017c00a16e90b9016da32015d0ee31c80b643a404b43c8023310800e01280220168cea03a80b60248052055a48a017404b012800e31090ba37685ba03a809201481560c38dba4374023012802201880560af9fc623888de8718052586a3ce228810e0a086d20608b222c48bf22ff85ce21882a22ae4057018802212b800e0438092014815604780560b480ca321807a4458ac23639f3a6f583ae0e89e2a7b280ce3b68d6670b407b024800e16e824e23b86d62d18c2e8a9a31a6ec406300884ae0038c4202040230038c4201e8022014815602b88c6023806a16680622b09b961439de902bc00e0088156014807a107804a03a80560af961a03281ce06785b272e9ad226583b60ef9cdd015c15643d831e0499149008c0920038c42231848218b807a023800e31088c612081be0089a8a0154023310802217a81c9008c4fa01e808e0038c42231848206f826217f896a0128196107801e00885f5023cc6a454407b107800e310828e078807a023a1c623185ae06580ae01585ee0a582c902bcc42231828e02e827a0b2408f01e804a0038c42014808e231893a16b827a8f6408f10780ea58680ca073819e16c8b5672e81521b0407b0128c420a382c622880ea257841e00381660248052055811e18a810a12a81868cd83be0aa825613e9169016d12662580b6449405731a9211012cc6a015804a00381de22697e244891f612081be0168baa17ea03618b9fd9016c04a5f8800e01581de47d912212081be5f69152310889a48485ee77a8cc213d82ee1889df5015c04a5f88055012c04a016800e03aa222014815602da48a449805f4899259016c04a015cc4233a404b0128c6a032800e16e805603a803212b81be5f681c6454921217b8415015c4ce00385ba00282c2888a42e39f80520558b220cc8bf21968e6a0378ac245d404b31a800e44880ea0b0a22290b80524458ac203c811e2c4911a36380ee4408ada7d940031f680ca000804a1f6805680888f623685aa014404b8ee80031f687e6012805e01287da015a02202b80d2123812a02b87da015a02201280d21238d9a01e82da023800e0e980027ff8122038a2ba01640e30489ffe02382da2679fe68408239034c7da015a02202b80d21af8049034cd9a040810d02bc07a01287da015a0221f887e600c800e06b825200083aa5f597aa8c987ee5fa407b01287da015a02201e86be14c407b1f687e6017c09612281d5012c05e648990201284ae1ae842e5f99981012c05e64099221f68056808996623d88da012876a212884e65180e20009ffe13b98ae130807a063945a515407b7ff98ae04f9922130800e0b587da015a02265986365f9807a27a8b2e034852e3938d4234e8d1613780ae2a29fe6603413f1f88a2a289997a65a89fe06840af62b80ae015884a20c83260c883e20d2997a1278a8665a40d32cb84c28c2a40665e980e28a83e202b821e2a29a4d017c04a0179ffe00080d2038c14600340d312b800e655a4860ea80e1017c7da1f9813e025805e00c81d5017c00e017813e212884e13b88f623687da015a022012876a23f80d2062820a5f984c205883ba64e99525e1872610b97165b786b209c8149017c13e23d88da1f68056808804a1da81b65f9800e8e7805e30e807904fc04a05081b604f81e5050c04a23d88da1f68056808876a003a43e212884e13b87da015a022050803212ba09608699165f0977e607991a1c986b2067938d086c21a13e827608f97bd09dc42a130981508fc7da015a02263e977a63f87261ac938d086c7da015a022086823e067842a34298f908fc7da015a022609982a5da87261ac9715086c7da015a0225f597aa0678d09050e43e212884e13b88fe23e88f623680d2062820a130814230083ba5ea821a1ad41431f68056808929e4d88d0a05097d5082d7c20ee9909062d8f60ee97bd034d89e0ee97b5012c2da23f88fa023818a01282b206b858e7ff8122016e20608e404b02382da23f88fa1f98846213805a163820a7ff8122267804a8aea206034418b0038276000823e01697e606283a630b995108fc276000a3ae02387da015a0220aca43e0b99966648982e640853265a979a91d86b2086823e14e93750b9c00e06b83a608f42b3328824a5fe427702382da7ff812238fa406267a2ba08e423f1f680568088ca2366420b23f88fa89b858d079c7da015a02204a40575358055051c14665183aa5f2407b5fa83ba6604057015800d017c84a20c8bfa64e9952642993e5f2989e1c98bda0d495d1015c07a017848a128884620c82721bb8d9220c807a01784a212282722128bfa00c805608281e60ee83aa64e9952642993e00087262f69ffe) (ReplayFast.packedGroup 6 0xe680de1d381d100dc01a0ad82ae0e6806e07a803684680762e780ae10385c61c182b900dc01a019a1fa0e64033006839a01989e687e401f0068a8229d80322c880362eaa2a60078ae25e0839a3488bf620c820600f8762252403f026867d00dcb2200680322a08a6e29d80368ae8ae20199b2a0e4860e0c28b42037403700c8a8229b8a7618a833285d803e00d801a029825500fc01a1d894d6011403700680365359fd60e6403745d80e6088403301b8a8229b8a76080803283e8b220cc80368e7a0328258096047803e00880d900fc01a01c40370068632027839a00d8f3a095403700681a68f380b28d040330068a762ea801e2b8839a019a0fa1a589e634884ea313998607483fe0098381007e032825809609283fe27f82da80ca09600485e2661801a80c80160e0801e228800a00b862a1a580aa8cd402f0068801007e0a2152803d006c62e006800e00c802e12ba2ea9219956049401b003803600b862e08a862e00d801a00b845612b401b06f862218b804a022802e00c801e12b80ea13686561749a9211c801a19081d9012c02e00c855e7ec88c22268069010c0520528ce900dc03200786220148ace2b2814a03a8cea231805a010814d00bc4ae06f8556012803600b404b06f8032155862e921807e0e280860068b821f68566012408712b803209b817d01fc032267a3d60e3a48618b8566155804b12b86ae05f8806048404300c801e09f8896040403715584ae18b9956010402f18b80f500ac0ea00b802a8718036055805203e402b043800e16c802a0c1802e5868b8203a802e012805225089861d0a2225868085012c0ea00b800e011804a00aa22a00b80ea10c843a0228495012c02e5868b8100bc00e00b865e24f87ea0b082be01580ea02480b61b2a0b21ef804a01486522c8862a2c48346027817606980e20b7404b00b82c2195810a055403700a830500bc02a0c182c207380ea0e682c2073802a03aa3be00b402b00d80ea00a8a12197809202d810e00385be7fe8302032a48a16c852100dc0c600ac02a007899a26880bd00ac02a27d89fa5f180360b081ce03a839900dc0ea0038212250898220c807d00ac22600d82c20af899e266805600380ea2b8862a7f9809e0aa813602480d60438afa01282de143802a069403700d8a1a58680ea872809203b4037586899e00380ea0288ae27f982ce02d80d6693838a2cf8036167817a03a802a03440a358681568718b8101fc00e03a895e18c8206028402b2288ca9006c8b20068baa83881fa06f854e28f81b1006c01a00c802a2bc81ee124862e812402b006803201f800e8c9811a0e3802a18b859e876a1960e29cc22c68229046c03200681be01f88b21b4801e2d78b6a0fb811a18b8235046c7da00c801e06e880618b8622091885607d85d206440bf181805101fc1be00c801a0a78aaa22c86d212ba38a0cf802a08c97da188807e069811901fc032006829e22c86d28e2802a08c852a00c801a0a7802a01fa40208c822e12b86ae02f402b12b862e05f401b846801a18ba1d9006c4ae00c8bf2825801a04a873d006e11a2e7a0fa2fc89e622c80321049f7200a801a2a38241052cace08041472fb9fed050c00e16e85a6443413f4aa847e4eb40ab108815a02a84e5049c00604f8825010c0420499c5e10a9d51049c42e1179c4500ec1261ca83aa00e40437508042712413f1aa9da504ac23203d412707f81266df842a6e7412711784466dc412315485561588269047c3728e781f1042da92274410716289068848ae2055866e1a241031b483ed03cdf9e3168a9617240e745c87ae45f40db036924900bc02e070810d036d1860368049038cbaa36740c727f80c5037c06611b810d034c10e2bc802d02bc8de1ce409f0d5809e0ee83b26c8409f3ad9e09023c36e01ec122865839901dc8b2182406b001822a6188d0d016c0ea0089281015c06208980560168bae01d807a023883e03a8ae201a893e085408f03aa3b2057806901ec076016885a5fb800e01580ea3078602647828601e8f4a04e82a64c1893e83589767f38d061e48136020c17a0b340770168bba2eb884a03a896601d80823078602647829a0238ae28b382668c481f1023cc1e03a82a68a1893e83580368cf81f2104408301d805a2ee8bae216883e5fb800e01580ea0d880e604180827fba4063d2a30a1e682ce02d8179020c00e03a8ae20a2815618a97ad01dc09201b805a20f885a5fb800e01580ea0558076307860264782860a6807a2ab9fe604e82a6172897628589fe1e486e204280b6922817a020407b03a8602647805a20fa2ce913407701e82c2016883e216862a096808e826897e7f488e231780b60038156015a48a5fb800e01580ea86b8b0e05d817a1b89abe0428076027408f01e82c200381565fb805625d80b686ba0b2922817605e810a020c076662407b003815603a820d01ad95a2de9a4e2848ae1018c092014405b02481565fba1ae05d805602d817a024805200380ea)) (q (ReplayFast.packedGroup 5 0x18a8086010801300f803268c804e23140070b89b7601b400300382da001802200b802a000862a06a81120fe800a00f80ae00c9a32177863a00680720078a125f98c5280c855a2ac837e0648012023a2d605b88b210682422c8812e16e80fd00ac02e001800e53583fa00a8b160af809222880521b4801e18a8a121af807a022a032004833613880b100ac02e0fe800618a803e02b8065008c02a0c0802100bc00a00f8006000862a00b849a8a580760208ce900bc00618a803e012809e33a400700e800600394d600b8052017803e012809a2c7875e12f890601a405f003806200b403b002800600881aa00f805a15c800204e856e243863a1938e5e02d894a00f807e0018022193804a00380a2029827200ea4960178131029ca122dca2ba02940b70038006535876201680567ff979e0ef856a02487c602d830a00e899e0e29b2a029c0a607640b701680560038a128ae80a677a4007126836e284a3ae0fea3ba016822600f85fa387800e001a4964604057015860200f409f01c8066307809d02cc03e0158536456913e1759141017d4d646082f6140813d012c0ae00f82da00380b20128a0a02d8045012c03230c8c3602c803e00883fe12380ae0b6800e7c99be67d883a27b49ffe7a184c604c82027e7804a3b689fe2bd9c36017817902dcc1e03c40b300f80ae0038602011c04636c40af008848e003803b2fc8b1a007402300c803a003829202e802100ec03e00e81160ef809900ec00e00c802202e82920038032008814e8ba800e825803e7fca3267fe80162fc810e36c863e00e401b006814502ac01a04140a700680a5028c01a0cb409f00682a5026c01a03040970068a91023c01a8ab408b0069f81021c01a8844083006878101fc01a63b407b006a33501dc01a8b34073006a0d501bc01a2b8406b006858d019c01a15f405b0068631008c5b216e9445001c00605a400b015806a024800e16e8052015800a0038ac2008925d002c01a016800a02481566ec806601ac02244a406700380221d5405b0068056002404b0068699011c01a02c403f006814200240370068036011801a00d8ae2007803e02480b60af80ce05d808100fc01a00d800a00f8c320c5403f0068c360024037089801a00d800a30c801a06640370068079007c01e2fc40330068009007c01a007a3ae01b8a6e29d82ae00c8896348827e2ea80de0d885c63434033006801e8eb839a0228a6e29d8b0e00c803e00d801a023403f0068066) (ReplayFast.packedGroup 2 0x801a0018016002803e1809f9e307820201d8b1202a4017005800e002801d005c00e006800200d800a00f80220b886028679f9e185863e0278202025883e218885a2c48b0e00980161248a0e1b884d5008c00a00f800e904801f0048045006c052024801a01680560048ce9006c03e))) (ReplayFast.packedGroup 0 0x2800e0048046)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3848:=zb 57 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3887:=zb 63 0 (by decide)
  have Z3889:=zb 63 2 (by decide)
  have Z3974:=zp true [7,11] [16] 1 0 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3980:=zp true [7,13] [32] 0 1 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  have Z3990:=zp true [7,21] [16] 1 0 (by decide)
  have Z3992:=zp true [7,21] [32] 0 1 (by decide)
  have Z3996:=zp true [7,22] [32] 0 1 (by decide)
  have Z3998:=zp true [7,25] [16] 1 0 (by decide)
  have Z4000:=zp true [7,25] [32] 0 1 (by decide)
  have Z4002:=zp true [7,26] [16] 1 0 (by decide)
  have Z4004:=zp true [7,26] [32] 0 1 (by decide)
  have Z4008:=zp true [7,28] [32] 0 1 (by decide)
  have Z4016:=zp true [7,35] [32] 0 1 (by decide)
  have Z4018:=zp true [7,37] [16] 1 0 (by decide)
  have Z4020:=zp true [7,37] [32] 0 1 (by decide)
  have Z4024:=zp true [7,38] [32] 0 1 (by decide)
  have Z4026:=zp true [7,41] [16] 1 0 (by decide)
  have Z4028:=zp true [7,41] [32] 0 1 (by decide)
  have Z4030:=zp true [7,47] [16] 1 0 (by decide)
  have Z4032:=zp true [7,47] [32] 0 1 (by decide)
  have Z4038:=zp true [7,59] [16] 1 0 (by decide)
  have Z4040:=zp true [7,59] [32] 0 1 (by decide)
  have Z4046:=zp true [7,62] [16] 1 0 (by decide)
  have Z4048:=zp true [7,62] [32] 0 1 (by decide)
  have Z4052:=zp true [11,13] [32] 0 1 (by decide)
  have Z4054:=zp true [11,14] [16] 1 0 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4058:=zp true [11,19] [16] 1 0 (by decide)
  have Z4062:=zp true [11,21] [16] 1 0 (by decide)
  have Z4064:=zp true [11,21] [32] 0 1 (by decide)
  have Z4066:=zp true [11,22] [16] 1 0 (by decide)
  have Z4068:=zp true [11,22] [32] 0 1 (by decide)
  have Z4070:=zp true [11,25] [16] 1 0 (by decide)
  have Z4074:=zp true [11,26] [16] 1 0 (by decide)
  have Z4076:=zp true [11,26] [32] 0 1 (by decide)
  have Z4078:=zp true [11,28] [16] 1 0 (by decide)
  have Z4080:=zp true [11,28] [32] 0 1 (by decide)
  have Z4086:=zp true [11,35] [16] 1 0 (by decide)
  have Z4094:=zp true [11,38] [16] 1 0 (by decide)
  have Z4100:=zp true [11,41] [32] 0 1 (by decide)
  have Z4104:=zp true [11,47] [32] 0 1 (by decide)
  have Z4120:=zp true [11,62] [32] 0 1 (by decide)
  have Z4122:=zp true [13,14] [16] 1 0 (by decide)
  have Z4124:=zp true [13,14] [32] 0 1 (by decide)
  have Z4126:=zp true [13,19] [16] 1 0 (by decide)
  have Z4128:=zp true [13,19] [32] 0 1 (by decide)
  have Z4134:=zp true [13,22] [16] 1 0 (by decide)
  have Z4138:=zp true [13,25] [16] 1 0 (by decide)
  have Z4140:=zp true [13,25] [32] 0 1 (by decide)
  have Z4142:=zp true [13,26] [16] 1 0 (by decide)
  have Z4144:=zp true [13,26] [32] 0 1 (by decide)
  have Z4146:=zp true [13,28] [16] 1 0 (by decide)
  have Z4148:=zp true [13,28] [32] 0 1 (by decide)
  have Z4160:=zp true [13,37] [32] 0 1 (by decide)
  intro h8 h16 h62 h64 h78 h88 h92 h96 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u87 := (R u120 (R u96 (R u88 (zu 23 1 [22,31,55] (by decide)) 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 (zu 23 1 [21,31,55] (by decide)) 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 (zu 23 1 [19,31,55] (by decide)) 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 (zu 23 1 [31,7,55] (by decide)) 88) 96) 120)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24921 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1284,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1284,Z1284⟩,⟨Z2199,(zp false [6,29] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [6,20,29] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1421,(zp true [14,25,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3493,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 Z1602 96),(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3737,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3737,Z3737⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨bk109.1.1.2.1.1,(zp true [25,47,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2869 120),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨(R Z4058 u84 84),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z4058 u84 84),(R Z4058 u84 84)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1316,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3211,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨Z267,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z267,Z267⟩,⟨Z1489,(zp true [14,35,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.2.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3561,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3561,Z3561⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3823,(zp false [18,20,51] [] 0 0 (by decide)),Z3823,Z3823⟩⟩,⟨⟨Z991,(zp true [11,25,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1981,(zp true [28,47,59] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2942,(zp false [5,18,30] [] 0 0 (by decide)),Z2942,Z2942⟩,⟨(R Z4124 u78 78),(zp false [29,39,53] [] 0 0 (by decide)),(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1339,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3322,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z406,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z406,Z406⟩,⟨Z1514,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),Z1514,Z1514⟩,⟨(R Z2484 u128 128),(zp false [53,57] [40] 1 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3610,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3610,Z3610⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1782,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1782,Z1782⟩,⟨(R u120 Z2671 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3882,(zp false [18,51,53] [] 0 0 (by decide)),Z3882,Z3882⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2018,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,⟨(R Z2995 u126 126),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1362,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1362,Z1362⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3439,(zp false [9,30,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z505,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z505,Z505⟩,⟨(R u96 Z1546 96),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3682,(zp false [17,20,24] [] 0 0 (by decide)),Z3682,Z3682⟩⟩,⟨⟨(R u96 Z822 96),(zp true [11,14,35] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1863,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨(R u62 Z2754 62),(zp false [5,6,54] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R (R Z4008 u8 8) u72 72),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z4008 u8 8) u72 72),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨Z1159,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2086,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2086,Z2086⟩,⟨Z3047,(zp false [5,30,39] [] 0 0 (by decide)),Z3047,Z3047⟩,(zp true [14,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1304,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1304,Z1304⟩,⟨Z2203,(zp false [6,53] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,29,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1428,(zp true [14,26,28] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨Z2329,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨Z3500,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩,⟨⟨Z559,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z559,Z559⟩,⟨Z1610,(R (zp true [21,25,28] [] 0 0 (by decide)) u86 86),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3758,(zp false [17,29,39] [] 0 0 (by decide)),Z3758,Z3758⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1939,(zp true [26,28,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,⟨(R Z4068 u87 87),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [25,35] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1320,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3252,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1494,(zp true [14,41,59] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3574,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3574,Z3574⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1754,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1754,Z1754⟩,⟨Z2628,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,⟨Z3848,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3848,Z3848⟩⟩,⟨⟨Z998,(zp true [11,25,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1988,(zp true [35,37,59] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2962,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩,⟨(R Z4138 u78 78),(zp false [29,53,54] [] 0 0 (by decide)),(R Z4138 u78 78),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1343,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3339,(zp false [9,24,29] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z459,(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z459,Z459⟩,⟨Z1518,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1518,Z1518⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3633,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3889,(zp false [20,24,57] [] 0 0 (by decide)),Z3889,Z3889⟩⟩,⟨⟨(R Z1094 u87 87),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2044,(zp false [3,39] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2999,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩,(R (zp true [14,22] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z139,Z139⟩,⟨Z1382,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(zp false [20,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3455,Z3455⟩⟩,⟨⟨Z509,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z509,Z509⟩,⟨Z1584,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨Z2522,(zp false [3,6,51] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3694,(zp false [17,20,51] [] 0 0 (by decide)),Z3694,Z3694⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1879,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [5,9,29] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,⟨(R (R Z4024 u8 8) u72 72),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z4024 u8 8) u72 72),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨Z1163,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨(R Z2097 u72 72),(zp false [5,30] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u64 Z3063 64),(zp false [5,33,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1308,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1308,Z1308⟩,⟨bk43.2.1.1.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1436 u32 32),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3521,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3521,Z3521⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R (zp true [21,25,41] [] 0 0 (by decide)) u86 86),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3774,(zp false [17,29,57] [] 0 0 (by decide)),Z3774,Z3774⟩⟩,⟨⟨Z960,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z960,Z960⟩,⟨Z1959,(zp true [26,41,59] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [5,17,30] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,⟨Z4078,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z4078,Z4078⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [25,59] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1324,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3262 u128 128),(zp false [9,17,24] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z300,(R (R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u87 87),Z300,Z300⟩,⟨Z1500,(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u86 86) u87 87),Z1500,Z1500⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [30,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3583,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3583,Z3583⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1769,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1769,Z1769⟩,⟨Z2652,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2652,Z2652⟩,⟨Z3868,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3868,Z3868⟩⟩,⟨⟨Z1005,(zp true [11,26,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1992,(zp false [3,5] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2976,(zp false [5,20,39] [] 0 0 (by decide)),Z2976,Z2976⟩,⟨(R Z4146 u78 78),(zp false [30,53,57] [] 0 0 (by decide)),(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(zp true [35,37] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1353,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3375,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z478,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z478,Z478⟩,⟨Z1527,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1527,Z1527⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3641,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩,⟨⟨Z772,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1833,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨(R (R Z3984 u8 8) u72 72),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨Z1103,(zp true [11,38,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2050,(zp false [3,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,29,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(zp true [14,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1407 u92 92),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3462,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1588,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3712,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1884,(zp true [25,26,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2810 u56 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨(R (R Z4032 u8 8) u72 72),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R (R Z4032 u8 8) u72 72),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨Z1167,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1167,Z1167⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3070 64),(zp false [5,51,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1312,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1312,Z1312⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 (R u62 Z3171 62) 64),(zp false [6,51,57] [] 0 0 (by decide)),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72) u86 86),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1467,(zp true [14,28,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3553,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3553,Z3553⟩⟩,⟨⟨Z602,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z602,Z602⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3799,(zp false [17,51,57] [] 0 0 (by decide)),Z3799,Z3799⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1967,(zp true [28,35,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,⟨Z4100,(zp false [29,33,39] [] 0 0 (by decide)),Z4100,Z4100⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [26,37] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1330,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R u62 Z3276 62) 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1507,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1507,Z1507⟩,⟨(R Z2457 u16 16),(zp false [51,54] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3593,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3593,Z3593⟩⟩,⟨⟨Z676,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z676,Z676⟩,⟨Z1778,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1778,Z1778⟩,⟨Z2662,(zp false [3,29,51] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3876,(zp false [18,29,51] [] 0 0 (by decide)),Z3876,Z3876⟩⟩,⟨⟨Z1065,(zp true [11,26,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1996,(zp false [3,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2988,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1357 u92 92),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3432,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z489,(R (R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z489,Z489⟩,⟨(R u62 Z1537 62),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk113.1.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3672,(zp false [17,18,29] [] 0 0 (by decide)),Z3672,Z3672⟩⟩,⟨⟨Z776,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z776,Z776⟩,⟨Z1853,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨(R (R Z3998 u8 8) u72 72),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z3998 u8 8) u72 72),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨Z1113,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1113,Z1113⟩,⟨(R (R Z2072 u8 8) u56 56),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1411 u92 92),(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.1.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3467,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1592,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u87 87),Z1592,Z1592⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3719,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3719,Z3719⟩⟩,⟨⟨Z895,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z895,Z895⟩,⟨Z1888,(zp true [25,28,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2819 120),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩,⟨(R (R Z4048 u8 8) u72 72),(zp false [24,53,57] [] 0 0 (by decide)),(R (R Z4048 u8 8) u72 72),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨Z1275,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1275,Z1275⟩,⟨Z2176,(zp false [6,17] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [6,17,29] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R (zp true [19,62] [16] 1 0 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1293,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),Z1293,Z1293⟩,⟨Z2200,(zp false [6,30] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z3105,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1422,(zp true [14,25,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.1.2.1.1.2,(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3495,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3495,Z3495⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 Z1604 96),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3739,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨bk109.1.1.2.2.1,(zp true [25,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,⟨(R Z4062 u86 86),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1317,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3215 64),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z272,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z272,Z272⟩,⟨Z1490,(zp true [14,37,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3563,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3563,Z3563⟩⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3830,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3830,Z3830⟩⟩,⟨⟨Z992,(zp true [11,25,35] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1982,(zp true [28,47,62] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2946,(zp false [5,18,39] [] 0 0 (by decide)),Z2946,Z2946⟩,⟨(R (R Z4126 u78 78) u84 84),(zp false [29,51,53] [] 0 0 (by decide)),(R (R Z4126 u78 78) u84 84),(R (R Z4126 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [26,59] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1340,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3324,(zp false [9,20,29] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1515,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1515,Z1515⟩,⟨(R Z2485 u128 128),(zp false [53,57] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3613,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),Z696,Z696⟩,⟨Z1784,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1784,Z1784⟩,⟨(R Z2678 u84 84),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3883,(zp false [18,53,57] [] 0 0 (by decide)),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2021,(zp false [3,29] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2996,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72) u86 86),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1365,(R (zp true [14,21,25] [] 0 0 (by decide)) u86 86),Z1365,Z1365⟩,⟨bk45.1.2.2.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3451,(zp false [9,33,57] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3683,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3683,Z3683⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1873,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨(R Z2757 u56 56),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R (R Z4016 u8 8) u72 72),(zp false [20,30,54] [] 0 0 (by decide)),(R (R Z4016 u8 8) u72 72),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨Z1160,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u120 Z2087 120),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3052,(zp false [5,30,53] [] 0 0 (by decide)),Z3052,Z3052⟩,(zp true [14,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1305,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1305,Z1305⟩,⟨Z2204,(zp false [9,18] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1429,(zp true [14,26,35] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3503,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3503,Z3503⟩⟩,⟨⟨Z565,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1611,(R (zp true [21,25,35] [] 0 0 (by decide)) u86 86),Z1611,Z1611⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3759,(zp false [17,29,51] [] 0 0 (by decide)),Z3759,Z3759⟩⟩,⟨⟨Z936,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z936,Z936⟩,⟨Z1943,(zp true [26,35,37] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2878 120),(zp false [5,17,24] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z4070,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z4070,Z4070⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [25,37] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1321,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1497,(zp true [14,47,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,57] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3575,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3575,Z3575⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1755,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1755,Z1755⟩,⟨(R Z2649 u56 56),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3854,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3854,Z3854⟩⟩,⟨⟨Z999,(zp true [11,25,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1989,(zp true [35,37,62] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u62 Z2965 62),(zp false [5,20,29] [] 0 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩,⟨(R Z4140 u78 78),(zp false [29,53,57] [] 0 0 (by decide)),(R Z4140 u78 78),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1350,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨bk107.2.1.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3357,(zp false [9,24,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z471,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z471,Z471⟩,⟨Z1519,(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2505 49),(zp false [3,5,18] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨(R (R Z3974 u8 8) u72 72),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R (R Z3974 u8 8) u72 72),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨Z1100,(zp true [11,35,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2046,(zp false [3,51] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z141,Z141⟩,⟨Z1383,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1383,Z1383⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3456,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3456,Z3456⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1585,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3707,(zp false [17,20,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1881,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1881,Z1881⟩,⟨Z2787,(zp false [5,9,57] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨(R (R Z4026 u8 8) u72 72),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R (R Z4026 u8 8) u72 72),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨Z1164,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3065 64),(zp false [5,33,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1309,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1309,Z1309⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1437,(zp true [14,26,62] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk45.2.1.2.2.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3522,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3522,Z3522⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1654 96),(R (zp true [21,25,47] [] 0 0 (by decide)) u86 86),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3793,(zp false [17,30,53] [] 0 0 (by decide)),Z3793,Z3793⟩⟩,⟨⟨Z962,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z962,Z962⟩,⟨Z1962,(zp true [26,47,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,17,51] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z4080,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z4080,Z4080⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [25,62] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1325,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨(R u107 Z2241 107),(zp false [17,18] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z320,(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z320,Z320⟩,⟨Z1501,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u86 86),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3585,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3585,Z3585⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1774,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1774,Z1774⟩,⟨(R Z2653 u56 56),(zp false [3,29,30] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3873,(zp false [18,29,30] [] 0 0 (by decide)),Z3873,Z3873⟩⟩,⟨⟨Z1009,(zp true [11,26,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1993,(zp false [3,6] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨Z2982,(zp false [5,20,51] [] 0 0 (by decide)),Z2982,Z2982⟩,⟨(R Z4148 u78 78),(zp false [33,53,54] [] 0 0 (by decide)),(R Z4148 u78 78),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1354 u92 92),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3388,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z483,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z483,Z483⟩,⟨(R u62 Z1528 62),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3653,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3653,Z3653⟩⟩,⟨⟨Z773,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1837,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨bk113.2.2.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨(R (R (R Z3990 u8 8) u72 72) u86 86),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R (R (R Z3990 u8 8) u72 72) u86 86),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩⟩,⟨⟨Z1104,(zp true [11,41,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2051,(zp false [5,6] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(zp true [14,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1408 u92 92),(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [20,53] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3463,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1589,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3713,(zp false [17,24,29] [] 0 0 (by decide)),Z3713,Z3713⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1885,(zp true [25,26,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2815 120),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨(R (R Z4038 u8 8) u72 72),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R (R Z4038 u8 8) u72 72),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨Z1168,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1168,Z1168⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3080,(zp false [5,53,57] [] 0 0 (by decide)),Z3080,Z3080⟩,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1313,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1313,Z1313⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u62 Z3173 62) 64),(zp false [6,53,57] [] 0 0 (by decide)),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1468,(zp true [14,28,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.2.1.1,(zp false [29,30] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3557,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3557,Z3557⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3800,(zp false [17,53,54] [] 0 0 (by decide)),Z3800,Z3800⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1968,(zp true [28,37,59] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,⟨Z4104,(zp false [29,33,51] [] 0 0 (by decide)),Z4104,Z4104⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26,38] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1332,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1332,Z1332⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(zp false [9,18,24] [] 0 0 (by decide)),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1509,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),Z1509,Z1509⟩,⟨Z2476,(zp false [51,57] [40] 1 0 (by decide)),Z2476,Z2476⟩,⟨Z3595,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3595,Z3595⟩⟩,⟨⟨Z688,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z688,Z688⟩,⟨Z1779,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1779,Z1779⟩,⟨(R u120 Z2665 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3878,(zp false [18,29,53] [] 0 0 (by decide)),Z3878,Z3878⟩⟩,⟨⟨Z1067,(zp true [11,28,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z2006,(zp false [3,20] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2992,(zp false [5,24,29] [] 0 0 (by decide)),Z2992,Z2992⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [47,62] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1359 u92 92),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2294,(zp false [18,54] [46] 0 1 (by decide)),Z2294,Z2294⟩,⟨Z3433,(zp false [9,29,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z499,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z499,Z499⟩,⟨(R u62 Z1538 62),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3675,(zp false [17,18,30] [] 0 0 (by decide)),Z3675,Z3675⟩⟩,⟨⟨(R u96 Z809 96),(zp true [11,14,25] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1856,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨(R (R Z4000 u8 8) u72 72),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z4000 u8 8) u72 72),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨Z1114,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1114,Z1114⟩,⟨(R u120 Z2078 120),(zp false [5,18] [40] 1 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(zp true [14,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z176,Z176⟩,⟨Z1415,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1415,Z1415⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3488,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1594 u32 32),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3724,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3724,Z3724⟩⟩,⟨⟨Z907,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z907,Z907⟩,⟨Z1889,(zp true [25,37,38] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2821 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,⟨(R Z4052 u78 78),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩,⟨⟨Z1276,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),Z1276,Z1276⟩,⟨Z2177,(zp false [6,18] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R (R (zp true [21,22] [32] 0 1 (by decide)) u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1301,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z1301,Z1301⟩,⟨Z2201,(zp false [6,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1423,(zp true [14,25,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.2.1.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3496,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u96 Z1605 96),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3741,(zp false [17,29,30] [] 0 0 (by decide)),Z3741,Z3741⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨bk109.1.1.2.1.2,(zp true [26,28,37] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2872 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨(R Z4064 u86 86),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z4064 u86 86),(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [25,26] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1318,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3220 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1491,(zp true [14,38,59] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [29,53] [46] 0 1 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3569,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3569,Z3569⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1742,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3842,(zp false [18,24,29] [] 0 0 (by decide)),Z3842,Z3842⟩⟩,⟨⟨Z993,(zp true [11,25,37] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1984,(zp true [28,59,62] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R u62 Z2958 62),(zp false [5,18,51] [] 0 0 (by decide)),(R u62 Z2958 62),(R u62 Z2958 62)⟩,⟨(R (R Z4128 u78 78) u84 84),(zp false [29,51,54] [] 0 0 (by decide)),(R (R Z4128 u78 78) u84 84),(R (R Z4128 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [28,35] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1341,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨bk43.2.2.1.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3326,(zp false [9,20,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72) u86 86) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1516,(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨(R Z2486 u128 128),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3620,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2681,(zp false [3,39,51] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3884,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(zp true [11,28,62] [] 0 0 (by decide)),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2022,(zp false [3,29] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R Z2997 u126 126),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1371,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨bk45.1.2.1.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3452,(zp false [9,53,57] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3684,(zp false [17,20,29] [] 0 0 (by decide)),Z3684,Z3684⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1875,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨(R u120 Z2763 120),(zp false [5,9,24] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨(R (R Z4018 u8 8) u72 72),(zp false [20,33,53] [] 0 0 (by decide)),(R (R Z4018 u8 8) u72 72),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨Z1161,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R u120 Z2089 120),(zp false [5,29] [40] 1 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3056,(zp false [5,30,54] [] 0 0 (by decide)),Z3056,Z3056⟩,(zp true [14,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1306,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1306,Z1306⟩,⟨Z2205,(zp false [9,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1433,(zp true [14,26,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.2.1.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3506,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩,⟨⟨Z579,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨Z1614,(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),Z1614,Z1614⟩,⟨Z2574,(zp false [3,17,29] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3763,(zp false [17,29,53] [] 0 0 (by decide)),Z3763,Z3763⟩⟩,⟨⟨Z941,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z941,Z941⟩,⟨Z1955,(zp true [26,37,47] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,⟨Z4074,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z4074,Z4074⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [25,47] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1322,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3260 u128 128),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1498,(zp true [14,47,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [30,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3578,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3578,Z3578⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1756,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1756,Z1756⟩,⟨(R Z2650 u56 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3861,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3861,Z3861⟩⟩,⟨⟨Z1003,(zp true [11,25,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1990,(zp true [35,38,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2970,(zp false [5,20,30] [] 0 0 (by decide)),Z2970,Z2970⟩,⟨(R Z4142 u78 78),(zp false [30,33,57] [] 0 0 (by decide)),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1351,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3359,(zp false [9,24,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z472,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z472,Z472⟩,⟨Z1525,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1525,Z1525⟩,⟨bk113.1.1.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3637,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3637,Z3637⟩⟩,⟨⟨Z750,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨(R (R Z3976 u8 8) u72 72),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R (R Z3976 u8 8) u72 72),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨Z1101,(zp true [11,37,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2048,(zp false [3,53] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(zp true [14,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z161,Z161⟩,⟨Z1385,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1385,Z1385⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3458,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1586,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3708,(zp false [17,20,54] [] 0 0 (by decide)),Z3708,Z3708⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1882,(zp true [25,26,28] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2807,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩,⟨(R (R Z4028 u8 8) u72 72),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R (R Z4028 u8 8) u72 72),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨Z1165,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3067,(zp false [5,33,57] [] 0 0 (by decide)),Z3067,Z3067⟩,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1310,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1310,Z1310⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,51] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3153 u126 126),(zp false [6,30,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1438 u32 32),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3524,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩,⟨⟨Z592,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z592,Z592⟩,⟨(R u96 (R u88 Z1659 88) 96),(R (zp true [21,25,59] [] 0 0 (by decide)) u86 86),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3794,(zp false [17,33,53] [] 0 0 (by decide)),Z3794,Z3794⟩⟩,⟨⟨Z982,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z982,Z982⟩,⟨Z1964,(zp true [26,47,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2893,(zp false [5,17,53] [] 0 0 (by decide)),Z2893,Z2893⟩,⟨Z4086,(zp false [29,30,53] [] 0 0 (by decide)),Z4086,Z4086⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [26,28] [16] 1 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1326,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2242,(zp false [17,20] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 (R u62 Z3267 62) 64),(zp false [9,17,29] [] 0 0 (by decide)),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1503,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u84 84) u86 86),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3589,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1775,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),Z1775,Z1775⟩,⟨(R Z2654 u56 56),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3874,(zp false [18,29,33] [] 0 0 (by decide)),Z3874,Z3874⟩⟩,⟨⟨Z1044,(zp true [11,26,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1994,(zp false [3,9] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨Z2986,(zp false [5,20,53] [] 0 0 (by decide)),Z2986,Z2986⟩,⟨(R Z4160 u78 78),(zp false [51,53,57] [] 0 0 (by decide)),(R Z4160 u78 78),(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [37,41] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1355 u92 92),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3417,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z484,Z484⟩,⟨(R u62 Z1529 62),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3656,(zp false [17,18,20] [] 0 0 (by decide)),Z3656,Z3656⟩⟩,⟨⟨Z774,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1849,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨(R (R (R Z3992 u8 8) u72 72) u86 86),(zp false [20,29,30] [] 0 0 (by decide)),(R (R (R Z3992 u8 8) u72 72) u86 86),(R (R (R Z3992 u8 8) u72 72) u86 86)⟩⟩,⟨⟨Z1105,(zp true [11,41,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2054,(zp false [5,9] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(zp true [14,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z165,Z165⟩,⟨(R Z1409 u92 92),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3464,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1590,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3715,(zp false [17,24,39] [] 0 0 (by decide)),Z3715,Z3715⟩⟩,⟨⟨Z883,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z883,Z883⟩,⟨Z1886,(zp true [25,28,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2816 120),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,⟨(R (R Z4040 u8 8) u72 72),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z4040 u8 8) u72 72),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨Z1254,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1254,Z1254⟩,⟨Z2155,(zp false [5,57] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z3092,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3092,Z3092⟩,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1314,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1314,Z1314⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u62 Z3176 62),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1471,(zp true [14,28,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [29,33] [40] 1 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3559,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3559,Z3559⟩⟩,⟨⟨Z613,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z613,Z613⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3810,(zp false [17,53,57] [] 0 0 (by decide)),Z3810,Z3810⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1969,(zp true [28,41,47] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩,⟨Z4120,(zp false [29,33,53] [] 0 0 (by decide)),Z4120,Z4120⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [26,41] [16] 1 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1333,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1333,Z1333⟩,⟨bk43.2.1.2.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3317,(zp false [9,18,29] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1510,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),Z1510,Z1510⟩,⟨Z2479,(zp false [53,54] [40] 1 0 (by decide)),Z2479,Z2479⟩,⟨Z3596,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3596,Z3596⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1780,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1780,Z1780⟩,⟨(R u120 Z2666 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3879,(zp false [18,29,54] [] 0 0 (by decide)),Z3879,Z3879⟩⟩,⟨⟨Z1068,(zp true [11,28,37] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z2012,(zp false [3,24] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R Z2993 u126 126),(zp false [5,24,39] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1360,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨bk45.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3434,(zp false [9,29,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z500,(R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z500,Z500⟩,⟨(R u62 Z1539 62),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3677,(zp false [17,18,51] [] 0 0 (by decide)),Z3677,Z3677⟩⟩,⟨⟨Z810,(zp true [11,14,26] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1858,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1858,Z1858⟩,⟨Z2731,(zp false [5,6,51] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨(R (R Z4002 u8 8) u72 72),(zp false [20,29,54] [] 0 0 (by decide)),(R (R Z4002 u8 8) u72 72),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨Z1115,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨(R u120 Z2081 120),(zp false [5,20] [40] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(zp true [14,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1416,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1416,Z1416⟩,⟨bk109.1.2.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3489,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u96 Z1599 96),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3733,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3733,Z3733⟩⟩,⟨⟨Z908,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z908,Z908⟩,⟨Z1890,(zp true [25,41,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z4054,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z4054,Z4054⟩⟩,⟨⟨Z1278,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u86 86),Z1278,Z1278⟩,⟨Z2178,(zp false [6,20] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z3102 u92 92),(zp false [6,18,29] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (zp true [21,25] [16] 1 0 (by decide)) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1302,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1302,Z1302⟩,⟨Z2202,(zp false [6,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u72 72) u78 78),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1427,(zp true [14,25,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u96 Z1608 96),(R (zp true [21,25,26] [] 0 0 (by decide)) u86 86),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3756,(zp false [17,29,33] [] 0 0 (by decide)),Z3756,Z3756⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [5,17,18] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,⟨(R Z4066 u87 87),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z4066 u87 87),(R Z4066 u87 87)⟩⟩⟩,⟨⟨⟨Z35,(zp true [25,28] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z1319,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3237,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1493,(zp true [14,41,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3570,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3570,Z3570⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1752,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1752,Z1752⟩,⟨Z2626,(zp false [3,24,39] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3847,(zp false [18,24,30] [] 0 0 (by decide)),Z3847,Z3847⟩⟩,⟨⟨Z997,(zp true [11,25,41] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1987,(zp true [35,37,47] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u62 Z2959 62),(zp false [5,20,24] [] 0 0 (by decide)),(R u62 Z2959 62),(R u62 Z2959 62)⟩,⟨(R (R Z4134 u78 78) u87 87),(zp false [29,51,57] [] 0 0 (by decide)),(R (R Z4134 u78 78) u87 87),(R (R Z4134 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [28,41] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1342,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3328,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u8 8) u72 72) u86 86),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1517,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1517,Z1517⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3632,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩,⟨⟨Z724,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z724,Z724⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3887,(zp false [20,24,29] [] 0 0 (by decide)),Z3887,Z3887⟩⟩,⟨⟨(R Z1093 u86 86),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2043,(zp false [3,39] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2998 u126 126),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1381,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1381,Z1381⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3454,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3454,Z3454⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1583,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(zp false [3,6,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,(zp false [17,20,30] [] 0 0 (by decide)),Z3691,Z3691⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1878,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1878,Z1878⟩,⟨(R u120 Z2772 120),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨(R (R Z4020 u8 8) u72 72),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z4020 u8 8) u72 72),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨Z1162,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R u120 Z2092 120),(zp false [5,29] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 Z3057 64),(zp false [5,30,57] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩,(R (R (zp true [19,22] [16] 1 0 (by decide)) u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1307,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1307,Z1307⟩,⟨Z2206,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2206,Z2206⟩,⟨bk109.2.2.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u72 72) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1435 u32 32),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3517,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1624 u87 87),(R (zp true [21,25,38] [] 0 0 (by decide)) u86 86),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2575,(zp false [3,17,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3773,(zp false [17,29,54] [] 0 0 (by decide)),Z3773,Z3773⟩⟩,⟨⟨Z959,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z959,Z959⟩,⟨Z1956,(zp true [26,37,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [5,17,29] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,⟨Z4076,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z4076,Z4076⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [25,47] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1323,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1499,(zp true [14,59,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [30,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3581,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z3581,Z3581⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1768,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1768,Z1768⟩,⟨(R Z2651 u56 56),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3866,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3866,Z3866⟩⟩,⟨⟨Z1004,(zp true [11,26,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1991,(zp false [3,5] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2975,(zp false [5,20,33] [] 0 0 (by decide)),Z2975,Z2975⟩,⟨(R Z4144 u78 78),(zp false [30,51,57] [] 0 0 (by decide)),(R Z4144 u78 78),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1352,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1352,Z1352⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3372,(zp false [9,24,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z475,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z475,Z475⟩,⟨(R u62 Z1526 62),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,5,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3639,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩,⟨⟨Z752,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨(R (R (R Z3980 u8 8) u72 72) u78 78),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R (R (R Z3980 u8 8) u72 72) u78 78),(R (R (R Z3980 u8 8) u72 72) u78 78)⟩⟩,⟨⟨Z1102,(zp true [11,37,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2049,(zp false [3,53] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1397,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1397,Z1397⟩,⟨bk109.1.2.2.2.1,(zp false [20,51] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3460,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩,⟨⟨Z512,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨Z1587,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨bk49.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3710,(zp false [17,20,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1883,(zp true [25,26,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2809 u56 56),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨(R (R Z4030 u8 8) u72 72),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R (R Z4030 u8 8) u72 72),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨Z1166,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1166,Z1166⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3068,(zp false [5,51,53] [] 0 0 (by decide)),Z3068,Z3068⟩,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1311,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1311,Z1311⟩,⟨(R u43 Z2225 43),(zp false [9,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),(zp false [6,33,53] [] 0 0 (by decide)),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1466,(zp true [14,28,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [27,57] [40] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3531,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z3531,Z3531⟩⟩,⟨⟨Z593,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),Z593,Z593⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (zp true [21,25,62] [] 0 0 (by decide)) u86 86),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨bk49.2.1.1.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3797,(zp false [17,51,53] [] 0 0 (by decide)),Z3797,Z3797⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1965,(zp true [26,59,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk49.2.2.2.1.1,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,⟨Z4094,(zp false [29,30,54] [] 0 0 (by decide)),Z4094,Z4094⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [26,35] [16] 1 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1327,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3270 64),(zp false [9,17,39] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1506,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u87 87),Z1506,Z1506⟩,⟨Z2435,(zp false [51,53] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3591,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1776,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z1776,Z1776⟩,⟨(R u120 Z2659 120),(zp false [3,29,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3875,(zp false [18,29,39] [] 0 0 (by decide)),Z3875,Z3875⟩⟩,⟨⟨Z1063,(zp true [11,26,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1995,(zp false [3,17] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨Z2987,(zp false [5,20,54] [] 0 0 (by decide)),Z2987,Z2987⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1356 u92 92),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3418,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z485,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72) u86 86),Z485,Z485⟩,⟨Z1536,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1536,Z1536⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3671,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3671,Z3671⟩⟩,⟨⟨Z775,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z775,Z775⟩,⟨Z1850,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨(R (R (R Z3996 u8 8) u72 72) u87 87),(zp false [20,29,33] [] 0 0 (by decide)),(R (R (R Z3996 u8 8) u72 72) u87 87),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩⟩,⟨⟨Z1112,(zp true [11,47,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2060,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2060,Z2060⟩,⟨bk107.2.2.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(zp true [14,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1410 u92 92),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3465,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1591,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3716,(zp false [17,24,57] [] 0 0 (by decide)),Z3716,Z3716⟩⟩,⟨⟨Z894,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z894,Z894⟩,⟨Z1887,(zp true [25,28,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2818 120),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨(R (R Z4046 u8 8) u72 72),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z4046 u8 8) u72 72),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨Z1255,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1255,Z1255⟩,⟨Z2175,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R Z3099 u128 128),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R (zp true [19,59] [16] 1 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1315,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u62 Z3183 62),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z247,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z247,Z247⟩,⟨Z1477,(zp true [14,35,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.2.1.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3560,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3560,Z3560⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3818,(zp false [18,20,29] [] 0 0 (by decide)),Z3818,Z3818⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1979,(zp true [28,41,59] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,⟨(R Z4122 u78 78),(zp false [29,39,51] [] 0 0 (by decide)),(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1338,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3318,(zp false [9,20,24] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1513,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1513,Z1513⟩,⟨(R Z2482 u128 128),(zp false [53,54] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3598,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3598,Z3598⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1781,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1781,Z1781⟩,⟨Z2668,(zp false [3,29,57] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3881,(zp false [18,29,57] [] 0 0 (by decide)),Z3881,Z3881⟩⟩,⟨⟨Z1088,(zp true [11,28,41] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z2017,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨(R Z2994 u126 126),(zp false [5,24,57] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1361,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨bk45.2.1.1.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3436,(zp false [9,29,57] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z501,(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z501,Z501⟩,⟨(R Z1540 u32 32),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3680,(zp false [17,18,53] [] 0 0 (by decide)),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z813 96),(zp true [11,14,28] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1862,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨Z2734,(zp false [5,6,53] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨(R (R Z4004 u8 8) u72 72),(zp false [20,29,57] [] 0 0 (by decide)),(R (R Z4004 u8 8) u72 72),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨(R Z1121 u24 24),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u120 Z2083 120),(zp false [5,24] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,30,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(zp true [14,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1417,(zp true [14,25,26] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3491,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3491,Z3491⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 Z1601 96),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3735,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z929,(R (zp true [11,21,25] [] 0 0 (by decide)) u86 86),Z929,Z929⟩,⟨bk45.1.1.2.2.1,(zp true [25,47,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2867 120),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z4056,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z4056,Z4056⟩⟩,⟨⟨Z1281,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1281,Z1281⟩,⟨Z2180,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2180,Z2180⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [6,18,30] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(R (zp true [21,25] [32] 0 1 (by decide)) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
