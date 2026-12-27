import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s19003 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080973869248479276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 66524816023593) (lf 8707691943194918322190) (lf 66524816023593) (lf 66524816023593)) (lf 1892547) (lf 3441009)) (node (node (lf 119309428007049) (lf 113257751363636) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642808479) (lf 8707628904894762926116) (lf 105015642808479) (lf 105015642808479)) (lf 1957999) (lf 12215148598)) (node (node (lf 97318121808009) (lf 12885884992) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 9003074050948594499626) (lf 44535388921925) (lf 44535388921925)) (lf 16443654372) (lf 9371729699350954491928)) (node (node (lf 106114751783081) (lf 1044957720103157796) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728663) (lf 8560226106682844512324) (lf 1728663) (lf 1728663)) (lf 141304291655872) (lf 102265185058846))) (node (node (node (lf 92919001325703) (lf 95662612316206) (lf 92919001325703) (lf 92919001325703)) (node (lf 11585104751532957909034) (lf 792726996127137812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443547845) (lf 3408255)) (node (node (lf 6510092319) (lf 8855274924974350483510) (lf 6510092319) (lf 6510092319)) (node (lf 17248559281) (lf 9445534696641506197540) (lf 17248559281) (lf 17248559281)) (lf 9372026984762366017710) (lf 13423370312)) (node (node (lf 1053944579064422562) (lf 139646433427532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 9445561724836340236336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621139049) (lf 102264782405656)) (node (node (lf 8929061901273685835922) (lf 1062965522482430002) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 5973286937) (lf 3244337) (lf 131951999451166))) (node (node (node (lf 1171593) (lf 8855446057362144362542) (lf 1171593) (lf 1171593)) (node (lf 35738356244511) (lf 1062947375842476052) (lf 35738356244511) (lf 35738356244511)) (lf 62129453998121) (lf 1144021517937393688)) (node (node (lf 96218610196615) (lf 139650191573046) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893181639) (lf 9445795905419894161444) (lf 13893181639) (lf 13893181639)) (lf 111225898279995991730552880) (lf 16107724912)) (node (node (lf 61027123601455) (lf 1080987063925211232) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353737) (lf 8560118010396182773810) (lf 132506252353737) (lf 132506252353737)) (lf 16846315707) (lf 8265096191712208519192)) (node (node (lf 93694038668630720082395158) (lf 765686706262409224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 104576584825608356753915930) (lf 3408201) (lf 11274715176))) (node (node (node (lf 3691192343) (lf 105561169854516) (lf 3691192343) (lf 3691192343)) (node (lf 69823216607263) (lf 1062977062656868372) (lf 69823216607263) (lf 69823216607263)) (lf 16846266603) (lf 1335340)) (node (node (lf 57727112241161) (lf 8855337980866691924032) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 7010555475006696325162) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445818464107210014896) (lf 756688303771942936)) (node (node (lf 131403384971431) (lf 1071979316391034894) (lf 131403384971431) (lf 131403384971431)) (node (lf 118761551708356) (lf 8560226100085774745656) (lf 118761551708356) (lf 118761551708356)) (lf 70927023808625) (lf 9371702681051725103134)) (node (node (lf 1515577) (lf 8560081958509419560968) (lf 1515577) (lf 1515577)) (lf 8657838161) (lf 3424599) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 1008919572671741996) (lf 1335443) (lf 1335443)) (node (lf 106115288719513) (lf 747687700647411732) (lf 106115288719513) (lf 106115288719513)) (lf 1925283) (lf 3252619)) (node (node (lf 972878684850667656) (lf 116556286296116) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9371810785588751548590) (lf 6789194542823244169252) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 69826438094895) (lf 954870335869190202)) (node (node (lf 128105521225897) (lf 13422395464) (lf 128105521225897) (lf 128105521225897)) (node (lf 61028197556239) (lf 6789203556619568693296) (lf 61028197556239) (lf 61028197556239)) (lf 16443539668) (lf 1080947480969248792)) (node (node (lf 16174686383) (lf 1153044111160246308) (lf 16174686383) (lf 16174686383)) (node (lf 1630359) (lf 9445831951809099235396) (lf 1630359) (lf 1630359)) (lf 3514795) (lf 105563719991326))) (node (node (node (lf 13490266249) (lf 11677368366) (lf 13490266249) (lf 13490266249)) (node (lf 12819325099) (lf 1062942977795899412) (lf 12819325099) (lf 12819325099)) (lf 7047274535) (lf 3539327)) (node (node (lf 1368227) (lf 864791192066850870) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8707691955289546227748) (lf 1630403) (lf 1630403)) (lf 9372022478413690945710) (lf 1597516)) (node (node (lf 59926672416805) (lf 9371900865823608832078) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 9445588746434104508464) (lf 62127843434573) (lf 62127843434573)) (lf 70926621024313) (lf 900803493458673688)) (node (node (lf 29140480991253) (lf 1062972119954849848) (lf 29140480991253) (lf 29140480991253)) (lf 14564368537) (lf 3408183) (lf 11274649640))) (node (node (node (lf 14027202703) (lf 139649654702126) (lf 14027202703) (lf 14027202703)) (node (lf 35738356146207) (lf 936849882931986452) (lf 35738356146207) (lf 35738356146207)) (lf 132506789404841) (lf 954870333990141982)) (node (node (lf 8486285992611741450374) (lf 1080966172667117626) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 6789194543922755797030) (lf 1646665) (lf 1646665)) (lf 132507192107217) (lf 139651063988344)) (node (node (lf 61027123585067) (lf 1144037459111116896) (lf 61027123585067) (lf 61027123585067)) (node (lf 696403) (lf 8707718984583891894322) (lf 696403) (lf 696403)) (lf 115457138711704186634747998) (lf 1008889887468552216)) (node (node (lf 105015777091763) (lf 6493992579054663139336) (lf 105015777091763) (lf 105015777091763)) (lf 6510321749) (lf 3391821) (lf 102265856147496))) (node (node (node (lf 10268893319) (lf 1080973869248479284) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117051) (lf 6494001601647080685604) (lf 140200686117051) (lf 140200686117051)) (lf 16040943819) (lf 11678277678)) (node (node (lf 31338833158153) (lf 12885524544) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 8707664936990316838954) (lf 128107668971721) (lf 128107668971721)) (lf 9445818463007429755056) (lf 7379454317788934766616)) (node (node (lf 8781505959783715651750) (lf 122607894986772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 729159) (lf 9003056044246666379320) (lf 729159) (lf 729159)) (lf 70927023743041) (lf 7084333437505344225310)) (node (node (lf 35737953558553) (lf 9002839845076273135624) (lf 35737953558553) (lf 35737953558553)) (lf 140752589668568) (lf 3391835) (lf 11275272232)))) (node (node (node (node (lf 10134560903) (lf 123153356161068) (lf 10134560903) (lf 10134560903)) (node (lf 105565532897448) (lf 828752495148040212) (lf 105565532897448) (lf 105565532897448)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 4228112399) (lf 15033172020) (lf 4228112399) (lf 4228112399)) (node (lf 11806492703664705568816) (lf 8707655926492527198244) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507192058031) (lf 1008913531800387648)) (node (node (lf 8560118009301034123400) (lf 13422755912) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929432590) (lf 9002812845468741419056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523800631) (lf 6863008534118911098904)) (node (node (lf 16174817457) (lf 1004403883382341674) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 9445831958406169002064) (lf 6510288981) (lf 6510288981)) (lf 3473689) (lf 1008893184392658974))) (node (node (node (lf 43433863667727) (lf 7379562416274619760686) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845856939) (lf 828759092217905172) (lf 16845856939) (lf 16845856939)) (lf 15638257831) (lf 107212584615960)) (node (node (lf 29140078370853) (lf 12214435894) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 9002866882067200196644) (lf 125908377215173) (lf 125908377215173)) (lf 62129722695761) (lf 14228676692)) (node (node (lf 26941189349415) (lf 1144027563506466894) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395977) (lf 9003056039848619868208) (lf 53331750395977) (lf 53331750395977)) (lf 113643491687329514818043960) (lf 109961363914776)) (node (node (lf 64325255864357) (lf 1071979319612260414) (lf 64325255864357) (lf 64325255864357)) (lf 1008925627771322520) (lf 3359035) (lf 837761893560385576))) (node (node (node (lf 114361021612168) (lf 1080963973643681844) (lf 114361021612168) (lf 114361021612168)) (node (lf 34638576148511) (lf 1062953972912341012) (lf 34638576148511) (lf 34638576148511)) (lf 128108474212521) (lf 13087522846)) (node (node (lf 26940786663461) (lf 8855446063959214129210) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874311) (lf 9445525690541763067942) (lf 57729796874311) (lf 57729796874311)) (lf 141303419363505) (lf 6420178589958019465240)) (node (node (lf 105015240155307) (lf 139654083887216) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728659) (lf 9003074055346641010738) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718) (lf 131951596797976)) (node (node (lf 105015642841255) (lf 9445471630853560107016) (lf 105015642841255) (lf 105015642841255)) (lf 778319) (lf 3440975) (lf 105564391079976))) (node (node (node (lf 10671546503) (lf 116553870311476) (lf 10671546503) (lf 10671546503)) (node (lf 106115691307167) (lf 8707610890496253411364) (lf 106115691307167) (lf 106115691307167)) (lf 1941613) (lf 116559171977268)) (node (node (lf 57728186064937) (lf 116561118134336) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 9002839863767970807850) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577880243) (lf 756688308335345688)) (node (node (lf 26941189365801) (lf 134155384815636) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038938879508502) (lf 8560172060188781084734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 70926620958785) (lf 819741997224329246)) (node (node (lf 66524279136281) (lf 9445831918823750402056) (lf 66524279136281) (lf 66524279136281)) (lf 106994141370981130044981282) (lf 3408225) (lf 8053489708)))) (node (node (node (node (lf 7305658333200028598407) (lf 983084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105565532782744) (lf 1098968476816801812) (lf 105565532782744) (lf 105565532782744)) (lf 15638241445) (lf 3187075)) (node (node (lf 122058542669966) (lf 983092) (lf 122058542669966) (lf 122058542669966)) (node (lf 106115691389105) (lf 7010564478907416199204) (lf 106115691389105) (lf 106115691389105)) (lf 140203773485231) (lf 13087801408)) (node (node (lf 102266259726498) (lf 14227767372) (lf 102266259726498) (lf 102266259726498)) (node (lf 8781650092566125297862) (lf 7674674293757002055728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783927) (lf 100065759117336)) (node (node (lf 837769598262853778) (lf 1071979318672736304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288969) (lf 9445831973799331790956) (lf 6510288969) (lf 6510288969)) (lf 3490079) (lf 116558836432926))) (node (node (node (lf 13892837519) (lf 7822347324439237607470) (lf 13892837519) (lf 13892837519)) (node (lf 1573050) (lf 1153018270220419092) (lf 1573050) (lf 1573050)) (lf 15503777959) (lf 1080971123154092056)) (node (node (lf 15302172834) (lf 9371954895824997842998) (lf 15302172834) (lf 15302172834)) (node (lf 1630279) (lf 9445669804630327558180) (lf 1630279) (lf 1630279)) (lf 70926084153393) (lf 15033983072)) (node (node (lf 34637904994343) (lf 9372026969911710318676) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 9003083061446384140336) (lf 132505178595529) (lf 132505178595529)) (lf 8523833403) (lf 1080947480969445400)) (node (node (lf 11363716797751741415444) (lf 1153051261945249900) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 761883) (lf 3506497) (lf 954855485616848936))) (node (node (node (lf 46730922074117) (lf 927843783054671924) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216705567) (lf 1153029265336860692) (lf 69823216705567) (lf 69823216705567)) (lf 1049465172316979368) (lf 864783498371137576)) (node (node (lf 31339370061863) (lf 12483231802) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 8707691956389057855526) (lf 57729259970569) (lf 57729259970569)) (lf 141303419347153) (lf 8264852997332330070040)) (node (node (lf 131403519221927) (lf 1004399483054063624) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762089264516544363790356) (lf 9002866893062316474424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445881521099197104318) (lf 6420223629252828135454)) (node (node (lf 9076653869361651925142) (lf 6494019600652427411464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827023) (lf 3391829) (lf 1080956277062467624))) (node (node (node (lf 1677893641) (lf 622644) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866551) (lf 6567806592340562624548) (lf 140200551866551) (lf 140200551866551)) (lf 131957302051044) (lf 139648916504628)) (node (node (lf 92919941079177) (lf 9371954901322555981888) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 9445588743135569625130) (lf 7181279307) (lf 7181279307)) (lf 66528306159701) (lf 6862972505321892069400)) (node (node (lf 62125695672361) (lf 1004399484933111844) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023641) (lf 9445795919713545322558) (lf 2023641) (lf 2023641)) (lf 141304358772929) (lf 10603626526)) (node (node (lf 31339638497305) (lf 9445471634152094990350) (lf 31339638497305) (lf 31339638497305)) (lf 1876163) (lf 3514795) (lf 12214255660))))) (node (node (node (node (node (lf 1204359) (lf 109959216431148) (lf 1204359) (lf 1204359)) (node (lf 66524816023577) (lf 9003056021156922195982) (lf 66524816023577) (lf 66524816023577)) (lf 1892515) (lf 3457393)) (node (node (lf 101165338640520) (lf 13825065012) (lf 101165338640520) (lf 101165338640520)) (node (lf 140200551833775) (lf 9002776810074652622884) (lf 140200551833775) (lf 140200551833775)) (lf 69826572574799) (lf 13087719478)) (node (node (lf 128104984289445) (lf 1144019866925072448) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 9445795908718429044778) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443654356) (lf 819738698689445912)) (node (node (lf 11879702697) (lf 1062972118612672548) (lf 11879702697) (lf 11879702697)) (node (lf 2023647) (lf 8707908145663846449220) (lf 2023647) (lf 2023647)) (lf 1157564758318907584) (lf 7379562407478526738462))) (node (node (node (lf 110511187370119) (lf 954858784151732270) (lf 110511187370119) (lf 110511187370119)) (node (lf 11585104751532957909018) (lf 801734195516096532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16443547813) (lf 3441023)) (node (node (lf 6510092313) (lf 102266795671606) (lf 6510092313) (lf 6510092313)) (node (lf 141300197695665) (lf 7010591500505180471332) (lf 141300197695665) (lf 141300197695665)) (lf 8855513644349823500462) (lf 113262784528460)) (node (node (lf 26941055131685) (lf 17046683724) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8707718983484380266544) (lf 1712209) (lf 1712209)) (lf 70926621122665) (lf 864774696439644184)) (node (node (lf 31339638579237) (lf 1153044112099770418) (lf 31339638579237) (lf 31339638579237)) (lf 8120901657) (lf 3375413) (lf 10604183582))) (node (node (node (lf 1450127) (lf 123156980039726) (lf 1450127) (lf 1450127)) (node (lf 69823350956091) (lf 1098976173398310932) (lf 69823350956091) (lf 69823350956091)) (lf 66527500509225) (lf 89620801290270)) (node (node (lf 127005875314855) (lf 8855301948771138011194) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 9445831934216913190948) (lf 13490512007) (lf 13490512007)) (lf 111225898279994892218925104) (lf 1144046259834699888)) (node (node (lf 61026184060943) (lf 131956428636256) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 8707691962986127622194) (lf 15101206729) (lf 15101206729)) (lf 16846250171) (lf 954846691940007960)) (node (node (lf 93696104730989123407855654) (lf 1062924286098046984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056403) (lf 3424585) (lf 100066832859176))) (node (node (node (lf 3691241495) (lf 12885426228) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405495) (lf 1099008059235991572) (lf 106115691405495) (lf 106115691405495)) (lf 15906726091) (lf 1597484)) (node (node (lf 31339370061861) (lf 109964048269376) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 9002803834970951778346) (lf 128106595147913) (lf 128106595147913)) (lf 8892402629997261095088) (lf 6715371531134182948888)) (node (node (lf 131404458746023) (lf 116009482878996) (lf 131404458746023) (lf 131404458746023)) (node (lf 134154915848402) (lf 8707800052675719594040) (lf 134154915848402) (lf 134154915848402)) (lf 70927023808609) (lf 1008893184392396830)) (node (node (lf 35737953558581) (lf 9002803816279254106120) (lf 35737953558581) (lf 35737953558581)) (lf 106390194929471084095537232) (lf 3473751) (lf 9371954888128416448552)))) (node (node (node (node (lf 1597587) (lf 13825065004) (lf 1597587) (lf 1597587)) (node (lf 101717107875993) (lf 765702099425329172) (lf 101717107875993) (lf 101717107875993)) (lf 1990851) (lf 3375481)) (node (node (lf 118759605084296) (lf 14227767348) (lf 118759605084296) (lf 118759605084296)) (node (lf 1581121) (lf 7010555471708161441828) (lf 1581121) (lf 1581121)) (lf 140203907735787) (lf 1008913531397734458)) (node (node (lf 128105521160329) (lf 116561655005256) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 7010564485504485965872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023543) (lf 83570937200664)) (node (node (lf 12953460905) (lf 1004399485067329574) (lf 12953460905) (lf 12953460905)) (node (lf 2023575) (lf 8707908152260916215888) (lf 2023575) (lf 2023575)) (lf 3547567) (lf 8265042151815214858270))) (node (node (node (lf 110512261243017) (lf 8264961095818015064110) (lf 110512261243017) (lf 110512261243017)) (node (lf 16845889723) (lf 1098971775351734292) (lf 16845889723) (lf 16845889723)) (lf 16040927463) (lf 878288798956634136)) (node (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9002839860469435924516) (lf 1663171) (lf 1663171)) (lf 1974385) (lf 13825761358)) (node (node (lf 1351139264859291684) (lf 123159127523406) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53331750412361) (lf 9445615768031868780592) (lf 53331750412361) (lf 53331750412361)) (lf 113643749955258445950943320) (lf 7600959361861928157208)) (node (node (lf 64324987412517) (lf 1099000916973879352) (lf 64324987412517) (lf 64324987412517)) (lf 15101272265) (lf 3424567) (lf 6862972514117985091624))) (node (node (node (lf 1450121) (lf 864791188308672564) (lf 1450121) (lf 1450121)) (node (lf 69823350956079) (lf 1062950674377408532) (lf 69823350956079) (lf 69823350956079)) (lf 128108608430249) (lf 1008913529518686238)) (node (node (lf 8486322021408760414342) (lf 12482871354) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 7010555472807673069606) (lf 44535120453701) (lf 44535120453701)) (lf 132507192107185) (lf 17046986878)) (node (node (lf 61026049810447) (lf 139653010145376) (lf 61026049810447) (lf 61026049810447)) (node (lf 1745107) (lf 9002866889763781591090) (lf 1745107) (lf 1745107)) (lf 115457138711704186634616894) (lf 123155503644696)) (node (node (lf 101717107957927) (lf 8560027915313891016712) (lf 101717107957927) (lf 101717107957927)) (lf 6510321741) (lf 3440973) (lf 9371783751342576058408))) (node (node (node (lf 12282175639) (lf 109959216431156) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372719) (lf 6567788577942053109796) (lf 106115691372719) (lf 106115691372719)) (lf 16040943787) (lf 13087653934)) (node (node (lf 57728185999397) (lf 8265069192104676802624) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 9002812842170206535722) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577896691) (lf 756688305382555672)) (node (node (lf 8781442908838841073806) (lf 129756532932628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 974937) (lf 9003074058645175894072) (lf 974937) (lf 974937)) (lf 70927023611969) (lf 7379481342685233922078)) (node (node (lf 66524816023607) (lf 9445561702846107680776) (lf 66524816023607) (lf 66524816023607)) (lf 140752589668560) (lf 3440987) (lf 139649252048936)))) (node (node (node (node (lf 11208302727) (lf 15033172012) (lf 11208302727) (lf 11208302727)) (node (lf 105565532897432) (lf 855774093314916372) (lf 105565532897432) (lf 105565532897432)) (lf 15906709733) (lf 3473785)) (node (node (lf 86441664369572064459407374) (lf 1144037459110920244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 9002803831672416895012) (lf 12953575609) (lf 12953575609)) (lf 140203907735759) (lf 1080971125838446656)) (node (node (lf 8560118009301034107016) (lf 1144024264971583560) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644899552838074382) (lf 9445534703238575964208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114783987) (lf 7084369463003828371480)) (node (node (lf 32439284441139) (lf 1004403883784994864) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 9003074085033454960744) (lf 5973385289) (lf 5973385289)) (lf 3522841) (lf 10603823134))) (node (node (node (lf 10671480967) (lf 105564793733166) (lf 10671480967) (lf 10671480967)) (node (lf 105015911276715) (lf 936845484885409812) (lf 105015911276715) (lf 105015911276715)) (lf 16577847527) (lf 89620398637080)) (node (node (lf 11275640994) (lf 116560447045686) (lf 11275640994) (lf 11275640994)) (node (lf 116561655931074) (lf 9445588739837034741796) (lf 116561655931074) (lf 116561655931074)) (lf 62129722695729) (lf 1080987068958376032)) (node (node (lf 34637904994347) (lf 139651802185806) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418185) (lf 9445777897618454413360) (lf 62127843418185) (lf 62127843418185)) (lf 113643749955258445145505848) (lf 9371846792941266337816)) (node (node (lf 64325255864341) (lf 1099000917779185732) (lf 64325255864341) (lf 64325255864341)) (lf 778333) (lf 3391803) (lf 864783491727261736))) (node (node (node (lf 12013723795) (lf 100063611633716) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 1098982770468175892) (lf 69823216705591) (lf 69823216705591)) (lf 132506789159081) (lf 878297596123529256)) (node (node (lf 31338833174565) (lf 123157785346106) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 9002812839971183280166) (lf 57729259986953) (lf 57729259986953)) (lf 132507191877809) (lf 711652307498156056)) (node (node (lf 97318524510351) (lf 17046683768) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 9445795913116475555890) (lf 1744981) (lf 1744981)) (lf 141304358985919) (lf 10201530392)) (node (node (lf 135801968418983) (lf 6494001586253917896712) (lf 135801968418983) (lf 135801968418983)) (lf 1040479) (lf 3457359) (lf 900812289551695912))) (node (node (node (lf 12282224791) (lf 123151745384500) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117039) (lf 9002758795676143108132) (lf 140200686117039) (lf 140200686117039)) (lf 62129722466349) (lf 131954482479156)) (node (node (lf 57727649128457) (lf 8855446067257749012544) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 9445561721537805353002) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846315699) (lf 92369177608216)) (node (node (lf 35737416622125) (lf 140752454680596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777875) (lf 8707746012778725933118) (lf 1777875) (lf 1777875)) (lf 70926084087873) (lf 837756396002246686)) (node (node (lf 35737953542185) (lf 1062927584632930318) (lf 35737953542185) (lf 35737953542185)) (lf 1892581) (lf 3440993) (lf 426028)))) (node (node (node (node (lf 1122313) (lf 17046683692) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 1153011673150554132) (lf 1531963) (lf 1531963)) (lf 16443613413) (lf 3416479)) (node (node (lf 999903581552427150) (lf 139646433427508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744825) (lf 7674647265562168016932) (lf 141300197744825) (lf 141300197744825)) (lf 140203773452463) (lf 1144021520621748288)) (node (node (lf 1053944579064422562) (lf 15033172044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8191291231262545068174) (lf 8560118009296671146032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 9371765728147973521432)) (node (node (lf 1089973376620322978) (lf 1153044111965552688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120967257) (lf 9445831974898843418734) (lf 8120967257) (lf 8120967257)) (lf 3162407) (lf 1008893186003435550))) (node (node (node (lf 13892968591) (lf 8855392014166615818286) (lf 13892968591) (lf 13892968591)) (node (lf 1564735) (lf 828760191729549332) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 107212585238552)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302198343) (lf 8707908128071660404772) (lf 5302198343) (lf 5302198343)) (lf 62129454063665) (lf 16107044899)) (node (node (lf 26941189316623) (lf 14228062292) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448521) (lf 9445831940813982957616) (lf 14027448521) (lf 14027448521)) (lf 17114816755) (lf 83570937397272)) (node (node (lf 1499191) (lf 1153055659186454644) (lf 1499191) (lf 1499191)) (lf 1007699) (lf 3522881) (lf 1008898681950601256))) (node (node (node (lf 46732801155093) (lf 12482723892) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307647519) (lf 1062963868517138452) (lf 34638307647519) (lf 34638307647519)) (lf 1080992019110232232) (lf 900827139132686376)) (node (node (lf 26940786663433) (lf 139650460008506) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 9445561719338782097446) (lf 57729796874249) (lf 57729796874249)) (lf 132507057660081) (lf 8855148807692109463576)) (node (node (lf 131404458762415) (lf 1004403881100640264) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400632852) (lf 8560172056890246201400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881518900173848766) (lf 6862945487022662680606)) (node (node (lf 9076626847213796245654) (lf 6789167505832317108232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2089183) (lf 3473749) (lf 11274911784))) (node (node (node (lf 3825410069) (lf 139646433067060) (lf 3825410069) (lf 3825410069)) (node (lf 105015911243935) (lf 6789167521225479897124) (lf 105015911243935) (lf 105015911243935)) (lf 16108069098) (lf 139651063988276)) (node (node (lf 101716168335497) (lf 1080969471739166784) (lf 101716168335497) (lf 101716168335497)) (node (lf 5167996939) (lf 9445615764733333897258) (lf 5167996939) (lf 5167996939)) (lf 66528306045013) (lf 7822203197156533583896)) (node (node (lf 62126769446957) (lf 950357388916310052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777815) (lf 9003083069142965534782) (lf 1777815) (lf 1777815)) (lf 141303419248833) (lf 8264961087021922041886)) (node (node (lf 66524279119913) (lf 9445498655749859262478) (lf 66524279119913) (lf 66524279119913)) (lf 1876131) (lf 3539297) (lf 1008908577555300396))))) (node (node (node (node (node (lf 1335431) (lf 13422362668) (lf 1335431) (lf 1335431)) (node (lf 66524279021593) (lf 9003074035555431710734) (lf 66524279021593) (lf 66524279021593)) (lf 1990891) (lf 3482023)) (node (node (lf 118757524684936) (lf 1144027563506122804) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200551833759) (lf 9445498667844487168036) (lf 140200551833759) (lf 140200551833759)) (lf 69826572574767) (lf 878307492936286266)) (node (node (lf 101716168319113) (lf 139650862661696) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458500) (lf 9003083058147849257002) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 134706416615636) (lf 837753097467363352)) (node (node (lf 12953460911) (lf 1098994318561935396) (lf 12953460911) (lf 12953460911)) (node (lf 1826967) (lf 8781695121958818873412) (lf 1826967) (lf 1826967)) (lf 141303352131776) (lf 864777994974527518))) (node (node (node (lf 11342651529) (lf 1008901980485484590) (lf 11342651529) (lf 11342651529)) (node (lf 11585104751532957843482) (lf 828755793682972692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15369543845) (lf 3473791)) (node (node (lf 319523) (lf 7379562420672666271798) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 7674674287159932289060) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9372026984762365821102) (lf 116561319460940)) (node (node (lf 59926672416811) (lf 8855392031758801862734) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 8781505959779352690736) (lf 44535523156041) (lf 44535523156041)) (lf 70926621122617) (lf 864774699392434200)) (node (node (lf 31339638579221) (lf 1044957721445335096) (lf 31339638579221) (lf 31339638579221)) (lf 15101272277) (lf 3522869) (lf 139648580960286))) (node (node (node (lf 1712271) (lf 9371954891426951331886) (lf 1712271) (lf 1712271)) (node (lf 35738356211743) (lf 1153019369732063252) (lf 35738356211743) (lf 35738356211743)) (lf 108807751488355205487591464) (lf 107212987334686)) (node (node (lf 6715398561535624495238) (lf 900822185156345914) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893165191) (lf 6494019617145101828134) (lf 13893165191) (lf 13893165191)) (lf 132507192107241) (lf 1335416)) (node (node (lf 61026049810471) (lf 9372026976508780085344) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 9002839868166017318962) (lf 16174948553) (lf 16174948553)) (lf 1144052310303654074) (lf 116558433779736)) (node (node (lf 93696104730989123407855638) (lf 6125057697579801018376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056395) (lf 3457353) (lf 9371765736944066543656))) (node (node (node (lf 10268893331) (lf 109956263641140) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405487) (lf 1153051255569743892) (lf 106115691405487) (lf 106115691405487)) (lf 15906726059) (lf 107214061076526)) (node (node (lf 26940786647049) (lf 9371846814931498893376) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 9445525692740786323498) (lf 114912455598217) (lf 114912455598217)) (lf 9445818464107209818288) (lf 6862945483724127797272)) (node (node (lf 131403384938639) (lf 122606552645652) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497220) (lf 9002947957855609290808) (lf 134154714497220) (lf 134154714497220)) (lf 70927023808577) (lf 10603560990)) (node (node (lf 31339772813337) (lf 9445525674049088651272) (lf 31339772813337) (lf 31339772813337)) (lf 1153045214564909264) (lf 3490135) (lf 131952670539816)))) (node (node (node (node (lf 106663500726406) (lf 14227767340) (lf 106663500726406) (lf 106663500726406)) (node (lf 106115288604825) (lf 792723697592205332) (lf 106115288604825) (lf 106115288604825)) (lf 1990819) (lf 3408249)) (node (node (lf 3959676955) (lf 1144030862041055284) (lf 3959676955) (lf 3959676955)) (node (lf 4362592305) (lf 7674638258362913259556) (lf 4362592305) (lf 4362592305)) (lf 132507192090799) (lf 12483584058)) (node (node (lf 6789194545579406164104) (lf 123158724870216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100948774286038799349235726) (lf 8560090987698906873904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523817079) (lf 10200973336)) (node (node (lf 132504104607913) (lf 1004403883113906214) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002143725928598) (lf 9003074071839315427408) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375385) (lf 109961766567966))) (node (node (node (lf 900812294652502150) (lf 100067235512366) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550824107) (lf 1153014971685486612) (lf 12550824107) (lf 12550824107)) (lf 16577798375) (lf 756694357796782104)) (node (node (lf 1466531) (lf 8855337975369133785142) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9445561718239270469668) (lf 1613893) (lf 1613893)) (lf 62129856913457) (lf 13826023502)) (node (node (lf 1351139265060642852) (lf 131955220676686) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 62127843434569) (lf 9002947953457562779696) (lf 62127843434569) (lf 62127843434569)) (lf 113643749955258445950943288) (lf 7822320290746845429784)) (node (node (lf 64324987412501) (lf 1062965523287736382) (lf 64324987412501) (lf 64324987412501)) (lf 15101272217) (lf 3506487) (lf 95668786282536))) (node (node (node (lf 1712265) (lf 900819985864507444) (lf 1712265) (lf 1712265)) (node (lf 69823350956063) (lf 1098979471933243412) (lf 69823350956063) (lf 69823350956063)) (lf 132506789388489) (lf 107212987891742)) (node (node (lf 8486322024707295297670) (lf 113262180548666) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 8560081975002093977638) (lf 57729259987013) (lf 57729259987013)) (lf 141303419363561) (lf 17047249022)) (node (node (lf 61027123585063) (lf 16107110512) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728707) (lf 9445588747533616136242) (lf 1728707) (lf 1728707)) (lf 115457138711704186097745982) (lf 9371954879332323426328)) (node (node (lf 101717107957911) (lf 8707601867903835865096) (lf 101717107957911) (lf 101717107957911)) (lf 6241820749) (lf 3457357) (lf 8855301938875533361192))) (node (node (node (lf 10671546515) (lf 13422362676) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 6789149506826970382372) (lf 106115691372703) (lf 106115691372703)) (lf 16846250155) (lf 1144021519413788718)) (node (node (lf 57727112224777) (lf 113262583201856) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 9445534699940041080874) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846332147) (lf 7822176175558769311768)) (node (node (lf 8781505959783715651726) (lf 129757338238996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 974919) (lf 9445795916415010439224) (lf 974919) (lf 974919)) (lf 70926621089889) (lf 8264925058224903012382)) (node (node (lf 31339772715033) (lf 7231979435594699227144) (lf 31339772715033) (lf 31339772715033)) (lf 1153045214564909264) (lf 3318163) (lf 1008901980485435436)))) (node (node (node (node (lf 11208351879) (lf 131949449314348) (lf 11208351879) (lf 11208351879)) (node (lf 101717040758936) (lf 936838887815544852) (lf 101717040758936) (lf 101717040758936)) (lf 16443580645) (lf 3506553)) (node (node (lf 122056462221454) (lf 131949449314356) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575601) (lf 9445525689442251440164) (lf 12953575601) (lf 12953575601)) (lf 140203907735727) (lf 107215269593152)) (node (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 7010591507102250238000) (lf 131405666967755) (lf 131405666967755)) (lf 16577880247) (lf 8855256894083166552088)) (node (node (lf 102816619585683) (lf 1004407182319927344) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901717) (lf 9445795942803289505896) (lf 8120901717) (lf 8120901717)) (lf 3440927) (lf 8265069173412979130398))) (node (node (node (lf 11745222791) (lf 9371846805035894243374) (lf 11745222791) (lf 11745222791)) (node (lf 1126004372998078634) (lf 1062946276330831892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16040911015) (lf 878301993096364056)) (node (node (lf 125355601207458) (lf 8855446061760190873654) (lf 125355601207458) (lf 125355601207458)) (node (lf 125357748953282) (lf 8707800041680603316260) (lf 125357748953282) (lf 125357748953282)) (lf 70926084186161) (lf 123158389522528)) (node (node (lf 26941189349391) (lf 123159530176596) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192781) (lf 9003074054247129382960) (lf 62128917192781) (lf 62128917192781)) (lf 113643749955257345633878072) (lf 927825091357147160)) (node (node (lf 64324987297813) (lf 1099008065611399276) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 3375425) (lf 900812289283096616))) (node (node (node (lf 115460667523219) (lf 12214255668) (lf 115460667523219) (lf 115460667523219)) (node (lf 34638576082975) (lf 1153025966801928212) (lf 34638576082975) (lf 34638576082975)) (lf 1080992019110461640) (lf 92369915904040)) (node (node (lf 22542605918217) (lf 9371954898024021098554) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 7674674288259443916838) (lf 57729796874309) (lf 57729796874309)) (lf 141303419347177) (lf 7084261376612771282968)) (node (node (lf 131403519221931) (lf 122604673466376) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135043605) (lf 9445831941913494585394) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334) (lf 1143997876692516888)) (node (node (lf 7010591510958326464662) (lf 8560036922513145774088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778271) (lf 3490127) (lf 8265042157312772997160))) (node (node (node (lf 12282159239) (lf 131948912148532) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 9445480653445977653284) (lf 140200686117023) (lf 140200686117023)) (lf 131957302051044) (lf 1335348)) (node (node (lf 97318121824421) (lf 1008911877701107776) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 8707718980185845383210) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224480056519836713138) (lf 83570937135128)) (node (node (lf 62125695688749) (lf 1004393987374891044) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827033) (lf 9003056047545201262654) (lf 1827033) (lf 1827033)) (lf 141304358904033) (lf 86866519293982)) (node (node (lf 35737953542169) (lf 8707601871202370748430) (lf 35737953542169) (lf 35737953542169)) (lf 1925349) (lf 3473761) (lf 1008906378532012076)))) (node (node (node (node (lf 40134926082057) (lf 819750793317351470) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576115755) (lf 801731996492808212) (lf 34638576115755) (lf 34638576115755)) (lf 15906676933) (lf 3359103)) (node (node (lf 4362330137) (lf 17046683700) (lf 4362330137) (lf 4362330137)) (node (lf 12953526449) (lf 8707664933691781955620) (lf 12953526449) (lf 12953526449)) (lf 140203773255855) (lf 109964249628744)) (node (node (lf 128654538793122) (lf 16107044940) (lf 128654538793122) (lf 128654538793122)) (node (lf 8781650092566125297806) (lf 8707691961886615994416) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144050111280365750) (lf 7379535382582227583000)) (node (node (lf 1089971177395601554) (lf 950363986925699122) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510288921) (lf 3391789) (lf 123155906297886))) (node (node (node (lf 113811198697607) (lf 116559910174766) (lf 113811198697607) (lf 113811198697607)) (node (lf 35738356244535) (lf 855781789896425492) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642313) (lf 10939990040)) (node (node (lf 88859811084653856798556166) (lf 9372026953419035902006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912811079) (lf 9003056033251550101540) (lf 6912811079) (lf 6912811079)) (lf 111225898279995991999184976) (lf 16107462768)) (node (node (lf 61026184060967) (lf 1144030862041350228) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206735) (lf 7010591508201761865778) (lf 15101206735) (lf 15101206735)) (lf 17114816747) (lf 10201169944)) (node (node (lf 34638441930803) (lf 1153055659991761012) (lf 34638441930803) (lf 34638441930803)) (lf 1007691) (lf 3547567) (lf 1080956277062271016))) (node (node (node (lf 1237015) (lf 900825483422728244) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 1098992666072973332) (lf 69823216672815) (lf 69823216672815)) (lf 1080992018976014504) (lf 13087604776)) (node (node (lf 57727649128487) (lf 7600959383852160712768) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 6567833617236861780010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 141303419314385) (lf 711652312061558808)) (node (node (lf 131403519221903) (lf 1004399483456716814) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974708232082422267924) (lf 8707746009480191049784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9408965512754617893054) (lf 8855193846986918133790)) (node (node (lf 9076653869361651826838) (lf 9002776794681489833992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826975) (lf 3539285) (lf 116559507521576))) (node (node (node (lf 3825410057) (lf 954876376337989684) (lf 3825410057) (lf 3825410057)) (node (lf 140200551866543) (lf 7010528450110397169700) (lf 140200551866543) (lf 140200551866543)) (lf 15906717924) (lf 900827140072210486)) (node (node (lf 128104447402121) (lf 131954281152576) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 9002947950159027896362) (lf 15772278987) (lf 15772278987)) (lf 66528305913909) (lf 8855220865286147522584)) (node (node (lf 62126769446953) (lf 1004400584444756004) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 9445804926912800079934) (lf 1728711) (lf 1728711)) (lf 141304291786976) (lf 100066161770526)) (node (node (lf 66524279119897) (lf 7010555459613533536270) (lf 66524279119897) (lf 66524279119897)) (lf 1925351) (lf 3309923) (lf 12482723884))))) (node (node (node (node (node (lf 1597575) (lf 622636) (lf 1597575) (lf 1597575)) (node (lf 106115288719529) (lf 9445795893325266255886) (lf 106115288719529) (lf 106115288719529)) (lf 1925315) (lf 3506545)) (node (node (lf 118759605084310) (lf 1008922871206674484) (lf 118759605084310) (lf 118759605084310)) (node (lf 140200551768223) (lf 6567833613938326896676) (lf 140200551768223) (lf 140200551768223)) (lf 62129856700463) (lf 900827140340645946)) (node (node (lf 128105521160357) (lf 1080973869248512072) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504266) (lf 9445831937515448074282) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 134706416615636) (lf 864774695634239512)) (node (node (lf 132504104607919) (lf 1099000915631702052) (lf 132504104607919) (lf 132504104607919)) (node (lf 2023623) (lf 9445795923012080205892) (lf 2023623) (lf 2023623)) (lf 3293443) (lf 864777997927317534))) (node (node (node (lf 13490135177) (lf 95665565106222) (lf 13490135177) (lf 13490135177)) (node (lf 12819325107) (lf 855777391849848852) (lf 12819325107) (lf 12819325107)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 1351843) (lf 8855301946572114755638) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8560118002699601379364) (lf 1614019) (lf 1614019)) (lf 9372026984762097385646) (lf 123158389325900)) (node (node (lf 59926403964965) (lf 116562057658446) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 9002866888664269963312) (lf 53331750412365) (lf 53331750412365)) (lf 66528306077753) (lf 105563317338136)) (node (node (lf 64325255864371) (lf 1062965522885083192) (lf 64325255864371) (lf 64325255864371)) (lf 14564368585) (lf 3359031) (lf 92367030157352))) (node (node (node (lf 14026924169) (lf 11677925422) (lf 14026924169) (lf 14026924169)) (node (lf 69823350956087) (lf 855785088431357972) (lf 69823350956087) (lf 69823350956087)) (lf 108807751488355205353373736) (lf 878307491057238046)) (node (node (lf 8486322024707362447522) (lf 109963645616186) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486430125394151096454) (lf 9002776811174164250662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419363565) (lf 1597560)) (node (node (lf 34637770743823) (lf 15033368672) (lf 34637770743823) (lf 34637770743823)) (node (lf 16175079633) (lf 9445561725935851864114) (lf 16175079633) (lf 16175079633)) (lf 2089087) (lf 8855446045267516456984)) (node (node (lf 93696104730989123407757334) (lf 6272631650169745866760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 137453853360330) (lf 3375437) (lf 8264979106917989695528))) (node (node (node (lf 10671562903) (lf 1008916274136809524) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 1153055653616320532) (lf 106115691405471) (lf 106115691405471)) (lf 16846282987) (lf 1080971124630487086)) (node (node (lf 57727649128485) (lf 1008911876090331200) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 6789203553321033809962) (lf 128106595131529) (lf 128106595131529)) (lf 9445818464106941382832) (lf 7084306412609045069848)) (node (node (lf 7010555477762724118670) (lf 122607358050324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 778329) (lf 8707908139066776682552) (lf 778329) (lf 778329)) (lf 70927023743073) (lf 783713200071098398)) (node (node (lf 66524279136309) (lf 8707691939896383438856) (lf 66524279136309) (lf 66524279136309)) (lf 123709958062288) (lf 3359067) (lf 9372026945722454507560)))) (node (node (node (node (lf 2617368583) (lf 1080987063388209196) (lf 2617368583) (lf 2617368583)) (node (lf 864792845495894168) (lf 801730896981164052) (lf 864792845495894168) (lf 864792845495894168)) (lf 1597603) (lf 3424633)) (node (node (lf 1302559) (lf 123153356161076) (lf 1302559) (lf 1302559)) (node (lf 8657575999) (lf 8560081973902582349860) (lf 8657575999) (lf 8657575999)) (lf 140203907735783) (lf 13087752250)) (node (node (lf 8560118009301034123428) (lf 131954818023496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465358) (lf 8707664940288851722288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147447) (lf 1143997876691959832)) (node (node (lf 16174686377) (lf 1004407181648838694) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 9445795929609149972560) (lf 1777753) (lf 1777753)) (lf 3424537) (lf 9371846796239801221150))) (node (node (node (lf 1171471) (lf 8264979110216524578862) (lf 1171471) (lf 1171471)) (node (lf 16845856947) (lf 801737494051029012) (lf 16845856947) (lf 16845856947)) (lf 15638257863) (lf 878294296514854936)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 8707718976887310499876) (lf 46734412161093) (lf 46734412161093)) (lf 70926084186217) (lf 14228414548)) (node (node (lf 1433647) (lf 13825409102) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8707908134668730171440) (lf 62128917192783) (lf 62128917192783)) (lf 113643749955258445950812216) (lf 900803496411463704)) (node (node (lf 31339638464533) (lf 1062972120357503038) (lf 31339638464533) (lf 31339638464533)) (lf 14564270233) (lf 3522871) (lf 9371729708147047514152))) (node (node (node (lf 1712305) (lf 954863182198259764) (lf 1712305) (lf 1712305)) (node (lf 34638576148527) (lf 1153022668266995732) (lf 34638576148527) (lf 34638576148527)) (lf 132506789388457) (lf 10940039198)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 9002803832771928522790) (lf 40136939708425) (lf 40136939708425)) (lf 132507192074417) (lf 6198817661073102192664)) (node (node (lf 61027123585039) (lf 1144046255204139120) (lf 61027123585039) (lf 61027123585039)) (node (lf 1990867) (lf 9002947954557074407474) (lf 1990867) (lf 1990867)) (lf 115457138711701987074490430) (lf 1080947481506611224)) (node (node (lf 135802505339063) (lf 9002749773083725561864) (lf 135802505339063) (lf 135802505339063)) (lf 794719) (lf 3359055) (lf 864783495485456424))) (node (node (node (lf 12282159251) (lf 113254932774964) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 8560036937906308562980) (lf 140200686117047) (lf 140200686117047)) (lf 15772246187) (lf 107214597963828)) (node (node (lf 31339370061833) (lf 8855392024062220468288) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 8707691958588081111082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662515) (lf 8855193843688383250456)) (node (node (lf 8781505959783715618958) (lf 134148203995156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 974871) (lf 9445831945212029468728) (lf 974871) (lf 974871)) (lf 70926621089857) (lf 95668115193886)) (node (node (lf 66524279136297) (lf 9445795890026731372552) (lf 66524279136297) (lf 66524279136297)) (lf 843877) (lf 3375457) (lf 11677319212)))) (node (node (node (node (lf 13356032135) (lf 16107044908) (lf 13356032135) (lf 13356032135)) (node (lf 864792845495894168) (lf 1062939679260966932) (lf 864792845495894168) (lf 864792845495894168)) (lf 15638241477) (lf 3539321)) (node (node (lf 122058542669974) (lf 16107044916) (lf 122058542669974) (lf 122058542669974)) (node (lf 17248559295) (lf 6789203550022498926628) (lf 17248559295) (lf 17248559295)) (lf 132507191861423) (lf 12886237248)) (node (node (lf 32438747504683) (lf 13825065036) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 7231952435987167510576) (lf 131405532717199) (lf 131405532717199)) (lf 17114783975) (lf 819738703118647320)) (node (node (lf 133602945163411) (lf 1044957720908464176) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385241) (lf 9445804952201567518828) (lf 5973385241) (lf 5973385241)) (lf 3473695) (lf 113260301500446))) (node (node (node (lf 11745353871) (lf 11677564974) (lf 11745353871) (lf 11745353871)) (node (lf 1581243) (lf 1098975073886666772) (lf 1581243) (lf 1581243)) (lf 16577781927) (lf 107212584878104)) (node (node (lf 125355601207458) (lf 123157516910646) (lf 125355601207458) (lf 125355601207458)) (node (lf 125358554259650) (lf 9002947946860493013028) (lf 125358554259650) (lf 125358554259650)) (lf 62129722499121) (lf 15033720928)) (node (node (lf 61026184060971) (lf 131955623329876) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192777) (lf 9445795912016963928112) (lf 62128917192777) (lf 62128917192777)) (lf 2056315) (lf 1008889885857775640)) (node (node (lf 11363716797751741530132) (lf 1153051261139943532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1007709) (lf 3440961) (lf 92364077432872))) (node (node (node (lf 46730922074131) (lf 1144014369366392884) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216705583) (lf 1062957271447273492) (lf 69823216705583) (lf 69823216705583)) (lf 1080992019110461608) (lf 878301994170105896)) (node (node (lf 57727112241189) (lf 131953878499386) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8560118003799113007142) (lf 44535120437257) (lf 44535120437257)) (lf 132507057856689) (lf 7379409281792660979736)) (node (node (lf 97318524477583) (lf 1004392885984198664) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632900) (lf 8707718987882426777656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445881521099733975230) (lf 139648178307096)) (node (node (lf 9076653869361651925158) (lf 9445480638052814864392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843423) (lf 3375445) (lf 109962437656616))) (node (node (node (lf 1253401) (lf 8053686324) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 6494019616045590200356) (lf 105015911309471) (lf 105015911309471)) (lf 131957302051044) (lf 1597492)) (node (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 9002866885365735079978) (lf 5302231115) (lf 5302231115)) (lf 2007157) (lf 10200907800)) (node (node (lf 62126769446959) (lf 1004396186398179364) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777863) (lf 9003074061943710777406) (lf 1777863) (lf 1777863)) (lf 141304358904001) (lf 1080950779504132126)) (node (node (lf 66524816023605) (lf 9002749776382260445198) (lf 66524816023605) (lf 66524816023605)) (lf 1990885) (lf 3490145) (lf 100063611633708)))) (node (node (node (node (lf 10268778631) (lf 900815587817979950) (lf 10268778631) (lf 10268778631)) (node (lf 11584834533905444192282) (lf 1098969576328445972) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906676901) (lf 3383707)) (node (node (lf 6509813785) (lf 8264979114614571089974) (lf 6509813785) (lf 6509813785)) (node (lf 17248559289) (lf 9002812838871671652388) (lf 17248559289) (lf 17248559289)) (lf 9372026984762366017742) (lf 927851487487967304)) (node (node (lf 128655344099490) (lf 983116) (lf 128655344099490) (lf 128655344099490)) (node (lf 8781650092566125265038) (lf 9002839867066505691184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926621139061) (lf 837753101628162072)) (node (node (lf 1089973376418857106) (lf 1004407182454145074) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8120901705) (lf 3178801) (lf 9371954882630858309662))) (node (node (node (lf 927837191354310790) (lf 9371900848231422787630) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35738356244527) (lf 936846584397053972) (lf 35738356244527) (lf 35738356244527)) (lf 66528037642281) (lf 13087473688)) (node (node (lf 100617059377319) (lf 12214796342) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528711) (lf 9003074047650059616292) (lf 4899528711) (lf 4899528711)) (lf 111225898279995991998988336) (lf 16107044931)) (node (node (lf 34637904994319) (lf 139652204838996) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948559) (lf 7674674294856513683506) (lf 16174948559) (lf 16174948559)) (lf 17114816699) (lf 113259898847256)) (node (node (lf 34638307680295) (lf 738665108095533064) (lf 34638307680295) (lf 34638307680295)) (lf 1007643) (lf 3375433) (lf 92367030222888))) (node (node (node (lf 2080579607) (lf 1080969471201902644) (lf 2080579607) (lf 2080579607)) (node (lf 69823216672799) (lf 1153035862406725652) (lf 69823216672799) (lf 69823216672799)) (lf 16040960235) (lf 1144021519011135528)) (node (node (lf 57728185999399) (lf 8265042170506912530496) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 6789194546121779052586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 141303419314353) (lf 86871619387416)) (node (node (lf 96218744414351) (lf 1004407180038225934) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070630109380) (lf 9445615772429915291704) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105473) (lf 92369580261406)) (node (node (lf 9076653868811560468630) (lf 6789194527430081380360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3359063) (lf 8855446054063609479208))) (node (node (node (lf 84628054252196339615170568) (lf 1008919572671742004) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200551866527) (lf 7674611236765148987428) (lf 140200551866527) (lf 140200551866527)) (lf 16108069092) (lf 954870335600754742)) (node (node (lf 101716705222821) (lf 9372026958916594040896) (lf 101716705222821) (lf 101716705222821)) (node (lf 128656686538946) (lf 8707908131370195288106) (lf 128656686538946) (lf 128656686538946)) (lf 134706416615636) (lf 95667712540696)) (node (node (lf 11216124835161333678120) (lf 1004403882979688484) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 2023635) (lf 9445831948510564352062) (lf 2023635) (lf 2023635)) (lf 141304291786944) (lf 8264979101420431556638)) (node (node (lf 35737953443865) (lf 9002803819577788989454) (lf 35737953443865) (lf 35737953443865)) (lf 1990887) (lf 3228009) (lf 12885426220))))))
set_option maxRecDepth 524288 in
private def p19003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18160558ba48bfb0ebc61e45f9872e214a2f5c33917e90c7e1ec831e824302ac09045bd81562e2a25bc0db096d02f60548ba2814b029405e435d86920d72186c3d106190d6e1a4835a86af0d241ab43e3879e0f8a2a5c3d30a95024e1ea80928a9b0f4c2a6454987a615222a8c3d30aa10c4e1e8831286230f44188430b87a20c2a187c3d1061d16962de85a48bcb17e42f245cd8c0a17322f0c6110bc117a6308860e8bc7186c2f145c98c3617222cec61b0b39179e30f85e68b63187c2d843f18bfa0fc21e0c5eb0781179e2f383c08bc717a41e043718bc60dc22f0c5e106e117962f2837097f70f3c5fd423384660462629c4ef00a607340ce4c3380ce307a2a7c3d30a9d1e6e287879a97af0ebc619443786962f5a0e9c43703a5272e05489ca82c302ac0b0403387ba00ca5d7c0ad175d2e9e1ed8ba6894f02ac253405586a20152065c0a90195033605480cc823302ac08c43eb87ae0faa1f3c3d707cd032605480c8818f02a406340c5815203121b2c34b06c90d861a5836085ff0aac17f42b3854e0aca15ac2a705690c6e1ec831a87db0f5c1f642c785520b1a08dc0ab02350476055811c863b0f6418e431987b20c62190c3d9064115761ed855c8aab0f6c2aa455987b615620cfc0ad033d068605681a0833b02b40ce419b815a066a04ac3dd0129155e1ed85568ab70f6c2ad44f58a2613d25dac0ab17692eb60558bac98a30034032808487d30f5c1d583e886830f5c1d5834107cd313e039828101370f7404d4c4d87ba00cc020800d00da0252625c03704f602661ee809898933024297409787b6025a623c06d0019025e0398285012d31161c5808698870f64160838c98830ab41764c3f8b820b7261ec345004e02141c482f2987707bc287852e98730cdc2604c378b760a4261acbdb0521170e30885c29867019c0138084986314cc305861d8c3e0f4c30e854a985f14e41e982530a22152a601c3d7180530b60f78c2b8a1e14ca1acc34906b130a61eb83e8900310fc22188008bdb0aec16f45878986183c3088600800300042f68586984f009c1a2805088730f6c21c4c25810a01ac1084bf585822fd2611c389010916462a085909843308430945cf8c3e173a610c4c10c0718143014bd984fe0f6c5ec4c1f87ba025a0e3c0bb038d307660a852e83af12542c241d583aa0e2c0eb4c1b80d60ea40434be387ba2f8a21cc2790871306601385d4982f0f5c2bd8c02982b11143064c13803e0032608c4fd0a5d2ec61a58bb0981f088c2d485b38c3616ca606c349055e0d5a2d3c61f0b4d302e1ee8067075a025c14b83e8893312646034bbd977a169a604cbe50c15177e30f85df06e1301e289851708210f961eb834107560f922ddc5bd0b75301631285d38c0a174a454c50f03ce22a2601c34707d530061ee827f012d2ffe1cf8bfd887a14ca5fdc399066e0f8a18fc33f063d2fde1ee8bf697f30e0c1c58bf784ce025a0e2c1c50b5718442d5458f8c22163a5edcbdb0c392fd6249831897e70f6c13a809697e314f429d841089eb0d3c29d84f48bef0f6c29f827f0ab90d8e1a5836286bf0d2c1af44c58bf217da23ac45f098a11d25f7c3db050e12542ad449b8932126c2084bed8916123c2084beb83ca07125f0c3dd04da2f82019c071006516be2de85ae97d30194034800c97cf17bc5f2c61f0c39091e1e98511048e152a2ecc2e10b83176430d85c097c709dc5f0c073012d2f7e03380868b3317e42cc4bdd8bee17e430a4bdb8c3e16d25ecc067012d11fe1eb847e97af0e9c1b0416182c22e2a21cc53f0a32155a00bc0a90872005a5eac41308f911ae235811f8156047a5e9c3ff0a012f4620d8477179f10142804bcd895611ea5e1c41b08f9135e26b847a83a702b427881d31786032a5e5c28b04710666056819888eb104c23a4bc987ee101423e4bc7883614025e2c4150a012f0e00181a0978302b40cd8405023d182620a8bb8802f005c06545ff846e18622d0c5a10c1217fa20fc41f01712efe20c80b8977b187c3054bbb88ca11da2cdc46d078d164e2cd817e8b17162c2c942b7854e0ada4e5c0150191048606383fd024102d605380b48c33029c4e5459f88c2118c1e3459b8b3618642cf4bb989de140207ac0f501652ede21180b9814e02e2212c2a7084a0ad25dac465023d2ece053841901692ec61d38362975f13bc0cf40b3814e02ca05bc0a7084a02da5d6c46f023d2e2e235811c9397066c1fb80b888ff0e941f3447b88f60fd423f4803866610f45c545c58a4617123d3c7a70882200a2e2c4af1299150e30985418c0a171222ec3d707560d0c1f340338066025222dc45d07e6116a25bc0dd01a2272a258c4b1097612dc5b344b1963612c458e42f58a86150420842ef85ea0ddc1774bab814e109405c4ba988d2119c1e345d5875e0222223c5f1088b186c2ec43ef888e0fbc222430585ee0c122c4c5890ba92e9e29f8558894f11ac09044a5894e0ff42524ba5823a11b4045c46f078d020e045837b01052e8e0b280cc9743105422a4b9f83c608f4454c1930389214e030805b00fd1e6e1d181f10a5d1e1e0428087004a08421d9c3b30f0e23d404f872487672e7c3cd809d0e910d9e1a4836707660d6a38bc71703d222a40f288608e2f1c9438b81e30e1507a60fa81e910a52e7e05180a10db92e7620483f50171) (ReplayFast.packedGroup 6 0x9c451b80cd0236287c51581311085318e60f8b4b00da0662607c25100c6231c04685ad0b32024a494c10b12512d26133809892df01b45fb4929841a1d2a2d7c5af118d233638c81930e411d3629f8bf90aad0c3e17b830e8e8f1d342b087469147120c2a7483f80e2311a30dc33305ee0aec30d472d806e02622f2c8cd0e41168e0c98251181e231a2c7c33d07d50d9e1ca839f0e5907162bc81c485a724a4243883e853709c401b809a838b30a41bd8bf2836f1794299410b841a081c11b8cc119c207144518367036e21e42c7855f053615e42bd810b08ba21b2085c20d040e078416482af05661de438682d3112e094403c843d0215163e6608ce1038a228c0db88790ef20fac19183e90a1e0f54031833d10da0f341ca8349055e220c15d8370836f081c1068ce1038a228c1b383950a1e33040f084fd0326163c02d80610a0625bc0db82cd0b46169c454829f04a20fa43c6458f89fa0d9c1ca8cc103c21cf41e6858f055e0d5c2eb85a7119b1b7c463c06318c5163e11b858f07d21cc22c7c55f0af231221b3c395046e078422e8c1706ce0fac2bc885b09fa1c8402d858e86cf0c8c19e885b072a232c463872111ae233421e805b06cd228e6708237040e233c4458cc1046e305c1eb829f05260fac614833d06e6228c0cd840509e6296617f83c6914711ec0c98799101a24dc48c825108e62d222cbc293044614dc2ab41c59276081c10681c511310e5e2cb8092838b08dc0f0875300b60e5c0e283eb07d2244460b894d123e228c15782b314b107162bc81c499c3081c67088be838b157c0e24ce1840e330467088b299830a7c6604ce1840e215427e8395041a081c0f0877d07aa1c6402d805f08ba305c45788bb059a10f41b687410af20fac1918c3f1161332604f871898eb027c3864c6384a222a246dc21d160d228e191833d123e24bc15d82d88bf3114c1a282ee8b1f1d0445188db0e42231c467806107a60b32169c741072a0d242fc889d10aa1c341e98c2f00c2188431184450bd2163c2f0853300fe0ae421d801b05a621b41d5887905e20f3463a47418a1e143446045f989fa17e21f2c58d03c233243a088b70e96252c49a84fd07c91d0666484af079e158c2b6893f0eae23044a884fd00c2143c0c982cd07c224541a28b4e8b1b236c2b188d28aa31e04390809f11a512be1cd8740859b0d2416685d70bba11142ef858b0c1a01fc169853086cf0aec61f435d8076014216cc3cd05ee30fc2578c62859f0aec2a842cd86920d9c1ae82cf00fe16342c585df0c2e0b32167c2cf05b2177c305853097cf153c5f383e28e830e541d1874099bf0f341ad442d885e10b41c64c15879a30541ad461d8c3a0f8a2d7c5af0bb93376446825f109d336e27e83cd18d93366157835899af0abc5b94cd58e8a027c3cc4cd3813e1de2668c52f199f2f741f14ccd8a1a143c38d4ccb8a1a143c45c4cc99122331e2b1889c998b0abc6304cc3813e1e8a314c5af0c5117e61ca85f91182143c63683cd124517e61ca850d18da14bc1e6860b17ca22c461788ca87cb0e8c2af81e10ac615841f2835b079a232c0c9825305262d2a1f2c3d30a1e01841a483a30bae177422285a70bbe162c30685f90a620b4c5b888d311ae0f944634b7184a622a24f6c4fd0e89042e4f6810b16e13306614829306f6307a624c7190ea61d5c390850f072a13f462441c5917e254c46c8c2f04a601840c98511038932fe3a288b3127e24ec46780610a1e30bc1298193038b07143114c49989230ba65ec29f0526295265dc02b041601ac2ea4cb9892a156a65bc4950ab1187630e85ee996b0e4c63145978b2e0c42659c53904ae152a658c1a5044532be15583c6995b12545d342cd859a14c2655c493063132a62b6881883030604228c0bf021d112e22584510821329e20d845f082132961378bf10aad328e0728b2096572cac1aa8a389943157c6144c9f875a30a216fc43d073e14341e982f70576120c18585d10ba60b7c31283bb0a9131861e6830518c20d5a649c357182a14aa16fc5e90b86178429982df00ba078464945e58bca185264ec4ed0a01326e1d48c58993331dc0424c9783ce14ba64ac53f0ab9324e00d808899230b0418c4c8f80d60222646c43f03f614d2645c027010532261bc838b0109321e15d885298bf0f241c88331055e317a642c03900a1320e0128082990300940444c7f80ce025263ec5d30be931ee033808898f30ab42844c7780d2314263ac2ad06b131ce240855c98e30ab427b835e98df174c312854e8bb30abc1e685d906b131b660e835a98d70c2c602854898d317cc2e182e098cf09fc632c53f0aad165e2e98596987b0e7402d8c3c98830c2c2e6c3bd0a910dc618285cd06e117062e08356975331041ab431797520c5c17f4c2b83e230aa308c0750c21111e223835698c70abc1ac830318c317342ed4c3d879213f461e4c5f86b211142f883e298bb00cc62e4c3f879a0abc61f83588c0f0c2c25e85898b12181a62ec045188e025262dc37b012915462f086230aa131661b08c5786c6315621082b48a1330541ab45038a120fdc2814c3d87c6111c1ad4bfd80da01521f8c56d17f9000600083f097eb14e42a54ba58a32155a5d1c0bf03b92e2e295836d05b9214e17b830a8c3f121412e854e8c37120c185461180de0032307c3a90f0d)) (q (ReplayFast.packedGroup 6 0x256a4acc0cf0292262c0a18958829f004c064414d802603120a1c013086203220a0c7e90ac61f82097c14d028605040974143828626520a6c961136204fc4cc412f825e053c0a6895d1302262a0a1c12f028604f44af8981131d1ebe21a80c88f5715c44a547598f561ebc12c8758934b158c4a147c787ae0f743e3875b013e1b924cbc435139526061ec83dd002a00fa0a4c149134a264c073897e829305244cb80eb12f1052607180f1130104de09b8b2715c6052459c436f95562da40738b1e8387089c0e8819a826f070c5bd813715ed070e0998141160907060e1836f038103b607380ed13bd3186138872c8a9b12242a6430d85760cac1864c4d875a021a59fcc4d14922a940d48b3e98bb06bc0d28a86989b313451f81af153531360d181a514292d8e5b181af034a2a725b1caa903522d0a5b0ca5b156a06bc5b14b1987320cac1f1426d80e609b404d46278c4a189c2e984c506160da41f149d38906186c2888c6e938b0ea41b0836308420ad40138c98902b0e6419b861c9003105c17382b48f7b2d8c58c84b316c1166e286859a837f0cc40df40f38f7a10f43da40e181c2039c06e80f31389038607080ed01ae274a070c0e113911e9e3d488010f4e20523aec39b066a2ca231cc09f0c711bbe377809f0eb92ca62b68cd095f3017410a476784a2093c3b345dd96262c840d381a316762edc54a45a596122c5410e8ade837317742d281b894ef045c53b4a8395062afc0928a9295d306ac5334add82aa129a54fcaf91652048c0928ab3083e2de254bcccf0a6503860708a6894ef05c453b4101820202ca53ccb13154204a45a945a9811a231c12885a89487290c53c8b0f02462a7253cc125024e2a1a521cae915ba04a453c4a3b9476290c54f81b3141d290e0d881af148528ee5a28a3b036a2a5a2d4c5a90b66087a624c3a518511dd63ba87790cea19dc620c29319852fd62868bf498570f2c1f14bef97de330c604c3fb081a14025f7c3f9081614024ecc3cb066a0f8a4b7c3cb06620f8a494c401080e128a3bac7751122083463a48db879621e2466c87908e61fca3bac05d074a30a42bd889700ba0e946148579113a22640f0820700ba215423f833d074a30a42af847f06461dd41a1886c8eeb14445ff860b0b9e2f94441848305763102388c33d08fd1abe2778bc689e3066c27984f10aad1796280842106c1166e2978c090a91165e24a855b0ab20de428b836106c610845f8458b88c60bfa168c2d10bbd142e2f485328933276403c8a20891f311c670809a860b301c2ad4035806a00320c6c59b023d042e08f853d078d0176085805d112201740c6889885b7155c24c8558831b0b6c02e818d0ac60c1444e43f18672124c27343058cea19dc04f8779057300cc494418d85b60e741e7805d040e07840c6858b06920f2442a86770cea143c030809f060a1de42f785f317ca177c2f4848f057230ac1f8837b087621b462e850a860b0b6c04f839d00ba0f8c5fd8323066a0cbc3ba886f10ca062c182458b80ba222a233c3f70335063602e888b08ce17cc2f485ef17ca0d2416d839d079e01741038855112e143c0308c2b031a177c2cb858b06f6123c66945cb8a7e09a42bb85568b17027c2c587788b2f225c2cb834510d9165e15d833f1105162e15c843b0cea19dc285886d0576220c01c8c4d00a1142e01482f2891f2fdc5f9885b185e2272233c3c905b60e7402e83e30646027c3bc818b10f20c9c1988883060a21b21f2c02900a10c160148c8485b70174106870c837f0abc15d83c918c20c142e585c90b8617c416e852307c504c629c861c817b0dec1c482f080e304a453e405d846e25bc35784fd08ce016c0f08131013e083408584af07920d6c222860d05260f3c103850300ba0b6c287879b059a15b41f08a5d00e21e841a2878c80e3157c5298c1f188e0e2c03880990332290c1f28193037e156c46b8a1f091e02f216dc4af09fa0f2402d835b0bba162c0f0809f088a017403f801b0c1a1df460f837b0712142c61e8535064610ec16d82f3115d142e1f086810d06317452e405d80ba018460f877c88cf04c4357896f041a042c257820703c208dc23387190792157c27e850f0a5e185426283e3189215dc3a883350e79119e11b829302621abc4b784fd041a081c28184670ada158c3a887570e321c84466850b18c62d2c2f286df033616a404684f10b66165a285c24f04a21bfc36f8c1f07162fba233c207041a25bc08584af0d5e08dc281829309fa2dfc66a850b0a1e33342ad87110aae119c29d819b023e236c5aa4cd589fa083410381e10a5e182c2d38719119a17945aa8c47033132fe2b187568bf300a42fc46af841a25bc09882070d5e32fc13a8cd4997f24fc0f08563197e099c66a4b71985e18a45b846af826208343a286b10d5e027c3cc8cc3988e3306019800c92df25bc49d4c4780da307a4b7c20d0ea6311c09886c50d8e027c4b787a2988f04c410682070ea622fc02d8cc311b2064c1498c1f013201b40cc8a3d049e00dc4234131821604c44a34929988e2fca098c10b126a04c4494810b040e3304281805b09fa0a4c52988b704a21e72098c10b040e04c445b496f97ee25bc670c071001904c6098810b198308dc46941319252016c27e810b040e086c0c985031486066c0cc805307fe10140018c1f0532) (ReplayFast.packedGroup 6 0x95437f430186020d5a42fc57708711c56261809f0a721c82226c25917e90bf622684e505fa11f2170c26918c904c61708d0f114223cc1cd83cb1866019c45683e30be617a409888a70a1e217c60881e717521c52098c277026122b61988bd711c122864a188a10a1e2f5c64d839b0796243c49b889706b6317c0d98c1c9143019c5f98c8517c230cc11d88b5114222f41e5839b0a1a14e430e833117ae22b2098c1311185343e1708d0f11f904c61cd823b050a04c447f4d0f992e08dc44b87510d821af446b806116e20ae44a84d0789fa225a670c0390129325e5f088ba988709d4477c03901310b8617088fc90a323842878d0710bd1c5664d88ee89f732ec61244f983ce217a223c9b107520d8c4ef84210a0210344e244238a1e325a1adc331055e111c1f143598c22310a17dc4230a010b864a187a107960e6c17d875106b208240358c1b126e30644878331055e0f8c2f980831906170c00d87e508860b821acc8970d7a1b041ac89c5126d0d6645d81e70d7a1b0415f8ce685f7027c4a142f9884a0d92161c50d0a720cc430e42bf804e0ebc6708c50857b0ea41b1405989fa0d6a02bc2c3044100061ac805900ae178c2f0835705f20bec15f82bd09f613e400047098e1207c40fe88508e131c240f387149a1b13f46744d0b890e0c3a2c3c5870a65342623988d69a0f307468281e7087a229a682c39f079a0abc27e8c9298d70bdc15d8c6a9a07218c27e88f09a032e7408f4cff85520d341c64cfd86a2296225fc473097d14261ca850899f71e64050893498ef0dec63b4cf986f20e2c28c878699ef0dcc1c0808495072a0c66fccdf0252048c5804cdf966a049c57141b98372337a67ac3f507fa1162679c06500a933c61b98381010d31161bc8c4499df01a400c4c25875e009c6128c8a86bb062419f835c8fab1f543dd87e30a1a3072611c37718452d7e5b78a4f06aa2d7a631c2c30031105e0138c6305e1088617982ed082e0ada0ebc27d0442075c64a4c11875e0214043802b04212ea61ca8c108bc70d241e685e28b83170416e452d872a13f4297860d010a11141c48ba886d714b41b5853499db0ccc21e85d899d72f941214ce7921e339c45d4ce9879a0e546744c2189fa0e540be843f18423232674c43d055e1426284853499cf143c60e4ce580d60094105808897470a0c28c806b04162e8a671c64f0ca20032670c0690046021262bcc57136130761cf83cd055e13f460e4cdb875a336602683e684f709ec60f4cd591a622dc5b8889098d7143429c848318d531ce0bd82908bcf0e8c02d8cda86170aec17b8349079a0abc16e85bf0b9e179c185853718e5150e1b18c4d09ee0ab429a854305b90a060398281183d33362418329097d0f961a283e499330cf462dcc5b07cd1ef61e68cd8896312c43de45a9832616a22d1c08d0b4517661c985d8987f0e4c61f40ed81d603b230fc5110c3d1d3613f874c8487159412143bf87920efa1b3c3a306cd17ae1ed85ea990b019c5fb4c4d874a0d82121c5390486130a2a5c20900d63132261c50d0a950cde5fd83370bea180c26145178a2e144c5f88bed0ab1307660e835698eb0cac15d830a862f0c5c1e349d5854e102c1fc89d497030bdc186436f8d3215c436341db9906100400381db030a0324205800b046e0a540cf81d51701076e1b7840b0016100400382a5046e067c5c0806b04d6021c064837903b52e0615389b108160fe42838b8086df320c15389b118c61b1c1fc840b0a0e2e14150836e98df198c35484730d812e165c2867686df19741fc80b906de07ec33b4c6388020fe422c84b708ad2e1627e86b0970319dc1fc80b90816002c0cf8a3b0d06064c34749e188160fe4283445588f227842bc84550d812dee1d2835e88ab127c5b486a908aa1ac25b4c2a708160fe41d289d4893f0a9c154840107f20eac1a182eb05da00a422b44558d9a1b1c153840708020fe422a86a106660abc21e8b81067a1ab424f848317092786153840107f231241f484550d821b1c35886a90d4210f41578b8308e6198a4efc2a708160fe41d489d58a020d7a4cac545078d1d7601582f08263143409846c3947629340d18a188cdb12841904479880e0fe423c43b187620e32333c66d0d861224333466d890e120c33646b387961d7225bc345133103860708995096e29bc07289d485e30a9c15483af05e118e631c86b28d471a7c577812915bd1a7e091812716391a7634e832706621a7a34ec6a306561a724d8c3a906c1266615382a9004e0ebc17646c9867e266234ac6950ae215ac36446958d2a158c34d499985560aa4655499581c2278454780d51599040e0818bb2931f10444c086c6931b027c31f498b813e18ea4c0c56d0d710efe1c883e2844309f4632421f84420efc10f4491883a0ada246c491091a1042334c6690cd610424aac07b00fa25523f5c8f70f12027c393416390361224405414182821faa088c16302210e161c283750109257621880c6837f0e7c0df40fd81fa25724bac435019525861c28375010d257e4af899312f2034c4c5495f92be25d4071898c92bf0364068897e92bb10c44adc01301952566421876f013e1bfa4abc435018d031600a80c4828705240a1895b1326034c074895882870524067897912fe036407789750286255a4adc0cf01a2038c072898d0286))) (q (q (ReplayFast.packedGroup 6 0xfa419183790e620b8421e8721011a0c2c2c7873e86170abc1ea82bb06160b7413985bf0dfe173c243803106211aee014845d016e00a415187570a1a1d140008731087a341438644ab887a12ba151c0010d760a8c02783ea854711740c582b3095611ec22d85790546235435f87d7100a10fc102847316cd23563ee820511a91aee35d800091ab0e8c3ee893f087e12bc11b88ce8d7f10f41578bcf16b51aee255845d169a116c1d1847b0d762ccc15986bf0fae23544364b338fba203421f817916652d3622e84ab00ba0acc35d847b17a21afc4368b4d10091afe15786bf119a2e1a5e8c88b169a203235dc45d056615e435d4bcf80f601f467646bb895608dc23d82970d76242c48a886d0a1a0d6a35dc43d0d760abc35f889d10b6233412c8b728d7f07f468646bb8746233c49f888b03fa12ba000c0010d7606443a846bb80021afc0c8845d0d7624dc3f2845b121e081422182af179b0acc5ad46bf831600060008c170ea1000635d8000878317841e046bb80ba305c22e81e1126e1f9448783cd055e110c68385088bc707f40f888548003017c1d183d5182e117435d89370d7e243c1a483cd0bc60abc4a8850d046e235c046853904b2130c3108623088a00022f1c45d182e15e4152826f0e12339c44b402980521d2a257c50d0a7209646184029816e178c02e84af0516023c01489350fc2224446ac4fd00b6305464640b791aa02dc27b83a506c5281e1fa83f70a89189e1b28bb10c4e0ad205bc28b011e00a446a874b140e02dc15182990956061423d8813108611cc5bc826104b609544a588b7174310e446940b789ee22440fe84ab031611ec40987e108e610fc05b4a07846e178c145808f0052234c255829f052611ec409847316f22cdc1288179140d178e3a5828b011e00a45d0874b112207f4255847b102611cc2f14ba1895611ec4098891169b11cc0fe8b6c91ab179446a4ad985ca0ad2501c3a506c6315462649e796ea0244501444b8226112c4f34a07916e081c3f048d595b20a2c047802911aa0a7c149874b102611cc5328b79012201e4503804113dd2356145808f179a00a245cc8d504b2094445c48d591aa097c44f45eb90be17aa56cc28b011e00a45e6828b011e00a4255874b1122204c0fe8473169a178e14b85e293cf044c086843117410b9e255843f01e50ac612c870e816f2d9c22d83a706be02dc15882e71552115c4f380d508622b6238dc71b0e1e07c442b471b83fa079c38d4b4d96da2f445b749c386f20dec0ec48bd87ea2f3a45ac4ed0a8a0fd464e48ad8af222a61378ba49143298c03d8b6a8f8b143c28687c490bf01ec03e89c2908b07540ee806f033d1e6e0bc8b2e8f03068c520476f8a32156a38ac375078d042e1ed8bad02150bee27782fa8c4f106c20e83648bd7292c03c89e68bcb0e941b18c4d08ba31522f1ca4b16ae01e404889e7008228021ecc3d9078d16a617b83270912189c2a7459788ca046a2a3c3271855129e0c884258aee0a92112c22504b20984417422591aa0954422402980521e741128029026208dc212431d867e0c7217ccbb105f1109603181bb084a224466a88d31026252c2d48273022e210a212c0630376224446982510326109466a894a884b15dc2788b4c844b00a43ce80290e9600a409888b70322089413785770a32217c2ad8cb91026234c25388bd108508961d182371122204c4a588d303fa143429c808d04b2130c31086230b6617a411182250a5e045c0d68843197a09ac52343f1892e00ec18e435b83fa179a180c5e506c50bf622183cd055e1422014c131060200a436f850f07360f2c0f8806105fa1de42f3823707e20f8c2f785a717ca193c32887810f320d6c45485770476093c2cb876e87e30cc43c642fd83e2143c3bc85e7046e0bf43cd84f717621e6217ec34503220e6c305861517ca1314615832705fa0d6a014c301073604c404f80290e1a0fc461583310e610fc62f785a7084900a61cd819107e200a430585a70e1a109646382370e410fc627b8bb1118500a6287852f187614ac0f081e70dc210ec2fc80291756044a1e7c269174d0d6e3c08c2f0f490bf63cb8577092617ac17e83f086030d6c36f835b02620c041cd83cb03221df43bc81fd0f1a0cc41ac83e30bde17cc2e78be50bd20f3c11b87990f4a1e042868cb30a5e14cc3b784f70876110c1b2875f084a081c22843cf84de15dc28c855b0902124c643879686b704c4180839b0796027c38c835b032208dc398833107c617bc5f28721079e22d43ab43cf8e4218f431f826f0aee0f3c2cb83f50dfe046c45e86f686b71c34398874506b30e6c1e584fd06b50c0618086df06021df42a3834b074e2ec421b82a70562178c3bc81fd09ee0e6c1e585010f4a0d6428687970a5e0c9c66745e3915a14022a3c5470ef21e640fe85e70a1a1e922a3c26f0aee14642ad87790f32124c61e83270f2d0c06664809f06020d2c1d38bb1086e08dc15382b1079e0e6c1e587210a021d5c12c853906b2143430e83270e7d0f3e13785770a32156c456863d17d90d6628a840d06b10c0611b85470e1a1d5c286839b07960f3c390874513da023412c85390e2a187431084450602178a2a3c5471142230e4f6870c917b095454f48b584b21c52456c515081a0ffc2bb8ca49143140c3ab872104de15dc28c8b7f1972) (ReplayFast.packedGroup 6 0x137c2c24343855e0d0c2844543870e1552284c325190d0b9605f851905060772024c2e50092028448d41b788860daa024c28b00920b9404e873d075a327c42083e680930b9443c80a105ca246c17281f70a86140c04e845d0fda07dc2a183d50e7a247448c8909075a0d241ca843d07ce0cf448b82bb009222c428781b6809307dc04e8543123213f43f6891d08ba242421e836b0c26180c39e83ad07ce0cf448b832319ca1f6c61084870a12012441b4543989215d423f8323074a117419e891d1212245c1cf843d0a85090664f821280930eb41418ba308b601245ba85d1120e110c3ec404984820a3446488c5087a0f9c4f380491661174621f843d0fa506de03181b68b6f0414059458787363342284c32304f2146464a848119ca13040be87da89f7042422d42e581420b921b6c3470aea0fb2199c3330a110ab60f581f704061c0a151c4fd1105000615184fb00020eb44d883e706c6108456c82a7075a176c0424245887a0ab2000c00105ca091447842e5848a0a8c27d83ad07ce0db42c381e103d607dc42789b105ca326a2c3c4fb05460eb42e88c570ba20db412282a309f60eb41f383230b6e20340bd84731216161c45945b78b6e091449b45878a1e0e7c2c345db8a02103463b42e585ca020a1b6c4fb05460eb42e88c9b048a0db467285da86db13ec15183ad07ce0cf42e882a309f6327c00085b70afe326c12282390a3209e464a8481126e242c1cf836c8bb708040fb87b88b6f0a8c27d852f875a13e61a383e6868726542db4245848a0a8c27d83ad07ce327c000884085fb0abc2db4245848a13ec1518c9f0aea0d4c1d683e70646000468182fd0a5e13e42848343114a079c42e452f83c201ac04342fd80020d4c27d82a3193e09146818575075a0f9c19182fd068614bc42888a685fb00041a984fb0546327c1228d030aea0eb41f383230686339417e852f8a12238a17ec8e105fa1f32122c4fb0546327c2ba83ad07ce176c12284fd072a0d241ea88550bce143c0f5806306860cf44368883087a0aec0db4245854613ec1d683e70646180428485db048a07ac0fb83431099091615184fb075a0f9c19186010a12176c1ca8343115e143c122852f100a185c0bd8c368c0313ec15183ad07ce327c2ba85db0bcf22ec44b81eb0686339a2edc4fb05460eb40358cdb0109174622e84fa8a130f34157843d0a1113e627c88a68b77218c0f388aa8b6f0e541e683568a6b14d444845418a3209e464a4509873e176a25ec5a7097913ee2a08601112207dc151800119f214241d780271916111c61284fb08a61e1c29a85030b0a08e40eb8607126a22dc59d8395079a143c084852f18f202f2284c2a3193614d449a81f70b7622dc2db890d079a0abc28487e08b77143c60e890c84430b0419d822088a7309422985fc8b6f082c6414541912216dc15185410c0207dc48683af004e111c4a589351286143412683cd175214b4305833b17ca228c49545b791220a8c04785410c0207dc4868027068a111c1d78cfb079a14b4286894a8a8300042c082a3059218040fb85411996307464d89348a8307dc1648c9b0a0614d45b7820b126a0b241e682af0faa142622185088a6b13f449a44bd8c162ea2257c39519250ab6286808d04b214e425784c30c42188c2d985e90a56069c11142a380020ab415142dd857630fa156c5e70e1a179c22e873116b61d44199843d0b7613dc1cf89df03ee27b41d289a30e222dec39f82ad05760b7429a85410b6e174430984bd10a62ffc37f84810a1e1c64599853f0e4209045b34b5b8b76179c3f689a31185176e1ab85db088a15043068b8a8b77179c22e873116b61d44199843d13be1c340fb8ce906d61d14305861713461c442e785bb0e7e0aec429848116ce08ec12082450e421c6428c8c9496cf31cc37b4b5b8bce1174398839f13be1fb43ab89a30a1a1d141e682af06ae1114306852f03ee1c325a6c46f05fd277e2f3872686db2034493890b08e610f4199836c84fb09f465648d591aa225a2f3c09d0bcd212e0fe81f11095179e22e89df0bce2d345018d02969b238c6748a0311e1179e2f387ed11f9179e4ef85e710c50bae20e841305d50db617b836c8b87042410c45358bd2170c29a8c7105b92cce28c82830ab9150e15d854293bf07f443145e7920a268c28685e711e1268e624847f10830d1c2bf47ed8aea300a2c3c43d0b0d181e303817702f61fb2303c84102e6203a300c00111ed060e05f818302cd142e21e8333098112f619480311a150db625e86070c020db428549958ba6176a151c00105450c76249831c92e70dec4ea46bf87e62f4a151c74b013a23da000c0010546327c14f86be91ab13f449b46bf875a336404146bb8802102c28e8cfe8cdb102c20382ab132916fe20082a9080e0aac3364515872a31b2170c06b03b90a8e1518001046e140c170851504120a4c49a88d3112222dc27e825116fd145617082a30a06000449a889109fa2dbc0fd81e70fc222dc65d890d055e0acc5c4430b83ba075428a819e85c30a5c14f82a30a0608dc000828b126a234c409889109fa0b844a58577026211ec2398b6b16ee07ec0f382550fc222dc5d1884285c313f412c8b5903f6320c3f042a3888e000205bc9df138900a64c489730352268a000c0b700520a8c0008745072a1aec2bc83eb1852)) (q (ReplayFast.packedGroup 6 0x19e633c885910c90906120875b104214143b248218eb6081c10587ff013a1bda3adc8570eb62082432c8170ade206242cc55f1805215e410855f18921ef2410c8130cf21ffc10686f71042209604f8764904319843318c408483157c120820d0c3a2084411c8191026158c40d482184ea204c3b2809f0ded207e6548812848319ec2af82410ffe082c40c85650dee1ffc04e881b050a1d9233dc7ff0cf3204c2b888188c3b312402e44c3844e066a212c76f0a32056442242b7856a2ec415b43bd917a11f21dac56f05950cb65b3832c86a715bc0004343841214640ee430d84e610920dfccc71131029603381bf17e622745ba81bf17ae30cc1388b19014a0d0c1a940a580ce06fc4538c3317e632145f08b7516320254017823b062619ec1cc830d1102216405288570a7219e430e430d84760c3444c43138792222a186c56307360cac189830d0b9e174c2f7862507c60edc26141bf90c6019c04a8037037d0c4e1cd850d077a0ed430e41bf96ea2c640338095005e30cc11d81bf16f62f5c40f887f111e209443388730a1a122415d82f70625207e619823b16322dd45bd8c9b1046019c04a802f0722207c440887710de21aa40fc3c907222dd40338095005e143444188651042207c437c327170231f461548658b9a2ca4432482390e22224443887d1046143428b43539632221c4938b8a86870d4c43f888f104a21cc29a886709120d0a0dfc1bf0cf72f5c436467986560cc443741bf979e2dd4619887b050a19ec33c8885113627140df487b979e019c5ba860f17a2221444d81bf90f606fc4464bd197b208e25e7cb1911212e8e0cd840509e633f25c5c067057a26c44538c1118a9229e1d488a696f715ac2b2888e96eb019c6704b1991f20d1c6058af88b9b2c6424485ef0b9e2f942e68c7496cf175c2e7850891ff300413f853f11fd2d6e0c282a4965315ac125851688d311a417f4af9993e268c2bf47cb918a15e43de82a48ec331dc044475b8abe327a1c6c38d04aa095c3b0438d8eb609843e542e3871a0b8c0444ad98ac2158c3ef4aa78aca14342a74a97920215b447e451589fa07f428a434f869e067a3c4c90105961e224d1cc9f0af20eb447c833d07b6013422b89a30109299e48085918b221e22508cb850d8d279e3bc89df8f4613f43cc49a38702185c5f483c7132b102417f48d59a06240241ec8d512991b86370883c928b010c04a426d807209b2481c22d033d23fe1c58099062e157247cc3ad07cd175613b8c32804701a401185d48a0b01cc60f44578a7e08e2216c45b082a314c2778457085a0e9c28247238e46240c47f856d0ac223e24a0c36f0d7120ce42388430ae220ca174c2e908b50fb61a3857b07d9249e03583a9012a010404249078526084a259c4b3035e06a45a344b3949e068c52240d581aa039456844ad895a12cc5cb47238e46241c2b485731291241e4a0856b129d23fe48188ff0ac623ca481c5650ade15c44a247238e4623d23f2c7e90ada1f9247dc39b152d224e2b687a090d30e541cd888690af1434287885685cf019c5f940a5986609d46638275014a224a079c2e701e6110c43448e189de066a049c08d00c6094404948c988da047a463c3dd0c2d23162bc8c489157082460d48a798660a4c5ef40a58ac62242007c00f02760292452ca89154e037453648a3942206b455542ad85160ab438b485d88da046a428ca6716de06bc561484f86960d3c283484d8516159416541c78a1e07bc0e3484b80723262420c389012920c61048c188627153c6028312902b14fc2aa446f88de04723eac07503b11ef657c82128e0f09cc383435787220d5a196c3930f790b361d082cc85bf0ca416f42d9865a0b623e9c56710291f461cd8b288f9b02fc42247b9920215ac4a947b3886a128a3c3c351069e0672391c9030ace23ea389c7570ace1d42388c94d0ace254a383c577196d01661cd80588dcf212c38381e70e251b8627e88288c2f0d3465742a38546249a2ddc4fd084501661e4805886af0f241ab40c1818233ba2d4c51904de156a2c3c33f19550b06160852c836f13f41df8bdd036d0cde21e8336866713f4199452b893a00ec0b64517879616a225fc43f185912f628b8556895f12bc37381fb0e0d12be0fe82050f65114e21e8c38840307dc10082030dc10f9628784bd118d0db60c783e482fb10fc0be84c085a3120425f42cb809214ac47882cb11fa0b4447184af11d10b4622e8049059623f41b688ab0a1e14ac47b8d030b761acc47442cb80921644024836d1156143c031852b11e20e541a483d50792114c47188631a0616ec21182cb0b0e0b44305452d8076125c18f44538092185c229872686db012429588f10c2e1c9c38888e906da23f42f688e3095f340c199436d875a33943e888f111d20f341a3836d120a143429688e3055e110c68184ae8a5b0f3403580271832078429688628e23185c02487270a5623dc47885ed11c6218c1ac88e88bdb01ac01383af0109164600088e88a57185c02487270d2e02da165c395069214ac257860b0c2a177c26282cb07c5005600a80ca838f018c12d81c680ff01fc2c885ec8c2f012404f88f700ee277c4744397865a0aec01883968c27098441846078a3209e45f68c948c03027c39145e784de129a0dbc1fb036d176e13782a4872f095424383968ba3) (q (ReplayFast.packedGroup 6 0x76a061c65103d62f8410b82f113aa030c02e840b07f213fc10d800b034202e425a8676818707ac1b58bf3071609d45f0811b0ab624a406182150549046e0f5847905e2275410d840718c2046c1fc840b09fe07ac63780b5053e0a8450888a1150618c21ddcad907750dae1ee854285e307ac10d837b17e60f74294421783d630cc14981da83d7146c0f58217093e1ae210bc2170d8e1a642b8851b059614c41cd8571054e26c401383ed05e210ec1e581f70a8e17cc2f4836b0a6613f4287867e8a8f30ac1df86a48797029432242178d32146c05185530c7d07ae363851b0d321ab40f58217096e0e6c2b880a3014218dc3158547012e17bc6758640842f085c28d41eb8a3607ac10bc45d0d7107ae363851b0d321ab42d181eb014618d20f5c23d03d6143c1cd8571054e100400380a30bf20d1431b80cb042e18bc1e583270a8e23ec56a85fb01ba30da2d1c4b70a35154e1d78ce5082d146e2a9851a8b33019c35d455387ae086c1a6866d0b321a642a986c10d8e0ed43284553918e168c2d58553008a0faa2d5cc1f06f601141f345a3812a02641bd85531851166628d87ed07ae150e10d8529869a19b228dc6a10d721aa435689410732151c2f785cf170200bc34c85290a3631fc051863a8a530e642a385ef0b9e2e04017852918fe14c6051863e8a530e642a385ef0b9e2e0401780a3014218ac29483590c8914a615389b118fe0b2c3244525806e31fa28dc0a10c99145e165855f0ac2300c3494397811a0e5a25ac4b51476069c0d588a2840b307c10280948a170f5c30b44b594761b0c0d281a915550fb619189990d390e7e1cf87b912910eee3f3856d0fc50e7e3d5890486e32c6c2928b3085fb14a458f428987a20a0619282bb06920f34157837084bb211c2b18848848f2d8c525424181c62b420f8c2530a22091c61741638c4a174c284415d81a62c6a018c1f10ff2090437b80310eca057440980a317c21ffa0aec81902ba07c43fc80310eca2f8c3fe807317c20a0404b87ff0fde206c121862519c2174c40581630a12201a018c2410dee00c412e41f184821bdc01881f10eca097604f88190002201a123c62905f907c63f9825d10262064287815d073e090437b80610cc6198401882890ffe212c40583d1057607c430585a717ca177c5cf83bb0ffa091c40d827f198507c612086f7103207c4287839f006216ec5ff880d102e0ae61a3847e85130974409881904821bdc0308031038a206c5b882370ff9097612086f70cc6198405187ff04ba0ae440d425d98c21fbc12086f70062144412e82890ffa30bc31185ab0fe60bf6030819317d50a2663087ef0062099c04c88070072145c405424190320a244028241102619843f982fd016e203217ec03106b2201a144c6630cc20afa120c80705121ffc40c80311346090440d815d0fe614340fb8c1d19362032144c2890fe50b7e1d683ec85130eb414483ed102d0a264038819075a05740188333101a11fc462833d10360b7c405428785760c940bb84870a161624429424186822be2102c037051107b6033827a82bb1174402415b850e1cb2061c15d02b60262018c0c3103620642b0855f0062300c40b40c38062157c06187ff180621920acc5df0bae0bf2061c03110b200c42af83e9100a31244068807055e030c120815908b61e9c5e641598062157c1f488051892203440382af08f6030c120818b05662c5c25a8b5c818700c42af858f018600c410283ad0dea14c428d82410abe05643fb81ed0a8505661bd8379115a09bc3b781dd0a7a05643d94205994200c2061c0310abe30a42d185990a6200c4120837906f60eb437b81f1040a1fe43d488ad04de0b940ee853d0186128a2d1c0310abe163a2ccc55f0a3616a43fc81ef0a87062c3d445318322146e28d80310482157c152826f0ff214c464f86f48a6307943f8451b806209042af82a504de1fe40f88c9f0ded12d625a8816894f0e4c157832505761702045c08b04690c762748ca709cd00c60188822861b0ffc28d8269833e0762011cc19004601940064031902619ec0188ca9102d00c601886f70482129c13a8824806314c43fc82410abe0b9c3b288190322129c18682690fde1ff42a1802f00620c744054543981e1fca298c2410bcd0f160c882a481cf2b5c0738ac88483150c2d187fb0eb609043d48531102210fc40785d90fea150c2af87ef103e1d8c0e385ad0b320f14404481f848217642a1881f10131d6c41147fb8eb6208c12085430bb21fec40f87648ff720642a182370ffa1fec2d187ee8ff714c412087a9088620142b688170bb21fe42a181c70b5a027c2cc86f7012606440178c268a87176412082108a63176412082110b461d6c2ec82410f52078441187f90fde204c40c839b0a1e207c3b281c70b4e182c29884f7013e1bdc15e87f309fa20321e2c3c5012608dc3fd43c5805e00c4404831d89260c7418f83c50a85207e13a8c3304291c1e1f983fd08fa13822d1c75b0bb2157c411881f0ff209cc40c88170e0e32e413e853707161ff460f87f30b461d9242bc339192120861ff84588eb7157c2ec8241193e085233cccf517a9176633c87ff04121bdc2ec875b0abe163c40545d99032157c3ad83e9189209043d487f3101a2014403805b003a110c19285d88eb719e43ff82091046204c37b80971049) (ReplayFast.packedGroup 6 0x10d653f8a8d024a2ad202bc027075e314405b8056863710d455681ab16dd04ee27c81a50a2d003e09d8593001d038e155831a81b3036407180fd04822c840688ada8483034c12040d9955a2a5407780d913a203f453a453781c62ab454a80ef13a1038e29b89eb01c6279229bc0e919450c6615482ab06320182246c8b90ef61dfc129879e86870f341a1442b89ca10ac274431b85520c6c0304257892e018424642258a6e08943b682570f3d145e2698517096712cc506459b82462c7a2cccae502522c0a2b5ca850a922a522a3c0b114ed0c6e19f831a89f3151c27c4537844a1dfa27cc4f91511077662281dc80e301c429b455d8aba01e403d89da8abb270403e8a2484bf094c12f87728aa703e4059454f8a9e289457881ad15cd153e2a78a2b034a2baa2a7c1b3034e288a2a4c123024a2b0229bc5371515151e3518a7b024a2aa2259c4d3024a285a123c781048d127e259849f1435150e0948a648a7b14f42a18a3103522c222a1c1af034628ba29eca8918ba283229bcb23024e2b8228bc1150246145a299c8510a6606c40d98a1a8a67293c0da8aac8a530fd408f451d96b2291c0da8aa28a37146c58a407180e22abc0918af480e3049403843e58a3a0f9451e451d83460694509451b964e069c585451789f206bc510850b824e28d227cc69f15bd134e5148a210252282a0aec2f702b90c2e137830a899f14ec275855c87770eec3f444238736108a186c0c7019214643ea407580ea2e9204dcc4700e6026c066830d13950e361c6875889871f943f044b78dd60abc37644af876e166a251c53f046910d60d181a715850bce17984351622068c54944358362069c54342f3963e2a240d58b08849b133c26982f284930924125824d0ed5092641a82490f1d0c1629d853d09360c12134c76709461dc203ac53b0a7e146442285a9086a0324001807504d112b6127876c894f14ec29e8bed0609128e12882551039127e55681a5154111e661681c7977a071a0c0c2070301115610387cc88532dfc14f8b5885cb081c172441783fa016c27e8a4c87db079445f43e5835e2a621e8c39b072224ea1e5c06b1061080e101870c878b02fc0ef436f87520c021a7c351069d0cde2b28336820f041c5d9400f8852003a194c36f06521ee447a43b586e61c521d0c05500190e7e20d884e83ff07fc3df438b86960f1a1b7c39f0652158c47b436b844e12d21a1c39318190cde2b4894c86530e7c2b58565128d0c3e44582af10d9099e2b0826684030aec10040c1879a129a010c02101810c2e035834285e30a2c1da42d9897212b2164c1c909850a662758bc484f716fc03042758d92018203fc3a100fd099e1948c6a84030e4c16c417d8ada0cda0b2c56f02f905761e68cb481e3080425740eb82ca265a073c1a9035a2b0a06fcb2b1675035e07380d7114a036406f8a8e81cf03c407380e301d62b32078ca6d14d203c453740d781a2035c0ae41db87ba0f1c1c08c1e839f01e45264159958229940d48b52823701ec0de8702819b01cc18540c384ce23ba040c6b90ac61b32030c08100c102d61ca834907a20aec0ac4081846e0e2a030c38b00c21b1c04080b50d22142c29f85170d3502d604086b907160184363850b0a7e02d416540818d8e0dbc165806181861a3c04086b90ca22f8c32886ad00c20dec08d8c290a160f9c2af85370a7e0c8c2bf8b49005e1a0c36686c10906033431285d3061e1aa208dc06106f613e205ac5650d9901863288c010ca201845fb869880c31b1c32883dd0d760e941d5838f016a1ab413d8c1f04760f4431f86b10d0619ac3a086a10d9a0d240308489057617843118aa6816b19441ee8067016a046c0e783ad06d5073e04086b8823719445ec80b58ca20204061868b1346100403383dd075a33fc205851d07ce019c1ee83ad19fe307c04a81cf008e31ea040c65107ba030c1788275190a020434383af023502060618275190a02d4164806707ba1b1c35682a717c226c46198bf303b6046c34482990792020205ac0b504eb030c347826717f22f8c13a83df0d8e101c205800b08020fe463083cb13c206743de8b85078a0f940c88577095202e408e84b5026e19921e2cc6104ce1ab4203840118ce0f14254866717350f9620384010afa128c64a43cb92e62fda1c5c0c30d1d0bc6061865105e21a3a1b5cbe30d750bc617886cd0d8e1ab428686a90d322ca4625866a869b1224125854e85e314fc4634281850217da13ac6c70186157c2b882750d0a1a5463382818716300213ac0c30d1e1b1c2b186cd0abe1d320dbc1b70c8d07ae1068c80836f028c31540cd890614442a440c381861b1a05ac067053502060038401019a0fe4106808108b202d4070865b0cbe194c3e285630b99068610485e682370b9c5f08598818707ac0618c17036e1ae2061c1a10236030c31c8981036e085e00086a6836f030c08d898c834311540f5411b83d6046c22a82a7136207ac0ed820d082e08240f0811b01861ab4203840b081e10041fc86b914221ac40d0898f0d8106861e481a10ce619bc197850f0fa106861f288bb0cae19f419781b68237030c0f586ad023606841cd82a7136212dc34183d10a1e018c35486b105021a820d0c2df0d71030e32880c303d6085c0c883dd04360d343368be117e609d42bb837b054a27543de411b8412))))) (q (q (q (ReplayFast.packedGroup 6 0x245449f80478666248a019c29f052e00cc2af83df08ba17942818047039e025c1d68367046e09140fe8487046e13f423f8428839f00c40198297008e179422e82370af62364488893b0f46096423d82b3123e129466b40478132011c314409799b600ca01bc47301b22e0c15787d68067073c01b815b0066157c2bf8af9062e025c14387ff03c2170423d85ea839f00dc0f080330abe0f7c14b82370af2179423d83ed067a097c2848505039e07a40fe84aa867b0f7c1a0871b0a0a0cf21a0c3df18660cf63d280011245097e0f083df04be14140e7841703fa0eb212fc45d0bc60d4c1a088f91866079c12f833d09110fb64a9894d08ba0fb42828911123e00c446c893b0f4611cc157825905662dca1f6c1e101061d4c1f688988a1322ec38481e7186612ae43a80010eed105e36f80010e790eb643c80010ef109163988721048a1b7a1a9c70d03ce1c6218bc6e70e2d073e1d68c8e806f00dc0e783470abe056c0e78788850f175c3924037806e073e2f2855f00660a5c14f8579050e020c281883d13d2073c3a842878bca0c5c041828708ba140c11b835306ce105c49f84878f32233c122890a882f08dc27e842908fe105c3ab447f882e1c8412c86de86a7020c11b87a30ea6254c46c893b00b60964523423d847a1b72143c083046e117414383178c52011404c428791320d9c42d889d0ef212ac436423d8eaa096438f41e9850e1d3a0adc15b0516058e0198af882b711fc0ad831702c5056e23f83530abe16240b1809711b222fc0f4823d08ba212c0ad8911125e211c0bb8487052216d42e78509123d16261a98033129911fe23f83530c550f9e23983e688ff0d4c3a943e78c36162466642878db6000439c420388ba0f7c39e828704050d4e14580330afe157c1828347862e08e21a0c8af1162215419988b2860b0c141a0828b08ba0b2c3bc87930f1a0ccc501879886830a2c1eb83df112e247411580971176143c1ad8937069623fc11c430587be1d4439e820308ba0a1e425815b0e621cfc14386fe84571e84000891c84071d4439e83530dbd058e14580378afe00ce01b857b0abe0d1c1f38789109600cc11540378a5e080c2ba89530abe0c141a3834112221b1436383e718b618a41bd823b109600cc01b892f0742211c48f822702c614e446c43058c561d4a101c2030af60d1c425803307ce08ae314806106f608e4113822b074226541da42038a5e080c2ba83050ead080e297857b0abe14341018341068e0b2c23f87790f1a1e6460e87928c5702743d14629983e0dec1f346258652250425343fd87e60ff423e45f38be60cc419388dc8c3f014c0cc46178dde1f7a2fbc7470e9117ce46f832511d5139602284e48ae733cc609449b893617ca03ac26f00e9126e24d8711128d126e2b0856d12950c8620582ab09360c82283c5f70ae6251c2b788f683f303c406181f90e490e2e1c585068c272e9c42e85588c17322410945738ae62a5a2fbc5f7129a112e2b8844a8bf70dfc1e185548bf3158c3d2433791fa0cdc4a845f7952e23ca12ec25d108517ce4a689a512a10c861548320801f12ec00745ef819e02ca107c1cb041d179e3c1861311c90a261c982888bb330a41f5837b008a0252285c34500ad13fe3ce89470002246a269c94309fe246a259c4b309a6048c28545d785961b5206dc0db14e9174e3a884730e7917364f687528b8323f423988e8893b0a2c2af8ba106510d360b9834c84f7018401c80e304f5112e2b7894281870a2c06144258a7e1272086c10d08950ebe21c842485c70ebc1714023854e008a1dec41b07790a1e2b782868a2b268c3e5441180b61452182c09d0f49080e0fb820283d307a43a942f585520aac19042db860a0b6a045c2f5011610422b4c061067e0c622a6c5c100611226441887913a621b20b1c48902c61532196c483065900d60308034869b0a445ed834c8113092c2b481770c3e078c61a406980d2007c044410d8152029c08644a588e6247a24ec27f0469126e24e8061093508861d7802704410b4e16984a5172d0fc619f83f089ff11cc01842d385a613fc492848510711706239893685a70b4c49c44ff8912120c41d44bd80762eb40b644a7894e12f2268c27316b512de0938b3686430c84030431784fe14fc1ee8c1f050202641c0831686db12dc374409b97c6026a15ac231169a0f1a06cc4730f35030e06c81fe800b00e407180c3000a1732126c329093d07d65238aa303522cf20f9ca31163e06b458440d981e207d40f986f08187124c2e94005881a029c1fd80ad018600e419f884b0ba60014028818f09a202541bd838900e6019c126820f056a170462c84ff065212d45af8670800b174c061803910963384039806701321adc02580a7015200141b6820f01b2035c2eb40d9865203622ebc659014618b206cc0a7015a133406c8c0906361952002c04b014e02a40568005005a241c08784cd0652302418d8674818700e407180c30b99174e01c8841063d173601c826d907e0252061c40d014e0fec13680c3033200e404c82930a0212d433a45c181e21c5a0ffc0f10e1607fc43040e596762b0c07289f08b7f143c47d45bb8f761ed419887b686370c6c5a38aa103622d522d6c1b5162116ae4b1897b035a26122d1c97d12ca06b44c3459383360fdc410413b8276290a28bc20d1905) (ReplayFast.packedGroup 6 0x10ec350875d0a610886363803d12820bd401cc0610016001c01c82cb19c500f603082e5007a085c6308c4304f500f6172806100160aa400386c70d620f441e4803d0d9a143413a85690a5a1aa4240866b04f6338c130809f17ce18fc19882210d4109d6172803d0d6215f40bec6c1080e0fe423b8061054e31bc3548b87066a0abc5c7833b0d4100f635883c907a200c413a86c10d8e103c01e866b18de1aa40ba817d13b20cd435085f5059a180c16842e588160fe403082ab080e103c1548401131e1b1c36080818b0e02020dbc21705ca0b2c0db42e59316193210bc6b5042e192a16ec4b3148606b454142d3873225ba0f5ca87152606b4506408d976e0be202cc50d0a72023412c844d0c42188c2d984450bd201646588ba8817b0c2c2be402b841a0ea40158113175602f40f542238b6a16e42d884c507c60ee41db8222859f2f8c0cf4035806a05b20eec06b03b90a0e27e87e880770a0c3a74035807600d2166c06106760c6215dc3710a460bf215cc1e91121096e29a8946824304843bf8121105e096c44f41f19162232c0f8892282971d7c3f0809f0de504c6098891c824304843bd82551055048612884ac81b70954128882c818b02ec565812112ae03145708b25029627f206ac7130bed034606882b901aa036a068c2b913a203444eb42b993ca035454a42ad980e3192000c7490db2000439b42a382621f62143c09f04bd0a0e0988738838f071c25f4201840222da086c2fb09de0432079c0f30f7e2254220886a807b018401d803c84cf1e942b387a0807b0fe41904021807a008212fc5f90f45091644987a28457012c0414021858a0082101c8d90ada235a100c8bb0ada22fa0fcc58d11b107a644c856d112d073e1bc8513060107164608563117d06e619c82ee82f732fc3a9406d99c201b4002416b92ae2574270407f831201fa0aec0cf03f1056e2b6845282af0ab418b40579332015a069c26b08a903061cf859e816b0a0c1d7401786ba0fc4296803b092e00945d6801702d5017e1c9805e812714b41ae82c50059017e031851106920f4c02f82ce80ff125c25e83f080bf018c1a4808d07260aec2f083c10b2a0c24049405b82ae313a023c0a30dbd00de4ae8ac88067045c0b88a7715be034c562401d806200740bd81cf08f6011c462823700660fa464f807f0b1e00dc3a8873f0e621d140608752806f00cc023817b046e231428181cf08f6007403f858f07d200dc488894d113224ec49784a500b608045cc40378066011c0bd8237118a073c23d801d00fe163c01b850307d2222c49b890b0a9a07f421e8b6b1726187422d4037839e00cc0bd83e907d60f7c02388c5038a0c8c00e815b0002017c11b847b00fe140c614838f07ae02d4239803703d2057402d81fd03722dac14e8cde82bb21b40608882806f11cc614837b07d623141f48273030a145459a82e509720acc1748036816b243c05a892c82b71e643c687a10ef21e8c2c7843d00b60b743cb407f918a327c03f88c30ea501fe462883d08e6163c0e289e707d60c8c1f4805f00fe244444c893b02b624ba03fc1c5118a279c1ea883d08e6163c614838f06f60fac1f483df0002148c28f82a300fe242c46783970dc209cc0c2851505ca0ba406c87dc80ff0d241e684fd061e0574436401d808e05ec4628919039e00cc1f5832318520dec0e2823707d2327c48f891d10f21e4c39e8909119607f402d84fd07aa017c21e858f059a245c287839700fe22c441b801d05ca1f6a0f4c3730c09073e3f68046818310f406040b5816a03020bdc1cf120200cc6018203039e327c0bd8046839f080c01985e50b1e300c22e8c9f07be073c0f440b58a4202d20f4ca6711d2238c393886311e223f412f88ec839f080c0198c03193e011c0f481cf0066327c0238c0304060c120e7c56f013a1e820bdc62b03d1058e03d84b282bb0bdc15d83250bbe171c181404782c600cc0238c9f07d231240ae89210eaa24f444d89131806163c02d894f040224c20aecc9f1806163c0ae41638066011c624858f180611740b1415d927605743a9416392a6058c0ae893a82c7327c115415d923e226402d892f12220cb44a64047806605ec64f83e907d631241b38323008e300c2c781cf02c6057449f889d122a254412f892282bb1584122890f126e20f4662415b80b60572023c0331892140c614837b046e0fa464f83df1806163c23d826702b6227448a804712a1099e48c80010a9a2e644f3829b05a5056e62485030a1a00c40ad826706b613f42e98b9884cf225c436888304ce216a0adc8790e7a24740ad891684bf016c100417b840600cc0bd8030840700cc2ec417b9806163c101845d07be0b2c2c8817b0f49080e19b856f040509162b0891c84571c2c39d8c29074a0eac15985030e861cbc15785cd1711080e2b08904839f1d5c2b0875082c724b42b0893282b707f42418561039d00ce019815b0406058c39342038406056c019845d1406218c47488fd08ba238c2af88f106662402101c15b0066157c2ba8901120a143447482b911e20d6c43141e98ea2080c3a9417b8f1a1e5c3c987a102f60f9a0e7c3a30a1a104427e84ae812f25d40b640338abe0f7c14b85790af608dc019894d112e254446b80970ea207c464b822a812f25341ef8c33045500ce2bc855f006622744a9845d0bca)) (q (ReplayFast.packedGroup 6 0x19c02f847b003a12cc0d781b50d46337c14f8baf09de23840018209040e130c2818301074e00b40408127025212642e9406f80ce017c1a7847b003a00c403780d309f20a4c14f80710ad6039c06c8983152202245f081cb040e0314261845b085a05e45d8883d157d022600e819909e2311c04440d9803a036426940e7853e0a4c00e820909e2126a06cc007000a00c42e9809f19860912069c06f08f6007414e82a115522ab426983e1009e2a92037c06700be11ec00e81e1015a01bc50b81b3157e23845f080d3052a0a840c2804f03162abc560807516c20f8411240d3800e017c23d8067015a01bc50b81b3157e01ec0f08a9101a6273407788bd021a1bca069c47b00be019c056806f1522285c0d98abf175e238400184ef00f62a040f08041009a27d45b08135152214042818421082a10dc55d802d0976114437e40ad800e078400280310106012c4e284b30a0601f60d98a8280df019c018847b0ba601f403d89bf009612ca033c05f069e11ec0188bad1782046408f846b080a11b4599890300de0a6c0178185076a0e0c06980ad00ce260c06c808712fe01ec2e940d988f6260c00e829f0412038c4c440ad803a00c405883bb01b206bc0da80ad053e22f44de40d992ce04a44b640ad932604a44d4406792ca019a055c20311a5017e003805f08f6001400e80310156157c056829d0526290c03884b3035206b454180d91986126c35f81cf0aae13b45f8836f082a038c5488a811576087425c820311a1038e01884d30ba6027c12240d9853a00c423d81ad0a062a0a062ca91157629c425c80dd0c2d0226044848c815b017c23d8031015a04ea060c977130604944bc40ad88f6017c055801d00620a5405680c116c6134c1f0804f167d03065058a0f1426285c10e80bb9a12232a056c0ad035206bc5b1812715cd02b61238127144a068c51140ab815602b4150849e815b04ec01840ab80620a7414f80a9948615ac0d485431471029600e849a8113099c04f871280cf258c017405f80be22f408f405f80be0a4c25a405f80be019a039c7a108e61e4a033c5a30b5600ba02fc007006211ec02f84b5053e001400e80b10232047c1fa82b705b60d9402e83bb14f2039c574405f803a0a741508add0636126c2688612805f2eb40c6400981822f0a002c00500be1a5a002c0730c7a0224346803100ce00bc07180bb081a1024004840307f6028432780a918662f8c0f6800504761a0433486ab03c614441a640898436017c11c4073814602ea033c0bb014a056a017c02f01c602ec02f86750d1a03b435e83df081a1024055840307f602b421280a90b06312c33484a1049612145be827701121a02017c0e301761034204840307f605f435e8675005e19a405185250c7900be06c8177047e00bc34080730d8a0314365402f98fe00bc0338177047e078c0c982910b6a169c2d885cf19c2070410f86ab028a0cbc1888369044505f632780a101750596033860e82b7028432140ed8142193a071c0bb0ae21b1206cc0a30c79029605d80a5014618ca054c0ab015a109436540738a3202a4056828500e6077a062c56503ee30d412140bb803a1ada053c0e715d2286a02fc67500be103420483fb0a0211f401880ab014e02b416e40819606048c59b406196a606f45b6405f9812029c14e80ad096900f605280a30e1900e65908af3024a2db201bc0070ae5006e0058863014a1de400d889705e2226200dc00b10c602943bc852f01422242005c00b006e064405287790412215410687c1006208dc00d829310b620a41288171018900de0058037112207a444c839b112e082442a820d0f8210fc6168615098a276443c4037801608343e0889900620b7c22e887908f6225c079845b10da11cc06c804f1005002e28b87c10cea029400d87791052002c42a8037112e00e405b888b11320e540e34039806e157c64f82b8806f002c28b87c10062006c4148171032200f401c88290f82215405d88990a0607bc01b82ba807b0b7c4488191003620a428b87c10016215405d80a50ef200c40b880b30cea02dc4458391113211e40f78a8915920534076400b803620a405287790796306c436888b0726002c16f81a1112208dc44e887911b622640df885b04c20b0a005cc1b11160f2c43683930a2e1f042a58083112222640f4800a8037061401c803d10aa082413582a51132157c00d403d814a1de411b885b04a206ec00e8891030a00e4189888b007a09cc149889d191614e4288886d00be1f4c4418017112d00f600381bb0cea00e411b801d1122226400d855f198e07a42788cb90ae6322201cc675016d006e003801d11220c4c445867510d2145c3e082bf001621e443680830662110c0f082090b7e2152005c01b004e21b4221887905a60abc1988c68800f001c01e803900c20a9c4d889d516d20dec67081b6800f001c01e803916d2020410b40078072275415389b10c7e0dec030800b000e338404f8ce2810300e44ea837b080e102c11b8bf30a8a231a01ec6c70abe00f4203840b081e10041fc898f0d82018415582a9010100e600e8038807b163c0304039807a1a6435c803d12821ac401c858502f900e601c866b00c20aa42964039807a2504363815b0072038a0adc22109021ae4363839b007a250436086a913b20cd40bb85f50c060594260815b0cba) (q (ReplayFast.packedGroup 6 0x1c29484a6807700ec0fc80b100ae22dc24681931531015e12f81c50326094454c4017800e015c2f7802305260a7c00282df0322033c018806b138a322467b8c770a06021400b806901c2025c25384f10826290c54184b3035a006a04bc03b03f2151c12e4017800e0dd400289c518660b7c0c88031002e32e40fc80970a062a0c03880e713ce09440e240578bde008c14f82930322033c03580d1191201a465c805680d7001c00282bf009a00dc0cd83f707fe101422c847d09d101a606383fd02d5015e00380050bde06440188023053e271428182bf05660a4c54f8c33019e005c02b806919ee31dc072808513ce0dd403580978b3e11f417f8a07076901ae259856b036a337405e854901bd01a64ad804d07fa10aa02bc16700820342013c34500ad008e06780b3032201ac0678023004e06440598149032203b40418cf1003e01040448096804f03f40414023819e02cc0c8895f01ae008c1b980ef01da022415284cd02d1008e06780b300d2064406b8005004603bc67a80270082047c0c880ed02cd009e003876080470d14013802305d903be06780b3032201aa034c19101ae257c1bb8389070e0df4217806905c60b1c00b806a81db001c0028265002e020c609803700ca066c043840509e603a61ba8cfc80d7001c00280cf0a16020c0a680370b26035a019c29705be22ac019806b0a6d00ce281826b04de098c018803b04ba02c40b88a8905e607ec11981d100662362035c007052e001400f8263079609ac0a1806b04de0b7c0188119001a0e840208197010e070c1bb80d719ea151467e831f08ea13e4056803b048215aa061c0f101861f3a073c01d04b5035611b8bb4817b2c1c516835515f502ee0038cc2815f2b9c53d81a9144902ae12485e68103311c1138bfc807706fc448402b8062007401d84d300562f8403980e900cf02cc040402b810202cc01d803100560a4c00e84d3015602045d5805d041a0d7c2e9837b013e307c06a402b805600c401d82370176019c0c980810c3202f400e84d3015e02ac15280e701660464138807301d3027c28b85d281cf00c405c84190a9e04942ee8b110b8a2c3205ec03b0062039c14b829f046e02ec00e84d3015e02ac015808101d218645f08073013e174c0418553017903a62a781250a36169410e8a2f03662c42073c081173a038e11b811e815f08dc057807701560a741508081020600ec015801d0062134c05d809f01aa2f8430c8067032607945a08b470b8a2d1206ac03b003a00c414580e30f461e4c2398130815f00ec018829d0102040404185d281572edc040403b81022edc23d8081005600ec11b80af01aa0a7400e803101ce1864055820105f2064c02e8b51161e130c0bc883c81cf081c05940d58abe0074152806f0202186404185eb01aa22a428c853b01ea2112057c237007600ac040847b003a0a4c037861904de126a01dc02b010211ec01d80af16da03660598bb705f2017201dc081176e08dc0408d01007501be03780d9168606b45b5403b81020be414b829f054208dc015847b00762c745ab8b6b14962bbc09980b9016606b41fb84191686067c30c8c470a2e03a4022804d1402060c2f580e681d32dac258883c80770a5c14f82a1046e00ac0408bab08f60a2c06c861917c200ec0d98a3514a2295c5148133017202cc20c80cf14c2145c29380e914b60b5425d817f0b420fba074ca51008a01344f9818310be039a01dc237010218645f08297053e0a8423d801d05162cd45bb88a1160204cc05c80b308322e4c28b803b171a01140c18a0501cf0244368403b897600ea06cc06f036606945a840af815e2edc5cc40af83662992037ca631482069c525402b810202cc0c5808101662edc05c806f0eea10640188897119a11ec0158b6d166e2e645ca817505b212ec2938827171e013408882a48057031446d8081016602e40378419112e2334057801d052e15f443c8897066a00c401585f10b3a1724095812d060e04540ba82f7105214ac44140d399a61c32015c897066a2fec4ec83bf10da0e74445802b0e19031600e88908103017c069806180c20314040805f112e11ec06c8031119a2a440bc801d01ce020c0038005057e145c02685bb1569039e46680ed142d0366003847b00be00c444b88cd0102031403080d9052e00140738cc301d212cc076c07b0e1903a611b80e907020dfc1a7896b134226b40ec811a81d308dc044810b12da26bc03d870505621b4a073c23700c2020402f8897119a11ec00e8cf1000e001401882bf0a2e15f422d80f302162bfc0918b2e81b300c456089b713722cdc091808916050186062808100be225c466847b0542036456080e905420a545bc823714ca039c03d80ed1866307c5f087030c3e0182076c185031601d413487b081d30a8423d805f112e233406c8ac1018a0a8414a8b79046e299403d80e701d230cc5f087030e1e094c38240e9830a062c1c640e781d2012c4f740d980be034e00e889100be07a2062c05f08f6225c4668081018a0a840378b6c818b00c446689a9134e13e4044c237005d020602f8031112e233423d829d0eea0a7c0378b3702f21f02037c01d0571017e11b805e80cf22ec23988b080bf017c0c5805f053a00c403780b100ce08ac025829d08f600c404081270aba174a040c5eb0de5017e018806f0162) (ReplayFast.packedGroup 6 0x107c0298bc9046e01dc0cd802b00da0a4c14f803d001600140f0803f0006038437286e3012e064c079899f133a167c5e1400387fa032c00a8069000601442648034812f1b9437182510d9d01de02f841f00a62f240158293053e00f400e800b000a07841038033007e2f1c03b81cb01c21bca03bc00b014e02b42d480ed099203ac0284053877a017c20f8627012e01dc018807f00a601e44ee812313c5025e03b807f143201e44e7407f8f7a2f8406e405f877a08dc5da80311792107c015803d003a12d4313819b17c20004299819100160a9413781c304d6017c04b814080bf007408781f901ba097423a8131022e04b2029ca37024628aa01fc41308fa11d401f83db0bf6167a01fc237082611f45e48053042a104c018847d08c6118414981db076a2f2423a802b007a007428086790602215c01f80a7028203740588985130e167a01fc46308c2076c00e834f033e040c2cf8003007e0374097825d1379014e11b846108c600c41528053069e070c0cd859f04d6257c3e38991022e1eb2029c03d015e14f425a812312fe0e2a000c0310542005c14f802b0abe15dc26c84d5046e002c2638297007a00741de83fd1792017c25a862700060d440cd805309220374030800102da06040b4807f0082074c17782c7076205244d9895506d9037601e89df01ce027c2e64001826e018442381fd01ba000437d86f900b21c02030caf10b362aaa02fc03d077a2f240cf84b4802f0a84018829f09f20a5c038803d0abe002c00b805f046e0184259807f0366069403d8a83148608f408988b5117a2ebc27780e90601017e02f803c802f00f400b805f8aee017a089c03d0a0627b45414017801600c4150829f09f20a5c038803d003a054400b81fb03fa08dc112838d096606bc0d981a51506290c28184ef06022f141d38113009a054c198843482a71ccc38e82590dad054600582a100620a7c27c829700e208dc0b1823c829f0484112830d03a9037641481fd0da10126015804880b3158c02c400f81ba003a0a6c00b19f1027604e8212828b065410940c3818607fa067c0b9083e033a0a1c8bd023904f618a846881870574061413b8462232209ac3e503e904ce5138af7036a29f2098cb3915c60514567412d958e04f4582412b807a00741ed83290b0200a2051c0a302561ca4195873482570cc4193872a81eb07ac07a8a2f035628da07ac1a90b5903ce07a80f282372a1451681b5160d04561648c47059e0672088cc5309de0b2460f410d952a28e40da8b3a81fb00f459f88e101f9042e00e83288207072c0e4816881fb03f450a8ab703662a9207ec0fd14ba06c452440fd835e06d45b240ed8a32077a053c0a7154203b45aa40f581ea2ac40d68a9881eb06d40d48b4a81e728f450981ab14a503c65bf8ab3036a2952072c0e5156e2a6c0d68a1481cb03945a781a914b903be55c8b91036a297a076c1b5148903960d581b5147d037e1e187870469034e00e8795004e23aa062c22d178102160c5818f010a01240184085800a010c042409982a6054404c40a194e628240d68a6a80e7180447340498b8201cc013c02704362f2a013c0a1003a251c00e80a1004e12740244027804e007405088b6813b08641bc837b0789018e2cf841d08f9009e050801d01a60a2c11c894b00c6251c28782cb08960314495809d004e1d2a062c28b003a251c165855f0896124c40a809d19f21d2a013c005003a246c01380c51219034e426801d128d0316002801d016e0a2449a403d818a00f400580d3007a01b4015403d90c600f4050877881af02dc28140d189ee0af44f340cf8832138a066ca39162606b459d406d80da2f8411b800507ba022c5d18bfc8193001404580810471031e00e8580817b06b4521409b965a28cc0da8a8c80b7311c0cc80cd00b6026a049c2c1012502b60bd874a800f001c15f408b800e3302043c00705590216003826c80d7001c0454067800e0e82032c007094d015e003831c80ab001c41f403b800e181a01bc00718ed00ce00386108047001c247400d800e003200dc1910055005e491801d1236006c00b801d1236158c00d8be110f208dc0f8401b80161cf200bc09f0f25002e28b800b002e1fa2005c01b002e008c00582090f85008e00b8023003a1f82011c023002e0f7c01987e505160a8a019c1e70a1e00cc27e86b3002e1f6a019c005016e005c3ee4023800e0b7c00b8447000a142c011814100361f843ed87d70fba0d643f44023888e005c3ee800705ce08dc00580050a16082400b801b0fb61f5c3f487c30ebe1f2414185af0685007e11482270275002e041804b003a001c041801f000a02dc28b80b3191633c411b800d0a06019402a808706ea00ac017800b006614cc14b80370b3e19e423e802308cd00de01880ad09f100ce28b80170abe05040d0806a802f005c0678066802f033c0c880170796082411b80b3006607741528037086233d4266811f010601040b6814e806f005c1048191019e02cc01981490047001c1048191054a077445583cb000a0acc0598503010633c400f80411826013401b8089032e008c26383fd02da0322011c42709c6095c3d74017846e001416f803100460a4c14f8c330bde005c5e080570076046414f8191019e021401b80d0810b057c0b08c270a5202142188706810b11645da84e080af)))) (q (q (ReplayFast.packedGroup 6 0x8440e58031003e00ea032c04909de0b24088804b008216dc018803b003e03ec107403b802200044cd8ae50012009a00fc01102ce000454f803b003e048c4fd40498062000401e85b70022046c0248041009604340918213007a000408680a7039a072c0e48095007603c2024c001007a16dc05380110236009410881cb039203c4619804b021a048c020803b802200040b3801f13f100ce1b78502804f0044000856b0a9212da010c001007a029c29982130392141200fc13f01220a343b4401591aa009c4f340118062004400a801f046e00ac0c38596803f005423282391786008200ac015007600440a18189003e02640008015045205545d38bb7045a00fa00fc237002b08e408c8011031200aa008c01f0022008411c40118a0601245db813b003e00140008239045200440328005047208a41168001007a007445e8501002a047405b84eb0426086405f80328023105420d801109c213a409e83b480932edc00f8005000200f400e8239009208b411488bd0a0e01bc08e849f016e0274008406f800a02ec11c8bb7000222f4043803e803f03540008237175a047c08c813b07ea101445e83b501720c0403782a5003e002c3de401f800208dc08c811f080a22f41fa80b900de0a945d6813b076a0c042358209003e072c0b784e50055007e01e80f5003e04a403f85a30b56030a037c29304d601da036c25f0f3900ee11b8021807600840368c83016501b611480050176011a010c03b0b6e08a400280bb008e0e1467b822d19e6001430282b5016600840064053800210e43058c64807700ec029406b8872042a02cc005000200743128506807701641168229000200f400e8507065200b413e8161007620ca02cc229000200742838329031216f40164053845a0004053803c807703cc07a81390075012620d8bba807f000401e801d00921c8c0ac403b814200ec0da81a915a500ee50f81ab1439003e000803f00790006035802b00d6002c0008577001e023c01e801d0abe08dc04684ff0aa2027c3ab875300b21d12017c05300dd0006035800f011e000414f803d015e12d4116834f01360222007c06b005601ac036807300d60a7c14b82a1006200f40078bb7005e01bc05c805307ea038a017c237007618645db808d0166279c01780bd018a228436f40bd963e02f451b40c593ce00c40928af1145602f603d86de805f020c62280f905c1003e035829f0542003c01e8001015e12d4062822d069e00bc08c814903021d7a057c8bd01c501ce001806b80e601ac023c01d0fd6009c023879c814700f40598bb701fe02140374097807a021400f4073803a0d1c2c0406b803a16045e8806b00e60074013879c80e701ac00e8585004e0014007855f00e602dc3cc4073804e1e8c02880730efa1e8c01e85ed0f1a0d643c94073807a009c211860d088a17f41ab8793055e1e32035c01d0b02157c5e8878880a313dc15e80a2803300646318c23058a0142034cbfd0115014e02981250a9d00ee1168d00803f007c01d8b510352298a01dc1b50356290200fcabf142e06b454e4017870a04144b0401597720932007c031018e001401e8bbf003e12d40078413002a0b74034800700e5005600f800f07ea2efc063803d096a005c00e811d0b0200542c2401f977e005c002803d003a2f142818097047216042c283bd099a1504267801f016e084a007cbbf002e031c01e84b5001e04240348c2500e5003e5df80c7007a12d400b8005003a03d40078471025216ac2d180af0b02161427a84cd00760a0403540af807a00bc06180bd0965003e5df80c7007a12d400b8005003a08e409585810b0a13d426684d500760a04007806b8422084c22482bd00d6028c1148a82812f005c0574015889e005200bcbbf012e0a5c11b829f018e001401e84b5117a02ec08f8016818f00f430480c7053e08dc1a780cf1a02026c01740cf818e025c150829f006218245df807c818f182400e80c7006208e411682270ba2161426e84cd09aa150464a80cf00fa032e0a68212818700bc54140af803a1742051c0d1004e235204dc09b1356261c0d789708137026c0d881b512d1026e4b281b312fd01f601e807d09f1014e02981f280fb01f4259409789aa00aa03bc03d06d6066c25a40738542170a034c4df09f5017e28182190186279c5b740578a7e0f6c00e80e5167e001402b829f0a060d2c0e783c703ae11bc11a8279016e241a02bcb3f0872039402b8213000a035a02bc005053a172c1e7851308660a6402b405380a606cc0d28b1080a728dc0d38a2e806700cc0ef4051803a014401380a30f161e4419280d280a317cc0398784807f2d4c0d68a64806b2bb451681ad160d00b622b8558802b125422b8b330421004e14788d480230fdc180400f92d626d40d689a08007000c0c8847a800703541de800300be107c0f0862700ba08dc5e4847b007a0a7c149806d0022066c10481cb0082013401f807f02ce00c41458013001e02c400a8b2715c627fc0a387ac802b02c40918133158e04e43d6400f95262af4539800f13ed004e55b809b02462bf2008c05f083e000c313805d08f600f414f80a7052603cc002801d046e07840058041009a00fc27380e508be0f8423e801100ce00b41bd838905d50046008801302ce089407681208007017c5e4800300ba2f1c313400380be) (ReplayFast.packedGroup 5 0xb72004c0310012007c008802100fa000c11c40218012007c0068011000200f400e8239054a000c27c84b3034a01ec52188e109de09bc01980ac802702940064009801200340028001007a007411b8329016e3114281836b18c9002611b801f0022002401084f88013003400e800907b60ca2004c01f001a004401e80210012189c1b5806100261472010c00d00020074194843902ad007e00f822b0041007e00f80c88043011c00fc185003e0a540068021007a12d42818001039e155c29d83011386001405d86bf004e08dc0c5801d029e0f8402780fc8043008400f8025052a00f45f784b4804f04d401e4025846e062c14a8024803f08dc0c5829500b6007c0108025801a004401e801d028209740fc806d0162045c12a8a7c8043003400e81870935007e14a800109e222a403a84f30169006600e850700190056085800d802a00c4006801f004a009c04680b3083e006402e8021010603745f086190071009e012801500620044000803d0a66046c14e8003004d009600a8031006a00a40188001007a127c35780250036005201ac4f7006200660008bb70166107c00c804880430044000803d15e606cc5164015801a08e2007c051008d00360068503001e08dc00a841f0042011a00ac005002a02040454015800200c4006800f046e00741d98015059601245cc808500bd00660428b98801b003c0188237003e0014000803d069600d41b1836506ea0dec5d580a70a66051411382130432018c0e58025010a02ec006804f008600645c7403580622edc01a836106f60ef4012800f046e2514023403580622edc00782370022000401e84211772327424f8235077a084c10c8277004a10e40c7803e801f001406b801f0106000411b803500a226ec4f88011160e26f4018803d001e089c117805316fe0f1c01d8ac30246049c0868b9908f6018c2c584d70312136c0dc8b8901de0b5c055403b816603fc20f8048801f000401e80a7001e02ca01ac031046e007c0088001007a30cc2ea822702ca020c2818211006a029c007c0ff083e003a01cc0a3001f000401e80cd00920494007401f806200ec00f8011000200c4080841f007200c420f8101176e012401e81b300ca012c08080011471019601e8031083e04045db804903660004532404b807a00c420f8101176e01240d98011000204945164049802200045838b99024a2cea01dc03b0096009201dc01f000200f401d841b1772127a01dc0010a6600f200fc5b7003e00c4014c29d0006009600880010ad6009c2cc401f8b6e0044000803d0092012c00f802900620024054401f8096010402485b709de04441648065004a)) (q (ReplayFast.packedGroup 4 0x24011801480070074006800700060ca2004c00700120014034808b0176015408a8081032e0a4c102402180420022005c00b001a00740564021853a005200fc0070012003400e801f053a0ca200fc007001a0074194802100120014149801f0047002c00880030a060d2c00e8007001a22f40188009052601c4015803d015a0a1c11b848d044a22d410380930282296405880c08043001c006801d002a126c0058009053a0084000804d000613a403f880106c900860048011002a00c414e80031505007e0208022802b0054003c031003e00240028001047210e410980d7003e007400682390002141c13e8833001210e4109821108ae0044002803d0042089c13f8051004a15542498027150603d4264817300ae23a400385f2804f132c04b4025803e002400082390872032a010c01f000208e421c801d001a141c22b83db002200b402c84a30926122c1fb8cfd0339007e0048011000200f414e8293046e000c0108519039e13c400f402180120a740088003046e0a4c000803d0aae14ec010850305ba2a0c0cd811504120372010c009052600042ab853b0ab600141b780bb005600440048293053a000c0388237003a1254010820712b2154406d824f0ef90086004829d004200f40588011003a256453b8550804300740a5401f8a06) (q (ReplayFast.packedGroup 3 0x14004800f042608e4006800100d5001600180b907ea002405980f70002001c08384e90b6e001400b8cf70416308c19f8045006e29646778067045e1862007c009001703640014009800e000c5db8011000200f4004800b005e2efc05c84e909c20fcc1fa8237069e186450382a504d604f41ec84a88017007400683290013001c0018bb70022000401e83db0012115c0178bbf017213841fa8493047210e411380df14b100260038003176e0044000803d005e176c2ff8002800f006c001800d003a141c0c780b2800700840188011000612cc004801f000e00f400a8a83036a003c00580791392273409289c6802b) (ReplayFast.packedGroup 1 0x14009800700060044000803d001200c45db8237001a02e41fb800b005e0a94137819a801b107c001400980320016001841f0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19003 : (runProg 6 (evenMask 217) (s19003,get4 s19003 0) p19003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19003 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5477 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1431,Z7133,Z1431,Z1431⟩,(R u113 Z2513 113),Z3828⟩,⟨⟨Z611,(R (R Z5635 u90 90) u124 124),Z611,Z611⟩,⟨Z1615,Z7419,Z1615,Z1615⟩,Z2787,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z1027,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1027,Z1027⟩,⟨Z1944,Z7628,Z1944,Z1944⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4978⟩,⟨⟨Z1232,Z6332,Z1232,Z1232⟩,⟨(R u107 Z2234 107),Z7818,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3313 u124 124) u126 126),(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5513 u90 90) u102 102),Z175,Z175⟩,⟨(R Z1488 u30 30),(R Z7215 u74 74),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2556 113),Z3882⟩,⟨⟨(R u16 Z787 16),Z5659,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1666 94),Z7443,(R u94 Z1666 94),(R u94 Z1666 94)⟩,Z2835,(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R Z1094 u69 69),(R (R Z5836 u102 102) u124 124),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2048,Z7651,Z2048,Z2048⟩,Z3057,(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z1306,Z6518,Z1306,Z1306⟩,(R u43 Z2251 43),Z3547,(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z5577,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1575,(R Z7244 u74 74),Z1575,Z1575⟩,Z2647,Z4120⟩,⟨⟨Z968,(R (R Z5707 u62 62) u126 126),Z968,Z968⟩,⟨(R u107 Z1815 107),Z7485,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2865,(R (R Z4716 u62 62) u126 126)⟩,⟨⟨Z1157,(R Z5863 u124 124),Z1157,Z1157⟩,⟨Z2092,Z7692,Z2092,Z2092⟩,(R u109 Z3150 109),Z5042⟩,⟨⟨Z1381,(R Z6751 u74 74),Z1381,Z1381⟩,(R u45 Z2312 45),Z3653,(R (R (R Z5350 u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R (R Z5614 u90 90) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1592,(R Z7283 u74 74),Z1592,Z1592⟩,(R u113 Z2712 113),(R (R (R Z4362 u62 62) u86 86) u126 126)⟩,⟨⟨Z999,Z5757,Z999,Z999⟩,⟨Z1863,Z7570,Z1863,Z1863⟩,Z2888,(R Z4939 u90 90)⟩,⟨⟨Z1187,Z6160,Z1187,Z1187⟩,⟨(R (R Z2203 u74 74) u110 110),Z7754,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,Z3269,Z5207⟩,⟨⟨Z1413,Z6824,Z1413,Z1413⟩,(R u16 Z2455 16),Z3719,(R (R Z5410 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5489 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1445,(R Z7188 u74 74),Z1445,Z1445⟩,(R u113 Z2517 113),Z3854⟩,⟨⟨(R Z616 u80 80),(R (R Z5640 u90 90) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1620,Z7424,Z1620,Z1620⟩,Z2807,Z4532⟩,⟨⟨Z1033,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1033,Z1033⟩,⟨Z2012,Z7633,Z2012,Z2012⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4987 u90 90)⟩,⟨⟨(R u72 Z1237 72),Z6348,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u107 Z2239 107),Z7832,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3337,(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5519 u62 62) u90 90) u126 126),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u94 Z1494 94),(R Z7223 u74 74),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2579 49),Z3886⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5669 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7449,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2839,(R (R (R Z4644 u62 62) u102 102) u126 126)⟩,⟨⟨Z1108,Z5842,Z1108,Z1108⟩,⟨Z2052,Z7666,Z2052,Z2052⟩,Z3070,(R Z5021 u102 102)⟩,⟨⟨Z1315,Z6556,Z1315,Z1315⟩,(R u107 Z2272 107),Z3574,(R (R (R Z5325 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u72 Z389 72),(R (R Z5586 u62 62) u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1580,(R Z7251 u74 74),Z1580,Z1580⟩,Z2661,Z4232⟩,⟨⟨Z985,(R Z5728 u102 102),Z985,Z985⟩,⟨Z1837,Z7502,Z1837,Z1837⟩,Z2869,(R Z4728 u124 124)⟩,⟨⟨Z1163,(R Z5867 u124 124),Z1163,Z1163⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7708,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3232,(R Z5048 u124 124)⟩,⟨⟨Z1387,Z6781,Z1387,Z1387⟩,(R u45 Z2330 45),Z3672,(R (R Z5371 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u107 Z547 107),(R Z5621 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1602,Z7399,Z1602,Z1602⟩,(R u113 Z2719 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z1003,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1003,Z1003⟩,⟨Z1880,Z7584,Z1880,Z1880⟩,Z2892,Z4943⟩,⟨⟨Z1196,(R Z6196 u74 74),Z1196,Z1196⟩,⟨(R u43 Z2212 43),Z7761,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3273,Z5225⟩,⟨⟨Z1419,Z6846,Z1419,Z1419⟩,(R (R Z2484 u80 80) u110 110),Z3735,(R (R (R Z5415 u62 62) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z5500 u86 86) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7192 u74 74),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1647 u30 30),Z7430,(R Z1647 u30 30),(R Z1647 u30 30)⟩,Z2820,Z4572⟩,⟨⟨Z1040,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1040,Z1040⟩,⟨Z2021,Z7641,Z2021,Z2021⟩,(R u43 Z3018 43),Z4991⟩,⟨⟨(R u72 Z1247 72),Z6412,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2243 43),Z7842,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3436,(R Z5287 u102 102)⟩⟩,⟨⟨⟨Z320,Z5542,Z320,Z320⟩,⟨(R u94 Z1501 94),(R Z7228 u74 74),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2605 113),(R Z4064 u86 86)⟩,⟨⟨Z894,(R (R (R Z5685 u62 62) u102 102) u126 126),Z894,Z894⟩,⟨Z1771,Z7466,Z1771,Z1771⟩,Z2852,(R (R Z4688 u62 62) u126 126)⟩,⟨⟨Z1149,(R Z5851 u124 124),Z1149,Z1149⟩,⟨Z2060,Z7680,Z2060,Z2060⟩,Z3076,(R (R Z5027 u62 62) u126 126)⟩,⟨⟨Z1322,Z6620,Z1322,Z1322⟩,(R Z2294 u124 124),Z3589,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R Z5594 u90 90),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1584,(R Z7268 u74 74),Z1584,Z1584⟩,Z2670,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z990,Z5743,Z990,Z990⟩,⟨Z1843,Z7511,Z1843,Z1843⟩,Z2875,Z4923⟩,⟨⟨Z1176,(R (R Z5871 u62 62) u126 126),Z1176,Z1176⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7728,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237,(R (R Z5052 u62 62) u126 126)⟩,⟨⟨Z1397,Z6792,Z1397,Z1397⟩,(R u45 (R u43 Z2393 43) 45),Z3683,(R (R Z5380 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u107 Z556 107),(R (R Z5626 u90 90) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1606,Z7407,Z1606,Z1606⟩,Z2734,(R Z4446 u90 90)⟩,⟨⟨Z1007,(R (R Z5777 u62 62) u126 126),Z1007,Z1007⟩,⟨Z1887,Z7595,Z1887,Z1887⟩,(R u113 Z2934 113),(R Z4949 u124 124)⟩,⟨⟨Z1202,(R Z6228 u74 74),Z1202,Z1202⟩,⟨(R u43 Z2225 43),Z7798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3283,(R Z5235 u90 90)⟩,⟨⟨Z1423,Z6883,Z1423,Z1423⟩,(R u49 Z2505 49),Z3759,(R (R (R Z5440 u86 86) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z139,(R (R (R (R Z5506 u62 62) u86 86) u124 124) u126 126),Z139,Z139⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z7200 u74 74),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R (R Z5650 u62 62) u90 90) u124 124) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1656,Z7436,Z1656,Z1656⟩,Z2828,(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (R (R Z5826 u62 62) u102 102) u126 126),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2043,Z7646,Z2043,Z2043⟩,(R u107 Z3044 107),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R Z1301 u90 90),Z6484,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2247 43),Z7851,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3465,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z335 72),Z5566,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R Z7237 u74 74),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,(R u113 Z2617 113),Z4108⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5701,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1784,Z7478,Z1784,Z1784⟩,Z2858,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z1153,Z5859,Z1153,Z1153⟩,⟨Z2081,Z7685,Z2081,Z2081⟩,(R u45 Z3121 45),(R Z5032 u102 102)⟩,⟨⟨(R Z1333 u30 30),Z6700,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u45 Z2301 45),Z3618,(R Z5346 u90 90)⟩⟩,⟨⟨⟨Z474,(R Z5601 u90 90),Z474,Z474⟩,⟨Z1588,(R Z7277 u74 74),Z1588,Z1588⟩,(R Z2678 u124 124),Z4274⟩,⟨⟨Z994,(R (R (R Z5750 u62 62) u124 124) u126 126),Z994,Z994⟩,⟨Z1853,Z7527,Z1853,Z1853⟩,Z2880,Z4932⟩,⟨⟨Z1181,Z5984,Z1181,Z1181⟩,⟨Z2177,Z7746,Z2177,Z2177⟩,Z3261,Z5194⟩,⟨⟨Z1409,Z6806,Z1409,Z1409⟩,(R u109 (R u107 Z2419 107) 109),Z3708,(R Z5393 u102 102)⟩⟩,⟨⟨⟨(R u16 Z576 16),(R (R (R (R Z5630 u62 62) u90 90) u102 102) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1611,Z7412,Z1611,Z1611⟩,(R (R Z2783 u86 86) u102 102),(R Z4466 u90 90)⟩,⟨⟨Z1018,Z5782,Z1018,Z1018⟩,⟨(R u45 Z1898 45),Z7611,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2949,Z4968⟩,⟨⟨Z1214,Z6304,Z1214,Z1214⟩,⟨(R u107 Z2229 107),Z7814,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3300,(R (R (R Z5245 u62 62) u90 90) u126 126)⟩,⟨⟨Z1427,Z7081,Z1427,Z1427⟩,(R u113 Z2509 113),Z3763,(R (R (R Z5452 u62 62) u86 86) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5478 u86 86) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1432,Z7165,Z1432,Z1432⟩,(R u113 Z2514 113),Z3829⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R (R Z5636 u62 62) u90 90) u126 126),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1616,Z7421,Z1616,Z1616⟩,Z2795,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z1028,(R Z5787 u124 124),Z1028,Z1028⟩,⟨Z1964,Z7629,Z1964,Z1964⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4979 u90 90)⟩,⟨⟨(R u72 Z1233 72),Z6336,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u107 Z2236 107),Z7823,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3314 u126 126),Z5268⟩⟩,⟨⟨⟨Z176,(R Z5515 u90 90),Z176,Z176⟩,⟨(R Z1489 u30 30),(R Z7216 u74 74),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2557 113),Z3883⟩,⟨⟨(R u16 Z796 16),(R (R Z5661 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1669,Z7445,Z1669,Z1669⟩,Z2836,(R Z4624 u102 102)⟩,⟨⟨Z1096,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1096,Z1096⟩,⟨Z2049,Z7663,Z2049,Z2049⟩,Z3063,(R Z5013 u102 102)⟩,⟨⟨Z1309,Z6532,Z1309,Z1309⟩,(R u43 Z2252 43),Z3563,(R (R (R Z5310 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R Z5579 u62 62) u126 126),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1576,(R Z7246 u74 74),Z1576,Z1576⟩,Z2648,(R Z4202 u90 90)⟩,⟨⟨Z971,Z5713,Z971,Z971⟩,⟨(R u107 Z1819 107),Z7488,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2866,Z4720⟩,⟨⟨Z1158,(R (R Z5864 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u72 Z2093 72),Z7693,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u109 Z3151 109),(R Z5044 u124 124)⟩,⟨⟨Z1382,(R Z6760 u74 74),Z1382,Z1382⟩,(R u109 Z2323 109),Z3654,(R (R Z5361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R (R (R Z5615 u62 62) u90 90) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1599,(R Z7288 u74 74),Z1599,Z1599⟩,(R u113 Z2713 113),(R (R (R Z4364 u62 62) u86 86) u126 126)⟩,⟨⟨Z1000,(R (R Z5759 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1873,Z7576,Z1873,Z1873⟩,Z2889,Z4940⟩,⟨⟨Z1192,(R Z6174 u74 74),Z1192,Z1192⟩,⟨(R (R Z2204 u74 74) u110 110),Z7755,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,Z3270,(R Z5217 u86 86)⟩,⟨⟨Z1414,Z6827,Z1414,Z1414⟩,Z2456,Z3721,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5492 u62 62) u86 86) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1447,(R Z7189 u74 74),Z1447,Z1447⟩,(R u113 Z2518 113),Z3858⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R (R Z5641 u62 62) u90 90) u126 126),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1625,Z7426,Z1625,Z1625⟩,Z2815,Z4536⟩,⟨⟨Z1035,(R (R Z5805 u62 62) u126 126),Z1035,Z1035⟩,⟨Z2017,Z7635,Z2017,Z2017⟩,Z2999,(R (R Z4988 u90 90) u124 124)⟩,⟨⟨(R u72 Z1244 72),Z6356,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2240 107),Z7833,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3339,Z5280⟩⟩,⟨⟨⟨Z187,Z5527,Z187,Z187⟩,⟨(R u94 Z1496 94),(R Z7225 u74 74),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u113 Z2602 113),Z4056⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5670 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7451,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2840,(R (R Z4666 u62 62) u126 126)⟩,⟨⟨(R (R Z1120 u6 6) u30 30),(R (R Z5845 u62 62) u126 126),(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,⟨Z2054,Z7672,Z2054,Z2054⟩,Z3073,Z5022⟩,⟨⟨Z1316,Z6564,Z1316,Z1316⟩,(R u107 Z2273 107),Z3575,Z5329⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z5588 u90 90),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1581,(R Z7253 u74 74),Z1581,Z1581⟩,Z2664,Z4236⟩,⟨⟨Z986,(R (R (R Z5730 u62 62) u102 102) u126 126),Z986,Z986⟩,⟨Z1838,Z7504,Z1838,Z1838⟩,Z2870,(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z1164,(R (R Z5868 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7710,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3234,(R (R Z5049 u62 62) u126 126)⟩,⟨⟨Z1388,Z6788,Z1388,Z1388⟩,(R u45 Z2331 45),Z3674,Z5372⟩⟩,⟨⟨⟨(R u107 Z548 107),(R (R Z5622 u90 90) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1603,Z7400,Z1603,Z1603⟩,(R u113 Z2720 113),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨Z1004,Z5769,Z1004,Z1004⟩,⟨Z1884,Z7586,Z1884,Z1884⟩,(R u113 Z2921 113),(R Z4944 u102 102)⟩,⟨⟨Z1197,(R Z6218 u74 74),Z1197,Z1197⟩,⟨(R u43 Z2213 43),Z7764,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3274,Z5226⟩,⟨⟨Z1420,Z6847,Z1420,Z1420⟩,(R (R Z2485 u80 80) u110 110),Z3737,(R (R Z5417 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R (R Z5501 u62 62) u86 86) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7194 u74 74),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2549 113),Z3862⟩,⟨⟨Z750,(R Z5646 u90 90),Z750,Z750⟩,⟨(R u94 Z1652 94),Z7432,(R u94 Z1652 94),(R u94 Z1652 94)⟩,Z2821,Z4576⟩,⟨⟨Z1041,(R Z5815 u124 124),Z1041,Z1041⟩,⟨Z2022,Z7642,Z2022,Z2022⟩,(R u107 Z3037 107),Z4992⟩,⟨⟨Z1255,Z6456,Z1255,Z1255⟩,⟨(R u43 Z2244 43),Z7844,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3439,(R (R (R Z5290 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z5549 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1503,(R Z7232 u74 74),Z1503,Z1503⟩,(R u113 Z2612 113),(R Z4070 u90 90)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R Z5696 u62 62) u126 126),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R (R Z1779 u66 66) u102 102),Z7467,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,Z2853,Z4696⟩,⟨⟨Z1150,(R (R Z5852 u62 62) u126 126),Z1150,Z1150⟩,⟨Z2061,Z7681,Z2061,Z2061⟩,Z3077,Z5028⟩,⟨⟨Z1323,Z6648,Z1323,Z1323⟩,(R u45 Z2297 45),Z3591,(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5595 u90 90) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1585,(R Z7270 u74 74),Z1585,Z1585⟩,Z2673,Z4260⟩,⟨⟨Z991,(R (R Z5745 u62 62) u126 126),Z991,Z991⟩,⟨Z1847,Z7520,Z1847,Z1847⟩,Z2876,(R Z4924 u90 90)⟩,⟨⟨Z1177,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1177,Z1177⟩,⟨Z2155,Z7729,Z2155,Z2155⟩,Z3241,(R (R (R Z5054 u62 62) u124 124) u126 126)⟩,⟨⟨Z1401,Z6794,Z1401,Z1401⟩,(R u45 (R u43 Z2394 43) 45),Z3684,(R Z5382 u102 102)⟩⟩,⟨⟨⟨(R u107 Z557 107),(R (R Z5627 u90 90) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1607,Z7409,Z1607,Z1607⟩,Z2750,(R Z4456 u90 90)⟩,⟨⟨Z1008,Z5779,Z1008,Z1008⟩,⟨Z1888,Z7596,Z1888,Z1888⟩,(R u113 Z2937 113),(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z1203,(R Z6232 u74 74),Z1203,Z1203⟩,⟨(R u107 Z2226 107),Z7799,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3284,(R Z5236 u90 90)⟩,⟨⟨Z1424,(R Z7049 u74 74),Z1424,Z1424⟩,(R u113 Z2506 113),Z3760,(R (R (R (R Z5441 u62 62) u86 86) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z5508 u62 62) u86 86) u126 126),Z141,Z141⟩,⟨Z1466,(R Z7201 u74 74),Z1466,Z1466⟩,(R u113 Z2553 113),Z3875⟩,⟨⟨(R Z776 u77 77),(R (R Z5651 u90 90) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1658,Z7438,Z1658,Z1658⟩,Z2831,Z4588⟩,⟨⟨(R Z1090 u86 86),(R (R (R Z5830 u62 62) u102 102) u126 126),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2044,Z7647,Z2044,Z2044⟩,(R u107 Z3045 107),Z5001⟩,⟨⟨(R Z1302 u90 90),Z6492,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2248 43),Z7852,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3498,(R Z5304 u124 124)⟩⟩,⟨⟨⟨(R u72 Z336 72),Z5573,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1572,(R Z7238 u74 74),Z1572,Z1572⟩,Z2628,(R Z4112 u124 124)⟩,⟨⟨Z941,(R (R Z5703 u62 62) u126 126),Z941,Z941⟩,⟨(R u43 Z1789 43),Z7479,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2859,(R (R Z4713 u62 62) u126 126)⟩,⟨⟨Z1154,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1154,Z1154⟩,⟨(R u72 Z2082 72),Z7687,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u109 Z3143 109),(R (R Z5033 u102 102) u124 124)⟩,⟨⟨Z1360,Z6710,Z1360,Z1360⟩,(R u45 Z2307 45),Z3619,(R Z5347 u90 90)⟩⟩,⟨⟨⟨Z475,(R (R (R Z5606 u62 62) u90 90) u126 126),Z475,Z475⟩,⟨Z1589,(R Z7279 u74 74),Z1589,Z1589⟩,(R Z2679 u124 124),Z4280⟩,⟨⟨Z995,(R (R Z5752 u62 62) u126 126),Z995,Z995⟩,⟨Z1856,Z7530,Z1856,Z1856⟩,Z2882,Z4933⟩,⟨⟨Z1183,Z5992,Z1183,Z1183⟩,⟨Z2178,Z7749,Z2178,Z2178⟩,Z3262,Z5197⟩,⟨⟨Z1410,Z6808,Z1410,Z1410⟩,(R u109 (R u107 Z2420 107) 109),Z3712,(R (R (R Z5395 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u16 Z577 16),(R (R Z5631 u90 90) u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1612,Z7413,Z1612,Z1612⟩,(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z4468 u90 90)⟩,⟨⟨Z1023,(R Z5783 u124 124),Z1023,Z1023⟩,⟨(R u45 Z1899 45),Z7617,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2960,Z4973⟩,⟨⟨Z1216,Z6306,Z1216,Z1216⟩,⟨(R u107 Z2230 107),Z7815,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3310,Z5253⟩,⟨⟨Z1428,Z7106,Z1428,Z1428⟩,(R u113 Z2510 113),Z3764,(R Z5459 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5479 u62 62) u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1433,Z7168,Z1433,Z1433⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R Z5637 u90 90),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1617,Z7422,Z1617,Z1617⟩,Z2796,Z4516⟩,⟨⟨Z1029,(R (R Z5788 u62 62) u126 126),Z1029,Z1029⟩,⟨(R Z1965 u6 6),Z7630,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R (R Z2996 u90 90) u124 124),(R Z4980 u90 90)⟩,⟨⟨(R u72 Z1235 72),Z6342,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u107 Z2237 107),Z7824,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3316 u124 124) u126 126),(R Z5269 u102 102)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5516 u90 90),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1490 u30 30),(R Z7217 u74 74),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2558 113),Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5663,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1676 u80 80),Z7447,(R Z1676 u80 80),(R Z1676 u80 80)⟩,Z2837,(R Z4628 u102 102)⟩,⟨⟨Z1099,Z5839,Z1099,Z1099⟩,⟨Z2050,Z7664,Z2050,Z2050⟩,Z3065,(R Z5018 u124 124)⟩,⟨⟨Z1310,Z6552,Z1310,Z1310⟩,(R u107 Z2269 107),Z3570,(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z5580,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1578,(R Z7247 u74 74),Z1578,Z1578⟩,Z2653,(R Z4204 u90 90)⟩,⟨⟨Z983,(R Z5717 u102 102),Z983,Z983⟩,⟨(R u107 Z1828 107),Z7489,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2867,(R (R (R Z4722 u62 62) u124 124) u126 126)⟩,⟨⟨Z1161,Z5865,Z1161,Z1161⟩,⟨(R u72 Z2094 72),Z7695,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z3153 u126 126),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z1383,Z6779,Z1383,Z1383⟩,(R u109 Z2325 109),Z3656,Z5362⟩⟩,⟨⟨⟨(R u107 Z542 107),(R (R Z5617 u90 90) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1600,(R Z7289 u74 74),Z1600,Z1600⟩,(R u113 Z2714 113),(R Z4372 u90 90)⟩,⟨⟨Z1001,Z5760,Z1001,Z1001⟩,⟨Z1876,Z7577,Z1876,Z1876⟩,Z2890,Z4941⟩,⟨⟨Z1193,(R Z6176 u74 74),Z1193,Z1193⟩,⟨(R (R Z2206 u74 74) u110 110),Z7757,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,Z3271,(R (R (R Z5220 u62 62) u86 86) u126 126)⟩,⟨⟨Z1416,Z6828,Z1416,Z1416⟩,(R Z2482 u110 110),Z3722,(R (R Z5413 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z5497 u62 62) u86 86) u126 126),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1456,(R Z7190 u74 74),Z1456,Z1456⟩,(R u113 Z2519 113),Z3859⟩,⟨⟨(R u45 Z634 45),(R Z5642 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u16 Z1633 16),Z7428,(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2817,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z1036,(R (R Z5809 u62 62) u126 126),Z1036,Z1036⟩,⟨Z2018,Z7638,Z2018,Z2018⟩,(R u43 Z3005 43),(R (R (R Z4989 u62 62) u90 90) u126 126)⟩,⟨⟨Z1245,Z6364,Z1245,Z1245⟩,⟨(R u107 Z2241 107),Z7838,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3432,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z5530 u62 62) u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u94 Z1497 94),(R Z7226 u74 74),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2603 113),Z4058⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z7452,Z1731,Z1731⟩,Z2847,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(R (R Z5848 u62 62) u126 126),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨Z2055,Z7676,Z2055,Z2055⟩,Z3074,Z5023⟩,⟨⟨Z1317,Z6614,Z1317,Z1317⟩,(R u107 Z2275 107),Z3578,(R (R Z5338 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z5589 u90 90),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1582,(R Z7255 u74 74),Z1582,Z1582⟩,Z2666,(R Z4244 u124 124)⟩,⟨⟨Z988,(R (R Z5736 u62 62) u126 126),Z988,Z988⟩,⟨Z1840,Z7507,Z1840,Z1840⟩,Z2871,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z1166,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7711,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3235,Z5050⟩,⟨⟨Z1389,Z6789,Z1389,Z1389⟩,(R u45 Z2334 45),Z3675,Z5378⟩⟩,⟨⟨⟨(R u107 Z551 107),(R (R (R Z5623 u62 62) u90 90) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z7401,Z1604,Z1604⟩,(R u113 Z2725 113),Z4420⟩,⟨⟨Z1005,(R (R Z5772 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1885,Z7587,Z1885,Z1885⟩,(R u113 Z2924 113),Z4946⟩,⟨⟨Z1198,(R Z6220 u74 74),Z1198,Z1198⟩,⟨(R u43 Z2222 43),Z7765,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3281,Z5230⟩,⟨⟨Z1421,Z6856,Z1421,Z1421⟩,(R Z2486 u80 80),Z3756,(R Z5426 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z5503 u86 86) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7196 u74 74),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2550 113),Z3863⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5647 u90 90) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u94 Z1653 94),Z7433,(R u94 Z1653 94),(R u94 Z1653 94)⟩,Z2822,(R Z4580 u124 124)⟩,⟨⟨Z1042,(R (R Z5816 u62 62) u126 126),Z1042,Z1042⟩,⟨Z2025,Z7644,Z2025,Z2025⟩,(R u107 Z3041 107),Z4998⟩,⟨⟨Z1292,Z6464,Z1292,Z1292⟩,⟨(R u43 Z2245 43),Z7845,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3463,Z5293⟩⟩,⟨⟨⟨(R u72 Z332 72),Z5558,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1518 u77 77),(R Z7234 u74 74),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u113 Z2614 113),Z4076⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5698,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R Z1780 u66 66) u102 102),Z7475,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,Z2855,(R Z4700 u124 124)⟩,⟨⟨Z1151,(R (R Z5855 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2063,Z7683,Z2063,Z2063⟩,Z3078,(R Z5029 u102 102)⟩,⟨⟨Z1327,Z6694,Z1327,Z1327⟩,(R u45 Z2299 45),Z3614,(R Z5343 u90 90)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(R (R (R Z5596 u62 62) u90 90) u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1586,(R Z7271 u74 74),Z1586,Z1586⟩,(R Z2675 u124 124),(R Z4262 u90 90)⟩,⟨⟨Z992,Z5746,Z992,Z992⟩,⟨Z1849,Z7525,Z1849,Z1849⟩,Z2877,Z4927⟩,⟨⟨Z1178,(R Z5964 u74 74),Z1178,Z1178⟩,⟨Z2175,Z7732,Z2175,Z2175⟩,Z3258,(R Z5055 u124 124)⟩,⟨⟨Z1407,Z6801,Z1407,Z1407⟩,(R u45 (R u43 Z2395 43) 45),Z3686,Z5385⟩⟩,⟨⟨⟨(R u107 Z558 107),(R (R Z5628 u90 90) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z7410,Z1608,Z1608⟩,(R (R Z2781 u102 102) u126 126),(R (R (R Z4462 u62 62) u90 90) u126 126)⟩,⟨⟨Z1016,(R Z5780 u124 124),Z1016,Z1016⟩,⟨Z1889,Z7608,Z1889,Z1889⟩,Z2942,(R (R Z4963 u86 86) u124 124)⟩,⟨⟨Z1205,Z6296,Z1205,Z1205⟩,⟨(R u107 Z2227 107),Z7810,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3298,(R (R Z5239 u90 90) u102 102)⟩,⟨⟨Z1425,Z7078,Z1425,Z1425⟩,(R u113 Z2507 113),Z3761,(R Z5449 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5509 u90 90),Z161,Z161⟩,⟨Z1477,(R Z7204 u74 74),Z1477,Z1477⟩,(R u113 Z2554 113),Z3880⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5652 u62 62) u90 90) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1662 94),Z7440,(R u94 Z1662 94),(R u94 Z1662 94)⟩,Z2833,(R Z4592 u102 102)⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R (R Z5833 u62 62) u102 102) u126 126),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2046,Z7648,Z2046,Z2046⟩,(R Z3047 u124 124),Z5003⟩,⟨⟨(R Z1304 u90 90),Z6502,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2249 43),Z3528,(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨Z345,(R (R Z5575 u62 62) u126 126),Z345,Z345⟩,⟨Z1573,(R Z7240 u74 74),Z1573,Z1573⟩,Z2645,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z959,Z5704,Z959,Z959⟩,⟨(R u43 Z1792 43),Z7481,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2861,(R (R Z4714 u62 62) u126 126)⟩,⟨⟨Z1155,(R Z5861 u124 124),Z1155,Z1155⟩,⟨(R u72 Z2084 72),Z7689,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u109 Z3145 109),(R (R (R Z5034 u62 62) u102 102) u126 126)⟩,⟨⟨Z1361,Z6712,Z1361,Z1361⟩,(R u45 Z2309 45),Z3620,(R Z5348 u90 90)⟩⟩,⟨⟨⟨Z512,(R Z5608 u90 90),Z512,Z512⟩,⟨Z1590,(R Z7281 u74 74),Z1590,Z1590⟩,(R Z2680 u124 124),(R (R Z4308 u62 62) u126 126)⟩,⟨⟨Z996,Z5754,Z996,Z996⟩,⟨Z1858,Z7567,Z1858,Z1858⟩,Z2883,(R Z4934 u124 124)⟩,⟨⟨Z1184,Z6124,Z1184,Z1184⟩,⟨Z2179,Z7750,Z2179,Z2179⟩,Z3263,Z5204⟩,⟨⟨Z1411,Z6816,Z1411,Z1411⟩,(R u109 (R u107 Z2421 107) 109),Z3715,(R (R Z5406 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u16 Z582 16),(R Z5632 u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1613,Z7415,Z1613,Z1613⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),Z4480⟩,⟨⟨Z1025,(R (R Z5784 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u109 Z1930 109),Z7621,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2962,Z4975⟩,⟨⟨Z1219,Z6308,Z1219,Z1219⟩,⟨(R u107 Z2232 107),Z7816,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3311 u124 124) u126 126),(R (R Z5256 u62 62) u126 126)⟩,⟨⟨Z1429,Z7110,Z1429,Z1429⟩,(R u113 Z2511 113),Z3773,(R (R (R Z5462 u62 62) u86 86) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5486 u62 62) u86 86) u102 102) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1444,Z7169,Z1444,Z1444⟩,(R u113 Z2516 113),Z3831⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z5638 u90 90),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1618,Z7423,Z1618,Z1618⟩,Z2797,Z4520⟩,⟨⟨Z1030,(R Z5792 u102 102),Z1030,Z1030⟩,⟨(R Z1967 u6 6),Z7632,(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R (R Z2997 u90 90) u126 126),(R Z4981 u90 90)⟩,⟨⟨Z1236,Z6344,Z1236,Z1236⟩,⟨(R u107 Z2238 107),Z7829,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3325,(R Z5274 u124 124)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5518 u90 90) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u94 Z1493 94),(R Z7219 u74 74),(R u94 Z1493 94),(R u94 Z1493 94)⟩,Z2574,Z3885⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7448,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2838,(R Z4632 u102 102)⟩,⟨⟨Z1102,(R (R Z5841 u62 62) u126 126),Z1102,Z1102⟩,⟨Z2051,Z7665,Z2051,Z2051⟩,Z3067,(R (R Z5019 u62 62) u126 126)⟩,⟨⟨Z1311,Z6554,Z1311,Z1311⟩,(R u107 Z2270 107),Z3572,(R (R Z5324 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1579,(R Z7249 u74 74),Z1579,Z1579⟩,Z2654,Z4216⟩,⟨⟨Z984,(R (R Z5723 u62 62) u126 126),Z984,Z984⟩,⟨Z1833,Z7499,Z1833,Z1833⟩,Z2868,(R (R (R Z4724 u62 62) u124 124) u126 126)⟩,⟨⟨Z1162,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1162,Z1162⟩,⟨(R u72 Z2095 72),Z7696,(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z3211,Z5047⟩,⟨⟨Z1385,Z6780,Z1385,Z1385⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3671,Z5368⟩⟩,⟨⟨⟨(R u107 Z545 107),(R Z5620 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,(R Z7292 u74 74),Z1601,Z1601⟩,(R u113 Z2718 113),Z4408⟩,⟨⟨Z1002,(R Z5763 u102 102),Z1002,Z1002⟩,⟨Z1879,Z7578,Z1879,Z1879⟩,Z2891,Z4942⟩,⟨⟨Z1195,(R Z6188 u74 74),Z1195,Z1195⟩,⟨(R u43 Z2211 43),Z7759,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3272,(R Z5222 u90 90)⟩,⟨⟨Z1417,Z6844,Z1417,Z1417⟩,(R (R Z2483 u80 80) u110 110),Z3733,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5499 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1460 u90 90),(R Z7191 u74 74),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2520 113),Z3860⟩,⟨⟨Z724,(R (R Z5644 u90 90) u124 124),Z724,Z724⟩,⟨(R u16 Z1635 16),Z7429,(R u16 Z1635 16),(R u16 Z1635 16)⟩,Z2818,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z1037,(R (R Z5812 u62 62) u126 126),Z1037,Z1037⟩,⟨Z2020,Z7639,Z2020,Z2020⟩,(R u43 Z3009 43),(R Z4990 u90 90)⟩,⟨⟨(R u72 Z1246 72),Z6372,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2242,Z7839,Z2242,Z2242⟩,Z3434,Z5284⟩⟩,⟨⟨⟨Z300,Z5537,Z300,Z300⟩,⟨(R u94 Z1499 94),(R Z7227 u74 74),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u113 Z2604 113),Z4060⟩,⟨⟨Z883,(R (R Z5678 u62 62) u126 126),Z883,Z883⟩,⟨Z1742,Z7464,Z1742,Z1742⟩,Z2851,(R (R Z4686 u62 62) u126 126)⟩,⟨⟨Z1148,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1148,Z1148⟩,⟨Z2057,Z7678,Z2057,Z2057⟩,Z3075,(R Z5026 u124 124)⟩,⟨⟨Z1321,Z6616,Z1321,Z1321⟩,(R u107 Z2277 107),Z3579,Z5339⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5592 u90 90),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1583,(R Z7256 u74 74),Z1583,Z1583⟩,Z2667,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z989,(R (R Z5741 u62 62) u126 126),Z989,Z989⟩,⟨Z1841,Z7510,Z1841,Z1841⟩,Z2873,Z4921⟩,⟨⟨Z1168,(R Z5870 u124 124),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7721,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3236,(R Z5051 u124 124)⟩,⟨⟨Z1393,Z6791,Z1393,Z1393⟩,(R u45 (R u43 Z2383 43) 45),Z3680,(R Z5379 u124 124)⟩⟩,⟨⟨⟨(R u107 Z554 107),(R (R Z5625 u90 90) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,Z7406,Z1605,Z1605⟩,(R u113 Z2726 113),(R Z4424 u90 90)⟩,⟨⟨Z1006,Z5775,Z1006,Z1006⟩,⟨Z1886,Z7593,Z1886,Z1886⟩,(R u113 Z2928 113),Z4948⟩,⟨⟨Z1199,(R Z6227 u74 74),Z1199,Z1199⟩,⟨(R u43 Z2224 43),Z7768,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3282,(R (R Z5233 u62 62) u126 126)⟩,⟨⟨Z1422,Z6880,Z1422,Z1422⟩,(R u49 Z2490 49),Z3758,(R (R (R Z5429 u62 62) u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R (R Z5504 u62 62) u86 86) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1464 u124 124),(R Z7198 u74 74),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2551 113),Z3864⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5648 u62 62) u90 90) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u94 Z1655 94),Z7434,(R u94 Z1655 94),(R u94 Z1655 94)⟩,Z2823,(R (R Z4582 u62 62) u126 126)⟩,⟨⟨Z1044,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1044,Z1044⟩,⟨Z2038,Z7645,Z2038,Z2038⟩,(R u107 Z3042 107),(R Z4999 u124 124)⟩,⟨⟨Z1296,Z6476,Z1296,Z1296⟩,⟨(R u43 Z2246 43),Z7850,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3464,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R (R Z5564 u62 62) u102 102) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z7236 u74 74),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R u113 Z2616 113),(R Z4092 u102 102)⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z5700 u62 62) u126 126),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1782 u66 66) u102 102),Z7477,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,Z2856,(R (R Z4702 u62 62) u126 126)⟩,⟨⟨Z1152,(R (R Z5858 u62 62) u126 126),Z1152,Z1152⟩,⟨Z2066,Z7684,Z2066,Z2066⟩,Z3105,(R Z5031 u102 102)⟩,⟨⟨(R Z1330 u30 30),Z6698,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 Z2300 45),Z3616,(R (R Z5344 u90 90) u102 102)⟩⟩,⟨⟨⟨Z463,(R Z5597 u90 90),Z463,Z463⟩,⟨Z1587,(R Z7274 u74 74),Z1587,Z1587⟩,(R Z2676 u124 124),Z4268⟩,⟨⟨Z993,(R (R Z5748 u62 62) u126 126),Z993,Z993⟩,⟨Z1850,Z7526,Z1850,Z1850⟩,Z2879,Z4928⟩,⟨⟨Z1180,Z5972,Z1180,Z1180⟩,⟨Z2176,Z7744,Z2176,Z2176⟩,Z3260,(R (R Z5056 u62 62) u126 126)⟩,⟨⟨Z1408,Z6805,Z1408,Z1408⟩,(R u109 (R u107 Z2409 107) 109),Z3707,(R (R Z5388 u62 62) u126 126)⟩⟩,⟨⟨⟨Z565,(R (R (R Z5629 u90 90) u102 102) u124 124),Z565,Z565⟩,⟨Z1610,Z7411,Z1610,Z1610⟩,(R (R Z2782 u86 86) u126 126),(R (R (R Z4464 u62 62) u90 90) u126 126)⟩,⟨⟨Z1017,(R (R Z5781 u62 62) u126 126),Z1017,Z1017⟩,⟨(R u45 Z1892 45),Z7610,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2946,(R (R (R Z4964 u62 62) u86 86) u126 126)⟩,⟨⟨Z1210,Z6300,Z1210,Z1210⟩,⟨(R u107 Z2228 107),Z7813,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3299,(R Z5243 u90 90)⟩,⟨⟨Z1426,Z7080,Z1426,Z1426⟩,(R u113 Z2508 113),Z3762,(R (R Z5451 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z172 72),(R Z5512 u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1487 u30 30),(R Z7213 u74 74),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2555 113),Z3881⟩,⟨⟨(R u16 Z784 16),Z5658,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1664 94),Z7442,(R u94 Z1664 94),(R u94 Z1664 94)⟩,Z2834,Z4596⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2047,Z7650,Z2047,Z2047⟩,Z3053,(R Z5009 u124 124)⟩,⟨⟨(R Z1305 u90 90),Z6504,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2250 43),Z3545,Z5306⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5576,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1574,(R Z7242 u74 74),Z1574,Z1574⟩,Z2646,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z967,(R (R (R Z5705 u62 62) u124 124) u126 126),Z967,Z967⟩,⟨(R u43 Z1793 43),Z7484,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2864,(R (R Z4715 u62 62) u126 126)⟩,⟨⟨Z1156,(R (R Z5862 u62 62) u126 126),Z1156,Z1156⟩,⟨(R u72 Z2085 72),Z7691,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u109 Z3147 109),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z1371,(R Z6749 u74 74),Z1371,Z1371⟩,(R u45 Z2311 45),Z3652,(R (R Z5349 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z5613 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1591,(R Z7282 u74 74),Z1591,Z1591⟩,(R u113 Z2708 113),Z4312⟩,⟨⟨Z998,Z5756,Z998,Z998⟩,⟨Z1862,Z7568,Z1862,Z1862⟩,Z2884,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z1186,Z6140,Z1186,Z1186⟩,⟨(R Z2202 u110 110),Z7753,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3264,(R (R Z5206 u62 62) u126 126)⟩,⟨⟨Z1412,Z6819,Z1412,Z1412⟩,Z2435,Z3716,Z5408⟩⟩,⟨⟨⟨Z589,(R Z5633 u90 90),Z589,Z589⟩,⟨Z1614,Z7417,Z1614,Z1614⟩,(R (R (R Z2786 u86 86) u102 102) u126 126),Z4492⟩,⟨⟨Z1026,Z5785,Z1026,Z1026⟩,⟨(R (R Z1939 u69 69) u102 102),Z7623,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4977 u62 62) u126 126)⟩,⟨⟨(R Z1226 u8 8),Z6312,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u107 Z2233 107),Z7817,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3312 u124 124) u126 126),Z5263⟩,⟨⟨Z1430,Z7116,Z1430,Z1430⟩,(R u113 Z2512 113),Z3795,(R (R (R Z5471 u62 62) u86 86) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19003 ok19003)
