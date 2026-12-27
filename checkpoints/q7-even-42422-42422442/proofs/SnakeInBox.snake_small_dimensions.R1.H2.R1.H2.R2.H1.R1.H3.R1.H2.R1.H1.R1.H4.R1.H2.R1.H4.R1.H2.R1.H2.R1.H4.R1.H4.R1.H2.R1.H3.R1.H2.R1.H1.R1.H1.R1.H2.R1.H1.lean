import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203773452463) (lf 738678309751390228) (lf 57349)) (node (lf 10330573011789929414664) (lf 3309929) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92484965266054652776169490) (lf 102258876825628) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085556937) (lf 15033401440) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 22541666230281) (lf 17114816755) (lf 1098981673909780540) (lf 22541666230281)) (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 103916399648939) (lf 1144001175227432990) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 116012436684880) (lf 6510288921) (lf 6510288921))) (node (node (lf 918813498284261508) (lf 3277077) (lf 8707800044979138199594) (lf 918813498284261508)) (node (lf 1400875) (lf 1143993478645252112) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 139649654702126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1044951125180874820) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 97317584773261) (lf 3309885) (lf 97317584773261) (lf 97317584773261)) (node (lf 8707709976289488486540) (lf 927825091357048856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1008908579434659898) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 10738565132) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1204363) (lf 64329148440629) (lf 6936768486617095995412) (lf 1204363)) (node (lf 2080612379) (lf 3449251) (lf 2080612379) (lf 2080612379)) (node (lf 33538661834789) (lf 954873077803057180) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 950367282642059272) (lf 1744981) (lf 1744981))) (node (node (lf 92919001325701) (lf 8523800687) (lf 9002803831672416895012) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 109962102112320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311925) (lf 7822338313941447966760) (lf 68723839311925) (lf 68723839311925)) (node (lf 761931) (lf 1071972720797663268) (lf 761931) (lf 761931))) (node (node (lf 96216999387275) (lf 3440927) (lf 9003074054247129382960) (lf 96216999387275)) (node (lf 6862972516324592599178) (lf 7527109330774125920272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 954862085371232308) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 6051198663690790535176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3293511) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510375) (lf 136349643374616) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 112158508154944) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020816129425608) (lf 93467883945996) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 4630814725) (lf 1103514964915290292) (lf 11007164452) (lf 4630814725)) (node (lf 10478164998020038606860) (lf 10939924496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 134702322573477) (lf 17046683676) (lf 134702322573477) (lf 134702322573477)) (node (lf 778329) (lf 950349690858405902) (lf 778329) (lf 778329))) (node (node (lf 5033517067) (lf 3162371) (lf 6494019617145101828134) (lf 5033517067)) (node (lf 6715398561535624495238) (lf 13691805772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12550791327) (lf 7822338316140471222316) (lf 12550791327) (lf 12550791327)) (node (lf 1826971) (lf 950362887279837232) (lf 1826971) (lf 1826971))) (node (node (lf 7600842271574581174410) (lf 3195179) (lf 134154378182736) (lf 7600842271574581174410)) (node (lf 33538393350181) (lf 136349106503696) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 112162400469046) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 837761893560287260) (lf 11745419407) (lf 11745419407)) (node (lf 100949364644900102929432590) (lf 17046683712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 7674692288364302270476) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 79187223900077411688054791) (lf 2039929) (lf 936845490254381104) (lf 79187223900077411688054791)) (node (lf 88521357598865) (lf 13087244316) (lf 88521357598865) (lf 88521357598865)) (node (lf 12282388647) (lf 927828389891932190) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 14161182740) (lf 1728711) (lf 1728711))) (node (node (lf 42333143965709) (lf 3178765) (lf 7674728331454972461094) (lf 42333143965709)) (node (lf 97318121824421) (lf 1597564) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 927837185984954414) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 14161510460) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389090457605750796) (lf 3391797) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1008908577555349562) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 9002857859474782650376) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080563219) (lf 3318163) (lf 2080563219) (lf 2080563219)) (node (lf 11215908654132681343016) (lf 11677319196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523156041) (lf 1008918475039309900) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307833233612) (lf 6494001589552452780046) (lf 130307833233612) (lf 130307833233612))))) (node (node (node (node (lf 155655) (lf 1076488969238724782) (lf 801728704534691860) (lf 155655)) (node (lf 84122774184073) (lf 3244397) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816619602099) (lf 12482723868) (lf 102816619602099) (lf 102816619602099)) (node (lf 1008921229322191048) (lf 139654620758136) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 79790579942186610048679940) (lf 16846250171) (lf 91270471270436) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 107214464319540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 95668786282536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 130856044986478) (lf 15101272277) (lf 15101272277))) (node (node (lf 918828891648401540) (lf 3424537) (lf 129754184122416) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 92368640737296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 102266661453876) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 1071972723750453328) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114909770817673) (lf 3408193) (lf 114909770817673) (lf 114909770817673)) (node (lf 26941189349415) (lf 1116976278525181976) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323595) (lf 1116994970491748410) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 6272631652368769122316) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 1597587) (lf 68727329169461) (lf 6936777493816350752788) (lf 1597587)) (node (lf 3959676955) (lf 3375485) (lf 3959676955) (lf 3959676955)) (node (lf 64324987412517) (lf 13690830876) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 1098994316682887176) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110512261177481) (lf 17114783983) (lf 103365099356196) (lf 110512261177481)) (node (lf 30239724216359) (lf 123156241842240) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810909) (lf 116559507521576) (lf 68723570810909) (lf 68723570810909)) (node (lf 680011) (lf 14161330214) (lf 680011) (lf 680011))) (node (node (lf 113809185431687) (lf 3178789) (lf 130853829984306) (lf 113809185431687)) (node (lf 8633913991695749628042) (lf 918813493921579024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874249) (lf 136351522422836) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 747685508200841224) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3457353) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 783713199668314140) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 1117005965339246656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020815994978472) (lf 96766418878476) (lf 1117020815994978472) (lf 1117020815994978472)))) (node (node (node (lf 13221568645) (lf 7986896951) (lf 11141382182) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 13087473688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 134702859460757) (lf 783713200876404766) (lf 134702859460757) (lf 134702859460757)) (node (lf 680007) (lf 14161133582) (lf 680007) (lf 680007))) (node (node (lf 13624254603) (lf 3285391) (lf 6936768496512700645414) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114259631) (lf 123156845821996) (lf 17114259631) (lf 17114259631)) (node (lf 2056395) (lf 1062965522348212272) (lf 2056395) (lf 2056395))) (node (node (lf 9346855575561) (lf 3326251) (lf 8707746011679214305340) (lf 9346855575561)) (node (lf 59927477755949) (lf 810731499300290584) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035209) (lf 116560447045686) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 8560081958509419560968) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 3490133) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 11274616860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 113263120072776) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 9002857861673805905932) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 13355786375) (lf 136905641238745) (lf 12617777212) (lf 13355786375)) (node (lf 88521290481808) (lf 10940039198) (lf 88521290481808) (lf 88521290481808)) (node (lf 16577388711) (lf 86869740617758) (lf 16577388711) (lf 16577388711)) (node (lf 2023647) (lf 1044951121959649300) (lf 2023647) (lf 2023647))) (node (node (lf 80999653353768227677749252) (lf 3326221) (lf 6936768498711723900970) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 17047249022) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 1116988373153087534) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 15839420524) (lf 14832804045) (lf 14832804045))) (node (node (lf 88520417992845) (lf 3359031) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318390243469) (lf 783709906368053272) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 109963645616186) (lf 15772246155) (lf 15772246155)) (node (lf 1892455) (lf 6936615359831718608908) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3473761) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132547092496) (lf 98960341893148) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523123217) (lf 1144026463994871884) (lf 44535523123217) (lf 44535523123217)) (node (lf 1067481769849749676) (lf 96766553096206) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1138821) (lf 7852679219) (lf 1062937482922655764) (lf 1138821)) (node (lf 119307817394313) (lf 3285391) (lf 119307817394313) (lf 119307817394313)) (node (lf 133602810945683) (lf 113254932676636) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229187940496) (lf 950340894362599432) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 84122371432583) (lf 68727732084797) (lf 93469494558756) (lf 84122371432583)) (node (lf 95119098552453) (lf 12214362166) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222026781) (lf 7822257249148155150376) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272265) (lf 14161313828) (lf 15101272265) (lf 15101272265))) (node (node (lf 25840603766799) (lf 3375389) (lf 8560136023695180660784) (lf 25840603766799)) (node (lf 102816082665643) (lf 7527055287578597376016) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503794375) (lf 1008905279020466228) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 1099008065611399276) (lf 843877) (lf 843877))) (node (node (lf 7674566190327676371080) (lf 3522881) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61026184060967) (lf 109961363914776) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 954873077803057216) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196222757233557544) (lf 7674584201973245181964) (lf 13282196222757233557544) (lf 13282196222757233557544)))) (node (node (node (lf 1409359877) (lf 136905641205973) (lf 129752305074196) (lf 1409359877)) (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 64325524299797) (lf 113258019799068) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 950357387305697292) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 7379454313395251101828) (lf 8523849793) (lf 130852890460196) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 548928) (lf 100617059377319) (lf 100617059377319)) (node (lf 95509714816837451367415836) (lf 11275305000) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 614427) (lf 950373881725190182) (lf 614427) (lf 614427))) (node (node (lf 96217938911371) (lf 3309861) (lf 107764756545596) (lf 96217938911371)) (node (lf 26941055131661) (lf 79173159223312) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 837769590544482358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547))) (node (node (lf 46730922074131) (lf 3440973) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 918821190502694940) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898083468) (lf 1117009263874179136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960523) (lf 8560081960708442816524) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 11074183301) (lf 17114800375) (lf 792727003643379754) (lf 11074183301)) (node (lf 88521357615247) (lf 100066497314844) (lf 88521357615247) (lf 88521357615247)) (node (lf 1098981675319574676) (lf 819741997895434270) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 581655) (lf 950367283044712462) (lf 581655) (lf 581655))) (node (node (lf 11476885643) (lf 3547567) (lf 103365233573926) (lf 11476885643)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650460467374) (lf 98967723868206) (lf 139650460467374) (lf 139650460467374)) (node (lf 1810525) (lf 14161428530) (lf 1810525) (lf 1810525))) (node (node (lf 44531361898505) (lf 3244337) (lf 8707800054874742849596) (lf 44531361898505)) (node (lf 59926403915789) (lf 10200776728) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 12214829110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 114358336749576) (lf 7852564549) (lf 7852564549))) (node (node (lf 954846693886673028) (lf 3473751) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 26941189365777) (lf 918828887084204060) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532717199) (lf 136352864600136) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 6936642382528994508814) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11208417415) (lf 1121531563521933528) (lf 15839002732) (lf 11208417415)) (node (lf 123156108083344) (lf 107212987924510) (lf 123156108083344) (lf 123156108083344)) (node (lf 11584825526706189451290) (lf 113260301500446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 2023575) (lf 116009483894820) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743115) (lf 3375377) (lf 129753781469226) (lf 95117487743115)) (node (lf 128104447385737) (lf 756683904920027152) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 9150512897748741242926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1040479) (lf 950373883201585212) (lf 1040479) (lf 1040479))) (node (node (lf 97316511015049) (lf 3359035) (lf 97316511015049) (lf 97316511015049)) (node (lf 130304007577741) (lf 819738699360550936) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 9150503897146556252218) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 6493920523659648335884) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (node (lf 97318390276241) (lf 1144013269854748700) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 13825441870) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438094895) (lf 6936777490517815869454) (lf 69826438094895) (lf 69826438094895))))) (node (node (node (node (lf 1138823) (lf 16846315699) (lf 9002749779680795328532) (lf 1138823)) (node (lf 972861642219094152) (lf 3252619) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8929043885775664726162) (lf 136347495432220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 14161084424) (lf 1745107) (lf 1745107))) (node (node (lf 110511187370119) (lf 68727329366077) (lf 96768029491236) (lf 110511187370119)) (node (lf 99517413499013) (lf 102265520652346) (lf 99517413499013) (lf 99517413499013)) (node (lf 33539064438813) (lf 11274813480) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564270233) (lf 950373881590972452) (lf 14564270233) (lf 14564270233))) (node (node (lf 43433863667727) (lf 3490077) (lf 7674728336952530599984) (lf 43433863667727)) (node (lf 129205167038635) (lf 810727106085814288) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 109963242962996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876647) (lf 6936606350433440595976) (lf 876647) (lf 876647))) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810447) (lf 116558433779736) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960662733) (lf 927853678659469376) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 6494001588452941152268) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 2483134469) (lf 1117027414004498644) (lf 747687708834709540) (lf 2483134469)) (node (lf 33537050976269) (lf 3506559) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996995749) (lf 1117015860944044060) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 1062965519932293132) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1138699) (lf 8389599329) (lf 8560136017098110894116) (lf 1138699)) (node (lf 127005875314855) (lf 10939760704) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685050028) (lf 100067101294636) (lf 12685050028) (lf 12685050028)) (node (lf 1810635) (lf 14161362986) (lf 1810635) (lf 1810635))) (node (node (lf 113811198828687) (lf 3227943) (lf 130854501072956) (lf 113811198828687)) (node (lf 59926403964965) (lf 113259361976336) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 12214337590) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3408207) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384971431) (lf 1116979577059786780) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 1117015860944044096) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 103363488743436) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 1105927) (lf 16577880247) (lf 801737501433020464) (lf 1105927)) (node (lf 10805829775) (lf 123156241842204) (lf 10805829775) (lf 10805829775)) (node (lf 1396146124410372118) (lf 102265185058846) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1827033) (lf 950349691261059092) (lf 1827033) (lf 1827033))) (node (node (lf 15944059559947) (lf 3211529) (lf 7674692302657953431590) (lf 15944059559947)) (node (lf 26940786647049) (lf 16644595832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144016572148727966) (lf 102266258800686) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 6241820749) (lf 1062965522482430002) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398541) (lf 3277107) (lf 8781695117560772362300) (lf 44533509398541)) (node (lf 97318390292621) (lf 86871619387416) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 900822184887844922) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 7674692286165279014920) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813060) (lf 3440987) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737416605737) (lf 900815587817930780) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 113263388508236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845393964) (lf 846764700405825550) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 40133315338247) (lf 8523849851) (lf 936852087324147772) (lf 40133315338247)) (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 12685107379) (lf 136350046027806) (lf 12685107379) (lf 12685107379)) (node (lf 5973385289) (lf 1310803) (lf 5973385289) (lf 5973385289))) (node (node (lf 112709673787525) (lf 3490065) (lf 8560136020396645777450) (lf 112709673787525)) (node (lf 8560081976655523119240) (lf 900799095143366672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111478853765) (lf 9150593962542034059310) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 1071972722408276028) (lf 2089183) (lf 2089183))) (node (node (lf 114910844559503) (lf 3522875) (lf 114910844559503) (lf 114910844559503)) (node (lf 130304812884109) (lf 102264782405656) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 116560715481146) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 738678309214519308) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253401) (lf 3342691) (lf 1253401) (lf 1253401)) (node (lf 97318323159184) (lf 927841584031383580) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858316945) (lf 136353669906516) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584176538181550126) (lf 8560136005003482988558) (lf 13503584176538181550126) (lf 13503584176538181550126)))))) (node (node (node (node (node (lf 90117) (lf 140203773255855) (lf 747685509006147604) (lf 90117)) (node (lf 1261056275853262856) (lf 3342697) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 92487031319406406334308386) (lf 918836583665713180) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724066449) (lf 139653010145376) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 40133852274697) (lf 17114816747) (lf 936856485370658884) (lf 40133852274697)) (node (lf 1351717) (lf 98966985769012) (lf 1351717) (lf 1351717)) (node (lf 12550824107) (lf 94569274638376) (lf 12550824107) (lf 12550824107)) (node (lf 8120901705) (lf 122609506451536) (lf 8120901705) (lf 8120901705))) (node (node (lf 7527046280383705464964) (lf 3326229) (lf 97868346441776) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 711647910256951312) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 1116988373421981742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 1062965523690389572) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114909770817677) (lf 3326269) (lf 114909770817677) (lf 114909770817677)) (node (lf 8707709974640019669132) (lf 954846689523925016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 136351925076026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 846764700271607820) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1335435) (lf 68727597867093) (lf 7674638249566820237332) (lf 1335435)) (node (lf 1946378259) (lf 3539321) (lf 1946378259) (lf 1946378259)) (node (lf 33538661834773) (lf 13422362652) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 1044951121154342920) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187370117) (lf 14093884496544902529118) (lf 97867541135396) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 112161125400640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221912093) (lf 112161460944936) (lf 35738221912093) (lf 35738221912093)) (node (lf 1007709) (lf 1098994318561935396) (lf 1007709) (lf 1007709))) (node (node (lf 113809185431691) (lf 3473695) (lf 103366038880306) (lf 113809185431691)) (node (lf 8633913991695816810658) (lf 102264245534736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 6567707497755597504520) (lf 1892581) (lf 1892581))) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 10201563160) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 1144026463994478656) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129425576) (lf 6936741460621285212172) (lf 1117020816129425576) (lf 1117020816129425576)))) (node (node (node (lf 9463472261) (lf 1117027413064843444) (lf 846766900637040676) (lf 9463472261)) (node (lf 85837127663780156267462668) (lf 13087408144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 134702322573461) (lf 136347764326428) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 950350790370050062) (lf 729159) (lf 729159))) (node (node (lf 9597722763) (lf 3187075) (lf 93469628776486) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 112163273277516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114292399) (lf 112161729380396) (lf 17114292399) (lf 17114292399)) (node (lf 1728715) (lf 1004406082808283184) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574581174406) (lf 3244331) (lf 134156391448686) (lf 7600842271574581174406)) (node (lf 26941055082509) (lf 9664692240) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 918834387863830582) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 92363272028188) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644899552838074382) (lf 136347764326464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 8560136003903971360780) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 9597689991) (lf 8121131113) (lf 1062946279820984368) (lf 9597689991)) (node (lf 123705863954585) (lf 139648916504604) (lf 123705863954585) (lf 123705863954585)) (node (lf 12282388631) (lf 1008893184392560670) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 950362885400789012) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 3195149) (lf 8707800042780114944038) (lf 42334217707533)) (node (lf 92919941079177) (lf 17046683683) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 954858784151830574) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 14161576004) (lf 8389369885) (lf 8389369885))) (node (node (lf 10035389090457605750792) (lf 3424565) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130304812884139) (lf 94568200896536) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 12482773050) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 8781532959386884407304) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563207) (lf 3375457) (lf 2080563207) (lf 2080563207)) (node (lf 11215841098488869093392) (lf 1116988373152940060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 136353133035596) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307833233580) (lf 91268994875406) (lf 130307833233580) (lf 130307833233580))))) (node (node (node (node (lf 155659) (lf 1144045712696787118) (lf 10738630676) (lf 155659)) (node (lf 88520954929289) (lf 3309933) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617462112403) (lf 102262903357468) (lf 100617462112403) (lf 100617462112403)) (node (lf 941365585509941392) (lf 17046683772) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 79791760533807327459983364) (lf 1144052310303654074) (lf 6936723459416915230756) (lf 79791760533807327459983364)) (node (lf 88255274414891845003001860) (lf 100066497396790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 98967321215016) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 134154579869812) (lf 14564368585) (lf 14564368585))) (node (node (lf 1171471) (lf 3473689) (lf 134152230699056) (lf 1171471)) (node (lf 90068884532267570048622626) (lf 756683910557270032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302198343) (lf 9150422829054728552500) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714764448) (lf 1062977069569114216) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 114910844559497) (lf 3440961) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189349391) (lf 83571205734424) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 1144016568390221882) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757368004648) (lf 6493992581253686394892) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 7158066364012550996100) (lf 112434676557187077582389300) (lf 9002812830075578630164) (lf 7158066364012550996100)) (node (lf 10671579283) (lf 3391869) (lf 10671579283) (lf 10671579283)) (node (lf 64324987412501) (lf 112158508154908) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 950340894631034892) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 110512261243017) (lf 1148555360443678942) (lf 114360215797796) (lf 110512261243017)) (node (lf 30239724199943) (lf 123158389325888) (lf 30239724199943) (lf 30239724199943)) (node (lf 68723570745373) (lf 123156577386536) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007699) (lf 950362886608748582) (lf 1007699) (lf 1007699))) (node (node (lf 96217938927759) (lf 3195173) (lf 134152364916786) (lf 96217938927759)) (node (lf 1417261) (lf 927820693310537744) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 12080611380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876131) (lf 792721504474628104) (lf 1876131) (lf 1876131))) (node (node (lf 12013756563) (lf 3539273) (lf 12013756563) (lf 12013756563)) (node (lf 97318524477583) (lf 819741997224149020) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 113258019799104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 6936768482219049484300) (lf 1925227) (lf 1925227)))) (node (node (node (lf 10000375941) (lf 8523800631) (lf 846768000148668454) (lf 10000375941)) (node (lf 1288081172555055126) (lf 89620801110044) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 974931) (lf 14966439950) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 3293443) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 17114259615) (lf 136350985551916) (lf 17114259615) (lf 17114259615)) (node (lf 1663131) (lf 1062972119417978928) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854093) (lf 3457327) (lf 8781532987974186729532) (lf 26939175854093)) (node (lf 59926672416781) (lf 837753097467166744) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 123157516910646) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 8707655911099364409352) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136316053) (lf 3539285) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 92367298560028) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 116561655005256) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613)))) (node (node (node (lf 10134610055) (lf 1121531563521933528) (lf 13154648132) (lf 10134610055)) (node (lf 123156108132504) (lf 10603749406) (lf 123156108132504) (lf 123156108132504)) (node (lf 1107986125593821334) (lf 1144001175226941470) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 1062965520469164052) (lf 1826967) (lf 1826967))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 8707655929791062081578) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 139648916504700) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 95665833639982) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135106764) (lf 15973638254) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 97316511015053) (lf 3408183) (lf 97316511015053) (lf 97316511015053)) (node (lf 130304007577765) (lf 810731500105793560) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 900822188377571386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893319) (lf 3490145) (lf 10268893319) (lf 10268893319)) (node (lf 97318524526761) (lf 12080021532) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412305) (lf 116562057658446) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307430383788) (lf 6936768483318561112078) (lf 130307430383788) (lf 130307430383788))))) (node (node (node (node (lf 1204357) (lf 16577896691) (lf 6567779561946705330196) (lf 1204357)) (node (lf 720660063086346376) (lf 3342703) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 133603213631667) (lf 116553870213148) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 116009215262728) (lf 696403) (lf 696403))) (node (node (lf 92918464454791) (lf 8389566573) (lf 6936741473815424745508) (lf 92918464454791)) (node (lf 125905692598437) (lf 13087719478) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311931) (lf 102265856147496) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711950553) (lf 950362886474530852) (lf 16711950553) (lf 16711950553))) (node (node (lf 43432789811215) (lf 3391773) (lf 8707709976285125509168) (lf 43432789811215)) (node (lf 96218878664843) (lf 95667175669776) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512007) (lf 12080119860) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645))) (node (node (lf 7674638247921714299016) (lf 3547567) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61026184060943) (lf 112160387203096) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510062301381) (lf 13422362688) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 8560027917512914272268) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 2483101701) (lf 136905641205941) (lf 134150351650836) (lf 2483101701)) (node (lf 12550627467) (lf 3359103) (lf 12550627467) (lf 12550627467)) (node (lf 64324987297813) (lf 14227767324) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 14161117196) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 7379454317793297612932) (lf 8523817057) (lf 134151425392676) (lf 7379454317793297612932)) (node (lf 96218610196615) (lf 1597504) (lf 96218610196615) (lf 96218610196615)) (node (lf 103916399665325) (lf 139649252048936) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007643) (lf 1044951123167608870) (lf 1007643) (lf 1007643))) (node (node (lf 113810124955787) (lf 3326245) (lf 114361826410556) (lf 113810124955787)) (node (lf 59926672416811) (lf 1143993478645547024) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 102266795671606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 6493992579054663139336) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3457357) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221903) (lf 927828389891653660) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 116556554731584) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 8707655913298387664908) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 13221666949) (lf 16712130791) (lf 11409817642) (lf 13221666949)) (node (lf 10805829787) (lf 102265520603164) (lf 10805829787) (lf 10805829787)) (node (lf 1098977826827436180) (lf 100066161770526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 1071972719321268238) (lf 974871) (lf 974871))) (node (node (lf 13624500363) (lf 3424519) (lf 127554489745446) (lf 13624500363)) (node (lf 26940786663433) (lf 1117015863829921888) (lf 26940786663433) (lf 26940786663433)) (node (lf 139650460467358) (lf 100067235512366) (lf 139650460467358) (lf 139650460467358)) (node (lf 6510321749) (lf 950362887414054962) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398543) (lf 3326257) (lf 8781587031169715273788) (lf 44533509398543)) (node (lf 59927477723149) (lf 1116976278524887064) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262138234951729288) (lf 139650191573046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087250813074) (lf 3539287) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416622121) (lf 954857684640038940) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532684431) (lf 13422788680) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590604) (lf 738678309348737038) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 13356032135) (lf 136905708339416) (lf 15973220462) (lf 13356032135)) (node (lf 303139) (lf 11275624488) (lf 303139) (lf 303139)) (node (lf 11585104750433446281258) (lf 116558836432926) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9076798002143725928598) (lf 116009618112550) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 112709673787531) (lf 3408145) (lf 134151828045866) (lf 112709673787531)) (node (lf 128104984289417) (lf 783705503086903312) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115943859833552900) (lf 927837189072076846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778271) (lf 1044951124644003900) (lf 778271) (lf 778271))) (node (node (lf 114908697059465) (lf 3391803) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915460010125) (lf 7822239225953552613400) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 918836586887086138) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 6567707499954620760076) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282224791) (lf 3195235) (lf 12282224791) (lf 12282224791)) (node (lf 97318457409704) (lf 100059853537308) (lf 97318457409704) (lf 97318457409704)) (node (lf 53331750363153) (lf 139651802185806) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584176538450182190) (lf 103363622961166) (lf 13503584176538450182190) (lf 13503584176538450182190))))) (node (node (node (node (lf 1204359) (lf 9224480056519836713138) (lf 6936723450620822208532) (lf 1204359)) (node (lf 972865490711134344) (lf 3375481) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8929061900174174208146) (lf 8322023452) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 846751502306869256) (lf 1728707) (lf 1728707))) (node (node (lf 110512261111943) (lf 114852565098911132447113276) (lf 6936768495413189017636) (lf 110512261111943)) (node (lf 125906229502117) (lf 12483584058) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 1116985074618204200) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711884953) (lf 1044951123033391140) (lf 16711884953) (lf 16711884953))) (node (node (lf 81604190059559036492267526) (lf 3522845) (lf 8707746005082144538672) (lf 81604190059559036492267526)) (node (lf 129205167055019) (lf 100065222246416) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 112162266251316) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 720654014831771656) (lf 942187) (lf 942187))) (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (node (lf 61026049777679) (lf 123155503644696) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 954875276826345536) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 6936723446222775697420) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 4630618117) (lf 1117027414004498612) (lf 765702107344224292) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 89619861569552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103915996995733) (lf 123153624596508) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1098994316951322636) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1006739467) (lf 8389599297) (lf 8707709969688055742500) (lf 1006739467)) (node (lf 127005875364007) (lf 139648916504640) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550856879) (lf 102266124582956) (lf 12550856879) (lf 12550856879)) (node (lf 2056413) (lf 950357389721616432) (lf 2056413) (lf 2056413))) (node (node (lf 6420178585566483398790) (lf 3309863) (lf 134153036005436) (lf 6420178585566483398790)) (node (lf 33538124898317) (lf 927820696397660176) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 1116992771199598646) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 6494001586253917896712) (lf 1990851) (lf 1990851))) (node (node (lf 83417800140907063963435012) (lf 3440975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452175) (lf 86869740339228) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929465414) (lf 123153624596544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1006706695) (lf 17114783975) (lf 11812470832) (lf 1006706695)) (node (lf 10671579279) (lf 1335324) (lf 10671579279) (lf 10671579279)) (node (lf 1396180759362289702) (lf 9150422816960100646942) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1777863) (lf 950350790772703252) (lf 1777863) (lf 1777863))) (node (node (lf 42333143932939) (lf 3227913) (lf 8560136018197622521894) (lf 42333143932939)) (node (lf 57727649128485) (lf 1015843) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575921) (lf 837765196524503086) (lf 4362575921) (lf 4362575921)) (node (lf 8389369941) (lf 1071972721737187378) (lf 8389369941) (lf 8389369941))) (node (node (lf 44533509398537) (lf 3309875) (lf 8781713131959281877052) (lf 44533509398537)) (node (lf 130304007577771) (lf 9150296712871999160344) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 918836583665762362) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 8560136001704948105224) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3473755) (lf 1237015) (lf 1237015)) (node (lf 26941055115281) (lf 918829986595848220) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 116561923440716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 936836692953399310) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 22541666164743) (lf 8389615675) (lf 1044938478381236284) (lf 22541666164743)) (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 12685107371) (lf 10604216350) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 1728672) (lf 8120901717) (lf 8120901717))) (node (node (lf 112711552868493) (lf 3522833) (lf 8707709972986590625834) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 927820693310242832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125908377247941) (lf 1008901982364893230) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 1071979319478042684) (lf 1826975) (lf 1826975))) (node (node (lf 88520417976457) (lf 3178813) (lf 88520417976457) (lf 88520417976457)) (node (lf 6936768500368374268044) (lf 837753101896597528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 954865383906115642) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 747685508469276684) (lf 16577847527) (lf 16577847527))) (node (node (lf 1261021641035644936) (lf 3178857) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466419) (lf 954863182198259740) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 14228095060) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 8707709957593427836942) (lf 140203773485263) (lf 140203773485263)))))) (node (node (node (node (node (lf 548869) (lf 1144045712696983758) (lf 765699907515662356) (lf 548869)) (node (lf 1261056275853246472) (lf 3178861) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 92487031301390908245950482) (lf 954865381221548060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556881) (lf 1144037459111149664) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 40134926016521) (lf 17114816699) (lf 1062963872007028816) (lf 40134926016521)) (node (lf 88253503491431971867082756) (lf 12080930868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12550758555) (lf 783718698434543656) (lf 12550758555) (lf 12550758555)) (node (lf 5973286937) (lf 127557510103144) (lf 5973286937) (lf 5973286937))) (node (node (lf 918828891648401546) (lf 3375385) (lf 103365904662576) (lf 918828891648401546)) (node (lf 25841543503883) (lf 86871082516496) (lf 25841543503883) (lf 25841543503883)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709622460577) (lf 1098994320709419076) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 114910844559501) (lf 3350935) (lf 114910844559501) (lf 114910844559501)) (node (lf 8707709976289488437388) (lf 1008889885857677336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 12483264570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 936836692819181580) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1597579) (lf 68727597867061) (lf 8707655917696434176020) (lf 1597579)) (node (lf 1946378251) (lf 3187075) (lf 1946378251) (lf 1946378251)) (node (lf 64325524299827) (lf 109959484866588) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 1062965519663857672) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 92919001391241) (lf 17114816759) (lf 6936777502612443775012) (lf 92919001391241)) (node (lf 8412526040113556504708) (lf 116559171977280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311917) (lf 918826691282436136) (lf 68723839311917) (lf 68723839311917)) (node (lf 761883) (lf 950356289538883622) (lf 761883) (lf 761883))) (node (node (lf 87420906365063) (lf 3490079) (lf 114361155321906) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 837748703850086416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 9150593965840568942644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 6936642379230459625480) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3408201) (lf 12013707411) (lf 12013707411)) (node (lf 97318524510351) (lf 139648178307096) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 954876376337989696) (lf 130306960629901) (lf 130306960629901)) (node (lf 1049465172316979368) (lf 7674611223571009454092) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 10000343173) (lf 2023543) (lf 1062939682751217700) (lf 10000343173)) (node (lf 10478164998020038557708) (lf 89620398735384) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103915996881045) (lf 92369580261406) (lf 103915996881045) (lf 103915996881045)) (node (lf 974937) (lf 950356287928270862) (lf 974937) (lf 974937))) (node (node (lf 10403029131) (lf 3227907) (lf 6936741474914936373286) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 13825761358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114292383) (lf 113261241024556) (lf 17114292383) (lf 17114292383)) (node (lf 2056403) (lf 950367285326413872) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574514024582) (lf 3260715) (lf 7674728343549600366652) (lf 7600842271574514024582)) (node (lf 59926672416805) (lf 139647641436176) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 113261912113206) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 918826688060915740) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 139646433460288) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 8707709956493916209164) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 10134560903) (lf 13872496543863466164312) (lf 11946688562) (lf 10134560903)) (node (lf 123705863954577) (lf 89620801388574) (lf 123705863954577) (lf 123705863954577)) (node (lf 16577388723) (lf 10603724830) (lf 16577388723) (lf 16577388723)) (node (lf 1728663) (lf 950367283447365652) (lf 1728663) (lf 1728663))) (node (node (lf 42333143932933) (lf 3244301) (lf 9002947947960004640806) (lf 42333143932933)) (node (lf 128104447402149) (lf 17046986878) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 1008901980485582894) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 14161674320) (lf 15101305045) (lf 15101305045))) (node (node (lf 10035389090457605734408) (lf 3506485) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 130303739125901) (lf 783709902341521432) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 1116994970222854202) (lf 15772278987) (lf 15772278987)) (node (lf 16443547813) (lf 720654015100207116) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 11215908654132681342992) (lf 95665833492508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523155985) (lf 13691224140) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 6936723447322287325198) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144045712428351662) (lf 846764700808478740) (lf 77978150488493595035746308)) (node (lf 88520954912905) (lf 3342701) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816485367955) (lf 109955995140124) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322190992) (lf 1728607) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 79791760605864921497911300) (lf 8389615725) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 88255274414894044026257412) (lf 12214255651) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026805) (lf 100066832859176) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885013) (lf 950350791846445092) (lf 16711885013) (lf 16711885013))) (node (node (lf 17043571204103) (lf 3490073) (lf 7231970450385677025328) (lf 17043571204103)) (node (lf 90068884478223274941366282) (lf 94567664025616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 837768495059386420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 1062977070374420584) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 114910844690577) (lf 3473729) (lf 114910844690577) (lf 114910844690577)) (node (lf 61026184060971) (lf 1143997876692058136) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 918844280247222336) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282128667113555558440) (lf 90169349013516) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1089541) (lf 136905641320661) (lf 103364025614356) (lf 1089541)) (node (lf 10671579275) (lf 3416479) (lf 10671579275) (lf 10671579275)) (node (lf 33538661720085) (lf 954876376337989660) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 116009215295500) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 6198790635083801870468) (lf 8523849849) (lf 127554355527716) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 524323) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 95507501207548606221221916) (lf 1008898683830009896) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 679963) (lf 1004406082137194534) (lf 679963) (lf 679963))) (node (node (lf 113810124972175) (lf 3227941) (lf 8781496953679609561138) (lf 113810124972175)) (node (lf 26941055131685) (lf 9664200720) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 139650057355316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 10738532360) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 86865713807388) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 1008922871206674496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 7231916387398939181068) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074117765) (lf 7986798647) (lf 1062940782262845478) (lf 11074117765)) (node (lf 1288081172555055118) (lf 95668450738204) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 846776247694688404) (lf 810734798640676894) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 679959) (lf 846754800841752590) (lf 679959) (lf 679959))) (node (node (lf 11476787339) (lf 3326211) (lf 8707655927592038826022) (lf 11476787339)) (node (lf 26940786663461) (lf 116561319788628) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114194079) (lf 11543740460) (lf 17114194079) (lf 17114194079)) (node (lf 2056347) (lf 1071972721602969648) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898509) (lf 3178801) (lf 9002893916859104002108) (lf 44531361898509)) (node (lf 33538124849165) (lf 83567178907672) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 9150593966940080570422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 6936777487219280986120) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 3359063) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189365801) (lf 783720896249823260) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967695) (lf 123158724870216) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 9003074034455920082956) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 11208351879) (lf 136905708437736) (lf 13959954512) (lf 11208351879)) (node (lf 123156108132496) (lf 13087522846) (lf 123156108132496) (lf 123156108132496)) (node (lf 1531963) (lf 109961766567966) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 1071972719723921428) (lf 2023623) (lf 2023623))) (node (node (lf 81000834017453136196747268) (lf 3293455) (lf 97867943788586) (lf 81000834017453136196747268)) (node (lf 97318121808009) (lf 83572547584016) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336097181701) (lf 112161863598126) (lf 42336097181701) (lf 42336097181701)) (node (lf 794719) (lf 16376291444) (lf 794719) (lf 794719))) (node (node (lf 114908697059469) (lf 3424567) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915728511117) (lf 98966247473176) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 7822338323837052616762) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 720657313635139596) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 3514795) (lf 12282175639) (lf 12282175639)) (node (lf 97318524526737) (lf 1116991671687872540) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395977) (lf 123159127523406) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1335429) (lf 16443662515) (lf 90169885884436) (lf 1335429)) (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 123151745286172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942163) (lf 950356287525617672) (lf 942163) (lf 942163))) (node (node (lf 110510650499207) (lf 8389566525) (lf 7674611236765148987428) (lf 110510650499207)) (node (lf 99517145063557) (lf 100066497888310) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064504349) (lf 9150422822457658785832) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272217) (lf 1004406082002976804) (lf 15101272217) (lf 15101272217))) (node (node (lf 43433863553039) (lf 3440925) (lf 8781496952580097933360) (lf 43433863553039)) (node (lf 129204361732267) (lf 783705508321542160) (lf 129204361732267) (lf 129204361732267)) (node (lf 15503843527) (lf 1116991671687970868) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 720652915320127496) (lf 942181) (lf 942181))) (node (node (lf 7674638256168252850316) (lf 3178821) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 25841409253391) (lf 918817895189413912) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 1117002666804314176) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 8707601870102859120652) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 4630585349) (lf 136905641074869) (lf 8707709960891962720276) (lf 4630585349)) (node (lf 837756402512576650) (lf 3383707) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11363716799950764785684) (lf 116556554731548) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704470204565) (lf 950362884863918092) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454317793767399558) (lf 8523817025) (lf 7231970443788607258660) (lf 7379454317793767399558)) (node (lf 127005338443943) (lf 136350381572160) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685099188) (lf 95669054717996) (lf 12685099188) (lf 12685099188)) (node (lf 104576584825608356753915930) (lf 1062965521677123622) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938911367) (lf 3162407) (lf 127555966140476) (lf 96217938911367)) (node (lf 33538124898341) (lf 109960827043856) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 918834384642506806) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3490125) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 954849988058529820) (lf 11745452199) (lf 11745452199)) (node (lf 61028331806795) (lf 1144030862041055296) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 8781442889593360089100) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 13221798021) (lf 16712130743) (lf 846770199171924010) (lf 13221798021)) (node (lf 88521357582479) (lf 10939269148) (lf 88521357582479) (lf 88521357582479)) (node (lf 1098981675319459988) (lf 819742001921966110) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038938879508502) (lf 1098994317085540366) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7453250302387237781643) (lf 3457287) (lf 129753513033766) (lf 7453250302387237781643)) (node (lf 57727649128487) (lf 1117015865977405536) (lf 57727649128487) (lf 57727649128487)) (node (lf 139650460401822) (lf 819750798014988334) (lf 139650460401822) (lf 139650460401822)) (node (lf 6510321741) (lf 950367285460631602) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175837705) (lf 3162419) (lf 9002947960054632546364) (lf 26939175837705)) (node (lf 97318390292645) (lf 83571205439512) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 1116992771468492854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230218758660702340) (lf 3359067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189333009) (lf 11543085084) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125297862) (lf 139651399532616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590572) (lf 792721504877281294) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 7305658333200028598407) (lf 136905574121688) (lf 16375873652) (lf 7305658333200028598407)) (node (lf 319523) (lf 92369916493864) (lf 319523) (lf 319523)) (node (lf 11585104750433446281242) (lf 123155906297886) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1777753) (lf 116010289201200) (lf 1777753) (lf 1777753))) (node (node (lf 112711552835723) (lf 3440913) (lf 7231970447087142141994) (lf 112711552835723)) (node (lf 792726454291169416) (lf 837748699420655632) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111747322053) (lf 116559910174766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1062965523153518652) (lf 1843423) (lf 1843423))) (node (node (lf 97317584773263) (lf 3440955) (lf 97317584773263) (lf 97317584773263)) (node (lf 130304812884133) (lf 100065759117336) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 113262180548666) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 6936642381429482881036) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159239) (lf 3228003) (lf 12282159239) (lf 12282159239)) (node (lf 97318457409680) (lf 900819985864507420) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 123159530176596) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503516619794991923246) (lf 7231970431693979353102) (lf 13503516619794991923246) (lf 13503516619794991923246))))) (node (node (node (node (lf 1335431) (lf 2007157) (lf 7674593213570546450452) (lf 1335431)) (node (lf 972865490711117960) (lf 3408249) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8929061901273685835922) (lf 139646432968732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 950362884595482632) (lf 1990867) (lf 1990867))) (node (node (lf 84122371432581) (lf 2089087) (lf 8560081973902582349860) (lf 84122371432581)) (node (lf 6641602578041397330052) (lf 13087752250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860061) (lf 92367298756648) (lf 68723570860061) (lf 68723570860061)) (node (lf 778333) (lf 1062965521542905892) (lf 778333) (lf 778333))) (node (node (lf 81605370723237347941498886) (lf 3359007) (lf 8781532981377116962864) (lf 81605370723237347941498886)) (node (lf 129204361715851) (lf 819734305340571664) (lf 129204361715851) (lf 129204361715851)) (node (lf 57729259987013) (lf 113261777895476) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 6493893499862860808200) (lf 876611) (lf 876611))) (node (node (lf 3422773267) (lf 3293509) (lf 3422773267) (lf 3422773267)) (node (lf 11142049619144025096206) (lf 9150593950447406153752) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306155323533) (lf 13690830912) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 7674593209172499939340) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 2483200005) (lf 1117027414004367540) (lf 792723705108496420) (lf 2483200005)) (node (lf 10478164980977407000588) (lf 107212047613968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134702859460787) (lf 16643981340) (lf 134702859460787) (lf 134702859460787)) (node (lf 9002984002601856041108) (lf 950340894765252622) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 2885787659) (lf 8389402689) (lf 8781496945983028166692) (lf 2885787659)) (node (lf 127005338427527) (lf 13423108168) (lf 127005338427527) (lf 127005338427527)) (node (lf 12550856863) (lf 11543248940) (lf 12550856863) (lf 12550856863)) (node (lf 1810587) (lf 14161412144) (lf 1810587) (lf 1810587))) (node (node (lf 7600770206283894702214) (lf 3326247) (lf 129755526299716) (lf 7600770206283894702214)) (node (lf 59927477723179) (lf 116557896908816) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 100063880151094) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 91268592222216) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840616371454885892) (lf 3457359) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 1144001175226662940) (lf 16040452267) (lf 16040452267)) (node (lf 100948774286038799349235726) (lf 16643981376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2617319431) (lf 17114783927) (lf 846773497706807344) (lf 2617319431)) (node (lf 10671546511) (lf 1597468) (lf 10671546511) (lf 10671546511)) (node (lf 1396180759362289686) (lf 837756400431480862) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641))) (node (node (lf 15944059559941) (lf 3293449) (lf 8707709970787567370278) (lf 15944059559941)) (node (lf 57727112224777) (lf 1335420) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223011888) (lf 900815587818078254) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 1098994319501459506) (lf 6241820701) (lf 6241820701))) (node (node (lf 10035244958226898321416) (lf 3326259) (lf 9003074060844199149628) (lf 10035244958226898321416)) (node (lf 103915460059301) (lf 711652312329994264) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214667) (lf 927843783054721082) (lf 5302214667) (lf 5302214667)) (node (lf 16443613413) (lf 8707709954294892953608) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080579607) (lf 3490139) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605713) (lf 927837185984806940) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092016033906830) (lf 954875279510765644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 1062937482520002574) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 40133852209159) (lf 8523833451) (lf 1062952876890751036) (lf 40133852209159)) (node (lf 1368227) (lf 95668450885678) (lf 1368227) (lf 1368227)) (node (lf 12685107355) (lf 139648580960286) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 116011094507580) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552835717) (lf 3358995) (lf 8781496949281563050026) (lf 112711552835717)) (node (lf 1044931881915957384) (lf 9663905808) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 117111747289221) (lf 136351119769646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 1098994320172548156) (lf 1843297) (lf 1843297))) (node (node (lf 97316510998665) (lf 3244349) (lf 97316510998665) (lf 97316510998665)) (node (lf 8707709976289488486564) (lf 900803493190172696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 123157785346106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 765699906978791436) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330573011789929414664) (lf 3211625) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 32439284441139) (lf 12214255644) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 139652204838996) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485231) (lf 8781496933888400261134) (lf 140203773485231) (lf 140203773485231)))))) (node (node (node (node (node (lf 90119) (lf 1144045712696983726) (lf 792721505279934484) (lf 90119)) (node (lf 88520954929301) (lf 3195245) (lf 88520954929301) (lf 88520954929301)) (node (lf 92487031319405306755432466) (lf 1008908577555300380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 16644014200) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 40134926082057) (lf 16846315707) (lf 6494001601647080685604) (lf 40134926082057)) (node (lf 88255274414894044227608610) (lf 13087703092) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16845856939) (lf 7600842277067709333544) (lf 16845856939) (lf 16845856939)) (node (lf 8120901657) (lf 129756533358700) (lf 8120901657) (lf 8120901657))) (node (node (lf 918828891447050372) (lf 3408153) (lf 127555160834096) (lf 918828891447050372)) (node (lf 58827831894059) (lf 7527028265980833103888) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172895966150788) (lf 837768491032854580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 1062965524495695952) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 97317584773257) (lf 3375425) (lf 97317584773257) (lf 97317584773257)) (node (lf 1433647) (lf 10201071640) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 139650460008506) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 1062937482385784844) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1335443) (lf 66528305913909) (lf 97866467393556) (lf 1335443)) (node (lf 3959660571) (lf 3219847) (lf 3959660571) (lf 3959660571)) (node (lf 29140480991253) (lf 927853678659469340) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1071972718918615048) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187435657) (lf 17114816751) (lf 9002812838871671652388) (lf 110511187435657)) (node (lf 1368103) (lf 116561319460928) (lf 1368103) (lf 1368103)) (node (lf 68723839311901) (lf 113260972589096) (lf 68723839311901) (lf 68723839311901)) (node (lf 778267) (lf 950357389050527782) (lf 778267) (lf 778267))) (node (node (lf 96216999387271) (lf 3522847) (lf 129754318340146) (lf 96216999387271)) (node (lf 8633913990596238000266) (lf 900799095143661584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 1008905280899776564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 738678308946083848) (lf 1990885) (lf 1990885))) (node (node (lf 10403111059) (lf 3424585) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221931) (lf 1143997876692549656) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 13825065024) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117020816129196200) (lf 8707628891700623392780) (lf 1117020816129196200) (lf 1117020816129196200)))) (node (node (node (lf 11074084997) (lf 8121147447) (lf 792724804620124198) (lf 11074084997)) (node (lf 1302559) (lf 10939990040) (lf 1302559) (lf 1302559)) (node (lf 134702859460773) (lf 94568603549726) (lf 134702859460773) (lf 134702859460773)) (node (lf 729111) (lf 950357387439915022) (lf 729111) (lf 729111))) (node (node (lf 11476770955) (lf 3252619) (lf 96768163708966) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 13826023502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12282355871) (lf 116559775957036) (lf 12282355871) (lf 12282355871)) (node (lf 1728667) (lf 950373882396278832) (lf 1728667) (lf 1728667))) (node (node (lf 1187857) (lf 3309867) (lf 8560172059089269456956) (lf 1187857)) (node (lf 33538393350157) (lf 1143993478646038544) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668971721) (lf 927841587118587958) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258181) (lf 6936768480020026228744) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190661) (lf 3473749) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452239) (lf 954855485616750620) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300559) (lf 112163608428616) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 8781496932788888633356) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 11208302727) (lf 136905775554793) (lf 846774597218435122) (lf 11208302727)) (node (lf 123705863905425) (lf 10603487262) (lf 123705863905425) (lf 123705863905425)) (node (lf 12282290327) (lf 1116979577060065310) (lf 12282290327) (lf 12282290327)) (node (lf 1827015) (lf 950373880517230612) (lf 1827015) (lf 1827015))) (node (node (lf 42334217805837) (lf 3293453) (lf 9003074048749571244070) (lf 42334217805837)) (node (lf 97318121824393) (lf 17046683715) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 11677466670) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 15570985064) (lf 15101305037) (lf 15101305037))) (node (node (lf 79724190736521) (lf 3522869) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915728511141) (lf 95667712540696) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 102262903406650) (lf 13893197963) (lf 13893197963)) (node (lf 15369543845) (lf 6493893502061884063756) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681310224) (lf 837768490630152220) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750412361) (lf 139651667968076) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307833036972) (lf 6936741461720796839950) (lf 130307833036972) (lf 130307833036972))))) (node (node (node (node (lf 1106053) (lf 1990771) (lf 882793497827508244) (lf 1106053)) (node (lf 119307280490633) (lf 3162479) (lf 119307280490633) (lf 119307280490633)) (node (lf 133603213615283) (lf 112155286831132) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229322158224) (lf 950337595827666952) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 79791760605869319544422404) (lf 68727732084845) (lf 6494019616045590200356) (lf 79791760605869319544422404)) (node (lf 99517413531813) (lf 12215148598) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026797) (lf 837761893963087912) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 1004399484933111844) (lf 14564368537) (lf 14564368537))) (node (node (lf 43431850270727) (lf 3522841) (lf 7674692308155511570480) (lf 43431850270727)) (node (lf 90068884532266470469812234) (lf 783705504295010320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 954862082686713908) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976446263456) (lf 1099005866588143720) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 6493974569610265067656) (lf 3506497) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 26941189316623) (lf 7527172385566955733016) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 927851479636181056) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757367775272) (lf 6936714439023520940044) (lf 13282196222757367775272) (lf 13282196222757367775272)))) (node (node (node (lf 872488965) (lf 136905641320629) (lf 114359142055956) (lf 872488965)) (node (lf 12550660251) (lf 3441021) (lf 12550660251) (lf 12550660251)) (node (lf 64325524299813) (lf 13825064988) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771093) (lf 950356287794053132) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 7379382255801213173892) (lf 8523849825) (lf 129753378816036) (lf 7379382255801213173892)) (node (lf 88859811120682653817520134) (lf 1335360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 95509714830349899919687724) (lf 136350717116456) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1007691) (lf 950367284655325222) (lf 1007691) (lf 1007691))) (node (node (lf 113811198713999) (lf 3260709) (lf 9002857882564526833714) (lf 113811198713999)) (node (lf 33538393350187) (lf 1116971880478670864) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 1144013269855338548) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 846764700003172360) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 900806791724777500) (lf 11879702671) (lf 11879702671)) (node (lf 8707854107422429315212) (lf 14227767360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 7674638245168773726220) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 13221601413) (lf 16712130803) (lf 1071947981517602854) (lf 13221601413)) (node (lf 1288081172555022350) (lf 98966985670684) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1098981675319574692) (lf 98966650126366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778263) (lf 950362884998135822) (lf 778263) (lf 778263))) (node (node (lf 13624270987) (lf 3350935) (lf 6936777503711955402790) (lf 13624270987)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 102266796621982) (lf 139649520484396) (lf 102266796621982) (lf 102266796621982)) (node (lf 9224371956932425629850) (lf 1098994319367241776) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 26939175854089) (lf 3211569) (lf 8560226102284798001212) (lf 26939175854089)) (node (lf 59927477723173) (lf 900803493189877784) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 136351656640566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605))) (node (node (lf 810731505810817156) (lf 3424599) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416622125) (lf 837764092583575580) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532717255) (lf 1008916276016054344) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792429645) (lf 720657313769357326) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 13355835527) (lf 136905708437720) (lf 15570567272) (lf 13355835527)) (node (lf 1008894837821472912) (lf 89620801880094) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064487979) (lf 112160789856286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 1098994317488193556) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017453136398098436) (lf 3326223) (lf 103365502009386) (lf 81000834017453136398098436)) (node (lf 128104984289445) (lf 711647907975233552) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 113261375242286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 950367286131720252) (lf 778319) (lf 778319))) (node (node (lf 88520417992841) (lf 3506487) (lf 88520417992841) (lf 88520417992841)) (node (lf 130304812916909) (lf 810731504132325400) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 112162668904506) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 6051198665889813790732) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (node (lf 97318524493969) (lf 98964368424988) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535388905489) (lf 136353267253326) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438324303) (lf 8707655914397899292686) (lf 69826438324303) (lf 69826438324303))))) (node (node (node (node (lf 1597573) (lf 16577880243) (lf 6936714443421567451156) (lf 1597573)) (node (lf 972865490711134356) (lf 3178869) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8929061901273753084066) (lf 524316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 679955) (lf 950357387037261832) (lf 679955) (lf 679955))) (node (node (lf 92919001325703) (lf 8389500989) (lf 8707628904894762926116) (lf 92919001325703)) (node (lf 125906229469349) (lf 107214598537270) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 837761897989619752) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885001) (lf 950367284521107492) (lf 16711885001) (lf 16711885001))) (node (node (lf 43432789794823) (lf 3473693) (lf 9002857881465015205936) (lf 43432789794823)) (node (lf 102815948431499) (lf 98965710602256) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 98964368523316) (lf 13893165191) (lf 13893165191)) (node (lf 827459) (lf 6493884492663606050824) (lf 827459) (lf 827459))) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 61026049810471) (lf 113259898847256) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 109959484866624) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 9002749775282748817420) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1409392645) (lf 134705544077493) (lf 9002857866071852417044) (lf 1409392645)) (node (lf 15944730714125) (lf 3473791) (lf 15944730714125) (lf 15944730714125)) (node (lf 11363716799950764670996) (lf 15033171996) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002018649834406084) (lf 950367282910494732) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7379454317793767399556) (lf 8523620417) (lf 7674692301558441803812) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 136352529055808) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685099180) (lf 98967589650476) (lf 12685099180) (lf 12685099180)) (node (lf 1810643) (lf 1098994318696153126) (lf 1810643) (lf 1810643))) (node (node (lf 113810124955783) (lf 3211559) (lf 129754989428796) (lf 113810124955783)) (node (lf 24741897609229) (lf 112159850332176) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 1008906378532094006) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 6936714436824497684488) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3359055) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218744414351) (lf 10603446300) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139599) (lf 15033172032) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 9002803818478277361676) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 7231862348606289805445) (lf 17114783987) (lf 1062942981286101034) (lf 7231862348606289805445)) (node (lf 10805829783) (lf 112161125400604) (lf 10805829783) (lf 10805829783)) (node (lf 1499191) (lf 837756396404949022) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 116009215361044) (lf 1777875) (lf 1777875))) (node (node (lf 1155085) (lf 3178761) (lf 7231970444888118886438) (lf 1155085)) (node (lf 57727112241161) (lf 123158389555296) (lf 57727112241161) (lf 57727112241161)) (node (lf 139650191966366) (lf 837765192497971246) (lf 139650191966366) (lf 139650191966366)) (node (lf 6510321693) (lf 1044951123972915250) (lf 6510321693) (lf 6510321693))) (node (node (lf 44531361882121) (lf 3227955) (lf 8707908141265799938108) (lf 44531361882121)) (node (lf 103915728511147) (lf 711652308303462424) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443753096) (lf 1144014369366966326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 7231970428395444469768) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087049461892) (lf 3391835) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416622097) (lf 95661806960668) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191291231262545068174) (lf 1144024264971616328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429720636300764741676) (lf 10738581518) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1122313) (lf 2056315) (lf 882808891795603516) (lf 1122313)) (node (lf 352291) (lf 107213659013160) (lf 352291) (lf 352291)) (node (lf 11585104750433446215706) (lf 9150593953745941037086) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510288981) (lf 116010423418930) (lf 6510288981) (lf 6510288981))) (node (node (lf 95117487743109) (lf 3457297) (lf 7674692304856976687146) (lf 95117487743109)) (node (lf 1044931881915957412) (lf 79169132396560) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125907840344261) (lf 123156980039726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 1062972120223285308) (lf 1827023) (lf 1827023))) (node (node (lf 114909770817679) (lf 3506491) (lf 114909770817679) (lf 114909770817679)) (node (lf 130303739076749) (lf 837753097870065688) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 927843786141843514) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8707529812508821061644) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 3309923) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318457376912) (lf 918834384642424860) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538449985582) (lf 7674692289463813898254) (lf 13503584176538449985582) (lf 13503584176538449985582))))) (node (node (node (node (lf 1597575) (lf 68727329415221) (lf 96766955749396) (lf 1597575)) (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 927851479636181020) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1004406080123928584) (lf 1728659) (lf 1728659))) (node (node (lf 92918464454789) (lf 8523833455) (lf 8707655926492527198244) (lf 92918464454789)) (node (lf 8412526040113757855906) (lf 107214866972730) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221977629) (lf 109962437656616) (lf 35738221977629) (lf 35738221977629)) (node (lf 761939) (lf 1062972118612672548) (lf 761939) (lf 761939))) (node (node (lf 87420906365067) (lf 3408159) (lf 8707800048277673082928) (lf 87420906365067)) (node (lf 129205167022219) (lf 837748699823554576) (lf 129205167022219) (lf 129205167022219)) (node (lf 40136939708425) (lf 116560312827956) (lf 40136939708425) (lf 40136939708425)) (node (lf 942147) (lf 6936615357632695353352) (lf 942147) (lf 942147))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11142328842871013425166) (lf 1008889887736987672) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 130306960629957) (lf 1117004865827602496) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835670185) (lf 6494019602851450667020) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 4630683653) (lf 9150688575524852891828) (lf 801730904363253796) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 89619861864464) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99517816152213) (lf 1015836) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 116009215311886) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 2885804043) (lf 8120967233) (lf 9002857874867945439268) (lf 2885804043)) (node (lf 127005875298439) (lf 13691543628) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114292407) (lf 109962706092076) (lf 17114292407) (lf 17114292407)) (node (lf 2056415) (lf 846773492539424816) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 3162411) (lf 134153572876356) (lf 7600842263877932630150)) (node (lf 59926403964941) (lf 123154966773776) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 109963377180726) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 6936723444023752441864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840616371656237060) (lf 3539279) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403384971407) (lf 783718697226534940) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 1015872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 7231970430594467725324) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 2617368583) (lf 16577781943) (lf 882802294725836848) (lf 2617368583)) (node (lf 8191075032088930599054) (lf 10939760668) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1396180759362191382) (lf 900806791725056030) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1777815) (lf 950357387842568212) (lf 1777815) (lf 1777815))) (node (node (lf 24740957921293) (lf 3326217) (lf 8781496947082539794470) (lf 24740957921293)) (node (lf 57727649128457) (lf 1015875) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 918829986595995694) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 12617146428) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389073414974177288) (lf 3375413) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 95119232770189) (lf 92369177608216) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 954865381221597242) (lf 13893214411) (lf 13893214411)) (node (lf 15906676933) (lf 8781496930589865377800) (lf 15906676933) (lf 15906676933))) (node (node (lf 3691192343) (lf 3539291) (lf 3691192343) (lf 3691192343)) (node (lf 35737416572945) (lf 954858784151683100) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 6936714440123032567822) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 40133315338245) (lf 8523833403) (lf 1071960076145508412) (lf 40133315338245)) (node (lf 1400995) (lf 11678277678) (lf 1400995) (lf 1400995)) (node (lf 16845873339) (lf 1116979577328959518) (lf 16845873339) (lf 16845873339)) (node (lf 6510288969) (lf 116011631378500) (lf 6510288969) (lf 6510288969))) (node (node (lf 774698310208405636) (lf 3227925) (lf 7674728333653995716650) (lf 774698310208405636)) (node (lf 1044931881915941000) (lf 79173158928400) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8412670172896167502018) (lf 11677958190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510288977) (lf 950373883738456132) (lf 6510288977) (lf 6510288977))) (node (node (lf 114908697043081) (lf 3277117) (lf 114908697043081) (lf 114908697043081)) (node (lf 8707655931444491223180) (lf 918817891968090136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 9150593969139103825978) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 792721504743063564) (lf 16040911015) (lf 16040911015))) (node (node (lf 1261056275853262868) (lf 3228009) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 63225610002451) (lf 100063880069148) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085573265) (lf 136354475212896) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 8707800029585975410702) (lf 140203773452495) (lf 140203773452495)))))))
set_option maxRecDepth 524288 in
private def p40115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d605a800f016d4b163b992c38eaa1e92960c78710e54afe3fe88010e7d4af6041852ca57720bc419873ea57306d4948c61325214ade3ab8840a56b0ff4492821d13da25da959c69b042d4ac651a89e2a55f2474125528b8d364a2a956c9ed123208fa955c22d023e097a94bc67d0c264a5a954c9ed131d270e309867d03ba06dc0ff8905120e28d4516891d1386092c3528628a54f079c0f5802aa54b1ef41924a33946a28ca951c14904794a86114887b0de607941fe847512e628b448f824aa53f143c2aa4a2b945a28aa94ec6f30452092a94dc5312533270c51689a4938b28844e252978c5207fc94ac9c3145a241a949c9c3145a247a948c629251f27145108915047d4a363b988aaa51707b410b52898c3220c43df873ea50f27b44924913945a244a942c91d146a261a941c22122d64a0611f927f923a28d4488527d90a249ee41a92798d1a21ba93bc50b0a590a260208288a4eb1ba427a8638a4e71a1c10151c5818e0ee48e252718f061e04339526f8f86201a936c74510c61e2a8ccc27d0f0646620d5c7350e7206ac20d526b8e721cb403382c4921b27b44865269818e03fa933c955125149963b186351085498e3aa87a2a4c324ac513894f07c5497e3ae87e2a4bb05ac07f525b865612da8ffd1ff1255494e3bc9252a4530e8c3de832282130a049144105820a004408452598e5a1f8a92bc6970ce5495634d82188b631dfc3e185b10591494e03682c8a4a315ec3eb524b8502492a927c763107549363d98399017e0c3291dc3ab0ef20ba49004941912e36fa49ac05f072a09cc49a82ad0e221c64143923b249124d61398935126e2894513892912820a1c3899248a357196c32e91aa92ff28444bf524b834a110c8e85249817e0e54186524789ae1fec0a052458ede1fca921c259099d4906372863aa47f1a5c3cf8870a46f033491b523d89be15ec279523ba3c224a291cc00f027526764f0899ca46f0e941925235a3fa24a22d2c5910b4a1b3a919d1e1061948c63d787da864f0d64193522f8a2600aa916c4df0c4613c2915c2810e5a1cd4164801b083948a600c802105921cbc20e52278f5a1f52912c0bb029603a2911c68b0ce548863ab87a4a43f014c31a81d6a33301cc163487580a64662436c86d0cba21d24ffca1913fd487611982310055238e51388e2a437250c46391c2918323040065219870e0f8290bc7610fc5485612e813aa4271f1436745a394322822283c4e30b46141a908c4df0ea2188c279459f84f6014422282a48b1b167c2c686ce92ab28944aa48d191a2243a907c6c90b5948364ab8a191285482e0378672a413138c283520780e619ca902c7730f49480e13d804d06e60a723f5c7af04ee02f42bd87eaa40301b416251ff944e253a8e4c2c10586006439683288fd71fac1864a0d84f64722467c8cf141947f65128934927309ec02a87670545231e4638938a3f725244fcc721119e27e28fcc4e500de174c3be8518927f1ebc18548c3927e230c4a683e0a3ef1f843ddc7b90f761b3a8fac935144a25328f9c93723e3289c4a051d985c209ec1d091ef05421c8c39291d8a3df003c00882c50e5a0c924acc19b080123264648958a3db08e405e833b095a0c248f0897aa3d71ef43f151e9a3c223828f3c4e300aa1d9c28151e589c601543b38504a3c7285c8f0ca25127d477e3de87e4a3bb09e40048059080a115c16351db926a230c4fd878aa3b30b142d8c019064916ae2d886b90b55239e4f088e6a3af23948eaca191331474e50287d6a3a3205420d51cf84f601543b382a0a39b2824496ca191259472e3a7803d051947263b288150836004c15251c791c2265407681b909e527d646389f50e4147163e183248fd71f5c49f8a2514091f9e3f387250fd5470e13b805f072a0ab28e0c8f1237f28d448e51bd8eb21e828ddc3cb02c5050e32a89211442273a0a0c1410032050a8dbcc791682044c6f74dc99b9246dc59b85e11671372659a8dc70bca37228dcc8ad117637028dbc5ef0bd237628dac05d0eda0ab28d9ccb1195e208c65451b18f420bbc3aa8382a35f20543ab8838a35b03343de8328a3571bd438288ab0d9217524d4ca1513511ea637a86910c0e1c223d3c7a90e461e9a8d4c3d716cd469e37a86190d1219ca79cc2d5059a3ce28d2c6f50d261c2a8d1c6f50bee157c2eb51a182021b9c13651818dee46028cfc0c706b203fa2a1c3b9233914d62a185350ce546763e18808a33712242abc889110e1cfa2a8c5570cb615428ccc4e30c6a1d8c28347bf8f821efc36745658aca1b3c3df85dca32f1a6410c51958d32086a3c8ca2d13851e3e3c887110f1d464e36e8627047a46464e2918f944224528c6c913145a27928c5c55b0afd46262b385dca30f1be433988a50d9d461634886f50bf645fc35c8706a3071bdc287855f0bea175a8c0c50f0bb545fe287917d8dea17ec2eb517b8dea180437387069033221440c841a901b1f0c194480b901a1cb44055179840645de48e8a35120945d642e84d4a2e71a6c10d4a39924a27b451c421d844e125423a4213843a197c10951718f5e1f528b7c3c5059145b63ab87a0a2d71bcc1109166a2d30ff422e469d87fa123421a46418c26190434e8628a2cf079412540c9818a032436751658e721c9402882a4a2c7069420c516184e60a228afc04b0201) (ReplayFast.packedGroup 6 0xc3e13b830e861709dc18544ef89be13ba278c4df09e113ce26f84f28c57184c315428784e60a1a146c273051916f637785bc8c53184c31446258c261892316c6130c5909263798248849f1bcc12748a38de2228a2e1c6ef0b85170637785c08b771bbc2dd45bf8dde16fa145c27305150a16139828492f3264c4bc49679326259a4e7c9ed139d23e64f688f8923327b448c48c59432231247fca1911fd236e50c88da93ab289c4ea4997944e265a495ca271255277e5138a0680c3285403049b3942a26ca47bca1511ed234e51088d2919b288446649dd9442287a4b1ca2112c523f651688fc935f28b44d74961945a25824d0ca351341067e51a819e92e328d44b84985930a284a4edc9851405267e4c2899e8a1b278428648ed93c223b246ec9e111b9240650889008e43289439048c1944a23024ecca25141d23ae51288ea8e4327c439049d793ee1c824eac9f30e411ad64ef86b493a7276c35a49d193b21ad24e7c9dd0d6926864ea86b491fb275c35a465593a2195246ac9d30ca9234e4e786548a1b2684286419f91fa067a030c8d500c123364698060801b233400648c5918a0032919c33d0f5e09dc44b917124662812157c275055d092e379824aa74f1a04380c6ed0e0118de34586e90c6d4a3637c928ca5cf1bd4973536b8d364daa908c03f2421494e13e9252a49b09dc926523784fe48da900c27d2401471613f91c4a35b09fc8d651d185024742506c4411419150e3bf8542a3131bdc8c4481985022062406c27f10190a9613d82a4854709ec15144ff89c613fa282c4e30a09206e30e881a835b187c0d6429f84f60a7a150c27b05410a7613d829c858f09f416342c984fa0b22190c27f06411c3637a870c8e171bd438547098dea1c22383c6f50e0d0b1613e82c4858709f416142c184fa0b0231fc6190c7d18e630c86388c7b186431e456b89ce15aa280c4e30a01140e27185028baf1bdc2eb470f8dea1c3a28cc4e50a310ca613f8328864709fc191432584fe0c922ecc6f70bb1175637b85d48bb71bdc2ed45dd8dee1772455c6f91155106e140841a883b0a0420e44198502106220ac2810829105e1408416a2c70a048b153a583da45ca12fc6fb04bd4e1e3489386a5bb215c96e523b84fa48ea8ecc35523b145ee348917a8a23144433953a384921ac42de53a18a1e17f42aa539f8abe16b29cec04301594e6e0c480b4a733180c2a7539783be117a946c85b25194e5637b850f0ce54e4e21990a8a72325cc48f538f842e086c0e19310a5571bec955538d8a7a19ca9c5c1df252d4e263118ecea70f1bd437386010e114e16428887293331f5c2d1c5a313314e0e3718227093a08fa9bcc82926f126d64f689b4a7031d6c3d2537f83da08629bec81d10dd4dee94c852aa6371a1c371931aa6f31b8c2549352a6ef4b340fd53758c0a09a29b9c6f303ba092a975c6dd036a4b3a954c27b25d5269e51089a68c4f184c0da92cf2322189a492c925255213729b8d35d09b9243e487852d132626aa48dc99312354dbe36e81b503f64b2c96749579432255a9b6c91525c607ea9b5c85510e54da643f821ca6cf0aa4823536581f200aa9b1c6130c4d4d860708240a6bf06d494b535d922626229adc50b0a5d4d664db88f0a6431b8499052918dba4a429abc69b10dd4d5643987770ce54d4e0dc9290a6a32144437534f837208fa9a2c44f268a11429a6c92112da117a465c00d13c2232a119c2330ac61b3a9a5c08104054d260d7823ea68f184c0d78628a68b014415051678de6459a9a1c6e101c205941229341922623ca4e4c9ed139123ee4c988faa67f07ec99ed2e311e926de51a89b6a6770f7c58652a5808603fa102c27f254907ee102864703f54c1e37a8263260d1a8e35986a3047d4ce6971898aa66f191c322845ea66b184c33d81b9104e1b7431446378c3218da999c0e10bca058293ac61924e94cc61e984dca65f197c338886ea65b0f4c65a52fb8cfa4bea995d0dd0af23e6a08fc1e90df6098412f821b042e047c0e09310929728544a5532986021222993c1b5047d18ee30c863aa64b1b8c0d992f1231f4b2c0ff49098dc20384484918f04794c6e30981b5263507160e681c500554c8e1138495036608fa990c0e104794c7e2af86cea63b1a3c10b531b904618a298cc6e30d0e208c95c53178dea4c1a98ac5cd02814c4e0539194a6230274048802aa61b08a4986530f8d32085a986c45d261711d44b5c96b12e728b44b953098c2613ac3124969946a25a2983c6950e154c1628589cd946a273432a530390ae216c39f5301884241024c8c993132128de51b89bd942a26f297fc1b510464a5a97ec08304054bee0da81fea5f3211c8b4421d87fa087231dc1cb0c754bde204846aa5eb032401552f390aa21ba978c1b325df12a411f52ed810607f2975c75b053d4ba633f85f30e01490630c9240924f264c49352e78dce181438452e5924211744b6ca2112d94b8e5108908a5c3214c427873ea56319544828a3513994abe37682290e02278c51a81dd255d2476958891ca5bf220c440873ea5bb1874440881aa5b70e6488a52d98c321ba431d52d78c3218ea31bc4f50c6d4b563aa87e2a5a7035c12052d18c3218da4f5c9ed13d54b3e1138491047d4b3611f92cb9226241a964c22103ba4a0412552c7a2ee07fa05bc1dd2539)) (q (ReplayFast.packedGroup 6 0x25be943896ea9bf0464a57d4af04914f0e36c84eb2785400680684212001537636d9296a58f07949639166a823142ca0849c98c52272421a54db925a239250eca1d29ba536c874834d1f3d5376196834306823e8aa6dc335066e3eaa50eca1d21363e2c19d908e943b28747c48347212553661968345068243ea511c3350672444a50ec331065e3e3a50dc1a103ed190602885218eca0a9228ec6130a3a27044e58791139a234450e82010a422192315d4911381147e0ee92c726e5147630986410c56147c100890511a22734511851c8a3f147c29389cd14362192a08c08328212d6e0f281df16b5535e36c86288a8f151c29c8672a9ab1ddc3ba8672a9a71b4c31454d18ec20ddc15244d98df61be426c54cf83be07faa66c4eb26c552f636d94bca8e313aca3854cb817e0e2c184420586ca08129b4c3190e7d27264e4896492d7077c1fe884b26d225ac22e51f1a3e2253aa64c2270dc612741204f659eca3c6c0aa8fd4a94f529c2a654c7836607faa62c91304814b3696681fca98724644bb54c1923a527aa5fc55b02324fca0ecc08103f5074e0ec801303a552f60ef8829252d52ee3bc82c8a973244c9c153a9802202ba951c1dd044219f40da86dd275218a44e089cb237e246c9518248a96f268448854b584964a4c314549ba9362442006c0e101b213bc4cf800ca967013407f54b18bae467290bc7bd242d52be9f885c0a95b1ae438354ab818e0c92a54c0672739529e0249208a94b1d9441c451d8a3a2192a51c08502c5528627485a8a93f1b4c380549d8f3621b2a4dd1bf28455266419879525bd525e3b987570e7d5256088824ea9274b7c4555491a37e459aa47c2290499523602682a4a9170ac417b47978f2e1e7439f42b385660bd2a44c75d290f1edc39f5485878a2022a10c113284216faa41c79f10e552060898248a8ff4754277547d933e24caa3dc7ff0ff61cfaa3cc8ab0fda51b42e05477805608b6116813304bd51d6110824aa8e7146433953c38c4a4f0c2c254718db2462c9e18624a8df21ec4d0546d937e249c126546b905206e42549036a8d313a42d75467922246fc4db9427a84e09229f5c07727d64daaa32d1bf0499518e3ab916d28c31cbc41d545f8ec613faa2ec0c301fd516e0c685d8a8b3143c2ea5457844208faa2ac3bf2339514e04b81eb24a95146427881aa89f19c410b544d8d9616b2a25c7630a094b4e96985aea893044c12654478a164e4aa22c129005504d6282875f0b5904c609881350055264e0368992a88724743805441a51a1e92a1fc0a5042550f642888aaa877029410d44138826206aa1cc65b0cde0862a1bc79b0e7d50d63b39208a86702ac8cb51af889a46bc22a54318ce2086aa17c1e9043550aea158628a85b4d8ca15c7912853279438054278ca216f2a12c4e90aa5508e1149166a8431ac4124541f8f6e1f92924c6892491507603382f6a837244c11e541981c24fa2a0bc07702b94ff628493fca82b13a42bf529b89d61b6494d9362a827013c281541183ba044c0fe940fa5c6472aa06c0c30205502e28581132816472a9d4d3a90c51502e4d3852ea8131a4438554078db606dc4148628a80b13a40d7863884071a1440e863f09d2080c29654038d9216baa00c2b910be1e129ffc0d70b5d4ff603b8552a7f726cc48b53f98f3e1e6c28153f780c602ba9fac0af0036073a9f9c8ab0fda093c2df93f1937a248a9f7c1b7252d4fb62ce8102a68f20749a353eb8f0e14ba9f4c6e1122626bc11e93e78d6215fa9f2d29503f54f8e2b0873ea7c319544d4852ea7bf4ac40fe53dd8f5a1d0c3c687d727b7277c4fe53d9808a02ba9ebc021039d14c62989299a53218929eac9b70b81472e49089bb2395080e3288202a7a7194429653d18f7e17442b553cf8a1e175a9e6c1df04054f2e28585bca793012428053c78eba21c29e2c5610d9d47be0fa91ee946f02a434b879f274116ee51b85baa78726cc4e353c18b8a1b3a9bdc6d909d64dec9b153bf84be08bc26853bd8ec6140a9ddc81d27731f2c44d48438abe175241ec8430e4e20f29dbc6930e1d4ed68b091ff07d14ece35885bc83df07bc0d653b1939a27029d7c7bf10114ba637081b525f613ac97449d79196275a9d6c6910e0d4eae3ac8502a7534a540fe53a78dca1a2438353a380aa1d9c15253938ab616ea9c7c6d7274d4d4e96892d7039a140a99dc66d10e54cb60298502a5e3157c2eb52e9a52a4d8a964c5890d9d4ae637387068aa31e7c2a852af918a2392944c50f0a994926372870aa48f01140248638a47b01a4339522989f64b42913c50f0a9d47be0f8802aa3db15f42dd89b7135947764169288a36346c43d351c789be471a8e5c6ef27454726347938ea36b1b749a951938de64b228b7c6dd25713ce61e39246946b09f48ee4a2d84ee47b2513c6132325289634092ae93871bcc4e14a218dc64bc23f5c33f0fd5159637b8564943f10c49c94a1987b24cea50ac6ed25d1284e1ec932c85131d4c1444a1184fe4722507c743244d281e13f9228864f09fc1934a0384ea49224fbc74d247916c613f85b093e70b4c79c495984f225624f8c2d7236924fe13b893e93db09fc8f749e184e6472a126c6f30499264e13e916e880b09e4202440384f2100a203c279080d100613c8400855b09d4156430d84ee0c32184c2770611) (q (ReplayFast.packedGroup 6 0x52d2b02c49f2c091f961ad87e4ac0b06e436e9282ac074dc497556018d364d42affc2ef10d957f61a2833906a244148778fb9064f031c19355fb89660a3c22755ed8246159c2eb555baab21f843dc88aaa86f244c51586a3113511ce372863888e311cc35984709437286c0d0800f039d45be3ca94369d9719f48b74e9f819a1f0caad4e8fabda3a3c1a0834f1d953a3e74783491d3d141e027875f0a0d57e626a82b108d505160078011028957ae1908323002257aaafbcdff1c0e22bc7044205818e0812afac81b0e7d57ce3e4873e93e309d44f85267a4ce101aaf8c40909ad52a60be94a8abdf019c05655ed9dee3b0c1a28e94aa730134a9c55eb8e4a0a82af4c18104d9579e0638320abcb1d6caf1c04d0541578603a802aabbf05d4136559b82ea566aaeec7790585576e4088406abb30e8c1f955d7814a09aaaeac75b05e2011c15055c185d65702ae9c7a50e5a1f92adbc2f307f1562eac586f90dea56dcae8ce0b116e3802ae7c5b9167157363bf82c6ab97152405855c98e620af401555c78ef20b1aae2c06700c60f22ae1c22726311fae3a687eaab831de403382c6a6e71ebc186491da6e624749c755bf8fe237c2adec77f058556ee4738980ab7301b416055b78df21bd4adb958b117a380aadbc8b12b1556d60898cee99c333840898b0eab671eb43eb4ead9d2a3b0c1668eacab630114058559d806e08e4ace559f8ef2567aad7c067058956b603382c087cb47c41f255ab80ce56a63bc82c4ab4f052c1f455a580b60232ad1c14900b6022251cca391145568691a958eab3f0b1400f873eab3b239c074559b875e0502ab9c3b72ae5566602e9584ab2f1dfc16242af80ba0aba702c8b5117e22ec70255798dee1bec0619578ab2b044408a8c70ab271ecc186557982ce55e2ac8c76b0f19563e02f839b2b095636033802aab171be437a95899b8236fc4578db6ab0f1dcc37b86f90f6e2012ac2c76f0559560e37b86f9101556063ee873eaaff0334406554d93c63272a4fc8352a99327633b949e991f327424e8c8eaafb1e34abdc9db127955e6031813caaef1dfc900557580720a12ab9c6f70df60334036814488b71a6c439445988b6194c22c55718d2e1a6c059556f8412286aab6c44f0c6a1132ab5c0cd076e0c92ab4c03322c1559e039806d0bad55963de835b246d558e3a7955f2ac347343eb54858f6e1dfc2e69484aabf00e48b0555d8f660e341f191f1061947d602f91f4aab70efc19251f58eda0e3c1f191f505591c4638887190fad409eaad9027085a428aaadc42308424052973c69504ce4b9a892c50b0bce16f2855c67111561dfc1e184670591106640a8418a05f40bc85584272249544e02181672a25449e8578427224d55663db87e0aaaf15143ac80490a09553634d81cb25b2553431e55558c52464499053c38cf24f0a9e3c755278d2196423878910c9554e7d5909b06a2444aaa8c3230652031c1c2554f8f3621c2aa6c85503da552e43882192a4b01243ac85450a053cee3de876106c21f92799c35f009a041a798cf3305b60b5416f8f309e673ccc16e82d11e753ccea928f32aa9342841a68fb6a47348e40804fb18f8652aa7c9cf9321723f0c1a191109f2755247d883411f2555261a683472139551e58980e119d9551602280b29f233e4485b83371f813e4619d83351f21425687b8fa5069a4252a97d5452a5e3e8c19c8f8eaa5f0cfca9755459f8a42ec19b90faaa87550c19d834d212d550e7d383351f29550616882d52135094612880cb027554fe10680acaa7b007400f9302aa77011ca9cc761054150ae33b942aaa6f0ee416154c18cee5302a9ac495236954ce0708164aa6317dc383429f8eca0a7a4b3c82712cd54be1a89092aa5b013414e54c5a98a247aa95c907122608eaa14d18d04814cd6489942892cf4cd40dc89cb12ce10daa94c3a72a4d421e8668339210d549e3e18322aa4b0b5c8435523848254869a08160a55b0bb414e4d259a4a35fc1fe8d4ca31f077c340918e886b10d49568964aa3f00840eb551da256409c21990a2aa371d8414f49938096075a122c77f132508ee11d86a5048954662df95178d421c02a8ac04f2a27030c0805511818e0402a87ca010f19543602880550c71542e3928808aa1312ac1205507924626f449086f30226142c46986a98d5216f2a0dd41b123d540e48f80e10dc2506a0ffc68703fd540634486e52a0220548b19502aa0b4b2c9c1550390761d8c31c5501a5ae4b440d28053039d53fe0078100a9fb49c416452758d1649d2a7dc04b009e18e22ddc7f10a16156c2dd88a2824f1d5417c41218242049c01554d1809a5342a7cc0c3027d419e4ed8932a0b3416482e846f20a140fe4f3938ea013145c09485d6a003402480084270846410a804d00920ce10b481f52a1892e4a82a7bd47d09dd07be11581eea9eb08a424b887b2615003606e800ca9e71e3404694f191ba28028c7c1b30dae463c99154ef818e53b60218100a5f3156c2df496fa5f225bca1154dd836e5372a75c08303f5538e37394e2a58f06d433e8221258d4c2e1fe930b25f12eae0ef81dd175553a602193f6a60b1bbc98254e78d22181c38753e18dde142c9f0535f8dba077c9af54e584424dcaa71c6050e195386343808327994be60f292f8a763142c9d854bd836e52f2943c56b0d9d) (ReplayFast.packedGroup 6 0x273c4bb57318abe17e42d656579432595c584572f8fa232e2b96c4070e2a0a32a24c22928915cae06f8240ae530eb41f9572780da04eab92d4fb02015c8e1e98bc8a88f1784a2351a9a3522bb29fdc55b27f615fa384c6950e115c8690e86ce89f713ecb0e431b8ac20c6c3e4571f893e302aa32d465130d5c762e48672a49f18e492792d6a8cf044c2ad9467048150962849424ae370c441bf5719977e0f7c57957178cf6209c11081b9093e4a42b8ac4eb2e155c4e47d89caae2323dc0b0570f8ab65bd2b86c5fb1b255c2e33d86d90c490ace0f582b2ae133b9475e81531c915c1e1ef8caaa4470d7c08145378df207b442e92230a6e465ab82c75f09fd5c0e2ad850b0bc204642de57018a1e17f4b1d56ff83da50cab6fc6912dbd5bf63e3856aadf717948c556f987ae0582b71c1130ab61b7c379822910f60934b71891f0c9a23f2b7bd1450af63f0246cc8d901114ff627493fcadeb17942de56f38cc622aab78d10506b243bab61c723101149063449240acc75b0cb318d2aaddf1a4428785fb0a9d48be272922eaddb23c40b052bd8bde4af2b75c68929f65a7aa53c5fb0a1e1a44a53965891c701dcb2c48d991c62362b74c4eb1af55b9e8e08160ac9b0facb2656e38de65b8ab72c85d11555b8e2ad81130bca5954124864911fa247ab70c5ff20115b7e2fd8706adbb1d543d056db8ab658dab6cccf7079e3322b26c2b12c995b5e67b83d3195557c6af88488adab232c49d56d38bfa4602b68c30106f55b3e0548554ad9b26f44e349d3937a274ab65c55b136e26843249392ad93065c2e6818ead8f0134b3e54618e465182b62d13b085a42ca813d0272152448c213902cad87598c4138dfaad830b2428a877f0bb95afe93882c6ad2b1c8cb4a488b8e761cdc273888aad7b0bd492982fead77030cb5b56b985da5a2ab5bc06302755ad62a0853f05fe50d602a9434ad67140427f91e700921d6417f56b18ab6142cb57c8d313a14cf699e8162ad5b014415156ab8a921e9ab54c3bb23595a9e0289444ad4b030c09d56a3834a106ab50c2c1058601c4938569f8d1249049de84728b0b150492385028a27034c19442b38a26488a049c093056516062c086a10b095a76147837aad3744142119102a2db0bfc17a877922d94eae29f93aaad331d8415156978f7a1f82b4ac72d0fc15a4e289809b0aa55a4608985bcad1f018c056568d86ee1f9ab45c76506d2578ab44c46108395a1e1ac8102ad0b1d8c0279208acf75a0cb3d512790f621e46c35031a24e40c2231c46508c619ca32cc6590d9d5a0e39387350fc15a062ad93f2a8df1bcca37567f8f7a0c8aa22c7610549040e06381028247048ca22567d8eca0a8ab3dc75d107159e628b85dcacef04bc2ec550f8dee143c91144e189c2543aa0ed41d05fd59d641e9032a83b507405756738fa2038c2c156718bc6369ab37ca8f152600aab36c24902161772b35c50f2bd959a63b2883aaccf17642ee850f0c2159960418202acc7208c4128d1eacc309ec226565f82220932b2ec30308ed596e00780110275596634885fb253d595e50c83dd190559562ad81130492594e9f885bc90bf217c28a91a6a4e7077405b917724e5594684f8a2321d5593eb2788251046343ab27cd17104e36cab26c28f05e9592e272861b0ce5592607880f700553ede20696469ee33edc3118f70ac8f079c0d656458cae199410b544f8cba513ab21c1eb00e95906140827d08d558fe88691170c464082b1ed10d221e15d4889563b8aaa153c3ac9208ac73018c02180b09c97392c7248672ac6f184c36c88fcac6b1a0c36f84eb10464a6694c852aa8df08a4a37543b83da50eab19c455089a205420e563183d6026410a53cf8bfa4f3ab17c7d1188d1b2e2ff87090cb6197c2eb86cb04bd533636c94ccab3f09f4acf556386a2558a8fac2d523e9537641494dca61708a498553618dc24d82a63c1df298d5726343934aa53719e494d537b8cf24dea3f2c7bd0fc956de13e95c8aa7f062cadb5495808a54faa15c6d32855288e1968a22a8af0794a4a46178d0e4f32286c6d728ad067e30b819e89c3138428656218df25882a54c2e7295154de3bf9536aa631b9ca9850ab80e242aaab7c0652add3cce0638f32a55b011c956562d8d264d42a03c67d280d0a261398288940f0d6c50349f7807627da2d8c3b90b6150b633b86d3285911ce34484728c83112c320562b881e4b72b14c77d10114bfe37192fea447186491145cfa34e1df42e78808ac4f46fc379887b253a08a432689a0a7a31b3c06793d0a3db156c8f65625845e097ab11c26103d2086c9559310a24b156c89256218c36139434d88510ce5587e89b8fb90af644c2b0ec6890dca4b427a0c4e70e6e139439885ff1e82175ab0dc4e309ce1b9c30285a6ac331b9c385509590a2116a846c4e30e761ca4347863925a2072c41d488b91161b3a7a4c2090ce53d0609788070ba93cc617682a093e73cc47a489f3211a0b647a04f919f224252b0bc2832a5e0d3caa15615890a1b3ab05c5ef278552d6aa8837ca1971b74a5a509d90ba582a7a4cf311e92427416790caa8531b4ca148c9ca68b0bbc9a2561385de5792b08c2271d95583e3468638ac1b1a6c30d84e510aa582e0f68672ac1307a49595607892a089c11f518da71e463499154c1a982092aa5ac1b90442)))) (q (q (ReplayFast.packedGroup 6 0x340c8158cf911763392815c8bd117233a2681cd0319f622fc675428bab420a2a80cc5dd0c15405e00c80110161404e82e82cd209510ce8098433225e10bc210902aa027404c80b90bf0856429280bc4230862429a809d013202e109480c512f886640a42149036886710cc2168427225d02b600c8011015954bea97954306a60cf47c4583790221012c1ac01900220b1418982a0b06724f44a482ad000e0c32c18d5152a26153ac17c26529cd60b608c824f83ca093a9d6c60727595bb61339316a5fb1a1497e522f8d3248bc01580990a9d274e113887b13a5508608994212dd960ae9f294ccaf0326dc8df82212f014fee37092412c3a06bc27493fb04751aae2ff86aa8377066c0dd47638ec6504ac14c44322c5609e34b86930c2160963ab88671075381658983df19cd22ce7028dc1116636dac10d8211955144e007801b03ae144a0d1c1a30469608eb4a9262b04332bc45c8cb0b03f09ec13e82f4b03b24e4151875b0aa5606e06683288f5309943d4581985fe0bdc03382c8b02f011cc0ac75b0545413e3f8904e8643033419058138c3e18640eb5811902a105a99ac6df01c24cd4a6456ad88965ab2c07c7430eda14a43c6580d8e8e27c4be1c4ef132e24daaa9c1551e5d44aeaa997c28c771a3c31d4e83a25644ec21090b29d033a0474186ceb0171b6c25397e4b0130aa41cf58078baa176428b813ab00b2104b07883ab00700dc11c80e8b0030b6caaf57ff80be0e3c15657fd80ce0b8c05950ada13242b416a9088a02b405421590b2aaa75ff4aa9834106863f12aa9d7fd1f660d34aa957fd869e0d441a28faaaf875ff4be18f8b06a6554abe1c3492f855ff684f8f95068e42eabfdd27128e55fe6425845eafef1f1419154278366464a944c9b7237e509a2fac5f525114d662ad85e5022a16fc9ac9332afeb068c0e757cb8c325f2aa87d3952a1e5f2e30e8840a77f098c0f493be8d9702acb2c46b3897e217419487c511551aae09686cb04ca1ae435e85d70cde097a352c6ad0491050e35986ab02860922321c5eb2f96190c4f186a4afe7221445551c78e9a15ec8e357f18a4e13babf7c0bf06115fb6241880cafd70d84a2257e9828e588ebcd8db6ab5740b4819842f202954d6ad5846a8457089ca9a411f823e08acb1147c78f8e0c92bf3c1b50a3d5296a528450afcb06d48c9566d83b619bcb3657e395165f860f688552c815f7eaab85aeaa331e643c992de8d4b093c12686470d4950864db91bf2841528e1ef94a28c87248ca8c89bd0c861702bcac01d004604eab1cd16f10e548a6418868d24511b2e13286ca90cb1a0c43254d38cee534ab18c6772f29104e42c8412a99b19e4a66522b82ce58e2289c6992c6111863e38512821311841da8483021248ac194451d8d0a1472aaac6dd2aa9471e01d91c6a86f1b8ca1b55078bd2541a2ddc5e10b755f760ef93248a6319e429852e98cfa4ba2ba6d74d0b5101fe03f852cafb715843e457d988825f5e40a8840a677196c99d4cf182260444678554d8bd65f2caa657d58bbe50aaba8c1132ea216fabe9c88528795f4617483f6af9f02149ad57cdaaae0124282876310e15f2e2f597a8af9306dca1557c78d5a2732be2c76510815f0e1a58f8eaf83214c43957bf8f2621cabdec75d10813fb618883ed07013dae7b581551fd95eee401812eaf73351408c8cd2ae6b5cd441557b78232093abdacdc12f6722bc6df56798abe59e2bd8d7751b255ebe2fc819281270fbc04957ad8d1a4b62bd5c01f004a139409d85d6af5326dc8df81132767093c126865127655e9e0ee824eaf4b0f5c58d56f982225be2b35c5fd2cd55e8e0269222aadb0a3cab645638ac6035266cc3d719b15296a52844caf375e6c6c957a18b5e16ac2af860eaf3f07b4afc579d812e4dfabcdc5f3165959861409660af3302648cb412f825e17e4bcbc55f0bb1266e480899aaf2b1b4c31257938c3e187420e579187ba32e2bc7c5eb1a895e361ee83df19055e2e03b8218a63f1bdc98f44fd89fa18e259dc119167516462ce85910ba95e264cb89fca843044ca1086510b815e1e114965eaf0b157c2fa9458af0701dc9bf5517924646fc4de89e32a2e16f2352c6a50e015e062ad94278226509aa8cc923237e26f44f19518aeff0fbc090818ea5eb19940f592f4aefb014c2a7577b87da32f2a18c65d28615de60da8628aeef005401381ce8ae315c4b1b463fa5ae18fc34591e6aeeb179c6d357738ebe4822bb8c33920a95dbe02881d68a071654281576d87f611aabb5c98512795da60d792cea77b18e49de92d6aecf021c9394fb783823eda9a4d34925ad5d9611081b30a3d5d8e14c837aaec30b4cacc575fa37e4a72baec80328b15d6e2519732aeb3402490e575780da0b1abaac75f0eba4b429a6c1e522ce0aa49a6575380960742ba8c9bf124e0922ba7c07726b55d363af87e2ae970a3c1f88384ae9317e497854158ab650523c4c78919314e469c88476ae8f018c01557458d32180c2aa574386020f229aed35d04815d0607084eb144d5cfe61a8c2509d630aab74cd6b2dd235ca7dbc2311f6d04d609a85a8ae7b33fc1eb8b42ae7702941f8821b05fe0bd40f594baae731a8412057378142071c10957358e42285ab99c6e101ce09021ecccb107b23332679ccf302262c52b73d6e70499273e1eb816292ef) (q (ReplayFast.packedGroup 6 0x34fa98bc69b023d4a6e1339542997322c46a84a918426513c2a4845a951b21b49ab878725351ed6341882328e1028605082188d5f20d431d45d98be25e3c8c18d4089db62dc5fe41e1835e4c82030cd3900c263546a540db8eae53543d2407f80ee4952030cbfd00fe2c6c03081e904c613146998d512a864c5c2ef86bd0dce097c6a084cd02160384bd29521299101fe5fe806104c6131469982271aa221ecaa185df25ce35043558d450ab61bbc13181e92dda4924a7386bd1a9234fc12f96370a16042c4dc85bc80c32ff45488a8d18a6634c6a58d392a4634cc248806116364b9c1338d410dc2354443d88bb1a9e4edc8d2924929ce177c2ff86bb1a9234fc6a2943d0c26142c06d84eb0fda1f448f6406198a6548c69998d31a961a545fe80610bbe1c1c35c86e71aa2350407085e50bde635c6a28d3f2eba334a030cbfd1a72548c699849118a6634c6a586950442018403f8cd32572350437080e10482519c4888d45237e200c126810b295a176206cc10b1006612203fcbfd0442470407098da80c3548c0308387099d01865fe8d392a4634cc2488c5331a6352c110889d15222a3403f80dd01be038406c8d410c0217dc69f8d450a16044cbd4948f1222247c4918973137a1704b4887b10d5e1a8423b8475259e0c340cd8943129223144c2807903c64914030407f9a72548c6998c5331a6352c65c8d5117fa12441108a91151a1b8c43d94c9122224548df89712f52589c4d3824d253a11dc6a280c10f6a0434323865103c20c342fb85fb1286350469f88c509da01fa65cc14717fa34e4a918d330922314cc698d4b0d2a08841958d51096e1b8c65c81131a8a54c46a081050fce5cbc7e25523aa4635428e0d65f23825be2a91d7b918a634e4c698d4b0d2a631265ccbfd19725e4406f9522a8cf088407085e528cd6326bc08910b18b2ff425386e316360884c628d452a6235040708241122246fcc6458c5963663142ef85e531b71c1c3738d40b18b631458d8113110a2ff41108851287a130ca3c87ed19a65e9428593591a7e63668bd8d40af7322145fe8c531a72634c6a5822104ce354445d8d4f10a2130caa194e70bbe17fc69f8d452f72142ca3c58d7af0e49fca64550981be5422c6ac8bd1aa1634ec678d50b1a30d2c7ae58cf917a34e2c66c82d10624afac65c0a5043163265fe8221098609340888cd2a50b137494280b6b18f22dc6a958c59176353a2b5c7c10ad545e60ee9178b18722f46a548f991f2263ac60c69710e562fe3ac886ab0ab1c8c3b99854b17b1a5c9ca58bb8ade226ac5cc1e7256562de48998b5a7063542c59c6970aa962c62cb9514afe3173440556ad8eca5ab2bf7c7472fe1478e2378811084a5fbc8f1882a940747f48f091c30e32280a333c6670cb619bc33094d505e614f43d258afa1f2436c1ca8ff8a3b7476c15658ad8eaa1f82c55c6e909ea169ac54c8550d364dac43787572fad629e0559194b0130f54c0458a583ce070495958a3943a0dec65e58a19b7a22e46df529ba89e50c40d780772535627e30686370c1d03160628100b13b07a412f589b908e0794341811304526266a838248b12f33f41eb8b40af4b5e94669589595c222ec56c5893989e31641fe8c52b1233dfc0a48f2ab11f475c076509d8df2427291ec1eb2479593eb27903cb11b0cfc84752598e464962b27d051066e3dfa6d8d64f1b8636c44148d14b11709f413f83c8acc7598c7038d29105237e2b14c6730f7e58a2c44c1ed03d2133a97ac1e725e9621e070932102ba5e0e0d79782b10b1a14a67588390aa49ea34fc1df298e06cc24f8905120e273448986ad0d3e08fac40c69504ce50eac3fc4bf2fee549c455587d8eea535429a85050d1a1e9a92bc7a50f46215492b587b830205ac12f4a23b0f6536451190e8b0f7426c85d833321255b1633e82210372147aad5d27f269d08060408200a2f3020433e9179016d287ead58a1f2d89428e21790a2b0f310947415877a15210a4891587585de4aa2c39c2ef0f4961c62f784eb0a6161be28585e9022652bac36c49f04424de49a7975f8c8e5d7c488534f8dba4d3ac35c69b10a207a437d8263262e1adc35d86bd0ce650f48fc825eb0d3098caa158678d36520ac32c49f30c71b5c94158618e7e1e8c2ab882f081e5142acdc2592b35617e1b392acb0bb1d3c1a8955eb0b70e443fa585983d2098cb1248d58a161a1c46a88d125f9615e94593a5008a075ac2ac84110e15b46113849d299211dc06b96d0b0a7211c9a654df8a16537ac28c1d70431613e43d849d044e11d2c26c28f0b7745bc17b41438de6142c08c81430b751a9637989bb137e234c49386a4b0974f1439f58498bee5e5a9c2c381088a0dfa4bcc073058906663499384822f0c041bf40db8ab61b8411086f313421ad447e8911124e25e44dc8241259e523c94e8477288e00dc06d8199022e4934c23c8cb128d61164929166b087199432b8218b0831b94923969eb07f1d54436583d81ea03f4015521ba436280a933c7130e36499c146583b876e1de490055f38c36187436186c52be560e6834900b086241d2b96c7590a0957de2ba852509dd568629f84fe927f478449f55438d2a1c3a897c45712b1429e4a1892d12ae5cb2459c8b32bed429683b8f8320fa1fac82a502b8f5e0c3a681c77923320b1c038867299cb) (ReplayFast.packedGroup 6 0x26ac6a080e11a722474276806116ea45f48bf8d490cfa535c4e5891b2df145fe48e93931a9e1a4c4d586e5274e20d496b92d1039a32e28bec69300c22dd45fe81af036a3524372883525ad40fe0d98d33a6da08ea4d5cd391a6626ac6a74d33923a45ec69f917d1a921a24a988d450a162c6c0308b7501061b9c81f8d3917fa243c68281b303f6241c4898d5111624e0c6a984c51a65243e3428835134a4b440d784e9121d45f658d806116ea24748bd8d3f01061a142768bfd0dba06d49f29778a07f24742768b1b00c22dd45fe8c5304d24a8c9248d4899a706d433e9554944f0384372868926c2245497181fd035e6104b758f1893cf23044ca84f2934b20d4bd6491db1a6352a447c019020116069c789e3237e5392276cbfd00c22dd458d881d09da314c0ee822119a6223c0418d3f123a352c36b938f13c627948df8913135e52041248d45021605248c189ef047a09046a08d49035e1a2c31e84e91aa222642c0491d963601845ba888f010634fc03b8cd309da314c40e98d917fa08840308b7501c224746a481b50cfa289c4f784e912225bbcbc08d44923b2ff407086e1044201845ba81dd2c3a490427481af28324c8448f891724ee09244d98d45021615fc2ac917e911f334c5fe84ed18a608840308b7503ba207458d96251a92223c6a086e101c22474b0e924109d206bca0c9321123e2694483891724ee09240fe89b31a8a042c342857f257a34fc2ac917c923b2ff466984ed18a608840308b75123a352a447cb1b09da314c66996251a9201845ba81dd103a2ff431b8d3f0d0a279c0fe81af2482223c6a589a7207d279e58d84ed18a6334cb128d49103a18dc5fe822100c22dd40ee890525c646fc4f3948104924e3c6a2810b1a96468c2fb92410a2e4f647a8562597fa08840308b7503ba1b740da867d03fa241448392e3237e244c3c889e7290227bc9909363271e351406b8d4109d2352c2af86e70bee16a2669cbfd09da314c110806116ea077440e8b1b19a658946a481b50cfa07f44828907237e244c124814d13dd589658d881d0bbe44949d38d4a99a72ff4110806116ea0774041815702a234fc124891f122627bc6a491250c6e352c6a081e1248127be36e81b50479194e3cf98b289db34e42768d49103a35444118d4f318658b4a3844ed89da042c40e8bfd00c22dd458d86531a96334c09c9125271e279c4f78d39134e4b8c47d97a5111e05840708d40a24b17cc2f8962699a701845ba8d4b103a2ff458d8d452f1e627c9c789e725c6334c0d791251a8218dca758d3ea24b01845ba8bfd271e27bc47d89e5135e278c4db80e10ab64dbcb7a912502be13a42848d3f00ee1a2c2a74cd380c22dd45fe978f271e279c97189a713ca26bc4f189b71a8a20744478d4126de44942748d3f0d1618f2447c81d00c22dd431b86e91a7e080e04182028ca7194cb128d388ca72074b0e9241035e13a4372868909da042c5fe8b1b0ca608ec48b927711ee351409c8d392f4a05842ef87068ca7207492081af17fa01845ba8b1b01c2350431b8d3f01064db440e8bfd248206bc6a886e3047e1ac469c8b1b103a49045fe80e11a8218dc69f81af09da2c6c0308b750106042c0fd8905121626dc47b8653027235142f493ca8ca72c6c6699543139d13b640e84ed111e194c9c98d4e921f243c0fd53939a7226ae45d8d508ca72c6c3298d332c3a490402984e90dca1a244d592771a8a54c43838cb9a75621b24d5cbfd2cca4902329d241035e58742748bfd00c22dd458d8a8f152608bc69c8cb92c4a08ec35180e11a8218dc9c98d3f1a8a1a1404185e90a1614b44d189ab146623440fe8653098a13046a98cd30fe2228ab12d69117f932e61178d392c3a13a437286190df62c6c5478a93122e26cc93b8d452726350465c95438bbe4e9a65ccbfd01c21b842bf85590d9e221465c52bd80c22dd4284850f1a7e1a1495e53938dca186427d9849263e468c3be8556a4ef245c4d98915134e01845ba8bfd26de350431b8d3f0d0a020c2f49276a6df1b8407096fa911f13b45fe806116ea2c6c6a486130dba06d469c936f0d721b9c6a88d41094e038411d8911122a245c4e289b3299a34fc8bf8d450dde17942ad8583111e26841138d33098a1b9c6a086b917fa01845ba81b51aa2129c070823b122a2714a668d3f22fe35142f293931aa54dbe2768d491a72207458d95431a9e1a4c38385df17fa01845ba81b52c4a354cb978d3f01064dbc0fd982b1a66242c6a088f70bee35142608cd3022a273ab97c6930e0e177c5fe806116ea06d48bd85fb1a823514070855b296e34cc9c996f984765a462538d50a72701845ba8bfd122224544db92e325f619449c984c10fe2334aa5bc6f10dba184c11392eb10fe52dab12c06116ea2ff442884c510d634cc9b78083010234fc3cf8c8caa8735244118d5089db550c6a48b1b1a9617642768d3317fa01845ba86d70d021c044f392e304e258940ed92fa89db2ff40308b75036a1b5c340870109da2792b32c1af3169080e10181af03f5550eaa18d38ac4f350431b8d3eaa87352c58d85d917fa01845ba86d70d021c044f392e3134e279448995431a661314c635543903a2ff40308b75044e12449679361035e350431b86e92cca34faa91d1bf28e9018669c8061197332e46a954719162354a2ecc5d90be6))) (q (ReplayFast.packedGroup 6 0x535e96581fc9e6b3d1479e82cd1e6952b64b49168a68b4d1422754a9a0ca4c0483453f5808a4fd2a3ed1cd0511504ea098ccca8ef1b5c110944322cd51c60ef9465a5d64b2c97d5459806a5fbaa27c0a504d9504e66488bd19794f9641a81cea7b3007c01481f72c954ece3468872a727352c97e538f90a21a5ca8c8872a6c7434c16d90c6a69719e4314533d8c0616b2992ccb717aa32ec623986d198d4c3e4899360a61b43247f5839521d12a3e37c95bd151e5a8293bc0530a0123e6bc680852a6623e426e506b83be4bf2830c2210cfa5f9a82dc1df2695411e37184a9284d40f636c9870a073519426e4fd384424c927c0c6dd2fc93de67bc8ccc9ef71b84a334f799176332a796c84b03ca123443f83fd26193cae11081dd26493ca6110851e91ab1bbc46a4f2781064cf497e47018daa1c02500c3d70fe24d624fdc05b0a4e0234a78878e8b4b11f423f85a493e31edc92f472199ce33dc32ac8bd19fd0ffe2cb93aa833f067c9b143038eb2504a152c3ad2b2d067e0cf906b2766414c199905b06560cfc152906d0c2a3e02152c32b239e0bbc837832b239e1d9c7988055054a10e420f85210b3e0ffc1658f2d301e27ec8fe895513e20c0c832900b26da41d230ac1850b2e04122dfc76d0f1a55ec8e1419f833e4d8a2b7c18507f113860fc808a860b09dc05f805b1181067e0cf906f20a60cfc1998f8106565794177905a858f05f41fc419f833e4d8a157d44f08b5067e0cf85270a36414c19f833306563cb482d8f8105da011c9c7419fa0a60ccc82d819f2766414c13b832b26c6138402692032d160a8422284390e460abc1828fd7017e0b1c824805f20ea1d3426f900b007e48b44ca88c103364192163c17d00ce52a416380b103da4c3a157cf2d033e06c41c3856f055e41222b7c19f075206c2270d053067e3e02157c2d727b106c619583f2833f414c0cf803526c606c41768f2c83630ccc82d419fa0a60ccc82d819f0eda0aba0cfd0530666416c0d8819f055f0ffc9b141b1859606c43a69053067e49dc19591c309c227f4500899711ba13bc2b6856f055e016c04681470b7e0b840828f788b7f04147bd456f8596414c1999277207a411c82882e3028e569479544e185964f921ffc2e120910abe1578f2905c23c9a157c2e705da40e20d8c74d2af9067e165819f27b2414c19f833324ee0cac0d882af05da3de47e98305808605f4a2e42af865640f47bf8fd5008e4e4a0cfc2cb0e9a414c19f87af066609dc93b832b060a0e541cb819f03621e344fe899709de15b42ba82af20a23dfc0bf9060855f0bb47bc8fd3008605f4a0641b186563c9c7958f151e36013492e419f8e9a137c02e93e513f627f450091fd0e4223044cb88dd055e1854afb97ef09e2023c04681df07fe21242b7867d0362058447888f7136e067c2df86a709c219529f2c74d0f194f663b685270e9a55f44f853b3a0a60cf4834522d807e48b29c9c16728b94e3e0be938e9337484401f862313354e3e80b80fea6db066caed525d818649729b1d04124ef0ce48294f87933e237c0474f7da4ee3e0c7be833d1f0d40ee81d9045067a410a99cd339069e5dc299cd057066a41f295ec76d23b53cc60238f30a5474a8c81d834d20a94a8e19d833720854a2639a8840a4ef49dc82b833b20f949de1a9833f20a945fe8bf8f7d065a3de28bfc343066240ea828d05106561f9a892c32b0209266e4cd81bea0a30cac8288105224914862238520a0a345fc1a5833f20a145fe82b833120c544967bf8f8706663df26a9c0a522e53546089822101be0f740b088f111e64a2448997389a9f22ec6f4421783d25cdcc53821b042e182c04b81c128ed352e99c84dc9a93123cb2e4d4587565c9a6a0c6910bf652b4a2c4d3f9372247c9d94d058d2e2154a414c8d8ea613c4a3e828898a7411c81e82cf1e5528be51794cc97fb1b740da849123252dd642a869b26d648844374b1b924a508a549c1e5109662622e0c50b0bd21702547c6c5287926ae4dc89bb0f2225b448ed3370c5117d62ad96728bb33b0444c8ece879f128c1e784dc89db06d49b141c58d1a4d42030cd5109da35444d58d391aa217646a4891d0d761b9c6a085f528e22ff40308b75036a0714a1e94e7276e1fb469f85ff299a3514517c9c1136e511a2facbfd00c22dd42ec8d491aa217d40e2491d9aa224744d5cd4f117634e248ec1c50bb235246a8806116ea2ff4349870b0beb099469c980b18a517666a881c500c22dd45fe891d0dca4eb49d392491a7e181413286851a72314c45888bb03ba08846a98d4f10a217649928d048bb31b9434488352c3a62fc9a944f5835e2692276d8cf1a9507165478a93163626ac2ef84ed274e352c2ec85f30be25e3c8928d3f1a82157c287978509ea1a2c93a86e9315617d42a785a90eba1edc3b9924700c6030c39f966f038a204c0d0950e89db352448e8d5117fa32340308b750cfa13b45fe86dd036a18a44e28a2f1396246c4d585df16361a8c11d889b01ae03843e58d410dce45ec2d68d3f0abe17a46a2517d8dba5de2646c4a71a7126ae69c891d17fa01845ba8b1b1356350407093931a9e1a4c8be8d05093e06cc11d8911122a245c48989b725c626cc4c481fb00ee020c0408d3f191a1e7cb2c8d450ab64dbc27485530a125bd40a784dca2fb4e4c6a78b1b17fa) (q (ReplayFast.packedGroup 6 0x54bc55951af851e46babbcc8472c4b0794469892122d5504e33d86130dde142ca0954118bd2504254ec84703be273231cd2d1089618e239bd12b190508dea2389b9135e1b842ad86ef09d628bcb1b82370afd178e55985e30e6e2a72814c67d0dba247c3c8982b2ef11cde8148737097e2ba256cc22104991cde2f18a9d0e6e130cb124737b16e133c56c98b70e6e1cc4c4f84d69473212c51c916ab187067c83158b79566178c54e9029098a2ba2c5ac6e704ca4692c59c0a7232d5e2e0d7978ab1570464126589f910a2024a1e5895836a533ab0dc4e309ce1cdc39486052c361b9cc4a85a8b13b177ca37c55b28dd626636b9326b12b03ec3f1580f851e0be2b0bc26103d24c4aa97c8bb15c1547634c909c8bc7178cc4a8ab2aa2f04acc4e54438c361394347909c8b7b17842ad850b288e16f41cd839307324302320c4730c8258722f1c5e315654ee641a8636a167142c2f39516a02b42cca8e84292029428e47c96172a5d354e74190a330ed2b2ea219474958f029405387a4947b1784a37488ba7ca2a9a2f1cae10bc6292456686f52c1a0184566980f14da2b1c51e849308da00a4012823503ca21ec37a822908da138c273861b1aa6297456094810dc61b9c48f888b122628aca64962d01ae20749dc85ae947b21ec11486ef0ab628f4b1b891f22cd28f636f96e309262b2c27184730dca06bcb769283147951be36f861309d619e4a3789ad138215f44498624b01f178c5248a892c4b2ba4814c8b115c1354e52192e715812b5e1308d52951307a4b1045e38bc62a24566cad1117a2b82561c3fd20512a260fc93e515122b2ca328a5c95131a4cc07870183be01822f1ca6d0bc622f456881f927ca2b2c5fe8a5c8bc707e453885e327ca29845fe8acc8bc702dc8df89e303ba2b1c56b86810bc62b0c530849117fa1b5cb128acd284e06bc4d28a888bc7178c3805871b0563b2ac24c0871ea560ae40e962ca7cb138c00b802908e64f94b0e582987ae1372b17c8352c5d4236372908cac5f1a3cb1750b3aa3a40cc21390b2b02f0bc4c0b503ba67240eac07c8550df607ccb2557fb835e4a2abf7c679105246d2a81c2212a0651d235fc6c50d7e19cabf3c7ad0e9e1f548e69568afcb1ef4ab557d9904659ba7d0cb4518fa044c6f947f99f1a3e8419c8fbc8fef1264b9547198fee1c643fc518d8dae4632795c6871e555ee6a869814a9e30d9ca7857a583060412bc8c75d0e7d5e3e1d59200af1b3824bb8c8bb1c150a76028844505395d763b297d8aea309641dd96b6ae7305641f4573586aa3cc24fcc9f919ed2a3640e8a8c9e2b052c78a54ff818653fca7c4bd997b22f6c2758bdeae5f111cb3e531d83964c724fcccff115e340213ac2750ede27e2b89cf3705a6422aa5dc2f529760bfa6a9c1e91aa55be64de9446adeb038411091c0ace745f427687512e69595e2e4880aacab13a49b7516983be45a2b17c1cb0c7953160e589a49ef302ac8b94ccd935a160a47cc8f91ef222b466648f991f2332a549c1131525227ea8388d30d5a5202324c6e104421bc42ad85e52caa5204ba88649123e227c47e54678442632499048f991f232f44588ccca5db1a149764f7991f23de465e5413939a2704b8a540f822617a428581dd281e4bf2992c6df0ab61794bc080e128ce26b4b394f278bd2502a65dc5ff2535311ebfa801103452d8e36e932694f71b840708221298a459a53cc68303ca541a50cc1151e4d23e65ea8ccf11f2504c3498cc30dce45eca9887070bbe18146668851282658b465e84a7197e3314586850b197620bc50c84b7110a130c2628cb5188e0454110947894332c3453d8a79282658b4349885110e61d5c65e8a190f2a4b7ca1e92bf16c5331e12c8140997712e4a098cbd14f629e4586962d0d262144439875714321e5496f943d2dea63345b1ccb507ea0f5c8824a1987f2595c88248f9999e32f4a0986932c5a214443987571432333453c8a7b11f217ec6a091850f264e9c9db87070ff651ec74f82590d7a4aec40a93250972466a47cccbd2826286466684a714f629e4b16869310a221cc3ab856d197e2d8c25c88f9287a51ec416945f198e13ac89848f9a82629ec53c869310a221cc35d888311021c1c8b785df0bfe320c47c8b0c96c732fca098a1914f629e465e8ccd094e15b43f3962d0d2621444398757103a1b8437a927d105e517c663947b0cf213aca1e97f30c4a1aec36286c925be32ec25b89c1234a53541139149237e095cb36962e943315b4b7c8a1916c532de90397fa96c7504cb168ccd198e49249d388350c1632dc133826516c6411c6234a19a82658b4349885110e61d5c65e879f0f26320c6668a7914f6331c96f84a70dca20b441a943d275a4afc25c8a1907ea4412b7cccc5282658b4349885110e61d5c3c3881d0dc232f43109299197e1e7c3c98c83199a29e453d92df287a1fb4b7a882f257e32d41f98a132df212fc03095dd0552431ab7cccbd199a129ca098cbb096e089c7658b6320ba4d641338b0cadeb210439a88090986133499252998cf213ac2f0850b253154ce0da8083299a5c4ca99569181c2635ab39c8970b0559be1108ecaaccb0054bbb969eacbb4e9cb0e87590a7e1e92b13c3a506415896110850d24fe092aaedc8550ce5565e925846aaafb1b6c9a5557b902a60a2a78c447053d) (ReplayFast.packedGroup 6 0x7b435f8673234e5b94b2786c70d96075c694937f05da20f450fca1f08f24052365c3af02ea0fdc1fa82592cb612ccaf8828f2aca5a1c3654d458cf24c22599ce0911c722c470346cb82ea0ebc1fa825907063d540668d448a0305d412c82690d96033c12c8175075e566c1e5810b0a02135c9b581ed1d0609b49d386952a6245044718da31b6a2ccc6e28c1d01c219ec41182212aaa09340d78923043223dca0b48e3915a2cc46758c1b1b420884070965f2dce248c2f788f71b2e238c0ae514198d622b46344e8399d22cbc633826d18321a5411095312cbe367c49180e111ee5b9c0ae85ef00ee59646ca45018d96033c12c8175075e596cacd86f704da63649d3869507ea0fdca9887071f7644fc28086b90d7647cc45585d3213a19cc122820b05f60a3c6d8883d1b263a0c8a0513f8d3202ac94f4f55875e05d41fb83f5019e0e0cba882fa9d073d54292913e8d97033c12c8175075e566c1e5810b04d209b434a83f72a621b2c7dd8e82a3e719b445485d49f7747cc4394e839d06518c7dd88bb1ba1518e45d8b409f773eec45d8c789f773eec6768be10bde551c8e0c2212dcd3eee7dd88bb1bc53eee2f796f5117630f2741cc3f1bca31ec5a18cff1ba6088407085ef2381354e26a8d532be220f450f91aa9aa712cc23c883d300d17466cb84eb1b65159e6a998771d05033e12c8175075e4684b2d83f507ee0bcc17780cf06de0db42e8847908fe12cc23e826904da1a542b387030dca1b9c0eb943926fe0864b1d84d703b61404a31962d103a61e48178fbb18de376c6e38c290cf2432a7ddd0310af215d47dd5879b0f22fac68d8c4f162e344cb7a8cd0b0f3346c68c85ef162d518ea319807a02a46aebd08d28a343006c010813a8acf05d412c826d04d21a541d7965b2b361bdc2b384d726fe604c8d086ce8acf05d412c826d04d21a54acd86f7075e6364c6986cf2356159c09d45d182ea0ebc12c84cf09aa09b42e8865731a9174612c8175075e566cb2d923b07ee0bcc06785d104da45d426a84cf0dee09a4c44869508d619cc9bf81a500de10ec40c825103ae1b9436757a19a2622ec69545d184b20ebc26a84cf2b361b242e896e4adbb1b24b724d53b0f2354a8d5c06b00de46ac8d852f7af4218428d8d1872343171c38340cf875e05d41fb82ef05e60fd4acd825904d209b434a91a10432199403582510276030c06680cf07061d54c5f9806a3435b740ba825904d209b434a83af07ee0bbc17983f52cb6566c8d080c3019a032c06783830eaa62fcc0386c531b257c4c0951a182ea096413482072dba09b434a83af2476566cc6e81cb2342198cc6c92f709ad46861d7825902ea04ec03796dd04d209b434a83f705e60fd4b2d959b0dee19cca6a91f331b61ae438186e723421754b1d88a924de46c2c6dc3af23e60fd4b2d98dab1bf233c3ed58dd875e04ec037801b07ea596c37b81d73026469c37294d523e6636e38386f70b8e17dc2fd8487020246c2c6cc6c50cc61adc0ba825904d209b434a83af31a622aab6ec17504b209a41368695075e0fdc17782f307ea48ecacd84cf09aa62249bf885d08d6492cb1696dd31ab1adc36296e531a74c5438356dd90ba1bdc84e939529aa01bcb6e813b018603341c1580784d209b434a953104da09a437b91f70d761c0c37285d5300e19b4a1c80110042556c0eb95f109a962fe3aa931528be1c1ab27c4cf2dca1352185c39706155856243867322eb45d426755998512441c8a4545f8dce55628bfc7b3072e45fa8f9c85510a2135a8bfd59923e60c32243c4872c290a9617382a49f5b2cfc1eb8cf69ee33dc47d64cf3a2fe593a59dccf302222cea27fc4ff28be62fab8ac8232e292c363018b0cb1631d0c3b58a0f27b61e32c06c03530194cd62f89334a513010494455a3805e568ac4fc32f313d61fe34394ce8beb1b7c2fa5751819a5d4294cc6d9253150463429410991b010464644ed8cfa13b2c20c6893081609642e987eabef1d34afb580186866002321c1130c85434e19990d2a42f0d8490b536d88564db2bfec7b725a95fb60b698b0ad77059cb5d517d8cfa45f2916c75124595eae02397fc9027204cc12573b877a5fb2b7ec4e72f553d067a085e2ac270da4b09553986ee54e2069c0d32df91f1e06987c6a4531ba491456cb876e4804396956aa87750ecb9d400d89be003228fc6870a3d5ad637796caabfb0d3cafe56b3ad6a5aca29bc1cb0a6d5eaebd585e2add71b94b7558cfa4fe4d8226cc4d9059201c490358c990a61de422d58c78e461cbc42987952e574ecc4204acb8dae2b2aa84c2212a115866251972aaaef010ca2e4413910e104aa7bd12b29b70e1447c40ff8086031c0bf80fea6c71ebc05e8995133a267c8f08a0b11d20c3c3ed849d01d94a263a994f705110a9603382a4a2c317bc3eb43c5878a55da883c74f22c1434e1c580bf26e542b685694db30b942b601c8579029a03aa79ad4bd00c1314e629904905a63cd227ec6e909f93d4e30596190c1d3cf67a98f3d218e0b7c8694f53a15a0b4c16a8f52a15b3d1416b9106a113422494490aca1134d8c8445289859a0b4488350858e4a4a22841d0850af6420aab4c74f2ad117d62f285f4b18b109c832557f877e55fac5bc061055232c2c4fc38d0f6611bc185552f851e52ea8e4c1d7005607ac8e445e38bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x137c05e841f0eb609dc30c861f00f6240c70c8e611dc23bac0aa8051087e1ecc7528ed1128611bc408895711b627d4203876900121e9428d84e103a1240e2228e6080f70cc401d84df017a18643328657035e188c10c890308720dd45b08c8304ee38647688eeb00f6066cc238ea492070cc405e8ee11c323bac0aa8ea523d2600a185ceb9017a107c13d80472baa0bc41958ca11b360dac7aa830b1ada399c2b68577037e59ec77841bf8c4600ec75c80bd0c3208e4481899f245a146c5ef980311ca238447f91e1037e3a940fc8f0927363a225efcbc7028e0f5405895c517bd240e05e88e91206252491281bf1d4a3a2472981f92a8d399e01d80bd242226544cf91e111d23a9407682391df135b640e803b1d8208e46b6988f242135b633186570aee35b4763430b84f6366c7aa95d506d6328419582f10ea2137c75c80bd04ee0c2c2b685771cce3b347608e5d1d8e1ecc21f85491d764b0c23788110ed247ec1874e67903a3b6caea832b05e2011c13d8eb1087e399cb3dc5492d2a4b0a758ceb9017a035c36386c30c36187c758877900ce56bc01583c101a93ac6752894312921ecc13b8eb110223b42758c9f504ea1da4758854925853b6e13d8f5505e2198c32b8f091adb21bcb55430b84f6366c7aa95d506d6328419582f1008e1d4401d84e91d7202f406b86c30d6e59ec76d843f1ada16a42a492c30ef25a1c47091e10616564e7758ea5871a564a185cecd1d763a943d9846f06155a1e0758147016a02c410680631cea052c71f4edb807602f47368e5d071a1ecc1868943128e475447384ef01d6146c6b8c147029602c40318e3c9adb09ec6cd8f552baa0dac650832b05e21d4401d8eb9017a1b1c362843f091235b42378ebb1db60e343d9830d1286251c8ea88e709de03ac28d8147016a083473b4d6d8c3235b440e86630cae21bc6b988231ae159ee13d8f5506d60cac3a884df0eb609dc7318ec11df210fc1c687b31da60c34408894323aa27d427787690a361e926cdcca12baa0bc475c8ee91dc215ec1958751103a00ec331865726c613bc28d886f0f4d3286aea8367088a0dd465086231cc1328606b86b709d21b0c2d795d506560bc475c80bd0c3259ec6508d9b2cb2397473583d30fd559ee2bd8ee8acb3186465092111b3626548f08ebd1dd20f4c9b956458eca21cc41f5615af121e32af8c61d0c3e11e420d55df8a9a1674b46559b8ada50d2aaac28f11f1551e0b7968ea94b186430f86650cae6142a43c6190cc2195c2a985550b2e50d2a31c6231a41505e30c861f2edd50060679644a6130e1c1fb529f8eda5ffa8d8c18b02fe0dfa8d0c3912ec145d635b86570e0d3d563b98f54a283188c2bd8cc09f2b149cc064f89830209c27aac61d0c361d54a434eff86f623e2741c7b71011371602d814f011936d61bf88f89b47012cc094d538086186c30f80c32e8d34a630c861f2ea5196632b8658998f0eec66347f58ede563cbb587f490b30cbc7e247058e0a21647cf833d1f5521661a9833f21d11c167d990eb0676444a365c6cb06860d2c19890968d971b2c7ca832d1f4d1b2e19983451f1119c61a1834b1d39171e8f396ad25a1140633c862488ff15ec77f44658eba5f2a231c7230e4a201a128c5791e05033e12c8175075e566c37b8501262a171c23184d7099e2214bf98663019e0944367870304d9033e12c817504da018c036801d04b20ebc23184d702ea140498a84cf2fe6198c442959b0b8e009406786f70e060fd41fb84871b69118eacd85010b8e172c37b83af02ea118c23f87030e0a119430e88590d9e19cc0fa825088cb09641d7959b0dee033c28085cb0b8e1194430846302ea4c54b27847f0e0617dc2fd83f507ee34a4b7291a12cb6368c338813b019a09a47aa86cb03ae354a338d59b0a0211fc12c83af019e119443081750bee17ec1fa83f72342596c3384da382ea4684b2d82510ce301b4031867104d134a60ba91a12cb61864367825100da018c0358269234e2164338cf5505f511fe12c95de88c705d41d783f708c609ec067825902ea0ebc28093152b36172ca0080250ce2135423f92de8ce3118c13d80cf04b205d41d78501262a566c2e59401004a155c23fc29307e9009600f80250275118eacd85010b96033c231847f05f6119c23486be88ff09640ba85010e0a09b2231c50104b205d41d7965b2b36018c694821104b205d4acd83af2cb614040318d2901560834362846510c2172c37b8463213a135423f844d04da17dcb4f883d0ace19c2694c26f0bf602ba338d7a108cb566c28085c70b96033c12c8175075e4684b2d86f704d209b434a87030bee17ec1fa83f71f76368c338866322ea58546e284d708ca21642348e8308fe3d5417d96bb041a0e0cc2094a52cf6287c6944f558d2a0bb414791e72cd24dfcb0e81d69d07368c12c83af0a02033c0ba82692b3609b41fb86951f76371426b846910b2198c1fa85fb0bee1c0c2e391a12cb61bdc3678251012e5e7417d828f23ce0a4c0eb883b2c39371612c83af2b361bdc2e5817504da1c0c33182690d2a171c338961507ee0fd498a80cf23622294128801d003e01b404b8db585f60dac14987c92605368e12c8175075e140498a8da309ae5fcc2674da384b20ebc067817504d2566c280826d07ee1a547dd85f70b964c548d0965b0dee) (q (ReplayFast.packedGroup 6 0x107c142892b129e232c7244903868e23e23b4c3470796035c720922511ca231c3b48e9b11830b5494f476989163d54a6d428d8e2a0c2c20f828d11821da2465c14b071e0f8a460c32b1d223924166814b071e49841424769851a0cac38a830b00123ae41e5841f0c323b841b184b31d2239247548ee90176052c3bf83b913c22034498801911ce0b14075856d060e15ecb598ee2851b0a3438ac0091d7209fc3e187691dce398430e861b0e2a3b841a3823911820a3c14d873f0efe3aa416a8bc891831c541de87c304fe187430d8e9f2a4e2f347248483071e1144754876512051c561de835d0e291da630e861b0ee61d6c39f471d86ba23e238bc23909591c4e735857b1cc90a360048eb90f8609fc290828d08a61c4c1dc871588f6549a389c405079606fc92f8670851b1204146452180123ae43e1827f0796113422a828d081216c420281bf08730d0c1a38e92880b187430d9496851b0ef4a9341bf85ee42246414009837e00241988301051a3984202828101ae3b84748823911f20f2c30e861b051e0a6c1c087b71eaa1cfc5e48ee70efe0b54754440588723a42146c283037e0a0400483cb0c32198c32b8521051a10f47768ee91eaa21c477382db2366101417b428d85060cc4180828c8a430a0c19883010796035c3e58db4861700e401b8e5884a315dc12843079dd215e4772428d8796035c77f41bf860e3b42004c307051a002421c8ed080130c1c768828d00120cc405e83010796107c30c844106160a3c14c8ee11cc23bac7548eed006e08e47528943128e231c47391a1300603b470c81590ada06fca1a8ee286133bb43118ee2851b002420f8e91066200e41468929126a0a12146c331017a4784ac940099cc20c1c1848ed100123b8421e8eec80130c1c1848ed104fa0c0430e861b0c320a3429084391de61de4172875b001257cc39f8eef286a1f748e74521860e20747688455080b187430f84792d110a3601b8ed1066202f420f8ee108723bac3a28ea5128624b41468e9086130c1c1848e611da23bac11c803709160cc405e83010796035c20f8619071a3a944a18947125a239cc01922501da05640aa83df0ada55d42028441286a38647768ee305c6011c0df440586f639041e08bcc86130c1c730830908da10147684309847200dc2458331017a0c0420f86c70d8a12b41848a2d12fa25ec4c0848908120e1c1c6838b125a47844738e53061e600cadc871302aa0a3471382e31d41101630e861f2d110c1e18086c70d8a0fec183848b08de1224730830989160cc405e83010796035c20f8239179e0dec1478bc106120f541e998032b7612b2184c331017a0c24516894707be5672183ce61060e00e419880bd04ee107c0cd85211d4a250c4a3892d12ae0a1414682cb05b60b3438a8717080a232c22b80591d52571c7734521860e148438e8eeb08da0fec3318665118239ec724846b0ed123064608935859a3aa2460c331083e24d4754471d84fa066c183828307f60cc420f86c31dd61dfc1e188c12aea1c7449491e1066202f42298e7b1c922574774895b26e523061e1877f05960b64ad78e188e3b0e2c085877f00720cc405e82772aea24a48f08955061a1eac38e871b11821014404805908ae5b024aec61d0c3652224adc259070e199435b865712b605bc0bb82190e0e09aa4adc2590d6e195cc69826c8ed30f1c921471f84b209aa183c331017a09dc20f871f1d220c1c3d98ea51286251c4a488cf1cc23b8401b819b088e3bb4aaa86190ed23b8ca1a91cf0ada0dd4774874b0fad1da6408895709be1d4446589f50ed228d2183c307066202f413b841f1cc23b8477580370336111c3bf83c31dda555416282c300b2115cc1b895b1192232c4a2871d06190c1e13e85210662107c30e861b0c320e34183838b1cc23b847758e490336111c3bf83c5048a3bb414b82e5051e115c39f8ee7306e1edc3a2895d1dd2138446787d72b363b8a733c7b31d4a1dac4a489850fe5366e36296f28e3f1c7c7484bdf85aa3a6a38fc52108da0fec19880bd0cc61994770846b1d520e2438f937317be3ba238fc389066202f44a3894911da261473d871f099e134c44e8d9b1dd61ecc9224d9b84f6187430d92bf16c30a6c47c471f848e0964724814b00be046a290c331017a148438f8e911cc23b84754844707123bb49b6920d06111c7e19880bd083e00e438f819b1cc1148619880bd083e14847308e91006e066c38fd267214e0c3a290ce6105060fec19880bd006e066c29088c9128a3a945b08eea8a43066c01b8331017a0c0413b80d7083e4db420389590e3e1c6c1878943118a01646cd8e67051e0a5477085211dd9399e22b805907820b026cdc27d0d8e1b0c30d861f01aa00ac6b6c29911f132863bf83c305912d8613b895b11922514815830f06121eac38e83870712232c02c8b611d563a3475a8bdf86ea23e25b0c61d0c3609f43bf82c50e7e0a5c229875d1d39240e3bf873e89c3035c35b84e90d8616bc30c890280131d6c00484e101ae3ae419883cb16c24e1406b86b709d21b0c2d780bd1dd239842bd86232cb12d8606b86b709d21b0c2d78619054201447308903a2823ba2270ceb9051e0c2e19888f880f7226470e40099d720cc418580bd04f63d5400482cb05ca3864775917f1d51002613d8f551d720cc418587510076) (ReplayFast.packedGroup 6 0x148620f8279000e0c2c1848671050a24ac4a780091d7214841f495a7028e055471e8e112ea2395a290c41f04f2001c18583090ce20a14495894f125e25fc0048eb90a4211b4ad387171c9e0fa40a381551c3a5d4473e4521883e002475c82790612001c1858671050a24ac4a79219235a569c003830b083e09e41848671050a24ac4a7828d00123ae472983e10a422602183c30900123ae44be8309051a19c420f8279000e0c2c1428933119e276c77489e10e9e186477587ad11ca558c2b68ee312b60c1a4f0c74f0d8a198c45589e093db37046df88ad1b7927867738eeb0ed6283c8dc878a92b71d64ad0483982961c4e1c983e28ce3001c748461b916a238a21cc8b118810c2600380091d720cac33883090eaa47aa184c0091d72001c33887bd051a0d0c750832b04f209fc30e861b0cc2198c18484390e7e1e14b6583b51c820e4c64444398686001c0048eb9051a09e41958671061210e474b8e590c321d747518623195110e63de8ea104fe1b0c30e861b0cc2198c3af873f0f0a5b2c2ee8e4107260ed4b658e410c3227b464397730b72165474c4309800e002475c867108720cac18444ad80be5b52184c3cb095a1ef413f861d0c360c24bc88452895b187430f84812cfe522c20e430987960bdc15a847b2cfd001e14680091d7219843318007061212b4147883912b61c543c282b52fca1c4a41cd555095b12b4184800704f20a340048eb91072320c1b089e113ea39a411c8bc893eb0a3413c8007061212b40048eb91072320c1b089e1179208e47368e6b13ea1dac3a188e527b61e2a4fac6191cda39ac732876b286a47942b6851b27b9278630c8ef51df23bcc3d6876b0e861e2c4fe89df11ca1f5cacd8eee90731984331832b068e256c8e78e631de61d8438a8eef006e0a843c280472d963874727815513f512b61848007051a002475c86610cc612b441c832b12b61d8438a82a10f0a0ed44f6483984f212b4641829b0612398443086190c3a20e47708239178e2f2c4118eec93030e441c98e4292b70d1c481c34b1de91c4e7308eeb1dc2392411c834707262f32256c28f0612240c770435d9cd63c443118f0286130c244ad8ee88613195c00384470cc621c40048eb906ba09e414680d70d86186435b87cb06960c24a1a91e50b5a146c3008541161a332c66481551c4e388c45c98b086130d2c3e5844700123ae41ae80d70d861adc2d783091cc1001e13c828d00123ae406b86c30d6e256c3b485af000e0d7422395d51dd20d2c1848e6d1c22399438987ad13c212b2184cee30c3215ec1848cc0800f035c4ad876904f20a34003834713021c4c11c8bc9051e2f524c0c28d04f2256c003834701ae1adc36187690b5e26044fb823913ea3842003c0d70d6e1b0c3b485af1dea3bbc003857b05e2328a4fbd5d506560bc402380d70d6e256c36187690b5e09e41468981047239b47358e651cae1d34472803b1412282c8ea88e709de146c6b88b0701d605bc05d8e3c93eb0d1c06b86b712b61b0c3b485af04f20a344c082391cda39ac4f08e650e9a23924f0c02f02aa281450588cf23fa239c4a991a101d60f8c72d80bb070e0b943bc92011c7926065e2828f17a1001e77a8e1d1cc63be4777834b02aa00bc3a6857b11ca282450591d511b6239c4fb80eb01de001c0da808892b70024189d2171d7109e60048eb912b60c4c49a827892fb0d8c47c427984f20b34748431384f20b34748895b04f20b54169828d00123ae413f80d70d86186c30f86b712fa39847758ee91c323b9c01b82390722011caea87690b5e3b8c3a6857b11ca2f6c505831311ce00ac91280631c9125f613c82d505a6002475c8e191dc20d74aea8ee692b70d2c774832b04f20b4c16682cb1d2254ec70c493586c223e213cc2791d5123963d6925089c3224c3ea44ad8e9a1f5a13cc279095a1de474882db1dcd12b613c82cb095a56bc270452182121132270ce9105b23862256c009076a3ae213cc2790a42002475c84ad0e2a39841658ee106ba473c7768ee91dc60d2c2704521888e3b8213cc0091d7212b473082cb051a09fc13c85210eca60d44728e188a4308e41a3871504fe187430d8b610e7e60d44728e271c4a38a42908899062a48045f283931c1d239630d861f008e5632465c8991e1d09e638a82cb05be232c11c8347006e035c2208ed11dce09e40cd983b0ed239244728ee29197232c77648e58176016c91284df255d232e35b80d70d86186477387690b5e3b8c7748309113215ec6ee47698d86186435b943523ca14fc2d6471584fe187430d87bd0ec21cfa256c779095a0b7c77344ad895a3862290c619239e2f4c3118e20895b002475c80470c36187c13f80670056033472482cb00123ae439180470542186c30f827f00ce00ac189835d1cc20a347758ee1072608e45f0428d9cc2002475c828d1d3e55fc2598ee1051a08e426d871500123ae413f83cb1d3e035cabf84b3070a3d54185832b08da1da429088e5083e12b4465897c91cb0b345ef4521883e14847468285125e25fc26d84ac8ed31dfc4ae84548a430b2c1e28934851b0a3424582390ed2239438a80091d720f2c06b895b070a14824adc27f1eaa11544ae877f126b3a3416d8eb291cb0d1c38a830b083e392491288e5119724b4aba8e908ed31c54185834700123ae413f8769059a))) (q (ReplayFast.packedGroup 6 0x9ac53888a50d26535439f4017910a12d44ba8b690a060c1c29d80170996229200bc0170a76221425a897516d2140c18388511102220c36286bb0df218bc0e997770d1a49e439f8873318e5354b5681f103e613240e7826b04d200440258707065206344f0462f90a2220444186bb204e09ec39f862f318e2c92317c86d265e1de42354017910a12d44ba8b690a060c1c44086bb0e5200a400b84e3039e6014b1688bd15a114ee44284b512ea2da4281830711021aec29d88bd0c5e1ca427198052c5a2b42317c975110a12d45b48503060e14ec53a862f04f6409a53aca7510da1d948134a758eb6409a50dc8510d2658b44adc75710e52296428826b14e21d5cb16462f92ea221425a8b690a060c1c29d88511102220c35d88a70c5e09ac53886932c5a45bc81397b9108118be44088830e7e214444286c50df2133412b93550d26128445e872100c2256c6be453b90a2220444186c50d761be40e997770d1a29bc93c88310e7e21cca6a825714350c1e4288881110a1b1437c869b178e105c29d820726ae116cb1094d50eae4b7c54d830700c114ee4428881178e105c42888830d76580422d8757300a138c813827b14e914ce3b292de8a0725d445e8bcd16d21284442853b112618bc53b8c55103a229444284b51102132c12b841730ee448c89b8761085640b40e98051274e58748d385330a0529de1358d7f18722e7426581b31a4a2f3a317c8a712ea22f45e68b690942221425a88810c5e132c13184cd17a2105c6bf895b19f118be442897516d22f3445e853b11262f4c45284a1096a220436286bb0df218bc56a8d7f18ee2b4c6fb92a10d1e2a546a696a3040e11acc3b9271226e1d8496f462f910a25d45b4853b1126229445384a1096a220444186c50df21a5453b91370c5e44e253bc88512ea12d444086bb161918beb51820d040e61dc7a7964b04f60144bf594d10ec25a9cb4c90ef1f721cfc19582cb017a49c48bf90d08a772f4c4ba88bd179a2da42508885096a220444186bb17be20f429d8a95041a29da29dc8812cd220f44528885096a220c35d8c550996095c20b9027224629dc3178d250e0e1afc132853b27e9315663c8c3d208e2e825efc885096a2f7c4ba4b0d952a2c325efc4a122752f4e4ba84a1110a12d43108829107a44ea5e8c4cb04c635325e7d3832986613a5e6c8bb12e92da64ba8885096a2da25e3c6f92fc22deeb06871696d3128483445218a42436a5b0c8bd117637fa5aec689249d2c36250883d2cc640dc45d8c3d037237e254fc77d0a312a5e4189240952b1a3c9274a779e9e44ec932883b2cd21d5c3ae9131215244d489b852705ba57f46464a75a2de24e2537c029002e138c0e7960e93f74eb41344975910a11fc25a9069110a12d44ba89fb161a29bc45384c910a2220444186cd0d8a1aec37c826b04d229c4349962d0e0e4f643ab818d030618140bb884123ee622c8b797b929ed29be4fd8a6f11022214264841694df221423f84b520d2221461f8975161a2d7434d885113f611fc25a88730d36214444086bb14de09ec3ad8a752f7221049ab4a759102220c44284c922de2a7c1468a9694df1a6c0fc885110c2220444186f914ea13245378221204e0834103964b22de09f454a82f50796611253ac5670eae1a6c36286f914ee29d496f94d5040e409a5aecb0d0d3625d442889fb110a11fc25a88810d9a1b2436286bb059641a42648a7126ae1d5c42097b9204e42a410682071e9e461c167919921a12c9649c876530092c364fd8975187e221423f84b510ee2c345928d890992355495a916a964b221425a847f12ea27ec586888510ee1324030930b1b092c364428c5d1102132420b828d18a9147e0d9851e93f727ec67f4a7190e6116c349826a94df29bc5388c7f16ba28b68b7845a93f7221425a847f187e25d4441888513f628d4453913893f722143649105161a088481c9069145a27ea586c88510ee317411388a72272283e882906909ba033c4c38a0f1fe528d61c6839321de606c7f94a2d90ee40e426e88a7130e44e4507c971073211da4fdc10b023204444538d7728b62c924fbc3950732437a4bac4cb12e927861bd8a1d11f1049e3b0812693030df451188f892ff5d343f3497592fe30fc442847f096a220443b8417114e1334030898113c2336c67d821d04c625d45b492e312da27d6a63864522d127864ad8d8104c609945bd8b2503be06cc1eb84dd1312262c48992e304764bf40708d6b22f635ca4c0c88508fe30fc4bf88a7099a01844408417096a260413089e112b636124f0ccdb231e2da24c0cc3f110a11fc4bf88a7099a01844408417096a26041468cda930322144c08b2512b70ff44ad912c9303221443b83d709ba261c4b8821d1b0925fe442847f12fb12d4834495b87fa09647f8839307321374238883992e2261a38bc88111061b1437c81ed0d364dac9c7916f29aa2dd2338cf4705ae4442290c2dd211511fe246971e8643129c2498be686171a6c979430984ce50fa183c493051b0ff4891425184a211fc783428590f6089c4bb847684f309640bb826c80130edc1904007800e0c241e580d7060e536c183828d0d8a198c455841f04f2001c18583090ce20a14495894f125225540048eb90a42136c7318ef91cfa1c5c41c8e4e8e2f0eec8d6825908da120c26b912f1da5) (q (ReplayFast.packedGroup 6 0x3b344da90629d9b067c82b49b5865a4112365c6cb13693afe0219268936b26d475f835131193afe7c583391f3d3ace34d881d25e53ac6008951e9d470d2c75e4ea184524e44a114e9d8eca523274dc4eb0bda50b274cc3cb02b6053c7b541a78036069ca394e97973a5fd49434e8d90a26302393d04920de0b44820442f8cee51da0aece8d02b910b64058463294d10962128727085e492c21647278e4e109683490652952108c212900b2d5a41d2748d30120c904ce0999188885b41a4820842d201510be8349075085e4102685cb090be2328a393c727307247440098d0a8e4f0144b518727054539066558e4119613a367ec82391f9d39b60f597989cb31b2445385dc9037005c946440f881e206a729c6e90d1a4b42724d8cf22d5390e3c8917c9c8322bc65948178d324e8220bc4173022205c9ab4e278dc24a0a484c1b512124bea711ce2324a9389610c8e23842607a41364e0f8d2654c24dac6cb213e43ac19b8fb29233038448c89b527ce4d826ffccb708d5168e3a68cf90b461f6a6fbd35d09b937761ef8b409aff0d448564d778ff20cfc1a890909ae3442c84c84292205355633187bf25c135368b7886c9a6f587499692409a67098cb044d25893e06e49a791912999342e220967c99f31d3401d84ee99b7033409f4cc18ec20dac79885951981332e45588b299830dac8f291cf05de1552643c27f2e7657d263fc6e9263d31de346867281971dcc3db88071152229cac3875918ee2f4c065858d2ab131de3ac85350ce61e8434685052e0a596c12d858c98bb1ba49cf4c398eb661ca5efc67317a701ac90a47a38eb60bbc3d14bd18d2e153a5bdd0831f092da632a8ce68b3f1d841ba859e964b0ccc0a7838b21a647c41f14ad3893a570a555c83725ad2a6e2ff9676837f0dfc0df4a8ba0fa224c8404a87a8ba003ca7c4a6f9222191ca91411788ee035c08b488b81f616b2317c22725025e1a0ffd4b9123d005e0ff862f002e2f4cbf1888b1a7125d6b568b2491171be45bd45218a423cfa340c2dd208518be5e88017170e07fc4288a870c5e2da411380170d7628843408915138a501c56a8dae8d03005c543862f17a6222c3408d370996411c63146818c5e2a1c5b48227144224544e29407002e127444284b517a6222c0d98a8b1102220c35d81ff0d021cfc42886c90df246342ef8daf0d1a21cc9c789750eee1754bd84681955629bc3409379154d2a2e545977715364032445c1ff110a12d4543862f16d2127411380171102220c5ef81b3144224544e294071872222cb16884115a61cfcbbb902c95a71aec8d2873315a631568238c649873286c0ff4bdf802e2e1a4bbc55b12ee08725e9cb6917a222144408457082e12d4543862f093a0a32569c88111061aec346885115a61cfc36286f904ae4d525e8c0171a252f360dc81b317052e7600893d68a770c0406b83372ef6628a0ffc01703fe18bc29d8a95b14236e229dc8b91b6d07fe543862f16d2005c35d81ff0d2a4c1cb768707235614ec30085f7093a089c44088850d8a1aec37c8c651b264a84bf780611b5e21740f68a948a7736746328b2d2542038403098d70992339a0ffd1ab110a2a1c3178b69093a089c00b86bb0a761c1c0ff85ff0bf62f320ffc6bb03fe45ec9d680171b3a369c5ce8b2c83ff1aec44280170c5e2a1c5b48227093a14ec383870b10ee07fc3028bcd970e06cc37193771b26020c59641ff8c1609945c382270dc62884488891525c636740ff8da91e5631820ffc6ef0366089c2ad89a10c9a07fc6de453b8cea1a249bc8b8303a606cc29d4b9d8dde221425a8a870c5e2da424e82270dc621dc9b0855b12223b7c4d04a95996e2a54b51846a96d3005c4428d62961b06cc0418d3295ab1a34569ca2d106221aa54dc4cb04d52a1e00b8c16950b200c6a04a77836e304a53ac1b7104e40ca4adc65f12b64cba51ac11517c928b63ac875725a1283e24a942692eb1b3435d868d24f221cc3b991dc8e53089c37096b512224c8a317c0171b7d14ee41e84b51b6240da281d38f1ba50c1e36b8a14802f005c69580170d760c1c28188bd260e348a281c017189e221400b8503060e0c845f588bd00c245ac48f892311ee348c48982211102220c35d86952dda1c1c2ef91ab162e2a14543885126c2346ca98917b1a3a346408994a3145a322a183c017060e22ec4428017064212d444188770a760e1c3178bed1a16089c4539139146a283a317c53b0a06221400b8321096a21dc35d91a50d261ca44ba862f16d925d635d91a50d2625d4538c2591fe525d64288387110a1b1437c88a704ae07c440c90d0914b052479f4819873644e2394c01717d514ee00b8beb0a76005c5b686930d7646942818885002e12d443b862f099a3342317c7070dc60c84134814702ee181430385ff031a062462780611a12347468d8d190de6508c114855b123e248c489897311fa26f4a64973308ee3afc7268e1b288e02ec043955c8a07140c29dc0172355140e2818885002e12d443b86bb099613245e3826904d61a4c38385ff0c0a05dc6688321189e2fac6848b6d1a3a346c37980b70dc6088408c855b123e393447e4503802e1aec8d28307917a348a0f8d27109b106a602f876d071e476a00bc885096a25d45b48503060e214444088830d8a1be400b8281082e206401481a90996) (ReplayFast.packedGroup 6 0x21bc439928d22d651dc5708add103a20cc417891f0bbe2b1ca3d87911be2534cb1885e7035e13a46e9943917a119165238b671a4606e48d48d7d09221b74700986d105231d4265864500c12d9e52391a91afa124466c8acf15a21a6c42886f9023e31d44378873103a20cc5b351a9898a31d48d48d232c0a476a8d4ccd919ee131463a86dd097e380403084a722d64a0c8df81af130e4cc465580a528a613741e5952f2db133662668c75098635f466c8d231ad361b47004cd9899a31d42618d7d092208841c38acf15a21a6c42886dd1c0221ec264886f10e6018440e8833105e45ac75092bf123e22ac489879114565464120889b1b9a14063f585008c8f127c686464587fa1a744e4895f0c8e1914a564b9795ae1a6c42888732c2e51025c8c6bd04bd2de6185881d15352d9ec448a9b035e08645638b5fa51a1b14a6a4a9b84421b7411f975f2521292624884a71b01291e54d8d6919b22bb48d991a916ce291c1348b59234a4edc11081110dce177cb7380e11725291e66c91b323522bb426284cb14922e4c37391a504b2095c5234a49898a2de424882270dba03846fb4a47a35201845bc8b6715da2924523869310a21be4a98917b172e2e4408a89910fda22ac3628883110207c4b1c8b6707ee2d7c1548fe09323045424885c1137e264426e51b399b22bb426184c916f201841138491099a09a45ac91a522ce1b9c48f930f172533668d981b50cfa131426684cb00c2077ca67946525c62c8c4c58cd909ba49962538d84a48b089cc384d4b836a19f46a594ce9ad335a492251f1a6e24d3a6b4cd6924ca22f48d8d06118f535a6932906118e92a6e54d9281098a1a4c13286ab305e490c38791a50bbe1aeca1e87ed1ad22de45cb8b9117462e4c43d82369aeb46c417a4d69a34a1aeca1e87ed036a47c46ba8d69145e35ba94bc4492c594a0654d926523d64a02943c69710d54a069328b9aa4cf1cd44045265898a499493081df28ca4742932c1b50cfa13146be92eb122a4b8ca67926189960182928c12d2e91483637593d08a5314a47d34a9b95364834349924318de1a4c921906117254836906924f00c24b1c922520da41a493e8f48c74a41b12fc9069245a3d62e6a906cbfd23a24832921c60525714836c058e00a3f7127c2538d2688274aec209954f0e7d2db6246937126452a6e8d98b59236647ac5cd86930442483454d8b79148e2e8c524986d10f62db490c8b970bfe1c1c35d91fb28794866c5592159e12247a54dd1b3241a088437991eb17361b743098b6709922de45d1806110f645ac48f8f0911fa2e5c2ac88031535483611091eb173615b442886dd098612fc5b38ba300c2129c8b59605123e46fc5b68913130e5d6c120933111f2035c5af84b307e20a3c50d955b070947ee3ff87fb257658b28f5c8bd174546ce8d991e918ea47ac62c91f1844e1244c3851eba36647a463a81b50dba12fc03081df30564a5a8f4c8bd18f546ce96391b323b712fc03051b397fa46cc8e8c8bd1b0946cea728bfd301640a46c04b4990062a6c364943c845b127c5a44137845a04dc015445386fe4eec2295199822a1aa6377868729c217a42858905136e1aa454e518d8922352ca70518b81c25c420e0c1150b81024e14782670612029404997370382462a6bdc4911af5462eb24977ea313089c24882409af7129c6bd44a3894623e24fdc9fb281137e66d78df9117637ea8c3c699014e5c028b4c1eb04354506147943aa2770794a6f488f801e223a666c0e10dc2156cbc08ccca25f17ec387512d90a2448e9e3955aa217526ca645109acce1832881c5ed28ed43c68bd8dcaa1d721b44278840a15b044c28585e928f1429e34297dca0cb44cc8329138a1435fdca1e509f8df65f84b0693168e4f2b1c3934e238156388a84ccc732f0e33d23fbc2270fed425e37e82470a1a09b4bfd508f903a4d5a841c017287941d624f84a71a4141be2ee85e281fb03f4bb150658b723fca82bc0f326c941166fd88bd1b5d40de43d96d0902f029c40b5033ae1e50948c545c78c72171a5e6c38520660dea39bcbcd0e6e0e14819d7552d2d1cde3f38736a05b034c243501f8c7220dc2c2916c88d3119c2348cb68c73479c31c45c7aa1a171cb3e863e842b1a5413181e904290596041933f02c94036373931e9fc7005400e869b0d2e02ba7e7c4730b2e4e9a686c3211f9d320e16690d0979b28741bd8c8296df0134c0a447f894211fa190c32117de12446864b4996de129c5a44a77979a29dc5a64fcf9a0e345c24e8be89f6743bc1ca8ff29aef35dc7f48395218d35de1c4838b1fc51fe66bb90f10ff20cdc8574fa98d7a12227cbcf971f520d041a18fc89f53552488b4f97a17e42841a38f969f4f01743b694f283531d1443181a89f4743f41c98fe69f3f1ae435e80d49f170b943bc9756865b410c82a832d20b93e1627284e70baa178a511c8f914463e147c5832f0692425a7c5d09f067a423a7c2ca2329b20d3cb2847058e0a23e25fdcbfb1f0a3ea41a48fbc9f0b0d4c1a3910897f744147dc834b226d2fd65fb8bf517f24a645fd4f498db23512115c81d04553c2637796da9e0f17b45654859ad36407a382c7051e0e3c2419888589e133c1c87d83471f4d3c1e1a4834b06663e8a76fc38f2189083e10798131e913b6e0cf907083473ac40d149b5833e)))) (q (q (ReplayFast.packedGroup 6 0x33b46ec81af2f0e42b492a891f1b8e25ccc33984f2b5e5db255fc2210d361b9c95c85df157a24448df97a92cbe33ba55ec6dd0c4208fc12081af01ae5f7c92a49bb844258b441788510d3621cc50d8885097e5fcc946806122d6079448f8913137654c43fd8a432a064d840d7848b094e5984570873e94872b0455f947a937745ac49188f7110a4a34bf98221028e20248ce87b71376129cb9e8df116764ccc8568de522f6374a4ddc22122d6247c4899619028e090406b88f909660e041c182ef07ed140629882212c5a20bc40e8a1b0e4e140c34d86dd070e130c2648cd900c245ac0f2891f12261e4451593612c32090447c8655287a21dc4dd95311a8235bc6f28dc71d42140444d49bb94360884264806103ca130c66c916b123e244c9b0865510a221cc0a389bb003a1ccc0118abf027a45ecc4583eb0f4926ee2f18a1b0442132403081e5098633648b5891f12264d8432a943d0d761c1c2ef88830dba09048df89871242269c42888730f0e45bc9c784dd07be05546538c9f0cf24d6a32ac7ed12b6200c5628abf30de45ec55e453190a21a6c43987872c5a20bc40e8a1b0e4e140c36e8a6914da31ec253865518b2089c2988c4b137e62241eb87ed28f631c4aca935918de45ec95c8c6d0bbe19e42e09291137606bc4d3974f24a914c62818a6d14d2214434d88730f0e58b4417881d1436051c37c92bf287a1aec36286c911064b7c9c791a50e0e45bca6a8c6d0bbe3114105808507be40f47a28f4f0a6231bc1fc836f06da51a232aca6d14d220bc40e88510dba221426197f3251a312c3f6947b25760f5c63887b70f8204549ac8c6f0dce45ec95c8c6d0bbe1952393c6210a062144521801711561fb4393806109920c2c50d881d178e2c1458b849f19911c9e39392e704ce32eca73918922d658144918d1b1a3a5be468c5189989e31bc6388c6d164706e45174a438c42140c34d88510dba110cb168a1b10e62c145208a43168620744178221094e462458991a9164626fcc44887b15361dcca3d81af25762ce492a87b70f8262ac90c9557123e2cdc48986e725a546a62818443160a2d0cb16882f10a21a6c5208a1b1486462458984a70442207436e84bf2fe601843f6947b22d6079459c891f237e1e444c393311612619c59a8d4529be151c59b5189894e0884b16881d1486290450d86dd070e130c26492bf16460184a1e887b22d64e3c750891f166a244c3c88a2b0cf2090444d87eb0c4933261108cc8a18f0b9484bd551130135a6428962d10e6210440d926699934d3c53791b4978f1a6c428962d10e6206c65d9267108129ce3979266937f50f45e384ce92b7200c2f192be91f72f1ca1e46558cf217044dc89bf0f2223ec312816109d24ffa2a3c5df2571110e428869b10e6286cb16826725365bb4a7385ff0d761af4455928d158e1e949d2821304364a5c221844b21560bd41f784cf233a1222281c69b10a21be40f4986b30d24c1c35b867302bb151c99d411f948e047c0ae85030ca91c9e5829605162d1956539895b249e1c9c66c86450442018484b8911237e1324b2f865494e7256c25f80610e4f1c9c9274503823e291c0ae895b04da19dc36e8a7319b2191428191e916d2474431781af0be74a2c26745038d3621448f488bd099221bc5708add00c220cc41781e5257e2b2ca1e85f30a052d9e96f943c94e71a6c322885123d222f4bf9886f2a9a2b8456e8833105e51ec6f8495b94e6191426684c519b22da445e91d107ae256c6954a73951207a433b869b10a2188432284cd098a33645b488bd23a221bc43983d7044e2074419882f252206bc26582192b8201dcaab8a7307ee62dc8634a738f0e2b7442898670f2a45bc6e992df0be640f445594291bca51ec3db80d70c1e16aa322c8bd1685057608f8a47167e0574691849f0c8a33dc5398c7516bf0884ad5965e94e719147d6815d1a46127c2628d7d12b7089c8f8464582ba348c2668c75098635a46be415d967e2b3c568869b10a21b7470084a70c8a33dc7d6895b04da31d411081112cbe247c491886f122623dc419882f2a1208fc66481af2516084c267807709665fcc0ae8991a8f605024adcfad19ee2cfc34d88510df207a42658061098a35f44ad8cab05520fdc75e81f1218d256e5678ad10d3621444ad886f10e65264a1e495b959e2b4434d88510fda21bcc338833105e3734a3d89911bd9191670084a7167e2b3c568869b10a21b743108613099a09b463a86f30442130c6be887b09920184941916b035e247c959821310de21cc4898a2b11fa256caab881d105e46249b0855911364afc06b8ddf0f9650f435d85ae84571ff411545e787d623e2115d2bb26ad047e5238645023e179c5398677249e1c9c03088bd23a20c2c1158d2a94e712fc03091e90e4f22f4b028d2a8bcf1a6c56b84c504c2133437c84b50c8e132c73e96a120962da445e98b6823f291c34d88510df2179c5b38cd9023e47a48e8886f10e6207454d81af3112133cc6598b316be2dd208fc69b15ae0984544811f285e1cac399827d04f61c9c5394cd9892249925b3c5e70d36214436e84cd23d222f48e884c910de08845708add00c22074419882f22d6079495f891f298222ac48987910bbe1aec36491892c62035c2bb84e90b5237922f3c6770d3621442628885097e01848f488bd2fe6) (q (ReplayFast.packedGroup 6 0x27343c8898b0ea21174bfc8771033a127c26e84c12e790676408867d0de21b743099673105621f450b88a312aa1ec4203819d13a106fe04e80c100c222c42538ba5168a346c971898b037e189ec148d00837f2e9496384c118f904ae37383830b5e16b430091e4813b0304310809d0c4e2b04133812b037e4a2c40281af18f636142488b78837f134c97386dd0c261aac0df8e0b0de236146958de51be20184113887f12ed201613386f5135506fe0f486ab04ce4b9c7a0869b262e50bc399827d0e7206fc40293bf04be622c35e818b0e1926ae3558bfc825722c4060809d0c4e2b04095826725ce32ec94d94e71b0e31f46f38dd5313a37ca095c8b10c421bd413386ab17fa07a4b7689ab0d7a04ac12f4bfd83d21a6c42a909f2516615cb0b861f034a37fa5b7ceb300c1189e31388b117462b0431388b10d262dbc5fe94b7248631ec6f286ab0ab637c25b7c09d0c4e22c46c2462795821a4c04e80c10dba490c6c38ba51bce2ff433e8c7d0c4e60bc2758dd4923b21bc91088728d7f23b408d41bf95ae1a6c98b9617285e1cac399827b04fe1ce40b8922b0fc21e9436581be862f261c4c489690f22247204ec0c10c422b043498f4116de215425e8cf11ad207b4bf092e704ce620410d9313013a0244be684bb18f608846f28cb119fe374c1e984eb1a4a417c69583f3096648740f684091f6e11ac01595af062e1e0c35f84889ad333c46b48d6fa0c22e8a6b4cb6f097a31ec678cac116de12f40608cf103da4b9c133928b262606bc45884a70dba31f46f38dd504424a3ca664cf19162129c5b784bd01822e947c08c7c96df2b0434986f50182184c5b7924300c233c41338cbb2dda539c35b8e0b1be2374c33c850b1a3a31ec2608ad710165a8467f98b7209d347642586f12c4933c668e982f174637946788dd29aa337a45d38cf11bad34768d88ba29a3719f4c4a4b6f9582030436e84a7116201845b78d01135631f48b59283258e46fc0d78ba5130e0c249988cb29357018468086932486379c5728f410dba1aac132982f1be64edc6ea855b0bbe33c45d293bf15ae4c5c0858cb31a5a4f2c15481b9105226aa678c1df25d12dbe34992431bce2b947a086dd098231f4110960522d64a0c9638d2d123e06bc5d28fb71226099c94d96ed2e66090410988f901ae05cc98883111f3d2b06060811faba222f44588e0281832b040608b6f0996217425f81ed023e1b7468c8d1b09920936c4b8d8318f209347038de32d2233f2126c2270d2a4ae4a9885df19e2093448f8923122623dc967978b02c5346e56080c103da21745b78d1b1a331a5437c826726265bb465d821b0d6e1aec0488673153e22aa5b0cb611c0d3336110916b24fe5862060c11f018215f62538e068183018408f8e0716de15f468c8ccd0182346c08f8a7b18f1346e08f8b4081832dbc060811f1bc5030608f8ac10d2a227436e861322f64ae4a988b411b0631e46e885df236e37bc113887b0de6079433c986f1a7e354475088fd1226030412084cf070e40e473381552815333608f8b411c0e2b040f48263260e1af412f810b30d2177c266811f1a3603846c194c9199a548268dd3070dce378a68ccb6f1582047c973826719765bb494d94e70d7a177c4468c791b06381c6f18def28de3742446c2670d2a07a412f8173285d15f65b78061098a047c63c811f158215f436e8695110a08848b581e5123e244c120888d1bc603845a0488da2f654c45a08dd11bde19e485688452a0d15f656084c5023e1b74973826719764a6ca7385df18f2381c6f18def1ba21bcc110916b0ab613ac48f9637135e22342be4d098d2a099c8a04cefa09633461ca9054999b047cc4b4ca78cf25d0264fc491094e3622622c7df2b012dbe5b7811f1c0d02860e380a096df047c5b04ac1823e2e845608c45023e12fc5b78c78991737746574c45823e2e846228061023e4b1c63c4c45823e131403094711b052f1e37385f7273d1436286927f31552dbe5fe8d829583132c08f84c515812c5e36e92fb252a13b2562c32500220a82560cd83174251c40304abf8d6e4e52540cfeb25b643a204fc09f2975291e9c288f8948717946664a23844242b24dfc37d16de0e024ddc01b03ce51ca40dc37d2d8e0e023f5c37d14451f063658db48e4f40a4a72453187121faa280c119216662aa08fc8510df2291c34d811f0e4e051c2808017115614c43e089bb00c207b4bf0960d097e4dac1858a1b103626fca9887fb28f6101440a9683272a12d466c846b16ea5f4486349bf8a02286c39385310f82214400b88ab0c421a6c6b449bb8e4e140429887c10442214400b88ab0fda1a6c36e916b2c0a247c4918cd10f22252c08898091916619cb168d19103a42b46a28d1d2a62346a3e0c22110a2005c45584c30992200c03096051a1234742488f7b215a346c8bd8d188a632144280801711561fb439385030d36313c0dc849f0a62312c1eb84dd130e26244db891304760384637953122f631c40e08c6c8a63130c2648c5931262f3c63d45018e4e140c34d86dd2c5a286c4178531044214044dd8cd9137e1f04a988a4326c224448df965f150229fca3d47c190a21a6c43985030a021b743938531137626fc3b98cd90442202444187b70f82133cc448abf158224448df965f2b6a2b62560c22110a24d8411f8d6f1bca) (ReplayFast.packedGroup 6 0x346fd88b103892586132924892bf1af410f93488a331a3430c88550ce634149aa85189147261c4c48a3312261a8c451490d84b23faa0e2c1f104ca49240e244918c325d548fb41c5801a07140f88dfd04ca1aac262982f2492376c42891a50d7622ac3f686d1249239e46fd8dcb1bd635e4a2386ef0ab6274a0f8c1f1023d070e0e1964683e3003442884c50df6124442186190d1a49f425a84cb099a018448688bd23a22da4695918f23d607a456b826103e262dc825490d80c212d424886fb1afa257c5cd81e915ae09840f8890d2095257e700887d1a45252e6ef88bd1bc924360308cf7055232aa471c5d70bc5071600681c490fb0ff40d98bce838b62d408f98b510fa48a493e8017172e13142658061038a47ac45e91d10d3b463c69541c5898a132c03084b509222e6c6be81c52f5a604434e81b31a451a765618d22838b06bc0e2881d1a461a744af896512d224344fa449189224744524487db16a210e8228df48f93127c2538d2e8a0b1eec3f140c189d21412006c0c1001a238a060c00d01823822324d65b2411071e2f79532824b049413381e925561aac2f181c68ad30294a1745058ab2169a0e3d3110056071c10a44f78442089c62d44d7a516513c9bf431789660c5a209c6792f9d102e8a790b705a243621cfcd511aad067624893712c0d02867d68ad72dad02760df846a801b030436e809d15821a4c0068cd9073e36145a1822701425cf42058ba309aa07a4131930730d21af42ef825f02160672205cd85044e33647658d4b073b207420440a1813a0e7c5a1800d1b0a0304705887f15ba2b8466c8ac10d26104c5d180a1073a31ec205806110aa07b49b5830b0f0e20746648a9b035e086403b84d705960aec48f948f2892042c6f891852a62374c81e8de4857707b442a8227122625cc9b084751bca0fec8bd846b05762dd226bcd2b174601840f68cb105e657e421e91048817212c8b581e514f63794a98917b1be21f246e940a18d2633646c2841317462b74570862107960f7c1ee8cb111f215a4269885503da0ac4afc936b06163414c54975d102a1e6c925843d1ba60284205984d0a0a514c89884eb062a00ac6f280f506f5104e1138412873f0034560809d018213dc458839e880f0bac235439f99b20e7c113869309ae449c5a28d0107ae192463e86f32f0e20ac48f806103da4dac185881d080d192634986f503d2098c268930730d24e9442a936b0d6e1af437385490ce6097c2e5860a89ef03040068ac1013a13dc4588cd9073e089c8938693168a2ba45728649073a31f4379882b00c207b49b5830b0f0e207454d81af043201dc203891f291e042c7d091852a62375481e8de6880f1b743098913145623f49b0889b0ab2379c3e58406905724948b547c98cf2541a1cec1e904c60e7498384b50d7a41741d7825e8c9333645728ae90d261bd431083df07ba32cc667856918fa61b469684d310aa07b49b5830b2f3e3414b2697cd0f2a10f46ea809722623b8427586731bce54c428c456984c60e744be44f78182003466c8ac10d26135e1cf88b1044e2e94209d2eb1d96245440e92e31a3610269798060873f22c46c3439d8d2607a41318d33260e50bcc5280450d7a04c412f42b98bbe058a0ced173256601dc0d78163268208fa09bc5ab0b5a13dc9f1400d95820274060819d001a2d0c09b8d2b093e0ae4b9e8cff073a2d7c63d439d893e06e426e8989260e244c373823b01c2379215cc49f098231ecb028b6f199104de5a18e0b0dba04dc63d82210c925cf467f965f0222247c49189131296586447c84b30572135c34986f510aa07b4204846b054e06fc1ce86c50d8e4ca215cc6dd168604dc63d82211c16192467f965f123e244cb0c88f91246252c47b81112e7a1a4c26b8fb715ba2b8442a81ed0812621c050846b2bf6379415382b9056e20cc417839f073a104c622855700561fb418085690f91192611086930dba12ec030884b03ca45ac48f89211246244c3c8896d11ee586447c84b3062220ac658845d07f619246f895311bca4c840d78451103a35146e99185078e3502324c1130c92379495c917b0bbe528c6e9482b83ca212c110828f07d6278406b823d035e11341fd845c8f63030c1e441379f6e2b745708e0b098261640f482631a6633fc0e381371be2202c3f890728c5b044ca514317851e57ec9a3844c855717dc421400d81820274560819d11621dc425387b11a5a20a40068cc918f9003641481b915c6129c36e84c1097a340403083d709ba47c44c48223062e244c4b08791286e0aac11d84372afa18b43a7800c8f632b945748771094e1a4c36e87b118fa0884415885503da102423584bb054e34041eb81112cbe247c491936b06166324489894b0eae20bc95d950926c20e7c1ce8557199e379c3f68301188a5f6a415cc7d0442129c030916b14f6247c4918de7122623dca848241199e035c26b84b306224ae4a98917b0bbe3e846ea94a3196620161f5969c8f631dc425386930982098c6998d01285e06bc1eb80770e161c3c37385df2686379a3b8c8b11689101e3738abc837f19cc9388978833b03040ce81bf174619f40da84bd1e5231ea0dfc8b1174a12f4c058c7c833b11b404e80c10c2606fc7058ba315be2b6c03086f10cfa212c68d81df258e4d7c482890725c62c5c63d89691466))) (q (ReplayFast.packedGroup 6 0x247c8df8913130e090406b84dd0796037459e92431bb6556cbad88f909660e14a1a961e882b214434993c728bd0f66941919316e50716050800d18e504861ec80a1024209b40e284150dae047c92788bd0c8a12fc69584c90c8e4744a138b6923d65fec3174415823e028409083d9038a47ec13684bf12f90f660508121038a493c1ec811f0442005c03088bd0c8a50f469587ed0c86127c6f8984510065cf21ecc11f038a47ec0508121001a210c9278061167e29ec4a58e01002e50f411086e325062b3c56881af308a5eb4c668fac83ff1b8c94141fb8bc24f2a0cec8350339048608f80a1135607140fd81ff249e088434686190df2214400b812107b2510c0f697e1097e191c45e8b6911560c2c9b59355105a20c4563947b043237c40d7850c87b3005c428924f04421a3445e806116d222ac5708add1a56127cc2283d31962619c7dd93511ba61d5c416867f28f614046f841218992071400b8851014226ac0fd81ff249e088434688bd00c222ac2618ae115ba34ac1d883bd0ffa200cc6684b50c8e6194090886b308a06bc1ec92d9315a26fa1fecc7d116231ea0f8c1c909f9048630c868d10a202941f7981f247e553c438879507fa1be42f189bb082a4b742b3916f05ca0484bd681f10c7904860e4916502420c5618a83c887fb1be4401895b1376105496e41ff83f607144d5868d0c3202848fd811f249e214400b82211156348c7008acf15a20ff40f6909d097e0c2c9b584c90eee35f4416883119ee2b1ca3d82191bda06bc0ff98aa87fb38043718ad1159e047c42888ab0fda493c11086f90d1a0184950916b308a4a0c6be8923079606bc26189bd2db25b5c05298671f76514c9a88dcd0eae4a34a5d882d052251ec90e8ded12ee511c6ef41fb814207140fd924f0dae22f48f58d2b093e509a0fdce0118ea47ec3718b9b284e348a0f8d23f23ce0bd20e2c9ab24fa047a0ced32f03e103962878bd081bb0f5c67a40a18142003406e8263249237ec281816481bb00340e280a101ba03940fd83fd08e21164b9e8b4319b22e8c6c298831a5606cc0ce84dd0dc2262c6f2917b25c653ac6e94459ae7a2d0c5d18e0b19b2361427a88352c3a13a492081af274e177c22c84dd1bca50644c44225844a4d4a238c4c707fa2d0c7058d85174611c427ac06112d634aa238c835248258740e693a7197211669d385df106a1b9434986372a62374c6f880830a16243a1fec4cd07f907ee05080e5001a07140fd83fd01ba11c422c88b107fa1b8c27a98831a022e9469683d716d913d61fe8d8688b322c46c38ba5094e116441a9241035e4e0c48989890c4d11c63b883fd8dca186437d8851234a49f400b88ab04a6095c3df85cf0d9d07ee05080e5001a07140fd84c7099a0ff44588ba487fb133406e88b107fa361c22ccd2d10fa01821fec6e3094e20d492081af1b0e089c9c18911122a244c4b492e3131201840ef94cf26ee137497e933700ee02041e583dd1baa0a9c65988f90f3e603a0fdc4cd038a1dc2072c00d1bf6003407284cb02cb22c46fe40e581ca00340e28b3d014203743718d7b173201846bc8cf503be089c1eb84dd1bee262c07092e31bb64bf487840e5916200342668dfc81bb07ec372930703f6037407284c107fa12f4372869316862e8c22c96df2e7a4e9ca988d2b1bca374c2ef81b301c2059222ccba316865cf4238917b08b2212c695849f0366137445195bf19fd11c6b9e8061274e374c67f8df103be177c50c44599a8633545008d4687fb20d4b0e9241039a4f9411786fb274e32e456e86e50c3248a44b2927a844b28b443641fb9bf6039645880dd898a037413192491bf903762628ba507fa11642628e0b27ca1b8c25393a70bbe1b9411784c50df603746f380e101ca34b40d9823b122a245c4b192e3136607ec04080831baa5b7c6f993fb0bea4dbc40e8223991a10da072c0e10bbe131425e883500c24904b0e93fb03be06bc2748df327d217ec48380e481bb2b945738ae3274e177c37286190d2615b4914917b12ca54c46ea8df301061a14285927b1a5a06cc0fd9377120a241c48586b1044a088c4db891313524f2c11d852d0a5e043c06e874713cd03969768dd480fb1a149d385df0366129c37297dd299e1a7c1128223120e242c422884d1092244c4d48ad5047634dc072881d286e1f3c3e6857b13ae01f42964459898a2d121fec4c51bf9087640c8ff283e320d44bc40a183e226ac08f81c50142214410e81e9099a273432386d70c8a474445e82272e7a34ac26e819d131e37dc0d789eb01c228544a592751ba50876265806123a249f445e869d23d502860509260835706ac3df40a1949221443468619038a1bec27a81e90ce6273425a84cd014220e46c08cfb1a4e0ff426e8987131225a44b8891308b2087423882a90d460e5c1ca8cad035e388c89c91f91fe520e642889cd149235f443d8d2309ba20e410e49cd8d1a20d40e589cd2c5d13d64e88a49038a13347d684f51b022e7c11381df09ba261c4c4898b12d2244c971936113ea4bf46f08d272772373a27aca490dc635f4113887b1bee137407089871312377c4b88913043a4b3c27a8d2293a3071459f49cda98a552a4d5c00d108525e6a6281cb2c5e4954a92886c92ef186491486e90aae612a4b2c85325c2155c9e241f1898a047a0e2c1f112c2) (q (ReplayFast.packedGroup 6 0x9320fdc06f19fa01bc0fd82b989962cca0fdc06f1bc601bc15c989703f60aee0378b40857301f4372868900de31e438393ad2dda177c2ff8dd1174237bc28594e50232156cb29422da48609a20fdc06f00fa550c67e8de318f2044407091c083831fc40e041f5a9f654341bf41cd8ab607ea0e2d0550712412a0d5c6e310f64e0ca64984f096e11dc0d780d707f60a3c180845282cb0fc447c412180de15f2050c4e509ce41ba04ed13921de0e647f9407d96c201be09086930dea02840b2861900fa21541168221038a527c0f682b903560aec18488b119fe34ac24f806f196202740df83d320721354241847921de0e54868406fa93e22c4695849f19fe06ac42a81ed234e088434998811686597c088891f12464e9c48988f70bbe595c9b089cf1bca01dc0e6953126fe07d40378df1249611e43f88ffc86131bd40d5881d03da527c116822110aa186434987c91a02382c69686e3061232cc04e81bf07a60fec21a903909aa120c23c81af0216044498690690432061c5a24309844262045a2965f0222247c49193a7122623dc2ef823f2f06273a15dc12102ca01f40e282b9293e02841ec88b11a56127c25d84b51b0a21fc1848cb1084a099c5a183df09ba0aec4c4430983560c221ecc6f5035607b4a4f822d0442215437286190d261f2469684bb096a0c24659842504ce2d141ef90391f425b7c9aa891c861307b442a86932f3e492c9bf979d2dfe0734c2042b980fa0c2c0e2c0a10242059403e822d0dca186434986f5038a20d4416883105720ff41ec91a5002e0c2425f93a713f6593c1348975096a060c0bb86050bfe55640c68bcd0e6e11a4895982519b2284c9868cb487b334b41ec81b317490ae64588ba31a560ae4bb243fd8992071441a822d0dca2e947058d2d03ba3f4c34289fb1ba90f665d28e0b094e1b8c8c94309906a4f9437286f5234a005c18493a713f612fcc63964f04d21814b32969f188e4772184c013002a004441a86e50dea005c25f98c72c9e08d48ee41f583ea0adc235422d98f60f64184822d035720c441684c903550f6663d8309106a08b46278b5910aa1b948d28017274e12fc13488ab0bbe17fc62c86050fda31c443d872918dd0c26b16822d916231f20d5c85503da469c37a960d2fc2527c37286190d2612fc00b88ab274e4dac9aa947b101214e465b81ab08d5073634986f52a6214620e2c8550d264904b0e805324924e9c43582690c0a4eaa03ec12102ca1b94050807d0d5e0714030916b237e261c0e68ae1061208b4695849f09b908b61ec83df15ba1b9435783d9274e177c8b58923137a088434986f51a56382c658849f1e5a39246c28de52a6245ec6f88dd302264f2c3509283035e4904a2984fd105a08b21ecc6e52dda2d0a184c06104421b943578851002e58b445596ed1a562b74c66849f2e7a61120e6c06104421b9435786930dea129c0e688b1035e11cc92084e3105a0c245728d2d254261146c396ed168a29ec1ef8de7196613f4a29822db18e08b2184c061039a06bc920882d08e6138c54b84a722d646fc4c38923137a079411086e50d5e214400b88ab274e5bb42ef830914f6195426784dd08e6138c37286190d261bd41eb83df14fe33b464484fd0b0e514cb9043098fda20b452098cd28f62c4c59c811929be4be459a9275166d08b690e897683ff1b94b7641c587fa1b943578c4f093e29b45348851002e58b456a96ed115620b458287ed28f663346388c4b07ae045426e9359130e31bc4db917b0b8231b203ec12102ca028403e81c50dca01848b5892125c607fc1168ba31a56531c15cc68513f6374a116c8b1174a411c69641ff80c245ac49189bd27ca1b9430c86930dea214400b91a515aa4e9c4fd88ab04d217fc0c1818d2486556c69b9665319a133c816822d035e07340ff8dd2845b11ccb4f91e7001e0dfc3658ca1198632fc66285bd196907fe8b5892125c662141168e271729073625381fe80fb04840b286e50d2602840e28c7b00c22d646278a6714d646949d389fb04d231b492185ff18de31c4377850b00f907160b28121014220d492081cd2c3a1a4c92493a704d2490c65c416582421a4c050800d038a215418481ed18e6059426484bf1a3235ec6bc8b3d1bf603743718cf521320444c6b862f124603840d788f71bb6086495c807705710c261848d7b097e0592184cc7304421a4c5cc8165099211c425f8d79016e464c48f91bf0a02244c4b98a2b130e58b46fd881d0482035c43d8cf508ee226c6a483010f9623e418483cb09b90c261c0844706fd071609080a1001a07140b284f518e60f640308309098635e46fd92a11a3d0c266fd916b237e261c11086e3250633d40d79331308a32a406e830916790f66639885108862cf4b16845b143620bc03082210d2607948b58a7b1246376c47b953122f64ae42f185df15920f64267895b287a220c8b78ca91bd618b46e543d990a2130cbf987ed19ea37aca6f8dca838b048434980a1001a07140b2845908e241d41ec8501973206cc68f416582ca37ea22cc45909eb129c6fd445980c258b4419882f08b245ac8df898709ba35e41e58ac90d261bd442893d910e6133c4ad943d0d7621dc96f870b0e0e3a843bc826902ee5d0a22cc69308e22144261962d00c220cc22c44718da21b84385870726ea376a22cc22122d6) (ReplayFast.packedGroup 6 0x49463d806f02435bb494d86bd111901be0d585f51ade06ac0378121099631ea090c121035617d40308d8528e22e8a037c121035601bc2fa800d168e32045d38d8b04ca06d49758915138a60bca718dd7299a353a090c1ab1c16130c090412580de06ac5a14121835608b40928221024207de973826719fe379465d94e71be216f46e94121801a01bc0d581251c1608842fa86dd0cf607dc58c8b15097e2c74423916b02424d3448f91bf07f62c2c3c88987079e0c5c47c4125835604942608c7a824b07dc0d5822d06da01bc12f812486db12f425f8c80824b2d1c6408aeb1a5e04949df422d835617d46b781ab045a097e2628c7a845b06ac64084bd035601bc2fa8b4719020994c1794e3073d04967db812480df17d4006825f048e22ec830806f045a130c1b684db17461a54264806114f63794a98917b08750db600688bb1b0a336458d836c80df097c2fa800d1176051c116973d20c2003445d82210dba01bc27a8d8519b233fc5d19787022218bc34a891f124606bc48988f726fe4d8403b8de50a8e273a27ac00d1176361466c8b1b00c101be00688bb04421b7433d81f700de12fc2e791ab19fe0184b2f88470242333448f83fb09ea23e22e7c221001a32c467f985300c113d63c8831684bf17d4006822d1176097c2668c7a86db1324030425f801a22ec63d800d1176051cb9e800d11761b74262836d03d2098c98398690d7a1b9c2ef825f021613d466c84dc89eb26244c6891311ee05840b180e100ee35ccbb4821486db131466c84c5001a22ec5d196031b090a0e1b688f8845b5dc400641f783ee08b427a85ce845b08b4141449f97224c1a141c06f03ee0a0c31e841f107a127c31b82630c5a12d4840463d883e598a31bc00d117631ea316c00d098a5dc2313c1d32ce917d60fb85cf80de37e2141c00d093e07dc0378df90cf61b740dc882712ce27241fd8283083e074c41e90148b7b62ac08c81cd839a248a2c3d41508e515f69fa98408ad31a2437294fb02022e74b7545398bca519a29bc34b2e7114bec4b8dbc8a571dbcc2d451f9066553a18dc88906350c8623f83208a3302ec6bf411f823e5622286c5e52f01098613095168a0715ec67c440f910e103a280c1672aed13f60b7975089db1b7427644fb806a57da27bc749300113d6b8b800c83e31a3c0f843ff809e0ffa26ac8bf001901be430806e894f0ecc0bc9314894715b451342178ad2085a238c72330f9117e33592f488b31a1c54e42378bc208da229c5e10f69110e371950883ef07dc924443b801a018463d8dd31be2211c53c916a886b3d94c48814f1e290f663728689070a0df4063972485770324b9242b9af8e2412146c5b907361fd20e6c9bd039907ee48a823a83ef00340fb81fb051908b645a800c83f700348dc81f783ee098c133800d0d1206ac5a18c7b044208b40fd8061108e45ac0f28121124246fc1fd896d130e117c15c84c319b2361453d8de522f654c46e9989b1be10ae60e584732e7a33fc26e98b7091655b425141fba74e177c0e5847309d21b9431d883704c631ec1338b4315ba218484686890c3242740f6853703f61424a1c8dd325be01dc341885f0a5a37c4bd489a2845b07dc13181ab18f60884133800d0d12186400b8d2b093e4e9c0fd8061308a25bcb9e84c31b0907ee2ef885d213a5b9428485c9099237c459d947883ef00340fd800d057607dc66c822d028e09a40d58d85044e0ae46f286e101c237dc266973c857307dc0d58d85045a051c134800d057201848bd84cd1ba65cf48c642b9845a051c2658268845b003415d800d0572003434381f7045a1b943448269035631ec6c2822124e602dc28f807712423ca469589a7035e4e9c4fd84730bbe17fc0c686391ba613a46f8850b0a565d9c3c382ff19610aee45d8ba2845b003411682b984ca22ec5a1422d8d1208b20fbc1f7001a07ee0fd828d916a382a126d3a30c8107ee8dc800c83ef10d413291db00fa06ac37293a7275a31ec6f28dd30bbe17fc8b58df11246156c4de93cb0232130c67f41ab9176003203ec6892485003603e800d00de37e2090c1e525ca45aa03ec12100de07ec03e924903ee098c27b8267193e4e9c6c18061168231e48b58a7b123e378c4898973145609348d581cb08e63f3c2ca81ab03f620ac03041ab80de2d046c18c9f07960f746458e0711f20a3c0d58384849b4a8470341f780fa49240fb814704d201bc0908c9f274e177c372868903f62ccc030828d1bc609342669896851b2ccc8bd84cd028e625c26e898b25c62e848358dd083ef01bc0908c9f00fa49249d386e50d1218640fd86f51b0601845a082650c0a181c0c68b5b18f24a7448f8913051a18e46f186e1259e06bc2399241277a407c00780130f4e07dcb5f9089195d0a3625a9501051a46aa126c0e10dc2093426e41218572048426182bb098a01bc0a381fb312e01844158c7885770f6403e924904ce0aea1ecc06f00fa130c9d392490dca10ec262826913f631e42ff83d922d6248c4de8cfd1bc637bcb818dd0887749249d38605086b13141344425887610f492043fd906e13ea1ecc1fb00c10c2682b8192857301bc599424d9312263c4898919280a08ea0fdc06f03f6132459941fb80de00346fc81fb00de0ae20fdc06f1c0e07ec03e868900de1b8c5999249248612fc1348b4103da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2604a7b83bb07cf121caf3437d8e9e5584ab442ada2b242f48a581078a4e4a22004c08d29ee166c2c585970ada0ab447c87a10012041c85d90b51fbe1eb43a6814f07260df4845876f234224dc49e91fd13be26144a687d30fe622c41f3437d94d22602083c8f929ee165c2b68033068a27d48a4805b029e1d4c08390dd23420a2c49b893b083e265c46e84f3011218840fc81b703a640d2083d4f711f20d1450a8393029e26041da8af2801323e4747898129ee031c0b6837d1d260024083908a86fb23e4747898129ee031c1a28ef500124374083c52b0b660eec5434009801255ac083822f24250ab604694f70b36162c2cb856d1302031c19580fb06fa456c85e914b0e9e55a4494893323fa233c38887d70f560ab486f895313563ff2156cef91df601741568387090e0ca24a9c08d0ada53dc2cb858b0b3603ec1be907f1302031c389c259020d0df6195898129ee031c4e78e951d2642ec85a87ad0e9a1f5c50288cf23fa254c8d0871321160df47ef49cf86562604a7b80c7006656644948933125647f4467894f23421c4c4f383ff1dea3bdc86e837d820e0edc243825b84b60df21ffc74f2b65041e1db9726811b023403b82ff179102364c094f7018e0ffc4e789d7011a443c0839112811b53dc1ff89cf13ae23e402e87a1234224ec46e808d068a1eb485b828d14263f7a046d1512176056c019808d0a361494181914894270e444c083bb17c1275ea7b898106020cacb78805d13ae456c8a990bd02b600ccab48931133a237427d808d2296146c18149d7a3420e4449b91fd125625341f1815b216e55a48a849cf939e4412083c1071852013c2ba910c939f289c1958a1313ae273c8ad8a412179273e19594f707fe260453489cf14820c0c8a88ffb230220e2534cfdf0726299e1da8be09493056c0a78ff6948353dc01989cf2ad20c0c498851b11ba37147f94a13a2720cac5094a2d82d2412a509d4f7179201dc4c080c705ea0edc92986b3188242a489b97e713a722c460b47a1a2b60d1485e43ff8f420ffc509452b91f226044e9915b0a561eac1dd832493a70d1485e89c98f5a14aa1ffc3ff13020cac4e9909b222a00ccacc892923fa563c7f589c920b9274e1958a41145a29247fe90bd071e274c01991ff2b3129268d0893723fa24ac4a695690e263f7a520d15b2176468401992352b3128b61958a2d216a42f43a687ad0ede46841c88937127a47f44ef8985129a28ce3ea83e18fe622c41f04a2d865626040199599125247f48d089c920fd1e863d08a139426289e50090a893d727ac84547a186561e8485483ff220a273e89889ab1fe51e864c087a11392410a3d0c981139e0ffc19580332b3224cc467816d1302031c3bc9573076e01b49298cdb02761acc2e581f3142e4434760875309c21d5c08f85fb0f42609caed4a1795fa2f841eb8c16942b060c83e4a13af4a4172500c8f9068a44da4facfeb068a3fea4f5d0c9068a43724f3cff51ffa3fec3a995b293af432484590dd21be3f94ab491ff0e25274e0a783e289c3444c88a91170f5a13824e8d5111301273e82589c9877605b40638259247126ae144892b129e1c4c89c498f874e129c26297f0931b02f419f80ec93130e9c3e1896e92fb5854a2c40418ea60104167805d0a4a5f0cac2497980b6054408e496f86b252aa426c063109925ae2a4884892cf1dfc3e191c5077252d416484bf100d246616683450e9e56cc1c88a05141247f449695850002441a487c06705d622d2483d4592f12564245fc53f23cd210e2a48842916b010c0bf95ca914715d4944478d87121db43c689db306514ae8d0976b0a551c4e0a787128acb15943678e59100d22363b0836b1e61221e01d988f09dd21f601d834b0af6140c8eb80ee909b05cc05848498ee60bc49c048438316184241cc5b9185d20de5ed8c2702322ec2415c3d31c09209e3c88f4890331734a2a47f5967e5c1c6db47f180865a3a3e7c32b07f11f3608a8c108f931a44897449f83d2127a3e2c7c530351eee3dd8ce10222046459547bb9606318408a8c488f6b1dc457d811915e51dc6088811317b91cde5d88baf09d62ed2394c69b22591bee428982722451a8e5ea8c290fa230fa1bec37d296a1184909463f888e111431f469f801a1b843718da08877020c34289a725c610ea060c61309da030435a469d9abe35944118d668d1f067c83e43379f7242a419b90ee8cf73ee48548351226d0936195824d0d121b949d392492486060c0c685bc8cd7010ca0e465581ce3f12323c6330f75190ec648b748b7b0cac2de463d85523e6231bc5f90abe5d6498f462f9ef63692316cdbf0fa236722facd9309d636722e7c00d01be039c59445bda2562874baa91de8a8f11ec36544f58fa24f0a15dc61905751356aa98f82813f369c3f88ce6801f003c148809e88774f4c97642b983be212ca6382b92fb90f3e68988291b5d08b645f822c873f41fc1cb905486db2074411863b1bf10c262af85f920120c2218bc29311f1097e7a381491fd5003626a800c80df29c4834400d80de0034116c8bb1c01085636e86e11bb507de1eb8c8883574f2493b821480df003445a806e824b09d449e406f801a17d4309867b035601bc11686f31c1607dc09282671976539c6f88dd30992142cbbc806083ef06ac037822d044207dc092422d8356) (q (ReplayFast.packedGroup 6 0x1c1693e811e87c73d3c389961f0e0a0ed458383d3162106f6295800101fe0e043d383e3037a163ea1a853f274d06f62c781bd072513ce78c8f5d1ebe13cc7ab85030f5a15ec3a689988e27587c5944705a1a2587c1698b068b4305547dc458fac3e2cda295c00105ca03fc1c08afd20d20e4c66383bb0b662f842958f5f07223cfa295c1551f8e3f144e48f9a87270e4c78c814b1e3d148e60d8c19115a30721c0c3810e0913cec688f188727053c0aa8f6881ff03fc1c980ff00020134911951315fa00245f083c905c62f24270c3df182d0ffe436943d10a22204b9543e7816202d434d923c87c7608414383df076d03fe07f8345868a30fa1f0d06902d202321a2cc17051322c445e88bb188230dc0cc8c3c81ff03fc0008f33068a2f241448001068a1d6c3bc87a520d2060c0b4918120ca30ba1a2c2e520d205a41a243b7b14236da07fc001009a488c07f810101860d161e4800917c10b6616f82d321b501ae035813c85133d3c16990d0850f2d0c59f88b9168109be12c826e84e73bf477786231cc503fe000804d01fe040400c810305961de4ae382c50992305c1ef8b0111622bfa12dc14f1e5d040e89a82df1e9d03fe000804d24460404061808d9e9e3fcc89b8b2521dd00267d1838d07163ff2000d105000253dc046832b001203fc4f582cd020653dc0219269130103fe000808d001209cc3d0832b059653dc4c096cb1d7e05fc07f979704b630bc7ef85b9216d09cea7b807706560b2c4c0852b02f6410c166825b01fe27aa12dc2db068a455a046c00129ee260447c808d01f6096c64190a884b72bf41ea8a66811b002404690a8820705ec821408d80022604a7b80c705b60b3408190db21ba549486b808d21b215d4614410380020b6c89a80010596260407fc779076a56ba01ec03d1e6e0b7c85c403d85b60b647ad4009a152000416c8f4e800b5c4c16c82cd1e7d00060048001222a3d1c002832b007a03fc88783b709e503fe19594f701fe260201ed4f700862604081802d82f64172002c0012226445484d874f0f5a00247a394f711f20014887802d0ada03ec3eb8a09125a0a24886858f0b4213cca7b8ec11d862604063825a805b444c88a87ad213653dca898feb051a432401691112a4a0bac8868575194500b688991150e9e1dac143910d005a27f49369591222e146c3b1402da2261d3c49589df220e138401e887520410016a7b800900023d1c0219113222a1eb484d8981018e05fc080874f0ada165c3eb947d2219000600494f7130200b4002827300021e841f090b7076e5e5c41c8fde87c300043d0898129ee0024016800504e60d148a883b72f2e20e44fa43b786561404a7b4001a9ee2604016800511f203ec57e8001216e054c0de8fde800300b400294f711f203ec57e89810002454c0a981bd1ff90006016800529ee23e407d8afd1792260400482730ada0edcbcb8c2f07ce1d3cad98a05141247f4496910700020f841f18fe502a643621f1c2eb07c50f9e8a881531ff50f8e3a795b3141227fc89981530bd256447fc43b7a9ee23e407d83fe84b7121c12d42738ada031c79b8f591eba3d7c1f3891911f23cfc07d8afd02a63cbc3898f1e800b00244c094f7000a0cac29583e702f6410c1a2907c800b0024a7b8981000a3cdc1c994ee800b0014a7b8273072705ec8344273a9ee010c4e8411d8be236da002c02d00123d647ae8f5f000a3c7c1c981530b720f8c4a8894d125a23ac883800100060472002c00929ee00140b48f2e800b00240168f591eba3d7c0028f3f04e62602145cb130be233da143c523114509ce1db8a16800b1d3c3d682730ede0e4448c828b0aea441c1438f570002001401e95851e4a24dc43a89df13aa3d8440f87d4805b00b489c43ff837a2602016d4f700122604016832b07fe03fc79b43ff865653dc4c0834501fe3d72016d4f7005a166c2c585970ada00244c080c711f203ec1ff8e951d2642ec79b90b50f5a1d343eb8a0523fa121c12d8fdf2b1e422c1da8a1684b70eec12d96b687ff00b4a7b85970ada44dc1ff8a09125a0a2489843e1872256120dec3bb142d00b6004898129ee031c0168f5f011b010c0bf8100805b0024a7b802d030605fc797402d80122604a7b80c70a560cac080802d0096010c0278f371eba3c947ab95990f5a1d3c494892f126624ac4ec8901119e276c4a783ff0faa023479f81091e9a109c0cd81bd09d656441f08f5a8a5723e4081804307cf3cdc1a28f5c87c3243c7a7428b8f5a24a4499892b13b2233c4a78a32811b1dbc1c883e0801353dc04680090516443c88a83e720ba05a4279cfeb2f2e20e21f3c56d2136444c88a910f0f5a0df419594f707ce13cca2e8a87009e5e148868525184513ce1dd898087cf44548878feb02a20f9a145c009011a53dc14591530f42056c47c80fb15f90a2e85494f7011a00241458a0087cf27d4bcb95ce851715b419580fb15fa056c85b91510f5a0df2004c08d0ada53dc2cb80092136444c88a910d0e9e0a2c8888527120d0a2e00494f7011a162c2cd91150ada426c88987ad06fa14ac7f58597221a137c3a7803304e60f9c864876f2b1e0a2c49b841f132e2754279880f1042188495b911687cf2604a7b808d0b16166c0048ec31d8215b484d9113222a1eb41be832b076a0f9a3a9c4e520dd14ae1958ec11d86) (ReplayFast.packedGroup 6 0x13e082856d0a0251742908ae5009e25f259ac489099d2cce03892569657183cb3c8610964b06340c58adc96371dfca9b8b1b05892c761d483f6816b21cc34b80b49637006425f880c96331d6c4364b178eb6481209bd73104f61d6c3b992051012180c39a81368ea71e6c58b873b09ce256c3a94b178f2a1e6c1d88b66867343bc89b833921512c5658a8f5895bb412c79782cf20852b3e8688f4f059e42a2566d0df217a0b3c7af4ac995ba2b3c45e8aae9483157cab34653a676194a299c27b0a6525f65648acd14822c043b6852712f92b6e56d9134962b42dc16790d8962342f419c90fc96173d6478c814d1e3d2a7654e8f5e948329048a44887817a221a583cfb321a10b46585932b160e0b442bc90ba9617455c2bc8fc294d329a4583814d1ff20b447ef4b079f1e0b447e14b059ed23f947fc8a871fbd14a60178528942328448254b018e861d2485d4ac99592455a57dccef1fb12bc6821904b05a241ea575c18111c92ba675c8e4f072a3aaa573cf1f072a3d0a572cf371eba0ce47a14ae3a126422c1ca8fde95b72b6c8684ae19466454256fd0a9226a0b747a74adb85a242a2535ca6b1f35299e4fb839f819e0e7a2bbca6722a215dc7e2453390a250f4436933b0f0a14ca56ac1491e6d28467c18a8720850b0650882c105860c64bf987232a792a1e3b687490f16419caaf4521950e1482568d7d3214129b653690dc959b285486e4ac9a1720ce487c4a87950e0b4416b8f3695872af47fd4ac1ad820b24364878111552af67ef83391fcd2a767a1924d1e3d2a6e1cc907e952f3d0c7af83991e3d2a1e85c8f5b059e436a53fc61918ed29e68a38f5705ae435a1cfc39f209515de2bb914894e342f41cd8fde94db3e6c1a8908a94d73f1c1cd8f6887070e0c8514a699f3605347f24a67adee15e42ba8fbe9493436479f81511fc927de4fb90df218a0e647f249f7949227dc1cb8ffc949343f41cd8fe6948342d419c90f4946743dc19c90b6944f454c1cd8ff6942b422c19c90c494273fac98680ee800300048824a018f861dcc1de880893b30e1c1dc90c92a8227624fecbcb13fa2f924e7c9cf0b5527f61548bfe93eb09ac82e49ed876e51ea4a5c94b1b39279e6be91d11ac5276e2bd888693b3017c95e49d38ec61c8415480609147228c682880e915f0b3c7a3425f84be3eaa108c1511fd5082e108820b0ce50f8613d827f13010d163e1919d2cd60ca2046d07d20ee15d483c4001868a10e4046870500021dcc45788030ffa0f842f184c314b630fc60b8c09185e22f443d86ef186e1a4c26684c924862edc0308c29254208a4a11855b17d6247c95d96372cba30ca1f0c8af00020b2c1de898105e20e041f0808c93a321a433948af915e254e5f09723182d22be382879f087202340008a5b14ba30fc5f08c17117a30dc34992431852254c17291e720d222bcb0f49538f361dcc96f8851130253dc4e887c3097e45bc30e8952893f274c620408d811a127a4ebcc33297a2d42046ca17000210e438283bd13020e0413d88030bc61ff440087d30d264d4495d8e9d065602324eacc17117a30da21ccc17087230fa4e8c9810f86425a4e7d1e718ba47924e4c82d24f126664cc971907ae0f4c57848af915e05a441c408d859644dc87783c3078e1ebc8688ff3011a486c178876d226926ae5eb8be311762f924cccbd717860f5457b4953a0d205ec49542db85b60b3416a90b885b7422c16d90da929b493c632482b8ee61dec43941f783ee20ac70283d5165907de58481f719312126023827b109221b495d967c9093011c13d98151092152c95d9350927b43642ba90d68feb1fd45b4876307aa191249dc72f30a924be6e988bd1b9924b687b838921b1191659f8645165924ae37c82f5297642ac9034919897e55fa487cce7117633fa483d8c710d9240683d904b23ea3f62475c1dd29b9239634788f8915f0d7c7d848a38cd64dac40745b1b04a16c241cc8391fce0e247f2483987163b7a0aac15b02aa3f02410cfdf1fe2109c7e8481f94923d640a98f1e901f0bdc3bf981884b7096c7ec47d9a1163f7c85c81a9217d19ae33582fe8003000488247d3986e0aae1558c168f432e1c4588ba28ed7011caf74763993232ac45e8cb0876f2b34559422d876e08b45b04289a3de11aa077cba90ee22bca000c00101de1c142b68c17055630dc349924315fa0f741ef8bc9226e0a2489c87ad11f20a4c52e827b05e20b943ca8f4f21a22d9c8d08c41126e22c44ef87d8855722f461f413d8556196ca98406b827a01ac90547139b5e2e1c6df94bd1a25186e5a28b43115e2cfa2d0c3ff023d163e5968b4511622d0a077c0ef06890a261448c3e89e7196c32e8785292503fe4f6861b2f1903be07f8381000203bc17895d506021c145e48c17187e0f4c4588be118820c4426484cd287a30240308bb710ee3a82270cd9d1b5e364c74d8db6893f2f242708afc837b098c24f40ef837a051c000875b01fe09ec60b8a5d0b4230f407791e70b1e1e4c5b384f281df3ee45fd8f4f227244dcb0f9131005e03bc3a688e9119e2392382cc17187a168645d8c3e8a57303c6068c112532304a279cc41186e22bc61f43e3819a0eec5e941bd8a56000407f8381037a1c4c28d83e3286a24e42c7870487c713cc2d083e28e2700048f3852b01fe0e041f185a11e9d))) (q (ReplayFast.packedGroup 6 0x2267dc833f21dd00ce07a82ef011200cc1f888f914da06048254033811203d41798033011e0e941fa8359051a0e6c59c8838851b023c07a808900660e941fa8359065624cc86e408f81ea022401982ef21160bcc79f90dd05960e0c50a90c511f21ebc047828d06fa15b4a8a893c811f03d4177808921ba285447c83eb06a100ce07a82f301123cfc7f28033011e23e41ac898f1f35023e07a808900660cac5a2403385e63cfc7f282ef211600cc86e82cb0706285486288f9220e0fac494893123c2237492690df0ee63cfc7f2805b1d5620e4524808f2095263e0a488388113022489b481986560fd22cdc0cf20f90e6e3b985cd23390a361f88ac2826f2c3c0068af2811303d414688f907e20fac17982ef059602241c188390736166c49987731032033c09b493385de23e41f880cf0e9f20e4165907f1f06410c3d6985d0e9e47344ea459b90720e0c79b8f190e9e617449988cf0b363d644ea87ab0f5a606c4c78f5e93ab1f5c3ea80e113a9166e78c985d1266233c3a78b411e5e558cad9826d0f563d7cc0d8773098a49ba1cdc8390706280c07a82cb07361464535877324de4674ac185c914e209c413681e91152166c72781491c6929c67c181491fb129ae5388a6b02923ff43d6837d01c21f4a28cc5191f8205247fb451982ae05447b4439b9406387470f8f371e323c7c28c839b1eb23d7c3b9926f233a22a42e48f2f04e209b40f4859b8ce6159634d822c811303d414688f907e20fac1ac8351011215942cd8ac38b9a183c533c79f0459166e47c835907e20bbc06782cb011b410c82a87af06fa15b4a8a808c8acb0bcc145c0cf1e5d022607a828d11f20fac1f8835906a21dcc50182f305de0b2c5718ae901122b9c02e80332ad224c446e8a67011f560c138826d03f2094c047851b0c1e18442e285c90b361592044c74f11f20fac50183f105e60bbc165828b006655a4498893311ba233c0448ff7072a43da044c05d11f20fac50183f10596299c13881f90112023c0a891610f5e3f9a533ccd11fb1280e5f0800d19cd0a2e79b8f591e3e3d0c3a783950f5e280c14591d286a3299c390428d81ea0a3417790a906a23ee229ac86104590a36146818506562d1419580f505de40ec1fa826d099a047a146c32b01ea0bbc146816b0a6a0ce2146c0f505960bbc179828d164a26245708ac302a240ec0c08838964b03d416582ef05e60a341958b25168e289c1d18720968f21347ec8181168b0e8c1fa484d82a221341c3839b07ea060483f4b2595c22b0c4fb8151109b1c841f7883995fa0034596428d86563d6457289891ebe1eb41468f1f02d614d61d283f487cb20e4986411d808e59f207ac76321a2047407a910505aa44d207ac84d0a6a047407a822d0002003489b83e5302e047c428927d2aae587c6ce85ab117e25ac45543e5abaa00341f2811f0fea1334136906881eb0474426853501ea08b47d59113302e0004006811f24fa555c886857b164a25aca1e88bf1b392c968898fab221a15ec56ec5ab1b3903d608e9113109a14d4aea9817008e0f84000800d045a00b407a4a7990ce21a453c40f59d82562c08f885124fa0f9caab86970a9214f4886910f0ce615d40328d9d15664e7407a81e7245d0b36166909a94f34e341f3484d909a4342338c67105aa0b4c7ad497d82f6412a1f2c32b028e0d7c0b390ef10723fcc1f290d2915f475c075484d823a1ba688282d31e9d14d608e90a9059b0b348824533800a22bc84d44e3808e25ac2a4860f01622134b3c42d78bba183a168cf2f026f3e0c0ab9078823b0b4411682d7023e21440c888730a66473c1f68355023a1c8409b860302f22c5c4fb4137845a0b4416b811f10a206444398533023a25f453c813728790646346869723c904de5a287d3001a473c1f683550ece0154271811f045a214437c827b0ed204dc90286b90dd214d42a28daf032205d412b80d5254e09aa0c8c00d032209744a68f8120962e1c9d289d294f31aec90742d78a660474116811f0ec60b444be85ab117e180c0c58179287a2a2c1f98355162e29e43e98721001a364cc5782d70a4e3cfa545c3b1287922fe35d94028a670fdc1c382d107f20d5408e822d023e09ec4be83b70fa600346df84cd04da2a2c85287652d5a24e44d283b123ca14cc3c98b66823b0b44116811f10a2047445f897d2c3e252a45fc8bf286a479c34588728cab00343168654823b25f4168811d045a252c2bb91cf127250d41f6988313a64cac86c411d92961f4c32280e1001a04747e0475994ee2daa280c00d16a111862bb8b5885a32d6c1fb82d103161402168c2d1023e08b44288b5b07ee1d8c4be83830b56118429083f70eb21dcc902919d0a8a2d1c8c14461afe622ac23086bb0b590b465ad83f70ec625f459282d08af3063456e42d18af2102c168894a8af315e44a54b5b92fa0e8c1c14b5998522bc60068d9c8a4314840c38af0968f05d456e4b458d7a5132567c171159d15e62bb9525162a4cac5a082cf217615e47c74b419eba15e478c4b3f82ea3df259ccf9b1e7e055c86c42d785ae2b9a4bec97d06b257624bec97d02fa060459c836915ba1d8a59dcc99001a2f2259ccaeb12f92cde6db800d186d25f61fb83af07f20da428080430ec62b6c08f822d10a21be41fb83b1014222ac6cd83e715925462280cacf0ec5) (q (ReplayFast.packedGroup 6 0xab43b1822d023e1f4c428800d10e61a6c34b8b87010e364a047c0a105190226181802d00660e0c17082c7011e0fb4044828b00ce011cad78781045a0ce6ab8887285170a2c54b408f87060b8447c91cf011e062c2d58460860700b4019838305c22c72163c033070600b4156c27d0ef21d6c91d80a10f460a365b3811e806700cc89b405f94f20c2a019c033005a017c15283ad051a060415683f111c90ab63b183f306d20b1c797428d805a017c152803310723d3c08f87d3045a003474688511b26116c13cc083170d05ae84a822c80bf00cc016805f02d641a403683ab04e208b406fd36b31920b2202fc03304f2017c019802d04f20b9c17082cb166e20e414683f50e420cac54b8303023e0ce42b6859701be0ab219cc60d111e4424b6e8ac086070c0c7fe815122a50c0e06f85f11fee0e6487b428d875200b213cc02d04f205f458e42798ec609e40b58181051a0fcc3908369152e0b1e340907a851b06041f688e484f32c7401640df8f5a09e41cc8ff901be3f7a13cd09321f2037e16e837c806700cc47c802d247609e406f8ff284f300b417483ad07ee03d60c0906881bf037c0c080891536415206fc02d05d22c72044c3ed140500ceb09802d0656022406f803315c9037e17482c681130ba4b944033ac2600b491d8abd05d20cac2b78a3302a22c442dc8033212602fc1cc897911de261438c889d075227e2019c83903024ce2016c22d10c200b486e80332192000400680f505960224a7b8f9b0696037c86d828d0a6e569c86c8fe504f2412a146c7430aed037e01680891f3600cca7b8381045a4374000800d07c203d43cf80df08223672044c22d005a43740198001001a03d41658303051a0bdc19c84fb02ce412c0448270867325f4183428d851a0c0e116802d21ba00cc000800d01ea0ce402182f1060627ac0bf88f901f6164a19cc02d01ea00cc000822d067228b429a45939b3a4fe449e453581ae14d441c433981ea00cc000822d005a437417a804d001a2acc3cd879507c20b2c27d80c706be523419c811e8aef25444a789ff13be1e3c3c5851b08221c4227dd0c9218a0ccc7f283e51186434a208c56d0af6479c86b425f8726097a1e7c17b29d90c1e063835f296503ce33f8f06805b00cc000800d01ea00b4a7b822d01e60bc40278b37103a0c1c08f885110e6116c0c8868d170e16ac6d781b52fa90c1e178804f103a2cdc0068d9d023e1954746885111f2364c439845b051e17b43468b871a265f246d740d18d9e121c068880c81e700b4116803329ee0e0400083e101ea03cc17e80df801a2acc3ca879b0f3e037c41c811f16ce0ef48ce85f9139d037e006879f1b2601bc3cd8795166e2acc29a830701be279447c8791051e344c08f8dbf16ce1f0c8b789c91b5e0f3c0dc957c81e700b4116803301ea0bf4000800d1b3a2acca7b83e10f2a1e6c3cf806f23ce15dc304811f0caa2d9c47c947b051e27246898daf03721382016c0f30066000400680f5166e1044054816702fe05ec0168d931fb241e41c797b10bda280c6ce97bb023d104607a803307d300041168b37001a20e4181804f103a047c74688511b2621cc22d83070d1a2e1c4f28e431b5d0c0e41c80d70a6a0002079c593045a00cc000800d07c203d455982f505fa01343ca879b060603ec07988f9291a047c5b3833902d23a7c347433996ce0ce439f92bb25ba4d4499784110cb6578219cc7c30ffa13ea181c22d01ea00cc17e879f05ea164c0a38f33060618240b683e514060f24401811e860700040068d9d166e2acc1f082cb0f2a1e6c3cf83031b2658f42f68f5922a245143a685f5006a36bc08f862d1b7e2d9c1f493b51126254485b915523aa3cccc6683390712280a2c9c22d01ae00cc00080f510720bf429acb370dae00343cf8d93060e279448982410442089c6328d630a53131408f44fb87ca280a19cd0f509f643da146c03305fa03d212dc8ab2fb64c0a108c211221d087612d905c806700cc868408988b601be428811e809f21b4116403380de03d4027814700660b2c044821d02e205e40ba907b051641f43a1828c843b44dc07a8033009e051c1f783f100de022419c82ed0f8e0b2c10e95832a5244d43a18f4f1f723b84146802f0a52121a10ec21d14050ce633d88f881130fbc50183f102fa05ac0c281811312289c797884d1fb101be07a804f07e223e41f78a0300be2cfc583405f87e22baa027c05f009e00cc0378a03043a41a4138822d08b6214c044413f8e0a02360068dbc811322a4937406f8746013e027805f819e41a2027c0f5009e0e0c176883900be3f147fd81491eb9017e07a804f00be0fac2c9405f811223e2027c05f0b3603d4019805f01860ce408580d7079620e402783eb14062cdc03785df2fda058447b89e9193a0e7c2e6860f027e5a4c34b868b1bf101be19580c306720b2c037828b019e0232037c3eb021601bcb5d404f809e23e219cc3692965017e01980f506723fec16590fb22ae1db48e18937132e017c17683691eba04142b69459229218548a881511071017e87d9157072a017c580853514050ce601980f506720bb41b483f51e9e017489a87430a690ce619c80f48a6b0b2c1c3853525790ce619c8593960e280a19cc3eb067223e2294cfa70a36149c898859323cd0a367dc85292265023e78c833f1e85) (ReplayFast.packedGroup 6 0x47c000803300920eec8d68885287a08b2024c11f051a000401987bd04fe0284024822d287a22042dd404981420a3408f8d9b0df2000401987bd04fe1d8c116812f315a0014428943d0eaa4b54a8c86bb0d924b7c1b287770bba0fa40aa8777032a16a4105804908e2019405943e987ce012430785a887c31ef413f93032fe65aa21cfcfeb029a443a146c0010066047c1ad83a305190d0e1a187d887333eac0a98fc0835306a47cb437d82a63f62196c2cd0fc5006600c93a8864704bc864909b150e44420d4cfab1f3606a47b4425b942241ea108c15902963fda0aac189053501ce0398211221e05547ac421182ae05647a340739f56055478c40298d36604c103867325c2219c0148e5303ad00ce116800100e61d8413d8323065a011c12d811f04221be46cd8851287a556c35d86c90d9a14141bb803305e2605c1be81731f0a16a4a8c95570d5e02ca019c85100660ce6023833886fb50f4023827b05e202c42718f85271d0d66417935686a30ddc06193ec865b00040398761045a047ca1e86bb1b361be436685050f720c8c19682d90ec60a3c00b432d823e220413d832d076e45ba196c2dd0ec5065e38f819685b319c416c90c8864708b40398001023e0dac3b086f91b3650f435d86cd0a090b6633882d91e7d0bee7ba8fbf0c463f2216ec6e921a10b5e2ea91f30a2a524a093c9e101f60b72039c12705ae2784039825b02ce0bd216ec32d11f1049e08f822d287a220400087b905ae2784039825b1592049c2ce8f850b75049e428912d0e52556c34b94e9024d0b5e03982d707de0d4216bc351075e0b5a16dc25304d90b5e11680a100e6000408f8ac90ea6214417d82cd10e63f8c27942cf8b3a1bea166c75d307d0ade9518f828537404c82140738ec601cc4f0825b018600047568005025e1d540218211116a3e140b3922b2d1e152c564811f1aa600ac0f394d516ce498a12dc3e507921c82108c0632b8a0f9439041bf859a4322097c2db2192550488840058a660014864407380e604bc1cf8720825f0ebc039c9f70e421d8c7f98073017700343e9407395b644e400080bb028e0fe41b881470eaa04bc3338073108615242c482d680e7176c0399132825f27dc0df812f15aa3e3a0dfc8a51f3504be6db832b0ede0b3c7a18a9d0f6625244c297b30fe502ee59680bb159a42f487e817d0a763f1a05dc001165a0fb405d88f900e604bca9f8578825f2c540be8f9081771d5409796d32ba501ce2dc8da680e31d6c027c1bf2bb900ce14783fe805b0d7caf34001817600cc000800d005a36dc08f829b045a214403882e51d1a013c99d845b10e620745c3868d1b5e06d4b37942b09c2319492897b080e3047c1168851053600cc000800d005a3264038838105ba22acbf9801711060ed4191808906520a6443980192ae2040a038c22d0536047c016807106be0b741da8ad080e300cc000800d045a36fc06b811f10a21be46db86d70dda02ec016825b0efe0844ade82c5097e132c03980711ac6319453f822710f653246d789110c2650a48df89a10bbe523c2ac85b72ace369a108c02d0066000405d800d023e08b46df821104b7035c0068c9910a25fcc6b182b719ce0024036816704b50ade00684c9099a01848858c648537047c37c8033000200346db80bb005a53dc4c080c706b208b4428829b0772259c8e28543101a0adc039807101f628dc262806114fe252c6c98c651b5e19e4881429b90a20a6c4c043598066260408f802d05ba08b4428829ba87a5fcc1da8883212d02ee08f822d10a200cc05d94f7000200340168b2d05360b94171845b04e20c0e26a905c853700cc08f80bb070200b414d82dd87722c6a14dc0330002003464c8ab3023e08b442880bb29ee0e04016827d11565fcc00b888111064e3c1da95eb05360ca4acf90170205096ead48102817700cc1f480ba848b27e4004c009150102ee01680bb00660914ade811f099609b43fa905c848b02ec108c3c30059040e0819104817708441838033017607dc390911521d241741cc890d04d902ee0198001042200b40068ab3017636dc13e804f103a5b1c3b2822d106a047c8228b6709926324030935f170d02ee183875b0176047a01ec03d21363d1c16e9110842300cc4c0802d076a07dc882416b903e08447a340bb8ef209f496f825b2dca223cae34033805a00cc1d0816b0efe49bc05d8919048902ee05d802d00660e840b5877f24de16c41f8898905ce0ba441c822d10a2116c163c271055b29c4797416b817605ac1f8802d00660e8408f828d95a208b20b5c02d017600cc8ec83a107ea0cac1ac816b0e9e41f20b5c02d01760ba4138816b023d0a2e28c8b0a837f1de4ad48073166502ee0168033074202ec3bf8191963649ba05dc0bb0ec600b401983a123b2064456f80672b5e1e0408f86f91b361acc23381bf002255c4116419183221d8a05ad36b01690646016803323b20e84ad68ade817700b401983a1011356a4aee80190d66047a019d137005a00cc1c182e101121dfc1d683c52b7a0b14039807105160cac1569583017608b408f885526d621cc265826b03221a5c83d90770a4e24bc6c940bb98720a3428d87691c9e38d4777850301760524017857b115d0ab60168089054a3d3a146c75b24ad0a2e016803307060b84b948089805a00cc1c182e10112)))) (q (q (ReplayFast.packedGroup 6 0xd6c04e40eb9b820034620408980e6008407a87210012047c11680050112042400080eb014209f4568943d059a012474682c10ec6168438b82bf15be551422640f580020014039811f076a2784050802104fa08b43b1804910a20af43bc8339020503ae3de83610ec22b12039c0050efe00040108073075a3a0c16280eb0bf22902075c001000a0eb41f9836b054a1edc3b198ad15bd01ce002802100021edc03983c30efe2024ad797ae80e701cc23389e080e71dfc1dc81908043008407a802107e223e400282e100020cdc3de832d045900e679b8f25084e3d32010c0390142047c002827d000201cc116872110a250f4166804900125fcc3dc87793192485c084832910da0ffc2268011004220d40e8407384fa0ad41168049859a2d9a01cc00500021dfc3db822d059a55643f180fb078620242fc855f0326175c175933a8067196c33693c680530f0c002c11f006600040148ac9045a1d8c0028645007203ac1fb83f906e20dac401880115160ecc53485e31102102c62286fa80730014014803300720ec41fb403980660004bfe800500521d8c116811f007254e41678365037e01cc1e387f4807300cc0008029258a1edc3b980050c8a08b4564811f00920f1c40485cd00710126024854904bd001600280eb00521d8c019800107620fcc1b5852081d7047c116885100521d8c00080330f6e04bc16c92170672007c03183e50e422004424400580521d8c00080330f6e1dccc5692c52ffa00141b583ed1d062b3c8c140058066000401492c50f6e62b4301802f0ee6047c116876301d61c8440491830246278400284fd0535048e8c1850f24a21d5490b82dd158e05bc0e240eb8ee61edc40183c7077a178c0c9884913c1032e0aa8a5880730f1c42887b70ee64b147aa88090d2e174c9ca80cb17a20f8c12e89e12dfa2122014c00100661edc116802900720dc41964039800208b4014803900661edc1a1832c8073000408f822d005200e4167864500665ff43cf836500e60f1c39084e101765fa2039c645023e0f9439084cd04da0df201cc029045a000401987b7007203ec1964039873e08b2017c7b7315a03ecbfe4029823e08b44288001006600a4017803900e619141cc82f308b609c48344073800255943db83f102ea23e43f18761056d00e61d987b702f21734404860f0ee63a32017c029023e08b44288001006600bc01c864505160bcc436845b13e20d6c1f584e70e4100e63db83ef07e21f9c3f18723278e3a0c32d92f0805f00cc08f822d0052000401786fb0b322b2401c872107ea0d6c57485890df2229c367864500e6214422d84e680e70bcc16d82ac807300bc40183eb0ea6183c4f883ba805f1edc1f783f108e100a608f822d10a200bc01c802900e60bdc3224073805200bc1168861059600cc03989e105f23a7c0b7832b04b501ce01c8029000200cc08f802f078e1c8411687b70ec2485c3f184e1051e01cc483880880e708b44288ac913da04b4146894d166e1f4c37f9045001a088468993791b7d00a60008033023e00bc1e3822d10a22b2437c87b70eaa1dcc7aa879f101247e44f6873b110200a403989e107c603344e88c8680e700a401c82f100e61912014c11f00021d541168ac900661dcc3db802f078e20244f698ad2ffa214437c802905ea02ce0b7906880531cec3cf91f905e20a4414796c91392048cb96871f0052079c92a4039805e08b4564800100661edc2e685e3078e2024391872f0ee61f8cc268906805f047c1168851000200cc3db802f007223e4bfe87e324be1c8c3b093c713c206a432d87c7296100e601780490c8a0cac0178049045a2184165800101d61c841f283610166063c1918b05060a422c7cd874909ee00e449893b511ce003491240b3800203ac017819503260294059811f045a214456480330f6e1dccc56916f101209ac4e4855f0bae132c32d806110de20bc3e9800d0e2503ae017811f0326065405284cd04d500be116800100661edc196802f0002047c11686fb0b12166401987b70fbe03ac39083e5071e104430788090d2e20aa208cac913d90e3e30e846081d700bc075811f045a00cc401841081d7000408f822d0df616242cc8ac90df200cc3aa8f550f3e183c40189ed0e42220406883e4805f08b400080330f6e0cb4017822d10c20b2c000832b01d606241c7872107ca0d8412d438f814a051c08f84cd120227d2182c38f1609063e88890db071e3fe2075c2fd005f051c08f822d10a22b2416586f9000200cc3db87550ee662b4bfe8f550f3e15b42cc85f90b12165419585e3101245bc96f84cd09860ef440284c90d9e2784c0b8291031e272413581f90d3626ec20b823503ae3ee405c80eb218a3f9479f90d72036433cad1802f09be066c18288d681d73d3c017805d11b203aa273c27115f513961ca8f9486fb41e41be905c838b07144fa44e1925a443a26ac1952bae064a238c7e70fc617e4b6144678f6e1d843f044618df2229c06844119d1a183a1f4c7b7073d0eee428928685ef01cc17b887308b6011c34b93f6873f0b343f04399819e0b42108c76106d61f8a024c04904220e7a1a1c37705ed0c8e1918faa83533e4c50e812f03523e5c1a188630e8a27647f541a9825e06a47c9428d8d1a20b44354155801a2aa2059c4e509ce238a024c3991ed100ce0198001242e) (q (ReplayFast.packedGroup 6 0x41c12e4287896a1a4c2458c0d1ab2089c9a8927d103a3b2c6c841fd801a2d440fe800d15f907f6093825b0dce1a4c383870b04d2132c2ef953122f600340fe8c2284df4df48be425b84de096c25a86e7024e1a4c38582692a6245ec21c800d1b82364c6d38dbf1a261bc4342850b097a0ae4030425b84b609be137800d0f422e32137c49f16a9096e37381270d261c2c1348439048a20e437186932a6245ec12d825d801a1b9c34987070bbe54c48bd848b1b5e364c6d389a5106a620c3428083035e49ec4368061108a1e1c0ef93e10d5a4b3212dc48b036a19f4309800d1b82364c6d386f10106142c108806103be212c9ef4211801a215425e886f0422358a122c00d1b7d084640e961083fb30bc03084cd03be285c50c8a02838b077c9c941278dce122c07f81bf024e17dc2af870d274e09a46fc84c5096e05542748c17170e13b44e5891b16c6089c6b14127837e45ec24581c503fa09a49248df9170e305c0da8127165e36546d4941118cd049e10881272fb22cc2108c1b5042236ac6cb941118d107f60df8b87037e36f441c80ff037e132c0fe8da700c21334354811519cd08465698d6283fb45ec6c941c5837e03fc8bd848b097e07f413492491bf2130c3dd8c17170e3e040e28c6683fb131407f41c5838a4c6c4e5883911a206520e2cb311b56365c3548d3c837f04fc0d4c8bb032f003461f41959b26538403040298db600a2032c689248e01940574191af5611aa0c7c87f08ed01a622395d510e101960328069234d05c60708d5a82df19f40da81fc82cf07a4131931c82b31b9435741558b4e0de42d4412f9546003452b412d963e003457a412796060034577412398be00345d74109964e003457c402f84421bcc2458df92cde00bc43d869c805f122c30986dd036a00bc11f8379122224544d089c50ab2528427641078cfa06d4a6b9382820721841b640f588f626d206fcdb10c4d03065f78a7516a902d65c58f8118d10286050961c816746fc8b540a185fe0bd429f8779237902760da950525f5024e0da952b25f500be0179326811f32f42598d628113319c00c8b8880e7211c9cb405f83a62fac5a88a751865010e1fa9062807b024c684401984c60062017c9151236271406040298dbe376a010c15302b23c4a00fc1571ecd006e1138d6680331a54a17400991762d52002c361239d0006002800900360eac00081710031000600f80050012006c91d800115be1d8a000c22d023e214437c801f000a002400d923b00020b2c43982cd0cae556c2b68021287a033c35d86cd0a0a0cac1f883710c8a0b442ca904320f63cbc08390768043000411680050036002491d886d290a27c41f883710732191200fc0050012006c00082e12f1e1cb4108401b800a0024000801f0042006c900926b0e461cc401783c5045a047c3f1802907c20dea017d2010f0201b4ad48339045900a60b387f104fa354c0219579005207b402f936a8053059c3f898c92ead008600f8005001201b400d95a902061d8a00fc22d00360014004806d0002007c17582e301be008408f802910a23a34a1e97f30cd61f144f04021803e02cc004401f80360014004806d0002008400f96bd023e12fc8d689e109965a9200fc001000a002400d802100da0b9406f811f0c8a007c164826f09965a94181402180020b3400d800900425af442a811f097e46b44f08169024e556a010c01b000a0004172811f0042007e166872d003e241a010c85100020b34aad8005001201b406f827d00420edc02440218f6e52143f180fb032d007e14787e2803700141e08009800a006c00f80210012006617383f68013008400f801b000a0064ad795ad0efe1e0c0178ce5116600246cd86b3015a547480b402f800a008400f80192b5e1e0403395a92b5a006c05a4019845a0004002801b003e008401482eb00ce037c08f872110a250f474680092fe61ee400c832880530b8c17587b70efe203c40384bf045a203c9b58d051146006419489e0804308b4010800500362c740144021845a001401082e926760004166802f0142006c13e811f00923a34a1e872d1cb21f8c307837105161912017c22d003e00043db80050efe008440382e900360b3442887e308b60dc416386448043007c0008021040a00bc0048ce5003e00040108205005e002400d803d00e62c4a01ec01f000200841028245005f0004010801b0f6e00a4143816b0b3a00bcc5682fe8043097c00d8644803f007c010822c805f1d841bb87e88043001400d8021005e00f408f806710a20ed419c89e108b64e7201ec02f00420004044803d04bd0226010802f0036040c584403daa7200f400d80011c822c24039c2cf02d500be0028001056a09f41e180a10092047a014c01b0002047c322816b059e097a010c001004200143bc92630eaa09f41e1808e804300a411680a1000a0bac17480010eaa1de400d827d0f3e2d9c30d825f02d61674308401b80020084039801b005e0dc41f9402f8036007e1d48004803700040398089040a02740448001004201cca9c800504fa1edc3bf88092b5e0b1400d801f061200bc01e83e930410276004872081130084039811f00520284116800500520004a9c943d0ec60ed4044803d00ce010c0bd9571024e44b2044c27d0ef21d54a8c87a480e701cc0108005000202241d483f30e42) (ReplayFast.packedGroup 6 0x12d434f80ff0b1e038403c9869037a07a498382630982177c37297f11b5e024c0dc8dbf105217d46c98f49138e272c4d9891b0afe1ac41214093801a17ec7bc8513013e0fdca7c81f71f6901e6004800d1b3a038424587a100f2344c5868d9280f31e84004800d1b3a038425c832b0916146c0ac80931b5e4e9c2ef85fb1a2601e46d341598f4200240068d9d0dea122c42a81f302b236bc30c93a702ba469a0acc0e10d26078c11d8915138a09ba03cc1b304764fec81f8915122e20740408963136610dc646936e80c7002421c869f001a03fc03c817102b2018c10882671976539c6ce822598ca36bc11086f1001a36fc43c8061109607943098d93044a369a108c43900f205c403180090d3e122c578821105360ade1108241122246fc8b580608537003463242258cf25ac2031c439001a03fc0049869037a0064699829b2a26018c0b98449088a182cad8886d02720bcc26884b308f632f43f386ca82e31e8407f843902e2003415b82b91b5e20d411242b9801a4eb43728dae856f10e415b848b001a3e0463242b780f210e400481710d5660bc13292490f420ad60068daf0cfa184c378800d00c217d46c98da71096077c9d884ec82e31e840048439001a03fc15b82b502e236bc112c69300121b9411242b7801a207441a80a31b5d0ad621c800d01fe05c46d793a72c3a14fc436417180f210e4245817101260846070858e81271c040494171887200340048d9c814745f44e5891b036a00342458ecb0476089c2e78cbd096605c4096407981fe1a4c37a885510e621bc21e84490422036c0f6937f1a6611ac175806731920b1425d80790a92028c38386b714f108463d080ff0872084442a869310de2074c41800d091636bc00682a5acde3192108c0ff0d2610e424587a1310600341088dae81b75bb435b826729ce1a4c37a936b061607b4c4080da80ff0c2c0f682a5089201fa14dd86900320a6c69942a784524852152c85510e621bc3c3881d20790a6e224854910d90a3607384f484b70794b5741e38c4200340da8758814345b4050418f8a1647b209ac55b147900de3439764805f25cc0c740098dce0024b768839006e04d4006802f00121a54a9885e30dce1c1c2ef930722f636f46328aaf1b26369c0f197a91102220c00b89a303321abc3c3916f1b5e104c64c41e3801a36f46328d931b4e2144511403780121b9cb76883904b604d401786e700121a5438385df2a624c1c8bd848b006d01e6185885503da10f423595f90c8500de0068dbd1b8231945568ab11b26369c6b182210a16044c43f94492f520a1c69f8921124624444b989bd031e11d42e093cb07f61fbc350855d0fee08fc120830d006e066c4a188c500f2078c46682a709a60a2e42a81ed08d5096e37380092dda20e400486952a6204d40068da704b6044c09a8221001a00bc00486952a62178c37387070bbe45ec2458dbd1b822abc6c9850b050e280c25d806103ca45ac54994af2f52248c33c87ed11e224444de8daf2796067491486a1097208fc12081af01ae4904239882d0b2a0c6c39f98c7193225d404291bb2e350a1e0e093f13155096e12d8135826a305a12ec679010a3c9a09ac0090dce5bb441c80090d2a54c461781350226097421c802f00121a54a9885e30dce1c1c2ef917b027e296c6118c0910a208a4bd490ad11e2220444194a3033245bc5e4425d8dce0024b76883900121a54a988c2f087204d401786e700121a5438385df22f6044c44284bf027e308c030885103ca42b435893f2826b1b9c0049307176d00be017825d044204d400688610dce002434a87070bbe54c4b76917b0dea122c41c8d931b4e36fc34181130dc6041c03081ed10ba12fcbd490ad096a358c48889c114521b1443b8103299232dc44d80d708d61f2c45f842509d218946fc425d805e096e00680090dce4c1c632413590c203fa083c50b0d061bcc0f28847113e472a017c1a9182d002608392430d2600bc0048b53001a2e22004c02f001200345c3400980122d32060c6ef0a3900be08392430d26538c1328605274e122c01780c11bf204f409a800d1b6259bc633413597da23ac5dc40c1820e538c01784b524861a4c33a865d0cae099430293a70dce45ec37a848b018204d425f888509865fcc23e87ed0d9e4c7c14341359bf2208c09a800d2cde096a09ac6db104604d40ee93ef17e222c45f44135975a22c45de40c1907a074c6fc81271f020302017c10724861a4c09f81072486196c32b94e304ca18149d386e722f6097409a810729c60a2c25b8605274e065c921869304ca1b9c0d48c17005e3192145c25d032e041c92186930cea197432b94e304ca18149d386e722f61bd424584bf110a130cbf9847d0fda1b3c143c5591bf2184c45d82871f024c6c98c812318c231444e086a70a161162143cbab135630445d68bf3181a046428588470d4a170a12ec197020e490c34994e304ca18149d3848b1bf2208c12e966f1176148a12ec8bb04b722b4635413d988600346e14135827a157caf687fb0ffe468cb0d81692e6216a409a897f0ebe005400984b325be08d480641fd986200346d54197832e36fa093cc69001a2eea083c6e7024e1a4c385826904b607f45c384c5091612d493e8107167a2bdc922812c820f131425a84cb22f60a1c0418c171b7e358c03086e303be))) (q (ReplayFast.packedGroup 6 0x61a40de82172b5a14bc67483f71a76544c31e8c9a8143010c00680630142028c090d27d1b5d028e021808f0119028602180a1011e0034031848b01462e1c060d82b2cdd028e0068f8117110286050808f008600346de8c6504ca09ba050c08f008600340318009027e2e1c93e8daf3056028a047c04310c2023c6fc9249274e1b94004863f001a030413393ad031a062405088610f4e2e1c6c98c990f126122060c04310c2023c6fc92490dca1a249d380c1048e00242458269039611cc55585850432076c090822110724d84a918910811f059c0608043001a04840ca8cbb00f24a6c2ef81971046364c6d3828d026a023a0cac1210182010c004848b032e208c0ca8221001a20e42fa936123225c2a0cac0430182122c0c7c221001a20e47bd93611b4e24448c291bf02162b620b3c043018200342458167001a3e045c54167904659bc5c340c190c2010c00680c11bf2319403184cb0dca1314924826502ce010c006848b0242063c41c8b871ac607dc07096df29924b2c0ca41f780c613149248265274e177c021800d091620e46b18da701c24feca648449122e11cc4d99654831f1b940068d6717162cc469e822726c2245448b92e313665384c3f8d97035e5b7c239965503f904860048af100850306021800d031e3194090982f00c6132c3558043001a36fc5c380611b4e364c41181b5108e077c060418f80860034632804300c600240c78019099a61a40de84cb15e207dc070883883ef544c1318695001a2acc55782172b720fdc0308a03193207dc31e418f8086003415b8cbd09660ad403184cb00862184006818f170d0ade031832b098a12da15ac043001a00245bf80a310463682153d27f15b1090e03184c5096907ce08a8cea838b00340fe8a2f1b2d063e3108043001a0024051869d1046089c69e818f1661024e639800d0125063e0ef890882bb211c0f294128087063c0218063002e002425c84b502ba1c14349943d225a11f423d819717d61fb43498c29038a5bb465d80790dca30cc6178c231052511cb668f48838b275c0dfc6f50c324e9c92486e50c0e17fc0c687bf03ea3a5c9de418f9072018c02184b5098a122c0ae8bb70986285c60b84dd130e46fca2b8be082bb018c02191db09690216492945680ff13ac36c818e8087057403f92490086539c031870503321e1c9db85ff187e177c0e28085096630cc6118c2f25322a34121408580fe018c38280090d2644b435190708087305c021807f038a091c0ae8063001206fc3498851234a06649db86bb287a02140f993570c16112440185f2810b4edc3499249010a1f24b16881d056d02167a9879f054e302c61a8aff16aa45e45e54043801212cc35187e700c601fc2618a17008501fe0e2824702ba018c03f82670e0a49f404282b5099e30fc5a4824396a230246198243185d0ad6031927d038a0574b16882f187e58b440e82b5056f2d446048c33184602dc9498f48856b286c26493ad0d7650f46048a5b14ba30cc501887b045251ec90c8c2e810b018c382819900121a4c896927d10a201fc0ae84bf0966130c3518693010a13fc6198c2309d644f2042c6f5275a1e643cf86b7009e0fcc501806112a62f2415490cc80ff0ad40e2824702ba018c13486950e0a21440cc927d26ae286c40e882f087a112415b807f010a50f490282b9099e6224203937e8573200c153408591061e1c52d8a5d1866308c57e916f207a02145e4407f95fe30946058c3500fe3d24114862b17fd0ade0e2824704d2018c382885126ae111c0048695225a0ada15ac691038a091c0ae806300121bd4134870510a2066493e9867225a1e4c3cc9357088e112473682b505720af450b83f7057e5b7c8c2850f0bf61adcb2d820b2c750afe12381410f6a3fa215eca85054d0ae60318009056f12cc261810507ea151c47c42b580c621449ab843d033207141238a5f14c24aec5b387fb0ffa0ad4ad484cf311211aa15ac1c5048e018c00484b309861a8c1fa8141142e1ed47f742a7981230bcb718afc848702dc43d82a6838b090c38281c5176e09be9db85ff29ce00243498063033221448d286bb115644b494686b7098a132c26684b709b2467440487250f4a0fc41478d74838b1c141218bb700c6122c26584cd142e09bcc358c1716a22bf40e2806084df018c0cc8851234a1aec26686b7251a1a4c26584c509b21e7c1fb8a1700c2280c9b38bc88487090c1328bb6838b07146114243982e1c145db806324fa066424582431072098c2668a1700c22d4461981c50cfa1374611898b0f3e4b8c82d8bc88487132c0314073822a179430b8905121625a44db88f700e64be41c88162844b22ec09f421184421b84378855b0d6a249ca7241f395221124436886f0a9250c20bcc87b044e26820b8cc3f16a23cd45f5415d801230a20accf4923224d8203cc6072535018e21c800d1b82002421c869f001a03fc2458063096a01e46ce8d1302b2057406d96ed253632ec37286070449057600687a118aa09120acc00d1b3a1a7c2c780e118ca088415b93610976244467391bf2cbd024e3178b3c80f310e403184b5001a03fc0048d9d1a2601e4355982f04ca12f4260809f10164edc9248daf056a1e846df81bd15ae06ac414817902e632642fa8d931b4e4a6488e82df1ec501e621c800d00c6122c68980091b3a) (q (ReplayFast.packedGroup 6 0xdee42986972f7d092e0ee95c922ee092a1b8d37914de4d3a083c113020d0db633e862886cb5c945e640c5818a12421b0d183230d091612284c505d509161228337801a358a122c6fd08da0cdc37e801b00021274122435b8bd6369a1acc28104f60b021a8c8530a210d0e30c8c7e867306242a64337801a0ae40008d0d095212546b3432d801a344ca63806081cb17f407242ff801a0bfa191c00d1b6612746af431b801a323a186c00d1ab212746cb4309801a368424e8d5a860b12746df4303801a34c424e8d3c85ff2ddc24e8b8a85ef006cba542eb801a5ed2173c00d095612646b341798dc605e2038c2e500e10b7e1de846085bb1e5448341a78d82069a0e2c66303890b6e00d963280ff178403f42d9877e0e6a168c16d06a10936021824c81fb006c07e42cf85c61daa166c84f13910b1e00d8450858b006c22a42c18036113a15fc01b08990af600d84b88573006c25a42b78036119215ac01b1b450a6600d985e851f006c901428d8bca40ca142c043094509bec098e96848747240e7422b8cc62592107c49d0509082e00d91ae8257006c9a24009801204aa0fbc61f1375072e022820e834f187c0d341c58cae21ca0dfc6691aa906564299354831f0cfc9b14167998250d20aec57b0b4505663728b5c82ab631ca3041318272178c098413d8f3e194a09ac4ab000104860f696408037006c0604117801a2eda07ac501170d0306021811e816b20cca4e401b80360286006806980861f4a00dc0431b6e628400d806903da217405080c1016a13249ab8449087a54d492a40c190ba010c090869b09ad01a602180691b6d02c6812911b0c464482034c0b1096632f400d98a100d212cc428869b00861d8c22d935709865fcc5478a0313a6111c1f9847b2ffa0f3484390c08163010c5648ab33142214400d845b0142133c058877331422144115801a81636284428801b0d36028437c804326ae0674a1e8d9b10661b249c792df26aa076c3e989e7208a089c6c9894d2982177c16b977480d3010c6db808d10a2006c05884b7098632f40508043018209b41fa8069022e606492c80f4822f006c428806909860fd465e80a10df2010c3cf979b022e11ec82889b519e65ff409a40698d3611140348212826b16943308590822f183c3dd81411fb5030600d808d10a2116c00d808d10a2030422393568183023405884b708f6006c0528851098632f4be997fd26ae1124a2994bb287e06043fc40b18162010c25989e68163628405880b5a12a006a058c01b3142214434d851f014211b42678aaf01621e545598b66816321441ac895a8143028402184c513cd02860218db7003604f45448851099a1be408b8dbf03d22734050804308b604d43e983f70cee11b425b81e9091602c40ac81210bbe0fdc22d846d096e273402192552566555c29e820b0d6e1b0c0aa8d0b018219141ea8ebc8163089c245845b10f61b4c0f480432f363274a1489e313ca035c4b88913145611dc9c180b5060206bc3e5837f24aa4acc14c8b1704b20f9c058800716563b1a0acc22708b61b4c3768613139a3274a1489e313ca035c0bc891314564e0c05a81af0f9615cc92a85492aae2b7209ad3172c2e1cac39987a4822f006c09e81e910a227340508ad71b7e11b425b828f0da6214400d848b08b61e7cbcd8c9d13ca28ac05a811705e64954090c44926ad045e3e5887b08da12dc021848b0fa632744f18971044e045ca1440b590f6423c44d40a1808602768228dac8037010c05a801b014236e45c2809d18c63054021848b1f02620c6d640b5826a006a04ec4cb0037010c00d8db68127549c568401b970e04f4245809d1a7a306c0ef927d1b6602d404984c50035027609e804309161f4c04e894d1f02048204ecd3903be04f42628d63013a048209ec0a100862a5209ac4bf00866284c4189e7208a132c5c3804309161f4c09a8911237e02dc6324135844e6262060ccdf266a04da050c8610119024e97d92cb3131018e0319382811f077c42388d4811b010c1164089a936110a031d2cb30fd010e02180630112005c0068009091612e425a84bf01421314046943d098611f423d87ed011e5bb465d807925361b942ef8c650442024c6d7800d1a26364c5918da68147003468b8db303720712049cd351b32363489d8cde811f005ca1e8693225a1a7c0df80a3011e024c0068b83208e343a049c221001a078c060823f01262dc2047c00d1a2e2e2cb628db2811b131425f800d011a5bb465d80790dca36c46fc8c651b7a36746c9806102ba369a046c4bf001a023c6fc93a70c0e023411081351a2a04f469d8b89214e365209ac00d1b7e344c7958b8681bf343c8238db2814700345ab812718a23134a5e8c728143010c04484b500c60024245824315e20a6c11084bf107239240304093a9222442047c00d0c42078c06f408d801a13146324089811e010c03180a10112099cb7680790d7602340cc943d2c5a286c9028449287d02260508695011e010c006806300121bd42458089048e0884046885124fa58b450d882f15e2063c0518b3d01262a9c552936128f624446cd943d16ce46fc364966d26a9028eb16881d0442003441c81591b2502260508043001a018c044962d089234cc63240898d2a07e40478043001a018c0048d9f156a2cbc6338ab70112038413184cd0996) (ReplayFast.packedGroup 6 0x305c24e84a91ac604a431c8835018a34dc26080b507ed027e0a380e311f1014e22793a70bf6369c28d8c171b3a03840cb86e30dca4c1c07a832b00a6207441a8129095206cc11d8915122e258c97189b303b2088cb7d4053a74e58749208053197100a659b8029107203ac0a1809f18ca2584227409f8286319407f982f1b2619e43558da70a160994a718d9d0ab6305c36e86f10c261a4c38581970d7a21e411b88a1013e130426382611ac6018407a822703be5aba0a1c8b1032d00a607586f31072050c22780ff0d26490c0cb8879116200a460b8d9d0442084407a825b876a247ca7242118d26490c6ce86130de632ec03c80db1b4e364c030855b0a1619e4425825a828703fc37296ed01ea07749d385ff249206340c1824713f6186402186f50d26490c0cb88791162305c6ce8d931b4e1a7c10886850c96050c67384510b8e18e48f386412a1a04a4b078293141e5fd48fb8fed1ac511462de8bcd11f1113e619800d1b5d03ee07d88f881c712ac071434b8a1a290c7bd811311e20d2499942fb82fa4a92058c2fb01620d1c1a48fcb1f9a188c7bb40b181620d4c7b842fbac7e0bec1a590352292188c8ae43d98f860de21dfc3d9077d11361ec983c80930f6402442d787b20b5a224c3d90c6d0a261ec8288888f0f645b3444587b23112115c3d9045510f61ec8976807b0f6401e443987b2415a21bc3d91a9906fe1ec81be84870f64121443387b24e3a10bc3d9042d10a61ec98cc884f0f6422f442587b26182210c3d92a31105e1ec964888270f648f7441187b245ba205c3d92439101e1ec879687ff0f64a3d43f987b24aea1fac3d923b90fce1ec930287e30f6496f43ed87b2155a1f4c3d923350de61ec873e80570f6401543758cae199410d436f8d3650c4109821b26ae079c90f43638cde197c9cc4343869e0d4c7c641efaf6236da09dc1ef011a1a341ec813b0eba07bc00d8015105a0d0c3db882b0e7d0d0e021811f2fa60ae209dc13b057a0dd450f82b883df0ae406084c5057211e402182bd06de0dd409d80c103de0d8c80a82b70eba006cbde872f107a213cb41839104da005c15c847d097e130c1a18ac704325fcc0f5837886c704ec15e837500860d8c135838d0723402cc629040871b11e415c436381820b0e26282b883df030409d82bd06ea0dbc15c801b008612fc2618a1f2f7a20f4397886930320b0c1c887628277006c02181ef03a61594021813b023e010c428822c827704ec1a1c04310e608b20f7c08d0d1a04ec037c04300de21ca09dc0c107b204ec3b9801b002a1d543db873f0572155caac81ef098629cc23e8479068620f496e41ef87b204ec3b9801b002a1d543db873f10ae0d8c0f74379ab0e16343b9875514e652ec98f87a50b32489a1b1c3d902761dcc00d80150eaa1edc39f88570572155cac395591eaa0af41ba836f06f2010c4168869098a12fc26181d31d6229cc23e931f0b1a16641b1956f158e0834a8796b720da0e3450b800d2c450e367bf8fd5029a19121b1c92b244e1e9209dc2b9003604ec40997f3018104ee09d82b90086047c23c92dc82770f6415e82b900360054021813b188a1dd4bf9811e82771d543f0801b07ae458c15c82bd06ea0d8c1b7847d01821be426183e91ae2010c09d9091071a42c209dcd7100860fb4214813b071a44a21f6cd71008643cc8a1838d871a1c821f4c01b056e191cbde43d78572010c1e0c4bf023d08fe34d887084533b149c48e5c83df49e49ab81d2827710a4876412f86d2473a090c36905c2578a065c47903dd00e61ec92590fc61ce43db8b66804f18cc3754023808a5df200ac0150dfa2b2200ac0cb002a009c01181cf008609ec14090270781008e011800d07da0f041f98a3b002e010c1f4826314960484528803914be1284950984514a6130c1eb8a4c807309fc140821f04521224529402387da09ec1408aa91506010c09783f10072159c52a8a65044228fc541873d04f6008c3958281003a2ae441d84a90dc65f8c8b392a1123e2a6448984c3047e29f409d81af022220821f8c043150609ec01380150502073c800803904d104be554812f15522a0c1f883f384ce0fa2097ca6500732a0c013801507d2098c0e78a55008609ec00a8281003a09941318a3f148a06cc097917b154202bc04180391e421084791412f84f600540118281025e04040708f6f1ee610847ba43ed87da2aba1f8ca55150629148238ab887db0fc400683ec87d34924021827b004e005414081d707d210ca1f8cabb001a298a1f6c8b114bd0fa639e872b10810f9e391950a87c30f64b1c41299a2600345f541058a2e04a4b2140e38ada038c3e887e7020a3f121dbc3b70d1d0f66559800d14b90f562ce92b8879b357c6ac84eb1ab5037606e8b3c8243217409043c5955e003452d43c19506003452743bf84fe4da21dccc85001a2efa1dbd8c3065e3b3202fc05f18790ce619c8552876b1e4448989ef0ae213b21d8c22128365392077c0ef0ee204545d943a98e9a276a1c2d50d29f60e121b2d8c905850096bca8025132108060ef8200818b1b943448043018a00441b2439f8f2a5f021cdd0eb10e5031637280430dea0f640628bcc812f025c8b440b3816627021ccc6e3037220a49a541a5858a0694160439190da3cf408e908886ff383c896437d906a49ec43688532cb9))))) (q (q (q (ReplayFast.packedGroup 6 0x3e021800f07820ae2007c043023e04e400d804304d60b7415c826d02ca10e400780a50d3604ec00a86f9002e2144a1e847d10e6619c4048411080a20b4495944b02de12642fc8478893313542d5920c8273006c021826b05ba0ae4236826d02ca10e400780a50d3604ec00a84550e4a1cd43d5888902725f2c42080c10df2111c428847d0ff621ccc33892b07ea10f423281f700e205bc31986310c12514c01580b90e42252c24d830f0932478488f90232232471c7d7449ba2023e942bd90fe893304ec22a830f07124784871901d1f3a471c87044398572130c060415b841a09c20a9cb3d164e13ac594414d82a6053478b415182a210e200fcf6b02b6007a24ac455008609b41c8449180860284b11448f80da53f223cc8510df2006c02182b90dd6005c23e93c12fe503b601d92110c46267c47480ed001a027223ac6f72e3907262cc92c880af072402b4471966e17c4596435b86b62cb2233cb372ce23672232c043014207ba09dc13b08a9118e2328283033e0c1c23144658506006c1f7819f12de1c9415e8463850611540cf83910902496a230c043166d117e261872080ff511c03f89b91126209a22cc4bf0571115600d8128889b0bfc5a6444597ce0034683443b8962003425744399d323dac0a48fae885b10c4686417182e230ca20bc02f00010cae00082e7865630ec60a8493180d00be173802e81e31f0c078432b801a358424e8dba85d71d34918402f805e300424d8c1a81d709ec015843900aa16a2017c4a5091e302a014c029182e0bac029402981d600bc45b8028805f03ac45b802f166d0bee19582fa80730cac01c4409865654b21f5c88b11f10e161c288f8801f003c47c43bf877e23e21dac44d11f10e76195940c85ef0bdc47c40938656024a1bbc32b24b10dce19592a483eb07d447c4009801223e21b5c44511f10da64df88f886cf206c47c403d807a23e207ec0fd11f10d7e1958e9c86af0cacb13420b841623e214ec32b05390d5619592a886a30cac92e43258656507a18cc32b1e610c5619593a282570cac0954311865661d214fc32b053d0af6195948c856340dc47c42a1a87623e2149c32b28890a4619596a6850f105c47c4261abf623e212ac32b2ba9090619595e484770cac7d84237865654a2117c32b28b908ae19592ac84470caca8d4211865648da100c32b239d07ee1958a0c83e31f7447c41e186ee23e20ecc36b11f1070614888f8833b0d9c47c416f86e623e20afc35f11f105561b488f882870d5447c4139863223e207fc35711f103de19582a081e30cac19240e38fbe23e2062c32b057902d607888f8813f03dc47c4053966e00a4017c0eb028e010c02982470286305c0cb80ff0d2600bc6ce809f016a03142278409264a369c070887914f628e444a88970fda582c6a08d92818b4e9c924961d248209a40e48cb8816b050c60b8d9d264a369c1108247078a1bd440e80b5018a1b949d3819d106220b4b6f8129095229ec9b08061122207b442a91bf10be29fcb2f8b7506f217242e58ce707d60ac418a40c5848e050c60b82211b3a207405a93251b4e1a4c1e2844f018a244448a91bf138a45ac7a480611b2607b442a8abf2dbd031640e8d9d264a369c07086930442091c0a386f526424d840dc88970252031441987070d6e582c6c994a71a824614287837b10ce19cc1fc81ed1e7100be07f8693032e014c0758143182e0884123814700861b9c8bd953125721c2c6c98da70bbe09a428581132f520a1c4d18911138228a4673844311f2038c40e802f089e184c33c957d1a3a06bc03093eb26fd00be40e86e310f208840ce81f1025212a4120889b01ae1f2c09c83010622358c0178d3e82730e041c183eb2cf9038e0a382470d261c2c13486e304420c2c0308a930cf2113c31d9241025206bc97740c581c2177c52193c32e1a369a05ac14701ea09a46699249089d014e075814318ca03fc60b80530dba010c05a8b87260e61a40de82630dce177c08581971b3a038400c80772a26057c7c188f3112e244c4d785831a661ac40f040b58d26305c02986dd0c42184c07586f1028e19f40da80b51b2645ec6ce80c51b4e17942ad80e30f3e3414030884b03be04e497189c511a605bc9fe84ec8273038409c40e38ab6179460b80e1036a1b7459d80e3027324544d8823b1282160a071c67d25c62714100839d0c5103168bd869300861bd42fd96df0f9235048c2850f0d6e04e412a983108c610b41a895590f3e49bc1fb8380816b06d434986dd0a3602d46d395311b3a17d40708ca70bde10ec35889b10afd02d604181b50cfa184c2f4850b016a018442a886f103a45f44e389a925824d6a05ac6f11096077c95892ec80a7305c07583c50dea113c37280ff032e014c05a9229093a12a46b18129045e08ac93d40b58dca4c1c07a93a70c02364c60b83c5032e1b8c2ef86890dea02d4b0e92d909d206bc21d886f122a213c429938312be10f46b140b58dca4c1c07a93a70c02364c04185f71b4e0f140cb9249182e010c37a8835105a04a40d980b5270628846b1821f087a05549cd8f4e816b305c3428911122a26dc97181c1065a131c6734053889e065c372930701ea4e9c2ef8c17028e010c6ce80e1013e014c6c98083016a031441a85690afa3c62062d61d248213a40d7843b03f502d60cb86e50d12) (q (ReplayFast.packedGroup 6 0x42678881091ca9056e76784311a4104263d786c70d6e434c4a488cf0faa053401082d50b7d000e3308657045e180c30080030212056c20482bd0eb6154c05582710081056e0848003045e180436186610d6e195c2d782930446011c53385528213000c11786030d86198435b8657003604242d7819f0aa622340ad419f8036067c0adc0fd0625042600d8003045e180c2ce810904820bbc0ad4109845e167400d80030c06198432b85530212056e18382dc82130bb43e740fd81fa38d41978e2e81fb0cec1988ec0806321c4116400381fa505c36186b7000616bc30c861d01fa5ef401889351d7208bc300856d01db18647168e7f1d16395c05e80ec81fb00c436186b7000616bc0ec827b0c3a0dac49a822f0c02180c28d86610cca195c07e815b045a4acc3c981090aa5056e30c861f0cc6199432b81d10896086c1788035847e08b2018c6c30d6e000c2d7827b0c3a0dac11786010c06198432b803102b6154c3c9822c806308bc301860104e207e413686c30d6e000c2d781d90c3a24d409d856d0c32187c01897bd006a096450b8beb0982106c187847f1836125c600430f9cc63bf42158ed284b300341228dbb1a2251ac6d640359cba3b147678ec11c5e10c411c899a806309b4138827b0d8e1b0c30f80fd1cda00ac12c80d4800715b428d827b0c3e19941da80310132465c0af8eb902de078430c861f132610fc7748ee30e9a1ebc19a8a05141247848ea84ef000600d41878e1d08de385a19ac7af0fad00c60af8eb902de078411786010c0615b428d86190c3e09c4ba981091d0e39fc73e8e571c261d3401884ef133a282c44b82ea821309c473f856d04f6186430f804705e207447428e570e8e00fc277899523c2042419a81e1060e05546a98e871d7239d48698e3e866b39fc2b686c30d6e16bc716813b126a39f475c8239110d042636186b7008216bc084801b052508be36186610d6e195c2d385a90a9e153412a81e0840b0bbc43941098c32198432b8e2d1cfa0d4c19d83471d0e3ae473a876102ce5cd4ab28e131c7e0524084819f85de1f3a084ce131cfe198432b8e850aa6149c08440418c3244942b68041009a0c1c0cf822f1d72141c3b094d11c7e39fc00d8e7d065e39d4b09888d02423a1470984e51ce501060628e71040a0cd473e8eb90682010473a4335866a39f2102c34f033f0c1c0cf8e86808344942ce86190a0e15b436386c50d861adc10280c7074e0e1c1d083731c263a0473f8e711d120104739440b9d720cec716434f9d0e39c41a78e7c8803149ca2c80351f0d0f6673f8e570c463a2a0e0c6650cc2187c0e04335866a39c21a6c76100a203da1a1c67b06863ef41a690ae84b7088412d438d801a0f641c641518e7a0542032c6e500c909fe441843881df051c07741078bd2041a13ed5510fd506ce053974480db09f4036410584fe06ca048c09102090b4602682d085030a0440a837887db0b543c64243802a090a068c3bd01a10bc617884e2841f1b8c10743598ef624ea095c359025507360068c2b16aa30c41508be5023207321ecc4eb185907360e697a6877f1aec7d4439b8dca010c23996eb2d3e479c8958384872b363c0418b80872333740418b64871b363c0068c1e83e700341c6849d03e607f21c6ccd7022a3572199ca3503f90ba63e68bd685bb3ae4157c2af065e0cf476442af9d820ccc77a42a5889a020c1868c0c82af3ee489981571e9d0a86612800d1b2d07d69f885c2838301d4015414d9d6a3adc44c8eaa80431b1436181c111963bca00fc01f1ea200840a6415187f2103a0a6c14d1e39007e0a8801e801747844aa84010806002c38d830e80db030c036802a8397102c244402180423a647a841c19e1a3c2c36741bf9c663a8c7744145898a130c0a240219d3200820d9c77307b104e62e2856a81ff21440144097830e05ec6da406f8276006c00a8287005636d40ba80d4801f006c00780ff012e01bc9b580a5883255ecc5c4097814211540218c17012e31d45c290471b75025e5c38c1708aa06cc36b848b23263192037c0ff001e006c03787650382029434d8097055e04e4841802882730ae434d801b002a102c22d839b0c6606fa052c81d018221449d980a480d3115407a81b300d1029624580a101ea113c1528c1680df03fc0078139014a1a3403741398d3601bc07fc00f0276006c021879f0272179c0b2828301fe0ba4179849103960dbc824906d0c22047c39088bf287a414c25383951fad072e3cf813902ca124402187951872003c141813b08aa0e34052839120da18cc31a92f682730e34007801b03ea04e4109943f302e125209cc00f10d207d404b81390f2a1e6c00d80150086072c0e082dd105a18cc15c811f08220fb420584388397003c43481f5012e04e43cf879510ce1e6c00d801500860ae408f83ed0df2130c25f943d12560a840e58491153e172483642dd8382605c0eb81a122e507d609c879510d21e6c09d801b002a010c16e81d3105a18cc15c841107da0efc0fa97f5023e10e637c87bf28790b7602181390f3e1e543cd800f0276006c00a845507221c740b782e505ba20b415c83ed023e1be4261943d07fe11f423293af087a18c44a5860916f50f0622f811e85bb11548f280a114ee40448038f6d201e400c298900482731e6c00d97ca814b115400d81d30721) (ReplayFast.packedGroup 6 0xabcaaa8095008e152405c8e631dde393c77a8ef1007e1d34869857528fe250a05cc0211d72110405c846f1da102e6010801b07961b1436384410912000c7718ee52e123ba42ba8b20808f0f2c05f82af1dc2398413d8d53008e02e476a8ed71db23a9c3a387af07d902e633086630cca195c725846f2996250c4638ee711823aa2023c27b1aa6011c30f8067059e00ac0fc8ee70172043476a8ed91c8e1d1c1c59232821b198433186650cae11bc0968ee31c96137c01f819b017209dca65894312ae23fc4628959037604340878457001a315c6ae95cd026502fe13d8d5304ee0784a9c832f04aa0b8c7318eef1de63b4c7278eab007e137c0cd80bf095a23020a3c2510041001e0108007028d0526192878480b70084003805b028f06fc719405b8042016c036c01b1dc1016e01080071c66008475c832f1ada555436286c70152110400d84890c3e016c0368e191d523b44169846f1925016e01080a90cae19842a78665232e110400d8eb9065e07840a38d6d00060524080823f0172091c7748e190cc2198c33286571c960e2c869814f00b61afc4a341499d721b1436384891c7e384c73b814f08de04b20a3c1831cf502a60a380a91dd9051e0a480030cc2195cb0981550aa605f489240a9829206fc75c80210036000c28d815d1cba3b14916803f133e237c0b982dd224a54e40a38223059602a40b68e152b4a39120b9ce5d245a2674505875100363b040f08ec9113245c20aec149037e3ae40268021003609ec0ae8eef065e0784aaa8f030e9622648b88a0523c2434c728861f1aa601b471082291d5d05760a480210036146c0b98e6304e648b401f899f11be057411181831cf9088e13d861f0cc2195c2a7854d04aa02520aec619167a06fc02680210036000c28d866502ba0b741ce83dd07a20f6c3b09539064a393c6718dc528660f241678e1c82bb008430c955502b905ce3a88149037e3ae4026802104f60cbc0f0955502e60d7431188990f5e088c1438d531c7a434c4a488cf0fa90a1e30f8e111686053c71e806d1cb608a61698cb08447187c3308657012a153c0c183d8837f000c79941738292008413d86190c3e0784aaa8173012a057459e418b8f0a57ca04ac095050d05ce30c86610cae153c0ae8b3d030630cc0068e87113236ca0aecca907be36ba0a4c14902b7186422741498cae19840c585530eb60084001851b037e05cc28d80030042195c330818b0aa61d6c2a78223045206fc00d8273062603b41ae814305e23ae40ad87af031a05747328e2104722bfc0a480cf1ca106fe1118229003609cc71d831301da06fc1ae43138fca076419d8eb884470f2c111418b80420c4c0c542238446001c71d4313911a0c3e75e8251800e38ca111c229000e05ca0c5c0210036000c30c8223001a02c415e82f11b6636840b98619001a36cc003822901c209440c58b3085e31864151889904e6376a15ece391dea08e473542238042000c00d86190446376c61a82a31dea225478842a3852615ec78288991ddd0a4e71a88991c75088e010801b000609cc1ae851b01da06fc44c8c3e837f006c1398f051c7600ec281874d0af6001c0c7822902863ae2076c0ed044609cc1ae81bf06a638ea111c6191bb630d460987d1094a3bd2076c619016206fc0768dda837f09cc1ae835302e738ac3118e3681db186400680e71b6612ac71a405f8d8e1b0c30f809502e6035401540218042605c30e86190cc6195cb22805e816339bc71d82391df9017e32b8021302e198c43586192cc63bb2010c05f0cae19842a980ed004206fc058405fa82e088c0108293008604ec38e8eb900be195c33085530eb65f2a149c6570cc2154c3ad97cb282e0966770822f84b204a2058c6570cc2154c3ad941701da0084001861d0c320d5407e879f1d7220fc79d80b11bf1088e32b86610aa61d6cbe5941704463b841178beb04b33bb42188e60845f505c3329197045d08fe135860704d108be094800d0c3229dc7304223a82e03b4010813b08aa010c28d8665232e09c40a386191cc238cc7748ebd1dc629dc006887c837f0d543cf81bf008609ec36286631eaa332a0cfce2b1c7610ac71840ed8c32187cbb780210cc2195c07685530a9e1d6c18882ef033a050c0ec8eb902b6610c0c683f70c3a186413484c110823984770842d1dd9056e28d81099c5a3a1c73f8e7d1cae02f411c83a881db008428d86610cae011cc0b888d04560bb414c854d02860a8c0c58eb90e8203b40848e2d1d0e39fc73e8e57017a08e44ed410984e209a437e83f7099a014a076c04700421b1c115814304f61b0c30f80990056500406a405f9c5a3a1c73f857b01d9008633086571b460084b0981550456154a010c04d0cc2195c0108553303a1d6c3cf82bd02de186430e883f3086017c0cb812928d6113a010d4d10006146c13d86610cae605c6a9854d02fe5e8c75c912502de067c165831705c65f2c33086630cca195c010815b02121d1472585bf1d5104267828f110e9a04220cfc6610cae605c2a6817f0006013408080b9224a05bcbd18eb904f6354ca68851b2d8e0a8c391874102b6088cad78387033e3c449198efc844753440b796c7009a0a8c3a08109033f1864331865710e6598a0adc6191cba3b0476485d90452056a010c6b70d8e18647798e691e1e3c04010843128c5))) (q (ReplayFast.packedGroup 6 0xc8f286c50d8616bc07681431d721224003800b05460bc477e80b11dba00662378c028017186477a82bd1db20d742378c04800f186400191e5001600346d08db31ace1744003400b8c32000c8f28c352e7e302c003c27308de3b52002c0dd1b5d000e00180550c3250d43318657000e00642ca80050a8a002cb5688710c32187c0e886b7041a0162005c003000e24e400586190032141c1874005800e000c00c80051d721864a1a827b040218741b585950a0e002c33086570aaa3d543bc80a88033001c00182010c3250d400c80fb006201ec01880030c320084aab8007040200640af8eb9286a09ec30f83b501f6002c49c801b032e01543b386c70d8a199432b984304365ab421f826d09123ba42ec805f006a1de4af983c31332091419540358c3e19843328075029a04c41c482d3077100c6001861922f650d2010c003000e080400c8619286a09ec30f83b501f6521c04c8e7b22f609c200cc003000e1864a1a86c30cc61adc32b933d0ed216b42a0860100325ab401840198cca465c03d400b8006080402a8619286a1d9c13d86c70d86187c33086b70cae059c097805b02864cf43b4854107ee002c1d683ab2be6158cadb400b8d8e002c1d985630381002e33086630315001e00180550c3250d43b3827b0c3a19843318657006a00640b382ef05da002ca4385550c02008404d9555000d026e30e86610cc620640458eb9074a0e9c0e08785063a0de2045c0b91dea0cfc71a402180360c540ce4019806a1864001943504f6006400d831502de04ec074876905f9006601a800300aa1864a1a827b0d86187c35b808b017e006401082fd0a82026c2d680c7005500860018619286a1e7c01040bf8116000c02a8619286a1d9c13d861d0c3e555442080e9294a02fa074c6c30c3e1adc2a0809b076a16b2045c0350006015430c94350ece09ec30e861f011655540f88841080e0bf405580bf83aa0962045c003242e006201ac619000650d4330865705ca0b8c2aa860100aa198c04598433026112c01a408b8c32000ca1a86610cae0b9417185550c02002c03dc2711cf5001e420800680cf5cf46df405b8c3250d436186610d6e195c0b381550b590166384822c804345ec11640198c323ae416e850701f9002e33086570c065b3a003d23f0459000e28d80030042107c00d8007089610fc00c955500b60164005405f80f638a202ccee11d7a3b8c7768ed11132016475c815f1c6615ec6d08ca5001a0f7c43e40598d8e1b14180846f0912359c64b843b07a624fc4bd400b8032002c0338eb88017198c3328021000e10fc02c846b08ae016c00c95550896014400d841f04f60c040058ee11dda3ba4768881103c211bc02f84031eaa23247758945313d002e7678ec11d7611bc005897b112a10ea02cc01901163ae402c81e11dd1022e00c8067926a3ba202cc05b00420064aaa8007087e112c028801b0006146c13d86610cc6199432b8301148e02fc7708e331d7a3b8c7768e0d1da202f401d875100be3d547c595dd2b8e57047758e4b070e016470c8ea53046052c4a1894710c2475446d88e711da478c27884ef011603a408d889104b5017e33086570aa6153402f8067292a39ea05fc01b017e198c32b88710d8a1b1c18084890c323b8475e8eed1dce3b44754846f05aa324464b8823192902fe1808a471eaa38cc75e8ee31dda3b447548eeb017a137c3a888110f6609d44a48ea4815338cc75e8ea91c323bac05e82d322fd016e010801b003207640a18eb902aa146c7748ee1007f3b8c0238e3280330084003843f0896198432b801900b6154c4468021003600fc774806d86a63b8202dc75b025500fe01f8e32803300fc0038021003600641a6805b1c6a38e41a48e2e8033198c32b8021003219842a9801b007e03f475c8003052e0b8c719805b02921c5202dc05b12063b0202dc34706a63b2200cc021003600fc07e8eb9000e112c028827b0c3a186430f86610cc6199432b82550eb604142a780f7247e0b94203805b03a2629c07e8eb90d8a08b42fd801900da070418f831d2c9d01b607e8cc71d71016e303822c807f001c02880210036000c13d86610cae00fc02d82dd2f46031c111816d02fe07042a982e50481016e00186610cae584c2a9854d02fe449201fc0070cc2195c1a6803f05de22342a9403f800e0d34010843f0896006c13d861d007e3bbc77e8ec11da6137c3a8881100b609547aa840705ca387477c87ab1d5604948d0405b8cc2195caef403f80063cec75c832f1d79001e3308657000e00fc2a9805b2c263af202dc06d00b6001c010801b000602a471780fd06a63ae479d8ec8815301b402d80a9007e195c330854f0aa61d9400182ef0f9e0634716835306263a1a05cc33d067638e2036c06d0041016e010801b00b63b8204ac57b1725016e01095550152001c05c8007012a001c28d8eb91d7a076402d403f800e00fc4468ebc807f001c05487650042006c01f83191d823b2416e8353037e38ba01fc007007e3ae404ac1431d7900fe28d8021003602a43b280072aaa00fc04a80b9ad163af204ac51b00b738cc7718ee9008f00ec3a6857b031e140a01fceef1d823bd40aa97351c6a3ae428180bd132a47840849373030e4c22003c0210152110400d841f0a3609ec36386c50c3e0f2c02d80071d7212240a38d53017e) (q (ReplayFast.packedGroup 6 0x13cb16881d008600d49db87070d761b44a1e8c170fda00ec5db83e714e61fb489681dd089e280c617807b0cfa5edc284891f0f2218942748bd1067205ec0828380807730bc611850b00f500d602786932486214402185df0c0e13fc01d91a50d76305c5db81dd010e00d461496810719021e82f84db20ed00ee3038693248644b4027962d103a21440218703030653dc1c0876501a6021c41788730f0e0414bf9803b176631bc5d7929918e500ee5fd82f7182e073460489530075021eb1697c5002e0e3ca1e407f824630844e18b4e809f1a4c921912d2c5a0f14428869300861be403f93a7276e1c1c0c381750302099435b86b90d761af4a1e8a8b010e4f3c53983e7108221cc09e804f020a06c406a83832eba35b41448b34810f214403f86930e0e1aeca1e93b70302010c50d88731056481461c834302c901fe4288693008606140c686070bfe469435d943d151629cc1f388731056041461c838280f700345db8be1185230bc0ee97b70232156c0fa406d801a308a02fc7c30f6e1faa02ec4db0725016e021943d240a4b1458b87250fd60ef413e405984ae09a202ac6f9099a095c13e94d50eb6111a028cb31026e2bdc24e83e4808f2cb460b8d631b7e12740b5404195160fda01fc3d5225900ee24992848017002c60d4035801a20dc39b8bd902320e32018c12d093a2cc2010c4970952300200cc309181d002e6088c0f182601fc606400782b6002c003801b03b2198c32b8311056e21c4046400b800e006400581d90ec2000c36186610b3a061416883252031002e01d8019000e1d84090953903b21b1c3318665006207ec235917500160104c3d83ef099d002e003888d00160082018c0070032534401d800b0c32000c8f2861d0c3e0b1c20e83d9000e2234005984303b2060440c84c704d1006601d800703b2006435b86570e0e105a00cc03f001600ec003888d308607643b086190006479413d861d0c3e198c32b818d04d220643e782ef05c200644398eb9006220fc14a8131006900fe35b803b000e076432b870b0002281c205403b9cf6001c0ec87610c3a09ec01d87b706ee0de201dc0070076013490b800b000e07643b086190006479436386c50c3a198c32b8eb9091200c4220883f062221ca018c273067638dc0188e2a8077001c446800b308607643b0827b0cc2198c32b80f705de0b843c28715019e00d40c0827107aa4492005c007111a186430f8051001600ec0ec8291087e0d3417082ef0596167c028888d0c32000c8f286c70d8a34a40c0912503f2467c2b68489005e3bbc70e8ef31d560174200400b800e0144446800b0c32187c01dc37503a1002e13d8007111a01440ec834d05c2002c00c80cf006b1b1c361803480330b8417781d90cc2198c38a82370f09002e0ec8291087e167c36386c5242e1222003c6190c3e001c0058018806b03540e040198032001c30c800323ca1b0c35b8035007e110413980470b5e03b40a18eb900aa00ec44c8ee305425cfc2758308807738ec058803b1e09015630c800323ca1104139841f08da3bb43d786190006479444c874b08760a844bd898323c2233c81587db017a13ac71b4047806a186400191e5000e00fc2208273003209ec0268155067a3ae48ec80c7008e0c6402c4047818e47640aa804d04f61c9410882fb038100fe30c800323ca00d401f975d000d00fe1178272806b001c00d95f08063188c71d4019800e186400191e500325d741ae40198c32187c005c051087e075a003cee90d861adc30c800323ca002c2d786c70d8a001c17091d91d7200c4244808b006a5ab401f8ee305c25ab436286c723b2122400c8eb8807f186400191e5008d00d68ec8eb905c200c404586c50d8e122436186b70c32000c8f285af1c66186400191e5006a3b84771803b8f5e1d3401d857b131a303c60188e90926637a01ac619000647940068ee10472399472f846f079900c622a819d053a53c419f819e800f186430f800700a200c400d81d68063001c36186b70c32000c8f2800b0b5e1b1c362803102863ae4244803f006a011e71b8e351c620a4c23796e8807f014430c861f0896075a01ac6c50d8e050c2448eb90d861adc30c800323ca16bc7718019807615ec00c8ee08063002c0184019817a0c244c688e111d24784467902b05d611bc44c8edc800f1b0c35b86190006479400585af0d8e1b1401a8299000e1d94b9a8eb909123b8c719857b1dc239847688239003100d60058e3300161b0c35b8619000647942d78035033a001c40e86630cca11ac02a8ee11dc6050c75c819d0c32000c8f2857b008e016c177803e80b7186402d8bc5010e386202dc00d042a06d49c58d3480ab1adcc2186c30c32000c8f285af012a3b8a01fcee31c323b847738527007d00d6c21861900064794018801b08aa0c447718e331c323984773857b0a4e06dc5c7403180da38ca005c27b0d8e1b140268155006a002c02a8ee9006212248ec80c700b30d440e0400b82aa013413d86c70d8a187c3308665056a122400591d9018e1c94015831906a201d201ac155006a3ae402d82b500b23ba202dc0351d723ba40aa803100b30cf4770405582aa5ae4163822a806b0554026827b23b2031c19383570e4a0c640e0403180860a3c14c84630043610c7c4400b8d8e1b1424483a312dd001e35b86c70c32) (ReplayFast.packedGroup 6 0x4dc42886f92eba21cc500807107021224a7f812d07ca0144249800d15fd001600186bb287a1b9435b8035005a58b4428869300861be41ac8039003e001414f96c700160d9a002c69310a200e400f80030dca00d435d943d06b21adc01680430df200141c0800b877a467400580191071007ec0b88728033007c381843480170ef42e980cd17bd0016349885110e6000c373802d0072013408080c32c5a1b94bae86bb00861af41838489286a50f43f6981705ca1e7c00288030c16372400c800b064244ca00cc00d003205ac0a991448033003400c8d0d0042028a002c0030dca1b9c0168039009a0404758962d2eba1aec02186bd060e122406b86d1103a016cc3584cb000a21640944005942e00140f180f506da19f44e588d106590146028812c80b7133c145826900b6285c002800d03c603d41d88c6480b7416442c8444807300d400186bb287a1b9434983590dce00b4b16804329ee1fac02f80c72d0a53b444783bd04fa467425f96ef059200e43ab82f5240900e64f982f91675000e01a869300861c1c001803929ee1fac063805b00ce04e416f406780b600d402180390fd653dc00186930e0e162c16f405b806a010c01c87eb29ee031c00191a50d2600b4b1683c510a25fcca1e8883065213340244055a87a1b2401683c510a21a4c50d88730866111c3bb90188093220c42897f30df2005c1fc807b032900e63498851007221ca01dcfef112e3faa01cd62d0eca000c8d286930e0e00d401683c510a2010c37c803900761e54172879f088e0fc4024838101ae013406480550c16162c367821f04a6069c0358269005608d4a2984c3035e016c0068129142e019c2508a1280cf0a840fe8127215a2bfa02dc7bb1fd2019c50b8c650dc60a9c11e4055aa620402024ca010b8a0b7a01dc0392c5a1d941e286930e0e00d4428804312ea0a7c1b4872f088e247450082d9230900e6b168765078a000c3498707234a00d401680430df220d4417844b00720de494687730eee53541bd86c923ca00ec1f185dd0c160c1c2d7403bac5a0f143b2882f00861a4c0168035234a1c1c001844b00720de494688850ee6015437c94d50ef20e04026803b04d100fe7a588971e8d00ee0f581e731121ec401540398e5a220c13f844704a625ac0828381009a09a42138218800700d4b1683c5008618746cd81990eae101408297cb00be0b74aaa8003162d00d601c80350d2600fa01cc69306fd00d6021803500763bfc01c8693009e1c1c8d28851005a0f1437c887300b6182c2c482df090e50f402494d504ae01ee00b826911f6079c10382da80b70f14349885110e61be48bd842101a60344a1e403b80721a4c02791a510a24f1c016962d078a010c37c88730f0e00ec442888111060fc4219841129aa25d41be81db04ae2cec22781971072016c00683df18120176249910480b731946c9825d1b4d00ee1e2804f0d2621444398039234a1c1c9e3802d2c5a1be4a1e928d0fda1edc4b5880905020fe42618429099a0f1c896917b0392087c0d181291072010c12f869310b200ec02e8269004208646348dab03b661ba027c6bb082a50f201dc03b1b2e125c6ac403b894212346b540398d2658b41e28d9b1056257201ac69310a24f1c01c402d805a1a4c921912d009e58b402186f90dca4e9c41a93ad2dda00ec2ff8017049a0e6c1c0943d070a1f0c137402d8d26490c896804f2c5a2144021802d098a60bc13284cd0d56469435d943d14e60f9c420803510e6280402d8edb2aa900d602f827c805b1a4c921912d009e010c016803529ee1fac01d86bb077a50f201dc693234a060c3834035805a13242618b490d26490c896962d103a0f1442880430df21d94a1a803506020ef4799943d1b36111c35d8877275a5bb443981950f0e076c03d800d053651d407a8221007501ee2958bf5181201ec249961f1d4231ba03dc1fd185630d494c82a0806b58b43b2802d09921a4c921912d009e0f1442880430df20e0401a882f12b621cca1e8d9b088e1e5468186bb079246940bb8706806b01340168b492c5a214434986f92f8a5b1c1af872f016a00d41338079287e07dc1214035802e50f43f6802d09862d243499243008600d4303818300f6002c1909068806b00b4b1696c70d26490ca1a84c3169220744288043276e05ec2a8807b10e61e1c01a407b805a1324006829b00f607940ee8b70806b14ac5f5832100fe44cc89885251e9d00b63499243225a013cb1683c510a2010c01a8cbb0bfe1c1c35c86bb0d7a5b84a1e87ff0ff60fe40e98087099e09f4bae802d070201341af80b50056104c0d6402d84fa0d14016957f0326175c3378190810f12fc1e280350d2617fc38386bb287a1ffcb1687fb07f21adc9db9243225a013c428804314365f5c1df808729ee031c1e781691256461448e4087ac5a0f1401a86930bfe1c1c35d943d0ffe1fec1fc885110e632ec35b9243009e1be4a1a8f33302e5bbc0c985d30ce6076c0b8803519760f1434985ff0e0e1aeca1e87ff2c5a1fec1fc800d18ca01ee0069475123e1e4403d902901bd01ee0068b9916fa2dac1cc8b8a806b1a4c921912d009e58b41e28851008600d406d96ed099e1af4bf98a7307ce21cc41581050fd65d741f4403b923e40a44b98d5f064611da01ac035001a319407a8727089d00d607a86932486)))) (q (q (ReplayFast.packedGroup 6 0x1408f80010d761b244538885159200bc173802b05560034186867f002a005c2ef96232f6217b416b85d5129600cc1f54017800a0004565858103ca0bfc1858060802b0aac122829a80230014000811f002222140174011845a047c4288ac91156006c3e183bd0126120ca288011086e06c2008c005003608b408f885111560ef40788011047653dc00b822d0036047c42888ab077a024c24194510f86005200dc005000200bc08f822d098a006c4289357000a09ac1db401b800a08b408f8001151606c4aff802f07061314af4903a802f2c6407b4015845a2b2421b401380020016021811f0586116423082ab011a00140308043091601a4c31894c801f2cdc1228c16800b0f5c016800f0036001420c80132cfa60442408015018a04ec20c81e72af61a6c052809704310056016801b000a0054021826d01490056016801b000a005420c957b0196604200ac4bd0571001601880c1057200b4428845b0eae006c00784bf09860d94442928d08f61e945638005127253c4b9780e5028a010c1e080610ec60aa46bb90c2800b0304428845b005a1d5c01882b9110a4a34563800f0f4a031409d801b08f611f4bf984c30df200143e0809f004e05a401a908506c22022002c0c110a2116c016875700620ae4442928d158e003c3d280c50036005425f84c306ca5fcc34d82830072004c01f80050076005c109403f89f2015a01dc031031a00e400980c110a2116c15c8885251a00b43ab800f0f4a006cbe58015097e130c1b297f3098a207434d84550086001400b98bd205e076c0508b370dfe305c82290cb18c900e6060885108b600b43ab8031057222149468ac7001e1e94062801b002a11f4bf986f9004e05d401a8361000900d6060885108b60ae4442928d00360054016847b08fa5fcc37c803103860fd415986b900dd009e016801b002a010c8ca821306de06841b1802707ea075a018c031005a003c34d80431c4a5ab415c80c1110a130c26284bf00822a3c1368c530ec500c600d802d001e047402180310572010c29484948063047c0228209005a003c00d86f910a2116c3ab97cb14f100b634d804326a2047a007c0ff0d36010c43782b9018a14a4007402b88420eea011cd631b7e125c0944021837237e200fc003005100661ad8b36802f59ac28785fd002a008c0e780910055002e2f2800a80130afc004400b8dc2038429c850d035e26b42c340079176358a002c84107e22a2c53940038d262144001802d000e0fdc10283c5000a0084a1e87fb2c5a1ffc1fc953100320f2c02186f9143621cc1ff82812f961e1cbe8879f059a005c9db800b0ce611ac2848129204e06bc0e98263003e00340368839006230ac6378bf717b612840424031801a17bc9bd8c32803f409c758915f1072305c0cb84a902ad005e4288693078a00b4001800707ee0084a1e800514360ffc16695312c5a1fec3ff83f92f960a041028019008611d42e6800b0252010c8138eb122be3a441568838801701641038009a04e04a2003c003005a58b41e2869315161aec36286c91102005c01091a50e0e20d441987cf12b613341d783a300925a2c0ec800900a9001634983c5005a000c1fb8021287a29cc1f388192c5a214402186f9003e033c0028031037a001c12b800b0d6e1b9c372804f0ce620ac4208a9f233a5554447838280630fdc00c84cf04d24dfc9b581ed006100160028851005a000c1fb8693078a0084a1e83e714e6007c3f683cb0086131425f826930ce21cc1cf82ef020a3a0c1c180d7006a177c95c8dc8806b20e40778bb702c223c48df9421049e2fe2002c851005a000c1fb8693078a0084a1e83e714e6007c067881900861be40068005098a1eec134986710e60e7c0fb82ef020a3a0c1c1803503d60ed43058dc9032e3ffc44b8ff6806b010c34983c5005a000c1fb8021287a1314134839f1d06214443982ef14e60f9c082838301ae5f443dd84bf019e1fb400c83cb2c5a4954abd804b07d20efc0e5821f0e0e01d42ef850910720584b7388f127aa3182002c8512c5a00b400183f70d26007c00c800504c66224267887324aa00c6be89596803f1a4c38794831ea50016002800d0d260f14016800307ee0084b16881d04d2002c00386e70dca007c59e812d2c222bb2010c8511102220c1f040078d26000c265962d078a214402186f9287a095c12983e714e658a400381c52f265f2c0828f55057e34a41c1401f8d262144001802d07ee0064021860b1b923d641c88395022a033c7fb400b805a000c1fb88510d26520a002c69310a2000c01683f700320f2c17f801f03e60014005826909960c0a00fc00d00610066179887280170bfc006869300161c1c2ef801922f60c34152868502c623d497193cc8033520c305400b8dce1b9438183090646071c09e830c800b000c1e5962d103a1a4c92491a50e1e0c8c37385df22fa0c248c589c6800700b4b1683c510a21a4c02186f9006a000c35b86bb0d7a1b9c372943d000a20bc419895b07fe0064bae844b001621cc500807107021224026912529fe0404aaa80211a66132c0568039001a011c381801f043900e61c094ff142e00e419982e9007e01745e08081169500e601d89fd1fc10086267828b04d202b410e801f142e03bc7ea401f863607cc17f80811e350066a7b87eb018e5cec8af82be8017) (q (ReplayFast.packedGroup 6 0x94070971502c236bc1e586e500560152003c02901ea0024001813f001a0054007806103be065c37192ff1b5e1b9434493a7249209a4000917b2dbe2d64262802f01c2001c08a8063299201cc0d78911122e01dc23989b7136614fc14640358dca003408188251a2500c63008022805b1bf4029401f8352007c09f402b8d121bd437282ba804f208c6fc40198d22008a00ac839001f00a400a80390002065cc178b37117a003a00ac027002a065c014802b01ea006460b802d16b20f14004929b197601e40ff85df005e008c22784530a1658d4073803d0f11009e0cb8029004e22ec01540278252005407a81970052305c11084a906e2113c01581ff11722cda00ac015032e00660138224802b065c60b8015208e04a200ac019089e07e412380150011009e01380288033305c0cb802d00322d6200ac6e5275a0052016c02900124b9c00186e701ea04fc0168039006200d40cb88231176305c00b966e8073045c6324031801200c401ac07d089d00c601491db0062008c01480090dce00b497380f5078a00d4017855f0c0a402444286e70df21c3492186570cb6196411984492346121411880f902ea03ac02640358052000c09f884703be184c34386ef0a164c1446989051242130c50192fb305a2eda017c02f1b4d00c68bd8008805b1ea40004025907217bc5ac4021a70e008a00ed17b0001004e29c800b004100060098c17002636fc0008009000600746fc8025093a089c0098b87263200ae0048003027d00060048003003a37e4012849d00261be4011869503d2098c2658aaf260e06f426686b70dce123c0d58d9d09d6011c09f80011046243c0248061055220f410b8b3a803b002437293070012004c011924904ca20e413c800900564924012849d005a007401c80cf006a0024924826510720104344953100624e9a00ec0092492099437286890c32000c032924710ae02bc00e804307fa4fd40ac404390b61be41f983f10ac2094c367402d805600240098023249209943449531099620e40018b87099a14bc50180612332369a015c013001249241328839274e177c3728025093a1b8c43d822700462e1c34280831b3a4d841428911122a246c327864d0ca205e44d392e31462080cc5d852c802706a40094025832e13140128d7d0006001c6c14025848a131445e8c00802704fc2628003004a22f41738012804f000c0044025801a0094621800d000630ea012c6fd0011008e0368d9280371f2c5e34019836a1bcc37194e52326096c48f88911c85005634486e5249209a403e86390d121b949d39249005a063402a401183ba4bf2004c22d001202ec60b802b032d00260048019004500260048019023e010c00a869710da50f40088051025100461629555162d002600c811f10a22b2400480430d361a344368027002a074c26197f32c564a341b5801100360f9a011c11f10a24d5c0114019801200940f880e3103a047c4288ac90012004c05d8c1700ae01840138529110a5fcc59b8dbf129a12a48b58129123e46fc417883507f21e444f183ff013a4a343be917d193a03d400c81b303dd015e02b811e804b01640124057897e009a012c0bb023e2144564801300ae20bc4198dbf112e009c29484c32fe609b401283ff0f763f7202cc0bb00ae20d404e80590bbe009c05d8c17023e14a425f8061166e10bc4a64059801203ec40e8057017620d404e811f0b56009c2748529097e018405d8c17166e2534059963080af02ec60b8013025212a46df4043823e4d441164023823e004c05d826b182e131412282e6801302ec0044011823e08b442897f30d1a1a5c34d8869240a041400882612aaa010c20697530589006e116811f10a25fcc3ff87fb02a22b241bc83f90d1a1a6c3aa875b058a0b040d284832ea6010a004c11f045a21444a580090036229c0118d63097e13141e0806118ca079402b402388da009a00dc013166e047c11688510035002659b811f045a2144009800900375fcc00d40099296047c453802308e200240134023823e1ffc3fd8803114e004c6df8897112a2cdc116894b1592016434d912d0046009c00485df0bda364c51b850f102e029c3cc95bd13a6153c1ff842521ce24e443a8815206204a2011c4bf06160fe40114059823e1ffc3fd894b166e1b541168ac9002603d402c84bf0996358c0118c6507f228949a885ed0d2e364a02cc11f1006229c0098dbf112e2cdc4a5822d004e00242f68d93146e1a5cade89d3225a4352004cb37098a319400480f50b020aaa004c94b045a50f425f8061098a31940f28009166e214434d912d00b2619c6c980f30555016640180131b7e225cade89d32099002613684bf0ffe1fec40180131b7e225c44a8b37045a2b24004812907f258ac1ff84372b7a32644e990e521ce06340c498ad0ec227ca004c0091b7d015e6d38467297d002625482aa800b00140044055800a1142028c0053071013e00282b0809b00144f0404b800a3e6a024c0052299011e00290d6808b00147fb4043800a0e0a020c0051c3500fe0028e4e807700147f24039800a3d1a01ac0051e3d00ce0028e4c806318040858029000604fc0d48da71b26044c63281bd099603d40478060800300143878000805f0034617402d8e0e060c385402b800a04d2013c00500020b9c00dc2ab002f00341828d62802b) (ReplayFast.packedGroup 4 0x2401680010996065c0038039264a0052003c02916b2007400a8b59001e00e400380f504d2503c0104007807208841c38b59001e16cc0a08015022a065c37186f50dde00040068695000e12fc6b1801710f65e1c019803f123e25cc47e84770b6a0e5c022803b0c0211a2003c0150072088408a8b5922f6008ca3685c080030024030801500520094001813f000e008c00081070071001e0308029000604fc0038025002a0454015822128ae614c48f8923167626bc4de800b22f62d62005c0ab002a00a400186950dc20384009834b001614e41468129035e082a015c0290006001c34a8025002a045437c800f0dde16cc1c3800d18ca07a413184c530d24c1c8bd81bd2492358c00b85df032e1adc5ac94ff1bf2089c43d848f0ab603843098f090096083c4dc839725f10096003800d004a008c6d380090bf661a40048029000e00940118699001a369c2fd8003027e0184007838700720884c298b3b015644fcb77879d230a54c49d38648804b00a400380090d2a146c0068003000204fc00a80611b4e00e44238111044207941279853123e24844918b3b12261e444b688f7004a04a422e802b2a622d62015d32108464d82012c1970a36000401c8221002a000c09f869508865554a988b59004a4d844428016804b003c00a800d16b2))) (q (ReplayFast.packedGroup 3 0x4a400880f50d2a305c005800f02062cec49089dd10ca005a008c6e7016e248497180110032005e01887068027130c014400f80720884003806103ca00a4a40824901b2369a006c4c31ac5002ea118089123e55542f3891312e6013a003c0290006007c6de84c9121e001660b8001801200a40038003027e0004113800b001a319400a80f52f0e092c01b891f167604a44898973032e110c9c1984f2aaa06bc1fd8004800f065c000800d0016001c63280152f0e247c51589130006089c371849d10f6003cc6b93611136035c00d8b58801f04fc01a80268003000419b84bf0051001e003802e801700042658028800f) (q (ReplayFast.packedGroup 1 0x7c00a800519ce002c6ce8dbf0072001c0308029182e0384885800c80170054005800519cd002e3738dbf0052000c6de800700c200e40098d6329ea) (ReplayFast.packedGroup 0 0x1200a4001813f035200a40028c170002133467340058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40115 : (runProg 6 (evenMask 217) (s40115,get4 s40115 0) p40115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2831,(R Z7173 u16 16),(R u1 Z3 1)⟩,⟨(R Z589 u28 28),Z3799,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1275,(R (R Z5138 u78 78) u96 96),Z1275,Z1275⟩,⟨Z2086,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2086,Z2086⟩⟩,⟨⟨Z158,(R u109 Z3143 109),(R Z7368 u16 16),Z158⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4408 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1497,(R Z5312 u126 126),Z1497,Z1497⟩,⟨(R u43 Z2249 43),(R Z6270 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3417,Z7619,(R Z295 u78 78)⟩,⟨Z1042,(R Z4767 u78 78),Z1042,Z1042⟩,⟨Z1779,(R (R Z5583 u56 56) u120 120),Z1779,Z1779⟩,⟨(R Z2457 u16 16),Z6634,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z393,Z3603,Z393,Z393⟩,⟨Z1145,(R Z5014 u96 96),Z1145,Z1145⟩,⟨Z1966,(R Z5745 u126 126),Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R (R (R Z6922 u16 16) u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2956,Z7229,(R u65 Z28 65)⟩,⟨(R u45 Z622 45),Z3861,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1312,(R Z5159 u78 78),Z1312,Z1312⟩,⟨Z2155,Z6002,Z2155,Z2155⟩⟩,⟨⟨Z181,(R u64 Z3216 64),Z7432,Z181⟩,⟨Z932,(R Z4554 u96 96),Z932,Z932⟩,⟨Z1532,Z5391,Z1532,Z1532⟩,⟨(R u45 Z2299 45),Z6338,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z329,Z3463,Z7683,Z329⟩,⟨Z1089,Z4851,Z1089,Z1089⟩,⟨Z1847,(R Z5641 u126 126),Z1847,Z1847⟩,⟨(R u49 Z2505 49),Z6749,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3649,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1175,(R (R Z5051 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1987,(R (R Z5766 u96 96) u126 126),Z1987,Z1987⟩,⟨(R Z2675 u120 120),(R (R Z6961 u28 28) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2997 u126 126),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R Z695 u16 16),(R (R Z4034 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1342,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1342,Z1342⟩,⟨(R u43 Z2211 43),Z6110,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3317,Z7489,(R u1 Z213 1)⟩,⟨Z983,(R (R Z4636 u56 56) u120 120),Z983,Z983⟩,⟨(R u95 Z1612 95),Z5482,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u109 Z2321 109),Z6458,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z350,Z3519,(R (R Z7757 u28 28) u92 92),Z350⟩,⟨Z1106,(R (R Z4898 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1876,(R (R Z5683 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z488,Z3707,Z488,Z488⟩,⟨(R u95 Z1191 95),(R Z5077 u78 78),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2021,(R (R (R Z5785 u56 56) u96 96) u120 120),Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z7003,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z113,Z3052,(R Z7337 u16 16),Z113⟩,⟨Z808,(R (R Z4184 u78 78) u126 126),Z808,Z808⟩,⟨(R u95 Z1397 95),(R Z5270 u96 96),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2232 107),(R (R Z6194 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z262,Z3372,Z7546,Z262⟩,⟨Z1016,(R (R (R Z4716 u56 56) u120 120) u126 126),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5544 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z6534 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3564,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1128,Z4960,Z1128,Z1128⟩,⟨(R u109 Z1924 109),(R Z5712 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2555 113),Z6854,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3756,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1223 u56 56),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2050,(R Z5830 u126 126),Z2050,Z2050⟩,⟨(R (R Z2781 u120 120) u126 126),Z7083,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2836 u120 120),(R Z7177 u16 16),(R u1 Z9 1)⟩,⟨Z593,Z3813,Z593,Z593⟩,⟨Z1281,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1281,Z1281⟩,⟨(R Z2096 u120 120),(R (R Z5870 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z162,(R u109 Z3151 109),(R (R Z7401 u28 28) u92 92),Z162⟩,⟨Z906,(R Z4464 u126 126),Z906,Z906⟩,⟨Z1517,(R (R Z5336 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u107 Z2269 107),(R Z6282 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3434,(R (R Z7648 u28 28) u92 92),(R Z299 u78 78)⟩,⟨Z1063,(R (R Z4795 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1784,(R (R Z5604 u56 56) u120 120),Z1784,Z1784⟩,⟨Z2483,Z6662,Z2483,Z2483⟩⟩,⟨⟨Z397,Z3615,Z397,Z397⟩,⟨Z1149,(R Z5018 u96 96),Z1149,Z1149⟩,⟨Z1972,(R Z5750 u126 126),Z1972,Z1972⟩,⟨Z2648,Z6933,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2965,Z7239,(R u65 Z32 65)⟩,⟨(R u45 Z634 45),Z3873,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1316,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2178,Z6022,Z2178,Z2178⟩⟩,⟨⟨Z186,(R u95 Z3255 95),(R (R Z7444 u28 28) u92 92),Z186⟩,⟨Z941,(R Z4570 u96 96),Z941,Z941⟩,⟨Z1538,(R (R Z5404 u56 56) u120 120),Z1538,Z1538⟩,⟨(R u45 Z2306 45),(R (R Z6362 u28 28) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z333,Z3488,(R (R Z7694 u28 28) u92 92),Z333⟩,⟨Z1094,(R Z4860 u96 96),Z1094,Z1094⟩,⟨Z1856,(R (R Z5647 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2509 113),(R Z6765 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u95 Z1179 95),(R Z5059 u78 78),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1991,(R Z5771 u96 96),Z1991,Z1991⟩,⟨(R Z2680 u120 120),(R (R Z6972 u28 28) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u43 Z3015 43),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),(R (R Z4108 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1352,(R Z5225 u96 96),Z1352,Z1352⟩,⟨(R u43 Z2216 43),(R (R Z6130 u28 28) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3324,Z7503,(R u65 Z227 65)⟩,⟨Z988,(R (R Z4678 u56 56) u120 120),Z988,Z988⟩,⟨(R u95 Z1616 95),(R (R Z5499 u56 56) u120 120),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 Z2325 109),Z6478,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z354,Z3525,Z7778,Z354⟩,⟨Z1110,(R Z4908 u78 78),Z1110,Z1110⟩,⟨Z1882,(R (R Z5694 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z6824,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,Z3713,Z500,Z500⟩,⟨Z1197,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1197,Z1197⟩,⟨Z2028,(R (R Z5798 u56 56) u120 120),Z2028,Z2028⟩,⟨Z2731,Z7007,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3092,(R (R (R Z7353 u16 16) u28 28) u92 92),(R u65 Z118 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4238 u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u95 Z1404 95),(R (R Z5275 u96 96) u126 126),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2236 107),Z6214,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z268,Z3380,Z7569,Z268⟩,⟨Z1022,(R (R Z4720 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1731,(R Z5548 u96 96),Z1731,Z1731⟩,⟨(R u109 Z2360 109),(R (R Z6554 u28 28) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z381,Z3572,Z381,Z381⟩,⟨Z1133,(R Z4977 u126 126),Z1133,Z1133⟩,⟨(R u109 Z1936 109),(R (R Z5721 u56 56) u120 120),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2575,Z6892,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z545 107),Z3761,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1227 u56 56),(R (R Z5117 u78 78) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2056,(R Z5837 u126 126),Z2056,Z2056⟩,⟨(R Z2785 u126 126),(R (R Z7108 u28 28) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2902 49),(R Z7184 u16 16),(R u65 Z20 65)⟩,⟨Z609,Z3823,Z609,Z609⟩,⟨Z1290,(R (R Z5150 u78 78) u96 96),Z1290,Z1290⟩,⟨(R Z2101 u120 120),Z5962,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z172,Z3165,(R (R Z7413 u28 28) u92 92),Z172⟩,⟨Z921,(R (R Z4499 u56 56) u120 120),Z921,Z921⟩,⟨Z1522,Z5367,Z1522,Z1522⟩,⟨(R u107 Z2273 107),(R (R Z6310 u28 28) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z308,Z3451,Z7655,Z308⟩,⟨Z1070,Z4818,Z1070,Z1070⟩,⟨(R u107 Z1818 107),(R Z5612 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z401,Z3619,Z401,Z401⟩,⟨Z1155,(R (R Z5025 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1979,(R Z5755 u96 96),Z1979,Z1979⟩,⟨(R Z2654 u56 56),Z6940,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2986,(R (R Z7253 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u109 Z663 109),Z3879,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1326,(R (R Z5176 u78 78) u126 126),Z1326,Z1326⟩,⟨Z2198,Z6058,Z2198,Z2198⟩⟩,⟨⟨Z190,(R u64 Z3268 64),(R (R Z7450 u28 28) u92 92),Z190⟩,⟨Z967,(R (R (R Z4575 u56 56) u96 96) u120 120),Z967,Z967⟩,⟨Z1544,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1544,Z1544⟩,⟨(R u45 Z2310 45),Z6378,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z340,Z3495,(R (R Z7734 u28 28) u92 92),Z340⟩,⟨Z1098,(R (R Z4866 u96 96) u126 126),Z1098,Z1098⟩,⟨Z1863,(R Z5653 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z6779,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z463,Z3674,Z463,Z463⟩,⟨(R u95 Z1183 95),(R Z5065 u78 78),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1995,(R Z5776 u96 96),Z1995,Z1995⟩,⟨(R u49 Z2693 49),Z6977,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z3031 107),(R Z7320 u16 16),(R u65 Z69 65)⟩,⟨Z752,(R Z4142 u78 78),Z752,Z752⟩,⟨(R Z1356 u92 92),(R Z5248 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2223 43),Z6142,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3339,(R (R Z7522 u28 28) u92 92),(R u65 Z237 65)⟩,⟨Z993,(R (R Z4696 u56 56) u120 120),Z993,Z993⟩,⟨(R (R u95 Z1620 95) u96 96),(R (R Z5517 u56 56) u120 120),(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨Z2329,(R (R Z6494 u28 28) u92 92),Z2329,Z2329⟩⟩,⟨⟨Z360,Z3547,Z7783,Z360⟩,⟨Z1114,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨Z1886,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2530 49),(R (R Z6842 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3721,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1204,(R Z5094 u78 78),Z1204,Z1204⟩,⟨Z2038,(R (R Z5811 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2754,Z7044,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3102 u92 92),(R (R (R Z7358 u16 16) u28 28) u92 92),(R u65 Z128 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4248 u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1487 u31 31),(R (R Z5294 u56 56) u120 120),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 Z2240 107),(R Z6234 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z276,Z3392,(R (R Z7593 u28 28) u92 92),Z276⟩,⟨Z1031,(R Z4752 u78 78),Z1031,Z1031⟩,⟨Z1755,Z5569,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6578,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z385,Z3589,Z385,Z385⟩,⟨Z1137,(R Z4992 u96 96),Z1137,Z1137⟩,⟨Z1950,Z5729,Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6905,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3765,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1239,(R Z5126 u78 78),Z1239,Z1239⟩,⟨Z2064,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2064,Z2064⟩,⟨Z2807,Z7119,Z2807,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2937 113),Z7200,(R u65 Z24 65)⟩,⟨(R Z615 u92 92),Z3854,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1304,(R (R Z5154 u78 78) u96 96),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5990 u28 28) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z176,Z3176,(R (R Z7424 u28 28) u92 92),Z176⟩,⟨Z926,(R Z4514 u96 96),Z926,Z926⟩,⟨Z1527,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1527,Z1527⟩,⟨(R u107 Z2277 107),Z6326,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z320,Z3456,Z7667,Z320⟩,⟨Z1077,(R Z4836 u126 126),Z1077,Z1077⟩,⟨Z1833,(R (R Z5621 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2495 49),Z6722,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3635,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1164,(R (R Z5043 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1983,(R Z5761 u96 96),Z1983,Z1983⟩,⟨Z2668,Z6947,Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2993 u126 126),(R Z7293 u16 16),(R u1 Z41 1)⟩,⟨Z688,Z3885,Z688,Z688⟩,⟨Z1338,(R Z5184 u78 78),Z1338,Z1338⟩,⟨Z2203,Z6086,Z2203,Z2203⟩⟩,⟨⟨Z194,(R u64 Z3276 64),Z7456,Z194⟩,⟨Z971,(R (R Z4582 u96 96) u126 126),Z971,Z971⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5450 u56 56) u120 120),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2315 109),(R (R Z6410 u28 28) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z346,Z3501,(R (R Z7738 u28 28) u92 92),Z346⟩,⟨Z1102,(R (R Z4885 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1869,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2517 113),Z6788,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3682,Z478,Z478⟩,⟨Z1187,(R Z5070 u78 78),Z1187,Z1187⟩,⟨Z2006,(R Z5780 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R (R Z6992 u28 28) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z3041 107),(R Z7332 u16 16),Z88⟩,⟨(R u95 Z758 95),(R Z4170 u78 78),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R (R Z1381 u28 28) u31 31),(R (R Z5264 u56 56) u120 120),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u107 Z2227 107),Z6174,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z249,Z3352,Z7533,Z249⟩,⟨Z1001,(R (R Z4712 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u95 Z1624 95),(R (R Z5538 u56 56) u120 120),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u45 Z2334 45),Z6518,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z369,Z3559,Z7788,Z369⟩,⟨Z1124,(R (R Z4933 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1890,(R Z5708 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2551 113),Z6850,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3737,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1212,(R Z5106 u78 78),Z1212,Z1212⟩,⟨Z2046,(R (R Z5819 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2758 u56 56),(R Z7059 u16 16),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨Z148,(R u45 Z3108 45),(R Z7364 u16 16),Z148⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4354 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1493 95),(R (R Z5307 u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u43 Z2244 43),(R (R (R Z6253 u16 16) u28 28) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z286,Z3397,Z7600,Z286⟩,⟨Z1038,(R Z4759 u78 78),Z1038,Z1038⟩,⟨Z1772,Z5578,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6590,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z389,Z3596,Z389,Z389⟩,⟨Z1141,(R (R Z5008 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1959,(R (R Z5739 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2605 113),(R Z6917 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z565,Z3774,Z565,Z565⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5131 u78 78),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2079,(R (R Z5857 u56 56) u120 120),Z2079,Z2079⟩,⟨(R Z2812 u56 56),Z7140,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2833,(R Z7174 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z590 u16 16) u28 28),Z3800,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1276,(R Z5140 u78 78),Z1276,Z1276⟩,⟨Z2088,(R (R Z5865 u56 56) u120 120),Z2088,Z2088⟩⟩,⟨⟨Z159,(R u109 Z3145 109),(R Z7377 u16 16),Z159⟩,⟨Z883,(R Z4430 u96 96),Z883,Z883⟩,⟨(R u95 Z1503 95),(R (R Z5323 u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u43 Z2250 43),(R Z6272 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z296,Z3420,(R (R Z7633 u28 28) u92 92),Z296⟩,⟨Z1044,(R Z4774 u96 96),Z1044,Z1044⟩,⟨Z1780,(R Z5584 u126 126),Z1780,Z1780⟩,⟨Z2476,Z6638,Z2476,Z2476⟩⟩,⟨⟨Z394,Z3604,Z394,Z394⟩,⟨Z1146,(R Z5015 u96 96),Z1146,Z1146⟩,⟨Z1967,(R (R Z5747 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2617 113),(R Z6923 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2958,Z7232,(R u65 Z29 65)⟩,⟨(R u45 Z625 45),Z3864,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1313,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1313,Z1313⟩,⟨Z2175,Z6010,Z2175,Z2175⟩⟩,⟨⟨Z182,(R Z3237 u31 31),(R (R Z7434 u28 28) u92 92),Z182⟩,⟨Z933,(R Z4558 u96 96),Z933,Z933⟩,⟨Z1533,(R (R Z5393 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u45 Z2300 45),Z6342,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z330,Z3464,(R (R Z7688 u28 28) u92 92),Z330⟩,⟨Z1090,(R (R Z4855 u56 56) u120 120),Z1090,Z1090⟩,⟨Z1849,(R (R Z5643 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2506 113),Z6753,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u95 Z1176 95),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1988,(R Z5767 u96 96),Z1988,Z1988⟩,⟨(R Z2676 u120 120),Z6962,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2998 u126 126),(R Z7298 u16 16),(R u65 Z62 65)⟩,⟨Z696,(R (R Z4036 u56 56) u120 120),Z696,Z696⟩,⟨Z1343,(R (R Z5190 u78 78) u126 126),Z1343,Z1343⟩,⟨(R u43 Z2212 43),Z6114,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3318,(R (R Z7491 u28 28) u92 92),(R u65 Z221 65)⟩,⟨Z984,(R Z4644 u126 126),Z984,Z984⟩,⟨(R u95 Z1613 95),(R (R Z5484 u56 56) u120 120),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 Z2322 109),Z6460,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z351,Z3521,(R (R Z7766 u28 28) u92 92),Z351⟩,⟨Z1107,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1107,Z1107⟩,⟨Z1877,(R Z5685 u126 126),Z1877,Z1877⟩,⟨(R u49 Z2523 49),Z6809,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3708,Z489,Z489⟩,⟨(R u95 Z1192 95),(R (R Z5078 u78 78) u96 96),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2022,(R (R Z5786 u96 96) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2720 113),Z7004,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3063 64),(R Z7339 u16 16),(R u65 Z115 65)⟩,⟨Z810,(R Z4186 u78 78),Z810,Z810⟩,⟨(R u95 Z1398 95),(R Z5272 u96 96),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2233 107),Z6198,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z263,Z3373,Z7553,Z263⟩,⟨Z1018,(R (R Z4717 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5545 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2339 45),(R (R Z6542 u28 28) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3566,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1130,(R (R Z4962 u56 56) u120 120),Z1130,Z1130⟩,⟨(R u109 Z1925 109),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2556 113),Z6866,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3758,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1224 u56 56),(R Z5112 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2051,(R (R Z5832 u56 56) u120 120),Z2051,Z2051⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7085 u28 28) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2837 u120 120),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z596,Z3816,Z596,Z596⟩,⟨Z1283,(R (R Z5146 u78 78) u126 126),Z1283,Z1283⟩,⟨(R Z2098 u120 120),(R (R (R Z5871 u56 56) u120 120) u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z163,(R Z3153 u126 126),Z7402,Z163⟩,⟨Z907,(R Z4474 u96 96),Z907,Z907⟩,⟨Z1519,(R (R Z5348 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z6286 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z300,Z3436,(R (R Z7650 u28 28) u92 92),Z300⟩,⟨Z1064,(R Z4797 u126 126),Z1064,Z1064⟩,⟨(R u43 Z1789 43),Z5605,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2484 u128 128),Z6674,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z398,Z3616,Z398,Z398⟩,⟨Z1151,(R (R Z5019 u96 96) u126 126),Z1151,Z1151⟩,⟨Z1973,(R Z5752 u126 126),Z1973,Z1973⟩,⟨(R Z2650 u56 56),Z6934,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2968,Z7246,(R u65 Z34 65)⟩,⟨(R u109 Z657 109),Z3874,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1317,(R (R Z5170 u78 78) u126 126),Z1317,Z1317⟩,⟨Z2179,Z6034,Z2179,Z2179⟩⟩,⟨⟨Z187,(R Z3258 u128 128),(R (R Z7447 u28 28) u92 92),Z187⟩,⟨Z953,(R Z4572 u96 96),Z953,Z953⟩,⟨Z1539,(R (R Z5408 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u45 Z2307 45),Z6366,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z334,Z3489,(R (R Z7695 u28 28) u92 92),Z334⟩,⟨Z1095,(R Z4861 u96 96),Z1095,Z1095⟩,⟨Z1858,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2510 113),(R Z6767 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3660,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1180,(R Z5061 u78 78),Z1180,Z1180⟩,⟨Z1992,(R (R Z5772 u96 96) u126 126),Z1992,Z1992⟩,⟨Z2681,Z6973,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u43 Z3018 43),(R Z7311 u16 16),(R u65 Z66 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4122 u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1353,(R (R Z5231 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u43 Z2217 43),(R (R Z6132 u28 28) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3325,Z7507,(R u65 Z231 65)⟩,⟨Z989,(R (R Z4680 u56 56) u120 120),Z989,Z989⟩,⟨(R u95 Z1617 95),(R (R Z5503 u56 56) u120 120),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2326 109),Z6480,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z356,Z3540,Z7779,Z356⟩,⟨Z1111,(R Z4910 u78 78),Z1111,Z1111⟩,⟨Z1883,(R (R Z5698 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2527 49),Z6825,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,⟨Z1201,(R (R Z5086 u78 78) u126 126),Z1201,Z1201⟩,⟨Z2029,(R (R Z5803 u56 56) u120 120),Z2029,Z2029⟩,⟨Z2734,Z7018,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3099 u128 128),(R (R (R Z7355 u16 16) u28 28) u92 92),(R u65 Z125 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4239 u56 56) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1410 u92 92),(R Z5276 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),Z6218,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z270,Z3382,Z7574,Z270⟩,⟨Z1025,(R Z4730 u126 126),Z1025,Z1025⟩,⟨Z1742,(R (R Z5549 u96 96) u126 126),Z1742,Z1742⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6558 u28 28) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z382,Z3574,Z382,Z382⟩,⟨Z1134,(R Z4981 u96 96),Z1134,Z1134⟩,⟨Z1939,(R Z5723 u126 126),Z1939,Z1939⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3762,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1228,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1228,Z1228⟩,⟨Z2058,(R (R Z5839 u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R Z2786 u120 120) u126 126),Z7109,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2921 113),Z7191,(R u65 Z21 65)⟩,⟨(R Z612 u92 92),Z3825,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1293,(R (R Z5151 u78 78) u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5966 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z173,(R u64 Z3169 64),Z7414,Z173⟩,⟨Z922,(R (R Z4500 u56 56) u120 120),Z922,Z922⟩,⟨Z1523,(R (R Z5369 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u107 Z2274 107),Z6314,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z309,Z3452,Z7656,Z309⟩,⟨Z1071,(R (R Z4822 u56 56) u120 120),Z1071,Z1071⟩,⟨(R u107 Z1819 107),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z402,Z3620,Z402,Z402⟩,⟨Z1158,(R (R Z5032 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1980,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1980,Z1980⟩,⟨Z2662,Z6941,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2987,(R (R Z7255 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u109 Z664 109),Z3880,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1327,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨Z2200,(R (R Z6062 u28 28) u92 92),Z2200,Z2200⟩⟩,⟨⟨Z191,(R u64 Z3270 64),(R (R Z7451 u28 28) u92 92),Z191⟩,⟨Z968,(R (R (R Z4576 u56 56) u96 96) u120 120),Z968,Z968⟩,⟨Z1550,(R (R Z5414 u56 56) u120 120),Z1550,Z1550⟩,⟨(R u45 Z2311 45),Z6382,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z341,Z3496,(R (R Z7735 u28 28) u92 92),Z341⟩,⟨Z1099,(R Z4867 u96 96),Z1099,Z1099⟩,⟨Z1864,(R (R Z5659 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2514 113),Z6781,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3675,Z471,Z471⟩,⟨Z1184,(R Z5066 u78 78),Z1184,Z1184⟩,⟨Z1996,(R (R Z5777 u96 96) u126 126),Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z6978,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3033 107),(R (R (R Z7322 u16 16) u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u95 Z753 95),(R Z4146 u78 78),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R Z1357 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),Z6158,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3343,(R (R Z7526 u28 28) u92 92),(R u65 Z239 65)⟩,⟨Z995,Z4698,Z995,Z995⟩,⟨(R (R u95 Z1621 95) u96 96),(R (R Z5528 u56 56) u120 120),(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨(R u45 Z2330 45),Z6498,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z363,Z3551,Z7784,Z363⟩,⟨Z1115,(R Z4918 u78 78),Z1115,Z1115⟩,⟨Z1887,(R (R Z5704 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2532 49),(R (R Z6843 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3724,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1206,(R Z5096 u78 78),Z1206,Z1206⟩,⟨Z2041,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2041,Z2041⟩,⟨(R Z2755 u56 56),(R Z7053 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3103 u92 92) u128 128),(R (R (R Z7359 u16 16) u28 28) u92 92),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4298 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1488 u31 31),(R (R Z5299 u56 56) u120 120),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2241 107),(R Z6238 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z277,Z3393,(R (R Z7595 u28 28) u92 92),Z277⟩,⟨Z1034,(R Z4754 u78 78),Z1034,Z1034⟩,⟨Z1756,(R Z5570 u126 126),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6582,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z386,Z3591,Z386,Z386⟩,⟨Z1138,Z4996,Z1138,Z1138⟩,⟨Z1953,(R Z5730 u126 126),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z6906,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3767,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z5128 u78 78) u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2067,(R (R Z5849 u56 56) u120 120),Z2067,Z2067⟩,⟨(R Z2809 u56 56),(R (R Z7128 u28 28) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2942,Z7206,(R u65 Z25 65)⟩,⟨(R Z616 u92 92),Z3858,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1305,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5993,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z177,Z3183,Z7425,Z177⟩,⟨Z927,(R (R Z4538 u56 56) u120 120),Z927,Z927⟩,⟨Z1528,(R Z5379 u96 96),Z1528,Z1528⟩,⟨(R u107 Z2278 107),Z6330,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z321,Z3458,Z7669,Z321⟩,⟨Z1083,(R (R Z4845 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1837,(R (R Z5628 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R Z6732 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3637,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1167,(R (R Z5047 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1984,(R Z5762 u96 96),Z1984,Z1984⟩,⟨Z2669,Z6950,Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2994 u126 126),(R Z7294 u16 16),(R u1 Z42 1)⟩,⟨(R Z692 u16 16),(R Z3978 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1339,(R (R Z5185 u78 78) u126 126),Z1339,Z1339⟩,⟨Z2204,Z6094,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3277 64),Z7457,(R u1 Z195 1)⟩,⟨Z980,(R Z4586 u96 96),Z980,Z980⟩,⟨(R u95 Z1609 95),(R (R Z5460 u56 56) u120 120),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2316 109),Z6450,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z347,Z3505,(R (R Z7739 u28 28) u92 92),Z347⟩,⟨Z1103,(R Z4887 u126 126),Z1103,Z1103⟩,⟨Z1870,(R Z5669 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z6794,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z480,Z3683,Z480,Z480⟩,⟨(R u95 Z1188 95),(R (R Z5071 u78 78) u126 126),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2017,(R (R Z5781 u96 96) u126 126),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R (R Z6994 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u107 Z3042 107),(R (R (R Z7333 u16 16) u28 28) u92 92),(R u1 Z89 1)⟩,⟨(R u95 Z764 95),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R (R Z1382 u28 28) u31 31),Z5265,(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u107 Z2228 107),Z6178,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z256,Z3353,Z7534,Z256⟩,⟨Z1002,(R (R (R Z4713 u56 56) u120 120) u126 126),Z1002,Z1002⟩,⟨(R u64 Z1640 64),(R Z5540 u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 Z2335 45),Z6522,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z372,Z3560,Z7791,Z372⟩,⟨Z1125,Z4934,Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z5709 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2552 113),Z6851,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3738,Z512,Z512⟩,⟨Z1213,(R Z5107 u78 78),Z1213,Z1213⟩,⟨Z2047,(R (R Z5824 u56 56) u120 120),Z2047,Z2047⟩,⟨Z2759,(R Z7062 u16 16),Z2759,Z2759⟩⟩⟩,⟨⟨⟨Z149,(R u45 Z3115 45),(R Z7365 u16 16),Z149⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4356 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1494 95),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u43 Z2245 43),(R (R (R Z6254 u16 16) u28 28) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z289,Z3399,Z7601,Z289⟩,⟨(R Z1039 u92 92),(R Z4761 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1774,(R Z5579 u126 126),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6592,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z390,Z3598,Z390,Z390⟩,⟨Z1142,(R Z5010 u126 126),Z1142,Z1142⟩,⟨Z1962,(R Z5741 u126 126),Z1962,Z1962⟩,⟨(R u113 Z2612 113),(R Z6918 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3793,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1254,(R Z5132 u78 78),Z1254,Z1254⟩,⟨Z2080,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2080,Z2080⟩,⟨Z2827,Z7141,Z2827,Z2827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2834 u120 120),(R Z7175 u16 16),(R u1 Z7 1)⟩,⟨(R (R Z591 u16 16) u28 28),Z3810,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1278,(R Z5142 u78 78),Z1278,Z1278⟩,⟨Z2090,(R Z5868 u126 126),Z2090,Z2090⟩⟩,⟨⟨Z160,(R u109 Z3147 109),(R Z7384 u16 16),Z160⟩,⟨Z904,(R (R Z4454 u56 56) u120 120),Z904,Z904⟩,⟨(R u95 Z1506 95),(R Z5330 u96 96),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u43 Z2251 43),(R Z6274 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3432,(R (R Z7643 u28 28) u92 92),(R Z297 u78 78)⟩,⟨Z1045,(R (R Z4780 u56 56) u120 120),Z1045,Z1045⟩,⟨Z1781,(R (R Z5594 u56 56) u120 120),Z1781,Z1781⟩,⟨Z2479,Z6646,Z2479,Z2479⟩⟩,⟨⟨Z395,Z3613,Z395,Z395⟩,⟨Z1147,(R Z5016 u96 96),Z1147,Z1147⟩,⟨Z1969,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1969,Z1969⟩,⟨Z2626,(R Z6926 u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2959,Z7234,(R u65 Z30 65)⟩,⟨(R u45 Z627 45),Z3866,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1314,(R (R Z5163 u78 78) u126 126),Z1314,Z1314⟩,⟨Z2176,Z6014,Z2176,Z2176⟩⟩,⟨⟨Z184,(R u95 Z3250 95),Z7435,Z184⟩,⟨Z934,(R Z4566 u96 96),Z934,Z934⟩,⟨Z1534,(R Z5395 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2301 45),Z6354,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z331,Z3465,(R (R Z7691 u28 28) u92 92),Z331⟩,⟨Z1091,(R Z4857 u126 126),Z1091,Z1091⟩,⟨Z1850,Z5644,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6755,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3653,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1177,(R (R Z5053 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1989,(R Z5768 u96 96),Z1989,Z1989⟩,⟨(R Z2677 u120 120),Z6965,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2999,(R Z7303 u16 16),(R u65 Z63 65)⟩,⟨(R Z697 u16 16),(R Z4082 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1350,(R (R Z5204 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u43 Z2213 43),Z6122,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3321,Z7492,(R u65 Z225 65)⟩,⟨Z985,(R (R Z4658 u56 56) u120 120),Z985,Z985⟩,⟨(R u95 Z1614 95),(R (R Z5490 u56 56) u120 120),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2323 109),Z6466,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z352,Z3522,Z7776,Z352⟩,⟨Z1108,(R (R Z4900 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1879,(R (R Z5689 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u49 Z2524 49),(R (R Z6819 u28 28) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3710,Z495,Z495⟩,⟨Z1193,(R Z5080 u78 78),Z1193,Z1193⟩,⟨Z2025,(R (R Z5788 u96 96) u126 126),Z2025,Z2025⟩,⟨(R u113 Z2725 113),Z7005,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3076 u28 28),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u65 Z116 65)⟩,⟨Z812,(R Z4214 u96 96),Z812,Z812⟩,⟨(R u95 Z1399 95),(R (R (R Z5273 u56 56) u96 96) u120 120),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2234 107),Z6206,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z265,Z3375,Z7555,Z265⟩,⟨Z1019,(R (R Z4718 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5546 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),(R (R Z6546 u28 28) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3569,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1131,(R Z4969 u96 96),Z1131,Z1131⟩,⟨(R u109 Z1930 109),(R Z5714 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2557 113),(R Z6885 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3759,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1225 u56 56),(R (R Z5113 u78 78) u126 126),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2053,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2053,Z2053⟩,⟨(R Z2783 u120 120),Z7086,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2838 u120 120),(R Z7179 u16 16),(R u1 Z18 1)⟩,⟨Z602,Z3817,Z602,Z602⟩,⟨Z1286,(R (R Z5148 u78 78) u96 96),Z1286,Z1286⟩,⟨(R Z2099 u120 120),(R (R Z5915 u28 28) u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z164,(R u64 Z3160 64),Z7406,Z164⟩,⟨Z908,(R (R Z4497 u56 56) u120 120),Z908,Z908⟩,⟨Z1520,(R (R Z5359 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u107 Z2271 107),Z6294,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z305,Z3437,Z7653,Z305⟩,⟨Z1065,(R (R Z4809 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1807,(R Z5606 u126 126),Z1807,Z1807⟩,⟨(R Z2485 u128 128),Z6676,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z399,Z3617,Z399,Z399⟩,⟨Z1152,(R Z5020 u96 96),Z1152,Z1152⟩,⟨Z1975,(R Z5753 u96 96),Z1975,Z1975⟩,⟨(R Z2651 u56 56),(R (R Z6936 u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z2975,(R (R Z7248 u28 28) u92 92),Z35⟩,⟨(R u109 Z659 109),Z3875,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1324,(R Z5172 u78 78),Z1324,Z1324⟩,⟨Z2180,(R Z6038 u16 16),Z2180,Z2180⟩⟩,⟨⟨Z188,(R u64 Z3265 64),(R (R Z7448 u28 28) u92 92),Z188⟩,⟨Z959,(R (R (R Z4573 u56 56) u96 96) u120 120),Z959,Z959⟩,⟨Z1540,(R Z5410 u126 126),Z1540,Z1540⟩,⟨(R u45 Z2308 45),Z6368,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z335,Z3491,Z7702,Z335⟩,⟨Z1096,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1096,Z1096⟩,⟨Z1859,(R (R Z5649 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2511 113),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3671,Z455,Z455⟩,⟨Z1181,(R (R Z5063 u78 78) u96 96),Z1181,Z1181⟩,⟨Z1993,(R Z5774 u96 96),Z1993,Z1993⟩,⟨(R u49 Z2682 49),Z6975,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u43 Z3019 43),(R Z7316 u16 16),(R u65 Z67 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4134 u78 78),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1354 u92 92),(R Z5237 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2218 43),Z6133,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3327,Z7508,(R u65 Z232 65)⟩,⟨Z990,(R Z4688 u126 126),Z990,Z990⟩,⟨(R u95 Z1618 95),(R (R (R Z5504 u56 56) u120 120) u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 Z2327 109),Z6482,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z357,Z3545,Z7780,Z357⟩,⟨Z1112,(R (R Z4911 u78 78) u96 96),Z1112,Z1112⟩,⟨Z1884,Z5699,Z1884,Z1884⟩,⟨(R u49 Z2528 49),Z6830,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,Z3716,Z505,Z505⟩,⟨Z1202,(R Z5088 u78 78),Z1202,Z1202⟩,⟨Z2032,(R (R Z5807 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2742,Z7032,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3100 u92 92) u128 128),(R (R (R Z7356 u16 16) u28 28) u92 92),(R u65 Z126 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4240 u56 56) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1466,(R (R Z5281 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6222,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z272,Z3388,(R (R Z7578 u28 28) u92 92),Z272⟩,⟨Z1027,(R (R Z4747 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1744,(R (R Z5562 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6562 u28 28) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z383,Z3575,Z383,Z383⟩,⟨Z1135,(R (R Z4987 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R Z6901 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3763,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1230,(R Z5124 u78 78),Z1230,Z1230⟩,⟨Z2060,(R (R Z5843 u56 56) u120 120),Z2060,Z2060⟩,⟨Z2787,Z7112,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2928 113),(R (R Z7192 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z613,Z3830,Z613,Z613⟩,⟨Z1301,(R (R Z5152 u78 78) u96 96),Z1301,Z1301⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5982,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z174,(R u64 Z3171 64),Z7417,Z174⟩,⟨Z923,(R Z4506 u126 126),Z923,Z923⟩,⟨Z1525,Z5370,Z1525,Z1525⟩,⟨(R u107 Z2275 107),Z6316,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z310,Z3454,Z7657,Z310⟩,⟨Z1072,(R Z4824 u126 126),Z1072,Z1072⟩,⟨(R u107 Z1827 107),(R Z5614 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),(R Z6715 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z403,Z3632,Z403,Z403⟩,⟨Z1160,(R Z5034 u126 126),Z1160,Z1160⟩,⟨Z1981,(R Z5758 u96 96),Z1981,Z1981⟩,⟨Z2663,Z6942,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2988,Z7261,(R u1 Z39 1)⟩,⟨(R Z665 u78 78),Z3881,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1330 u28 28),(R (R Z5181 u78 78) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2201,Z6066,Z2201,Z2201⟩⟩,⟨⟨Z192,(R u64 Z3271 64),Z7454,Z192⟩,⟨Z969,(R Z4578 u96 96),Z969,Z969⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5427 u56 56) u120 120),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z343,Z3498,(R (R Z7736 u28 28) u92 92),Z343⟩,⟨Z1100,(R (R Z4872 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1866,(R Z5664 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2515 113),(R (R Z6783 u28 28) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3677,Z472,Z472⟩,⟨(R u95 Z1185 95),(R Z5067 u78 78),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1999,(R Z5778 u96 96),Z1999,Z1999⟩,⟨(R u49 Z2700 49),Z6979,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3035 107),(R Z7323 u16 16),(R u65 Z71 65)⟩,⟨Z755,(R (R Z4150 u78 78) u96 96),Z755,Z755⟩,⟨(R Z1359 u92 92),(R Z5256 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2225 43),Z6162,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z244,Z3345,(R (R Z7527 u28 28) u92 92),Z244⟩,⟨Z996,Z4700,Z996,Z996⟩,⟨(R (R u95 Z1622 95) u96 96),(R Z5530 u126 126),(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨(R u45 Z2331 45),Z6506,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z365,Z3553,Z7785,Z365⟩,⟨Z1122,(R (R Z4919 u78 78) u126 126),Z1122,Z1122⟩,⟨Z1888,(R Z5705 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2549 113),(R (R Z6846 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z509,Z3733,Z509,Z509⟩,⟨Z1207,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1207,Z1207⟩,⟨Z2043,(R (R Z5813 u56 56) u120 120),Z2043,Z2043⟩,⟨(R Z2756 u56 56),(R Z7056 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3104 u92 92) u128 128),(R (R (R Z7360 u16 16) u28 28) u92 92),Z139⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4306 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1489 u31 31),(R (R Z5303 u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨Z2242,(R Z6246 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z283,Z3394,Z7598,Z283⟩,⟨(R Z1036 u92 92),(R Z4757 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1768,(R (R Z5573 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6586,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z387,Z3593,Z387,Z387⟩,⟨Z1139,(R (R Z4998 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1955,(R (R Z5734 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u113 Z2603 113),Z6908,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3769,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5129 u78 78),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2076,(R (R Z5853 u56 56) u120 120),Z2076,Z2076⟩,⟨(R Z2810 u56 56),Z7138,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2946,Z7209,(R u65 Z26 65)⟩,⟨(R Z617 u92 92),Z3859,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1306,(R (R Z5156 u78 78) u96 96),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5994,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z178,Z3211,Z7429,Z178⟩,⟨Z930,(R (R Z4540 u56 56) u120 120),Z930,Z930⟩,⟨Z1529,(R (R Z5380 u96 96) u126 126),Z1529,Z1529⟩,⟨(R u45 Z2297 45),Z6334,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z323,Z3460,Z7670,Z323⟩,⟨Z1084,(R Z4847 u126 126),Z1084,Z1084⟩,⟨Z1840,(R (R Z5634 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2500 49),Z6736,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3639,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1169 u31 31),Z5048,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1985,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1985,Z1985⟩,⟨Z2670,Z6953,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2995 u126 126),(R Z7295 u16 16),(R u1 Z43 1)⟩,⟨(R Z693 u16 16),(R Z3980 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1340,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1340,Z1340⟩,⟨Z2205,Z6102,Z2205,Z2205⟩⟩,⟨⟨(R u1 Z200 1),(R u64 Z3280 64),Z7458,(R u1 Z200 1)⟩,⟨Z981,(R (R Z4606 u56 56) u120 120),Z981,Z981⟩,⟨(R u95 Z1610 95),(R (R (R Z5469 u56 56) u96 96) u120 120),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2317 109),(R (R Z6454 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z348,Z3506,(R (R Z7750 u28 28) u92 92),Z348⟩,⟨Z1104,(R (R Z4890 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1873,(R (R Z5670 u96 96) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2519 113),(R (R Z6796 u28 28) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z484,Z3684,Z484,Z484⟩,⟨(R u95 Z1189 95),(R Z5072 u78 78),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2018,(R (R (R Z5783 u56 56) u96 96) u120 120),Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R (R Z6997 u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u107 Z3044 107),(R Z7334 u16 16),(R u1 Z91 1)⟩,⟨(R u95 Z767 95),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R (R Z1383 u28 28) u31 31),(R Z5266 u126 126),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z258,Z3357,Z7535,Z258⟩,⟨Z1005,(R (R (R Z4714 u56 56) u120 120) u126 126),Z1005,Z1005⟩,⟨(R (R (R Z1646 u16 16) u28 28) u31 31),(R Z5542 u96 96),(R (R (R Z1646 u16 16) u28 28) u31 31),(R (R (R Z1646 u16 16) u28 28) u31 31)⟩,⟨(R u45 Z2336 45),Z6526,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3561,Z7792,(R Z374 u16 16)⟩,⟨Z1126,(R Z4935 u126 126),Z1126,Z1126⟩,⟨(R u45 Z1905 45),(R Z5710 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2553 113),Z6852,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3739,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1215,(R Z5108 u78 78),Z1215,Z1215⟩,⟨Z2048,(R Z5826 u126 126),Z2048,Z2048⟩,⟨Z2770,(R Z7064 u16 16),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z150,(R u45 Z3119 45),(R Z7366 u16 16),Z150⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4382 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1495 95),(R (R Z5309 u56 56) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u43 Z2246 43),(R Z6258 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z292,Z3401,Z7602,Z292⟩,⟨(R Z1040 u92 92),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1775,(R (R Z5581 u56 56) u120 120),Z1775,Z1775⟩,⟨Z2435,Z6594,Z2435,Z2435⟩⟩,⟨⟨Z391,Z3601,Z391,Z391⟩,⟨Z1143,(R Z5012 u96 96),Z1143,Z1143⟩,⟨Z1964,(R (R Z5743 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2613 113),(R Z6919 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3794,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1255,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1255,Z1255⟩,⟨Z2082,(R (R Z5859 u56 56) u120 120),Z2082,Z2082⟩,⟨Z2828,Z7142,Z2828,Z2828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2835 u120 120),(R Z7176 u16 16),(R u1 Z8 1)⟩,⟨Z592,Z3811,Z592,Z592⟩,⟨Z1279,(R Z5143 u78 78),Z1279,Z1279⟩,⟨Z2093,(R (R (R Z5869 u56 56) u120 120) u126 126),Z2093,Z2093⟩⟩,⟨⟨Z161,(R u109 Z3150 109),Z7399,Z161⟩,⟨Z905,(R (R Z4456 u56 56) u120 120),Z905,Z905⟩,⟨(R u95 Z1507 95),Z5333,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u43 Z2252 43),(R Z6278 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z298 u78 78),Z3433,(R (R Z7647 u28 28) u92 92),(R Z298 u78 78)⟩,⟨Z1057,Z4791,Z1057,Z1057⟩,⟨Z1782,(R Z5598 u96 96),Z1782,Z1782⟩,⟨(R Z2482 u128 128),Z6658,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z396,Z3614,Z396,Z396⟩,⟨Z1148,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1148,Z1148⟩,⟨Z1970,(R (R Z5749 u56 56) u120 120),Z1970,Z1970⟩,⟨Z2628,(R Z6928 u16 16),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2962,(R (R Z7238 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u45 Z628 45),Z3868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1315,(R Z5165 u78 78),Z1315,Z1315⟩,⟨Z2177,Z6018,Z2177,Z2177⟩⟩,⟨⟨Z185,(R u95 Z3252 95),Z7442,Z185⟩,⟨Z936,(R Z4568 u96 96),Z936,Z936⟩,⟨Z1535,(R (R Z5399 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u45 Z2305 45),Z6358,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z332,Z3467,(R (R Z7693 u28 28) u92 92),Z332⟩,⟨Z1093,(R Z4859 u96 96),Z1093,Z1093⟩,⟨Z1853,(R Z5645 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2508 113),(R Z6764 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3654,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1178,(R Z5056 u126 126),Z1178,Z1178⟩,⟨Z1990,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨(R Z2679 u120 120),Z6967,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z3009 43),(R Z7308 u16 16),(R u65 Z64 65)⟩,⟨Z724,(R (R Z4106 u56 56) u120 120),Z724,Z724⟩,⟨Z1351,(R (R Z5218 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u43 Z2214 43),Z6126,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3322,(R (R Z7502 u28 28) u92 92),(R u65 Z226 65)⟩,⟨Z986,(R (R Z4660 u56 56) u120 120),Z986,Z986⟩,⟨(R u95 Z1615 95),(R (R Z5495 u56 56) u120 120),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z353,Z3524,Z7777,Z353⟩,⟨Z1109,(R Z4903 u126 126),Z1109,Z1109⟩,⟨Z1880,(R Z5691 u126 126),Z1880,Z1880⟩,⟨(R u49 Z2525 49),Z6820,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z499,Z3712,Z499,Z499⟩,⟨(R u95 Z1194 95),(R Z5082 u78 78),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2026,(R (R Z5792 u56 56) u120 120),Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z7006,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3080,(R Z7344 u16 16),(R u65 Z117 65)⟩,⟨Z821,(R (R Z4237 u56 56) u120 120),Z821,Z821⟩,⟨(R u95 Z1403 95),(R Z5274 u96 96),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2235 107),Z6210,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z267,Z3378,Z7562,Z267⟩,⟨Z1021,(R (R Z4719 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5547 u56 56) u96 96) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6550 u28 28) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z380,Z3570,Z380,Z380⟩,⟨Z1132,(R (R Z4975 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u109 Z1931 109),(R (R Z5715 u96 96) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2558 113),Z6889,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3760,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1226 u56 56),(R Z5116 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2054,(R (R Z5834 u56 56) u120 120),Z2054,Z2054⟩,⟨(R (R Z2784 u120 120) u126 126),Z7098,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2893,(R Z7181 u16 16),(R u65 Z19 65)⟩,⟨Z606,Z3818,Z606,Z606⟩,⟨Z1287,(R (R Z5149 u78 78) u96 96),Z1287,Z1287⟩,⟨(R Z2100 u120 120),Z5958,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z165,Z3163,Z7411,Z165⟩,⟨Z920,(R (R Z4498 u56 56) u120 120),Z920,Z920⟩,⟨Z1521,(R Z5363 u96 96),Z1521,Z1521⟩,⟨(R u107 Z2272 107),Z6304,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z307,Z3439,Z7654,Z307⟩,⟨Z1067,(R Z4816 u96 96),Z1067,Z1067⟩,⟨(R u107 Z1815 107),(R Z5611 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2486 u128 128),Z6682,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z400,Z3618,Z400,Z400⟩,⟨Z1154,Z5021,Z1154,Z1154⟩,⟨Z1976,(R Z5754 u96 96),Z1976,Z1976⟩,⟨(R Z2653 u56 56),Z6937,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2976,(R (R Z7251 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u109 Z660 109),Z3876,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1325,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2197,Z6054,Z2197,Z2197⟩⟩,⟨⟨Z189,(R u64 Z3267 64),(R (R Z7449 u28 28) u92 92),Z189⟩,⟨Z960,(R (R (R Z4574 u56 56) u96 96) u120 120),Z960,Z960⟩,⟨Z1541,(R (R Z5412 u56 56) u120 120),Z1541,Z1541⟩,⟨(R u45 Z2309 45),Z6374,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z336,Z3493,Z7703,Z336⟩,⟨Z1097,(R Z4865 u96 96),Z1097,Z1097⟩,⟨Z1862,(R Z5652 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2512 113),(R Z6770 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨(R u95 Z1182 95),(R Z5064 u78 78),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1994,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z6976,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u107 Z3028 107),(R Z7317 u16 16),(R u65 Z68 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4138 u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1355 u92 92),(R (R Z5243 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2221 43),Z6134,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3328,Z7513,(R u65 Z233 65)⟩,⟨Z992,(R (R Z4694 u56 56) u120 120),Z992,Z992⟩,⟨(R (R u95 Z1619 95) u96 96),(R (R Z5505 u56 56) u120 120),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z359,Z3546,Z7782,Z359⟩,⟨Z1113,(R Z4912 u78 78),Z1113,Z1113⟩,⟨Z1885,(R (R Z5702 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2529 49),(R (R Z6839 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3719,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1203,(R Z5091 u78 78),Z1203,Z1203⟩,⟨Z2034,(R Z5809 u126 126),Z2034,Z2034⟩,⟨Z2751,(R Z7037 u16 16),Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3101 u92 92) u128 128),(R (R (R Z7357 u16 16) u28 28) u92 92),(R u65 Z127 65)⟩,⟨(R Z828 u96 96),(R Z4246 u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1471,(R (R Z5288 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z6226,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z273,Z3390,(R (R Z7588 u28 28) u92 92),Z273⟩,⟨Z1028,(R Z4751 u78 78),Z1028,Z1028⟩,⟨Z1754,(R (R Z5568 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6574,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z384,Z3578,Z384,Z384⟩,⟨Z1136,(R Z4989 u126 126),Z1136,Z1136⟩,⟨Z1949,(R (R Z5728 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u49 Z2588 49),Z6902,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3764,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1233,(R (R Z5125 u78 78) u126 126),Z1233,Z1233⟩,⟨Z2062,(R (R Z5847 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2801,Z7114,Z2801,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2934 113),Z7193,(R u65 Z23 65)⟩,⟨(R Z614 u92 92),Z3842,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1302,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1302,Z1302⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5986,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z175,(R u64 Z3173 64),Z7419,Z175⟩,⟨Z924,(R Z4508 u126 126),Z924,Z924⟩,⟨Z1526,(R Z5371 u126 126),Z1526,Z1526⟩,⟨(R u107 Z2276 107),Z6322,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z318,Z3455,Z7658,Z318⟩,⟨Z1076,(R (R Z4834 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u107 Z1828 107),(R (R Z5615 u96 96) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2493 49),Z6719,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z405,Z3633,Z405,Z405⟩,⟨Z1161,(R (R Z5038 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1982,(R (R Z5759 u96 96) u126 126),Z1982,Z1982⟩,⟨Z2664,Z6944,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2992,Z7263,(R u1 Z40 1)⟩,⟨Z676,Z3884,Z676,Z676⟩,⟨(R Z1333 u28 28),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2202,Z6074,Z2202,Z2202⟩⟩,⟨⟨Z193,(R u64 Z3274 64),Z7455,Z193⟩,⟨Z970,(R Z4580 u96 96),Z970,Z970⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5439 u56 56) u120 120),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2314 109),Z6394,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z344,Z3500,(R (R Z7737 u28 28) u92 92),Z344⟩,⟨Z1101,(R (R Z4879 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1867,(R Z5667 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2516 113),Z6784,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3680,Z475,Z475⟩,⟨Z1186,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1186,Z1186⟩,⟨Z2000,(R (R (R Z5779 u56 56) u96 96) u120 120),Z2000,Z2000⟩,⟨(R u113 Z2708 113),Z6980,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨Z87,(R u107 Z3037 107),(R Z7328 u16 16),Z87⟩,⟨(R u95 Z756 95),(R Z4158 u78 78),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1360,(R Z5258 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z6170 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z247,Z3351,Z7532,Z247⟩,⟨Z999,(R Z4704 u126 126),Z999,Z999⟩,⟨(R (R u95 Z1623 95) u96 96),(R Z5532 u96 96),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨(R u45 Z2333 45),Z6514,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z366,Z3557,Z7787,Z366⟩,⟨Z1123,(R Z4927 u96 96),Z1123,Z1123⟩,⟨Z1889,(R Z5707 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3735,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1209,(R (R Z5105 u78 78) u96 96),Z1209,Z1209⟩,⟨Z2044,(R Z5816 u126 126),Z2044,Z2044⟩,⟨(R Z2757 u56 56),(R (R (R Z7058 u16 16) u28 28) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z141,Z3105,(R Z7363 u16 16),Z141⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4308 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1490 u31 31),Z5304,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2243 43),(R Z6250 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z285,Z3395,Z7599,Z285⟩,⟨(R Z1037 u92 92),(R (R Z4758 u78 78) u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1769,(R (R Z5577 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6588,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z388,Z3595,Z388,Z388⟩,⟨Z1140,(R Z5002 u96 96),Z1140,Z1140⟩,⟨Z1956,(R Z5736 u126 126),Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6913,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,Z3773,Z559,Z559⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5130 u78 78),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2077,Z5854,Z2077,Z2077⟩,⟨(R Z2811 u56 56),Z7139,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2953,(R (R Z7228 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z618,Z3860,Z618,Z618⟩,⟨Z1307,(R Z5158 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5996,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z179,(R u64 Z3213 64),Z7430,Z179⟩,⟨Z931,(R Z4548 u126 126),Z931,Z931⟩,⟨Z1531,(R (R Z5386 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u45 Z2298 45),Z6336,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z328,Z3462,Z7674,Z328⟩,⟨Z1088,(R Z4849 u96 96),Z1088,Z1088⟩,⟨Z1841,(R (R Z5639 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2502 49),Z6739,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z429,Z3641,Z429,Z429⟩,⟨(R Z1173 u31 31),(R Z5049 u126 126),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1986,(R Z5765 u96 96),Z1986,Z1986⟩,⟨Z2674,Z6959,Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2996,(R Z7296 u16 16),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),(R Z4010 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1341,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1341,Z1341⟩,⟨Z2206,(R Z6106 u16 16),Z2206,Z2206⟩⟩,⟨⟨(R u1 Z206 1),(R u64 Z3283 64),Z7459,(R u1 Z206 1)⟩,⟨Z982,(R (R Z4634 u56 56) u120 120),Z982,Z982⟩,⟨(R u95 Z1611 95),(R (R Z5477 u56 56) u120 120),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2320 109),Z6457,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z349,Z3517,(R (R Z7752 u28 28) u92 92),Z349⟩,⟨Z1105,(R (R Z4894 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1875,(R (R Z5676 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2521 113),Z6797,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z485,Z3688,Z485,Z485⟩,⟨Z1190,(R Z5074 u78 78),Z1190,Z1190⟩,⟨Z2020,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z7002,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u107 Z3045 107),(R Z7336 u16 16),(R u1 Z100 1)⟩,⟨Z772,(R (R Z4182 u78 78) u126 126),Z772,Z772⟩,⟨(R (R Z1385 u28 28) u31 31),(R Z5268 u96 96),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨(R u107 Z2230 107),Z6190,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z261,Z3359,Z7536,Z261⟩,⟨Z1008,(R (R (R Z4715 u56 56) u120 120) u126 126),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5543 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2337 45),(R (R Z6533 u28 28) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3563,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1127,(R (R Z4948 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R Z5711 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3741,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1218,(R Z5109 u78 78),Z1218,Z1218⟩,⟨Z2049,(R (R Z5828 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2779,Z7073,Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z154,(R u45 Z3121 45),(R Z7367 u16 16),Z154⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4406 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1496 95),(R Z5310 u126 126),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u43 Z2247 43),(R Z6266 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3415,Z7612,(R Z294 u78 78)⟩,⟨(R Z1041 u92 92),(R (R Z4766 u78 78) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1778,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1778,Z1778⟩,⟨(R u64 Z2452 64),Z6630,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z392,Z3602,Z392,Z392⟩,⟨Z1144,(R Z5013 u96 96),Z1144,Z1144⟩,⟨Z1965,Z5744,Z1965,Z1965⟩,⟨(R u113 Z2614 113),(R Z6920 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3795,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1270,(R (R Z5136 u78 78) u126 126),Z1270,Z1270⟩,⟨Z2084,(R (R Z5863 u56 56) u120 120),Z2084,Z2084⟩,⟨Z2830,Z7159,Z2830,Z2830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40115 ok40115)
