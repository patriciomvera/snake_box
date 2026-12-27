import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s35847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 1071946882005975076) (lf 57349)) (node (lf 15100813465) (lf 9371702673355143708688) (lf 15100813465) (lf 15100813465)) (node (lf 15772246155) (lf 113254932627500) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205353373736) (lf 950357389721616432) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110512261111943) (lf 3506559) (lf 8707655926492527198244) (lf 110512261111943)) (node (lf 24741897609229) (lf 7379409281792660979736) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 8855392018564662329398) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 107213658521640) (lf 9002947953457562779696) (lf 13892706443)) (node (lf 958485) (lf 7822338305145354944536) (lf 958485) (lf 958485)) (node (lf 2023623) (lf 1144050653250650176) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 8781388846397831544844) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 918844288233209928) (lf 3691192343) (lf 3691192343)) (node (lf 55531042054213) (lf 7822338308443889827870) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 140752454778892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326211) (lf 7231916388498450808846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3359063) (lf 801737501433020464) (lf 1597587)) (node (lf 125355399856260) (lf 7822239221555506102288) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886822541) (lf 954873077803057196) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 1099000916571226162) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 9003074047650059616292) (lf 7379454317793767399556)) (node (lf 16040583345) (lf 9150341748868272947224) (lf 16040583345) (lf 16040583345)) (node (lf 132505178579089) (lf 139646432968762) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 1153049057083326472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389073414974177288) (lf 116561319460908) (lf 1153051259730493502) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 9371954879332323426328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 8855365009061525962828) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521933528) (lf 8707628891700623392780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929289) (lf 1080977173353726030) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412634141899923931268) (lf 900812289283031080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 140752454844436) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 936836693356052500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 140750240350270) (lf 13221601413)) (node (lf 26940786663433) (lf 1080943082922835984) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967751) (lf 1080987063388209196) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 140753864646772) (lf 1941613) (lf 1941613))) (node (node (lf 42334217674763) (lf 918841536568459288) (lf 8707655929791062081578) (lf 42334217674763)) (node (lf 1071961176328683662) (lf 7527091320773662916632) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1744981) (lf 1080987063388209210) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 6124985642184786214924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 97317584773257) (lf 1116999922186387510) (lf 1153055658985029712) (lf 97317584773257)) (node (lf 4362412057) (lf 86865311268894) (lf 4362412057) (lf 4362412057)) (node (lf 1007643) (lf 9150666041026793046100) (lf 1007643) (lf 1007643)) (node (lf 17248985325) (lf 7231979437793722482700) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269899) (lf 6198790635077291409424) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 1008898681950650408) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 130856044986478) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 7674611227969055965204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 140753327358060) (lf 13745036271623)) (node (lf 128104984289445) (lf 8265069165716397735952) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434569) (lf 954863182198341686) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 6272559592575707807752) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43432789811215) (lf 107212987383838) (lf 7231925414389403238448) (lf 43432789811215)) (node (lf 132503030800529) (lf 900803493190172696) (lf 132503030800529) (lf 132503030800529)) (node (lf 778263) (lf 1117004865827602496) (lf 778263) (lf 778263)) (node (lf 16443662549) (lf 801728703997820940) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 112161125400640) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 1080950779504181278) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 950349690724188172) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 1153055654421626892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 711647909854298128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 9150512894450206359592) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 8781587009179482718228) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 792724804620124198) (lf 1138821)) (node (lf 319523) (lf 918813493921415184) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 136347495383084) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 950373882396278832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 92919001325701) (lf 734170311808974864) (lf 7231925407792333471780) (lf 92919001325701)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858316945) (lf 9150593966940080570422) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 8707655911099364409352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600770206283894702214) (lf 1144021519011135528) (lf 9003074054247129382960) (lf 7600770206283894702214)) (node (lf 4228309031) (lf 9371864807339775852568) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 8855355999663247949896) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 6494001588452941152268) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 1117002671837872200) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 8265069173412979130398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564843680) (lf 1004392886789505044) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178761) (lf 8707745986390446866446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1062946279820984368) (lf 1409359877)) (node (lf 12282306727) (lf 79169132642320) (lf 12282306727) (lf 12282306727)) (node (lf 1062962225558880396) (lf 927853678659469356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976939) (lf 140751649882174) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 734173610880778264) (lf 8707628905994274553894) (lf 2885804043)) (node (lf 16040419495) (lf 83567179038744) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353681) (lf 954875276826345530) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 1153055654153191432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 136350381572140) (lf 8707800059272789360708) (lf 79724190736521)) (node (lf 991287) (lf 756691601769955358) (lf 991287) (lf 991287)) (node (lf 16711950553) (lf 9371900864724097204300) (lf 16711950553) (lf 16711950553)) (node (lf 8523833403) (lf 6567833600744187363340) (lf 8523833403) (lf 8523833403))) (node (node (lf 119307817394313) (lf 1008922877850550356) (lf 119307817394313) (lf 119307817394313)) (node (lf 5302198343) (lf 1008898681950535720) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 116009886548010) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 140748226986004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 1098986071956291652) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 7822320286348798918672) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 1144046255204073516) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726093) (lf 720652915320127496) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940491) (lf 1008913529116033048) (lf 8707664936990316838954) (lf 9731940491)) (node (lf 62125695672361) (lf 8855256894083166552088) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 1144050653250650170) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 7010429357724455305228) (lf 7986913395) (lf 7986913395))) (node (node (lf 6493974569610265067656) (lf 109964249595962) (lf 1153055660595642472) (lf 6493974569610265067656)) (node (lf 11584834533905444192282) (lf 954849988058644510) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826971) (lf 9372063005305799114848) (lf 1826971) (lf 1826971)) (node (lf 140754267570412) (lf 8707745985290935238668) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10805797005) (lf 684626312492679184) (lf 10805797005) (lf 10805797005)) (node (lf 99135754527527676485877828) (lf 918826688061112360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 950352990869733412) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 6567833605142233874452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3277175) (lf 6494019616045590200356) (lf 40133852274697)) (node (lf 1044931881915957412) (lf 8855391997673941401616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434513) (lf 1144014369366474806) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 738678308946083848) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593097067841052682) (lf 918841536971112478) (lf 9002812845468741419056) (lf 9961593097067841052682)) (node (lf 100067571941522) (lf 1008889885857677336) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511432038938879508502) (lf 1080977167783411776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 1062937482385784844) (lf 16443547861) (lf 16443547861))) (node (node (lf 5704458261) (lf 116559171977280) (lf 5704458261) (lf 5704458261)) (node (lf 17114325175) (lf 918821190502973470) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 950356287794053132) (lf 1827023) (lf 1827023)) (node (lf 141304358969585) (lf 747685508603494414) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8191075032088930599054) (lf 8855148803294062952464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560226109437932765320) (lf 9150666016837537234984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 140752454975524) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 1153051256911921172) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1098969579281874982) (lf 1138823)) (node (lf 1400995) (lf 1080943082922672144) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 113254932676652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 1099000916437008432) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187435657) (lf 107212047859728) (lf 1153019372147982372) (lf 110511187435657)) (node (lf 11879669927) (lf 756688303235072024) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353743) (lf 9372062982216054931510) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 8560172030501967134728) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898509) (lf 13086703660) (lf 8707800049377184710706) (lf 44531361898509)) (node (lf 105015642841239) (lf 9150512885654113337368) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 8855365006862502707272) (lf 5973385241) (lf 5973385241)) (node (lf 8121131113) (lf 8781397853597086302220) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546503) (lf 1008918479804039244) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 9371900839435329765406) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1004399483859370004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8781695092272004923406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 855781796473192498) (lf 4630618117)) (node (lf 12282290311) (lf 1008885487811117072) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465414) (lf 1144026463994478636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 140751649931332) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 8707655927592038826022) (lf 13624254603)) (node (lf 12819161231) (lf 954846689523761176) (lf 12819161231) (lf 12819161231)) (node (lf 8855446076609906966672) (lf 954876376337989690) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 6272532573176966791180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114908697059465) (lf 100066497396790) (lf 1153052359644790852) (lf 114908697059465)) (node (lf 8120623145) (lf 7379454321087469649950) (lf 8120623145) (lf 8120623145)) (node (lf 16711884953) (lf 9372062994310682837068) (lf 16711884953) (lf 16711884953)) (node (lf 2056435) (lf 8707655913298387664908) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 1080987068958376032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503794375) (lf 819747495453573160) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 116010423418930) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 7674584206371291693076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 1098992669026058320) (lf 2617368583)) (node (lf 7046766601) (lf 9371846788543219826704) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 954863182198292534) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 8707493781512778776584) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758505101) (lf 1080971123154092056) (lf 8707746001783609655338) (lf 13758505101)) (node (lf 35737416572945) (lf 900803493190123544) (lf 35737416572945) (lf 35737416572945)) (node (lf 972894631594852500) (lf 1008916274136809536) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638256168252850312) (lf 123158389325882) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564735) (lf 1144001175226777630) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 950352988990685192) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 8781587004781436207116) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805747853) (lf 7822104113566684741648) (lf 10805747853) (lf 10805747853)) (node (lf 114912455614661) (lf 1080956277062369320) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1004399484933111844) (lf 15369543845) (lf 15369543845)) (node (lf 3309873) (lf 1153018271562596372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 8707628904894762926116) (lf 79791760533807327459983364)) (node (lf 1044931881915941000) (lf 9150593946049359642640) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 7822338321638029361206) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 936836692550746120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87420906365063) (lf 1080953531370700830) (lf 7674728336952530599984) (lf 87420906365063)) (node (lf 417829) (lf 7527172385566955733016) (lf 417829) (lf 417829)) (node (lf 2023641) (lf 1080980466318344256) (lf 2023641) (lf 2023641)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 131952334995520) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028272) (lf 1116979577060065310) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1004407179904008204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018081) (lf 1044923084010487822) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140077751713934) (lf 756683906128085008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 100059853537324) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 950367284923760682) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 765702107344224292) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1044928582776586282) (lf 1204363)) (node (lf 92370051022980) (lf 819734301314039824) (lf 92370051022980) (lf 92370051022980)) (node (lf 130306155323595) (lf 136347495432236) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 950367285460631602) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379382255801213173892) (lf 918841536031588368) (lf 1153035864822644772) (lf 7379382255801213173892)) (node (lf 12819243175) (lf 7600815246673852039192) (lf 12819243175) (lf 12819243175)) (node (lf 132505178579145) (lf 116553870213178) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 8707800026287440527368) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175837705) (lf 13086752812) (lf 1153051258925187122) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 9150539907251877609496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 8855446071655795523656) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 7010528436916257636364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253401) (lf 1144026468625399884) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 9372062969021915398174) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1044951121959649300) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 765699907515662356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 140749435043890) (lf 11074084997)) (node (lf 26940786663461) (lf 918813493921579024) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644899552838074382) (lf 1144027563506122796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1062977069569114216) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 83567380529176) (lf 6567833617236861780010) (lf 11476885643)) (node (lf 1071961176731369638) (lf 1143997876691894296) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1745107) (lf 1144027563506122810) (lf 1745107) (lf 1745107)) (node (lf 141303419117745) (lf 8707502790911056789516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 97316510998665) (lf 954870335600754742) (lf 8781713142954398154832) (lf 97316510998665)) (node (lf 991297) (lf 8855193846986918133790) (lf 991297) (lf 991297)) (node (lf 680011) (lf 8855446074954330406990) (lf 680011) (lf 680011)) (node (lf 17249034477) (lf 7010564465713276665868) (lf 17249034477) (lf 17249034477))) (node (node (lf 2080595987) (lf 1117024662070427760) (lf 2080595987) (lf 2080595987)) (node (lf 8486430125394151096454) (lf 9371765736944066543656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 116012436684880) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1153012774004375572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1099005863165591656) (lf 13355786375)) (node (lf 97318121824393) (lf 8855355968876922372112) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412365) (lf 1144014369366425654) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 6493893499862860808200) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 17043571204107) (lf 89620801224734) (lf 8781713122063677227050) (lf 17043571204107)) (node (lf 11216124835161333661736) (lf 1008889885857628184) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729159) (lf 927853678659469376) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 738678309214519308) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 139646432993338) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 8855256897381701435422) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 950340894631034892) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8781713105571002810380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87971266199692) (lf 9371630615761105649680) (lf 87971266199692) (lf 87971266199692)) (node (lf 128106595147913) (lf 7822320299542938452008) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1004407181514620964) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 1153019371074240532) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 6567833613938326896676) (lf 92918464454791)) (node (lf 128654337392778) (lf 6198817661073102192664) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750363153) (lf 9371864823832450269238) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 140748226887688) (lf 17114718443) (lf 17114718443))) (node (node (lf 113810124972175) (lf 92369915838504) (lf 1153029268558086192) (lf 113810124972175)) (node (lf 7852154917) (lf 8855337958876459368472) (lf 7852154917) (lf 7852154917)) (node (lf 1728663) (lf 1117015860944044096) (lf 1728663) (lf 1728663)) (node (lf 113039213253971786519593014) (lf 7010501415318493364236) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14295408773) (lf 139646432968739) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 8265042151815214858270) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1062972117002059788) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 8707601871202370748430) (lf 3162371) (lf 3162371))) (node (node (lf 88521357598865) (lf 7822176171160722800656) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772262603) (lf 1008906378532012076) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 1071972721200316458) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457353) (lf 882795697656070180) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 1098968479770247204) (lf 90119)) (node (lf 15100813457) (lf 819734300642869264) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 116553870164012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 950363986791481392) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84122371432581) (lf 3539327) (lf 8781442902787499622436) (lf 84122371432581)) (node (lf 59926403964965) (lf 7526983234382605828120) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858317001) (lf 9150539923744552026166) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 8707628889501600137224) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480967) (lf 918841537642201128) (lf 1153035865627951152) (lf 10671480967)) (node (lf 7852040213) (lf 8265060162915189489688) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 7600977402648716738632) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 9002749775282748817420) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 927851487487967304) (lf 3691241495) (lf 3691241495)) (node (lf 46734143692805) (lf 8265060166213724373022) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214564909264) (lf 122606285078542) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 7674638246268285353998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 882802294725836848) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 8264961079325340647440) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1062963875027697860) (lf 1008916274136809516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052579047833768) (lf 140751649783858) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1153051257985663012) (lf 1138699)) (node (lf 16040468623) (lf 9371702677753190219800) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353737) (lf 927851479636181050) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 8781713103371979554824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10035389090457605750796) (lf 123156241842220) (lf 1153052359242137662) (lf 10035389090457605750796)) (node (lf 532535) (lf 9150666008041444212760) (lf 532535) (lf 532535)) (node (lf 16711885013) (lf 8265096220299510841420) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186392) (lf 8781415867995595816972) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88520954912905) (lf 1117005968225271886) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670170696942895236) (lf 918826688060948520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 116009483894820) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 1044923084413141012) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 936856485370658884) (lf 11074183301)) (node (lf 2751782921) (lf 1116971880478670864) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967695) (lf 1117015860944044076) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 140753864745076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 927831143637172248) (lf 8781442906086034505770) (lf 42334217707533)) (node (lf 1450033) (lf 7600878297068635340824) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1117015860944044090) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 6272559594774731063308) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114909770817673) (lf 1144021519950659638) (lf 9003074085033454960744) (lf 114909770817673)) (node (lf 8120705065) (lf 86865713922078) (lf 8120705065) (lf 8120705065)) (node (lf 104576584825608356753915930) (lf 9372062998708729348180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105589) (lf 8707718963693170966540) (lf 2105589) (lf 2105589))) (node (node (lf 10671579283) (lf 684626311150501904) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 1116985074618155048) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 17181597856) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 8707628896098669903892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852209159) (lf 3482023) (lf 140753864228980) (lf 40133852209159)) (node (lf 128104447385737) (lf 8855364976076177129488) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523123217) (lf 1008906378532094006) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541573198) (lf 7674512142180183867400) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 43432789794827) (lf 89620801388574) (lf 7674647272159237783600) (lf 43432789794827)) (node (lf 131953274978448) (lf 918817891968090136) (lf 131953274978448) (lf 131953274978448)) (node (lf 974919) (lf 1144026463994478656) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 882793497290637324) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677893651) (lf 112163272884288) (lf 1677893651) (lf 1677893651)) (node (lf 69823216705567) (lf 1116979577060016158) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1004392886252634124) (lf 1040479) (lf 1040479)) (node (lf 17249067257) (lf 7674512145478718750734) (lf 17249067257) (lf 17249067257))) (node (node (lf 10551960982613777367054) (lf 711647910256951312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 9150539916047970631720) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1098994318561935396) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 9002947938064399990804) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 801732003874881574) (lf 1204357)) (node (lf 352291) (lf 927820693310373904) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 139646432919596) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 1004417077924724784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187370117) (lf 878285499884830736) (lf 7674647265562168016932) (lf 110511187370117)) (node (lf 59926672416781) (lf 8855148807692109463576) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 9371954895824997842998) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 8781442887394336833544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 100066497314860) (lf 1153051258790969392) (lf 1187857)) (node (lf 7986470967) (lf 7822347312344609701912) (lf 7986470967) (lf 7986470967)) (node (lf 6510288981) (lf 9150503904843137646664) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 7231871351402665394188) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 1144024269602144328) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115941660810297348) (lf 8855364983772758523934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397715736690848) (lf 950350790772703252) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211529) (lf 8707800029585975410702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1071953479075741744) (lf 4630585349)) (node (lf 15503532199) (lf 900799095143612432) (lf 15503532199) (lf 15503532199)) (node (lf 1062963875027648652) (lf 1008918473160097836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315742763) (lf 140752455188542) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 878288798956634136) (lf 6567833615037838524454) (lf 9597722763)) (node (lf 12819193999) (lf 900803493190008856) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906966728) (lf 1008918473160097850) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 5460875833932270125068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015053) (lf 136352529055788) (lf 1153035866970128452) (lf 97316511015053)) (node (lf 4362526761) (lf 6715371534432717832222) (lf 4362526761) (lf 4362526761)) (node (lf 15101272217) (lf 8855446073854818779212) (lf 15101272217) (lf 15101272217)) (node (lf 8255332411) (lf 7010555458514021908492) (lf 8255332411) (lf 8255332411))) (node (node (lf 720660063086346376) (lf 1080980471888609364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6912860231) (lf 1080956277062205480) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 122606956314666) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 6272631656766815633428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 140750643003460) (lf 1006706695)) (node (lf 2751766537) (lf 8265042144118633463824) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125297862) (lf 1144050653250650156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 6272523563778688778248) (lf 16175177957) (lf 16175177957))) (node (node (lf 112709673787531) (lf 1080947480969109528) (lf 9002812842170206535722) (lf 112709673787531)) (node (lf 35737416605713) (lf 9150404799263056248856) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 918844280247222336) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674566190327676371080) (lf 112163272884282) (lf 1153055660864077932) (lf 7674566190327676371080)) (node (lf 11585104751532957909034) (lf 1008893184392396830) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728715) (lf 9372063014101892137072) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 8781532961585907662860) (lf 2089087) (lf 2089087))) (node (node (lf 1319067) (lf 7379382255796850196496) (lf 1319067) (lf 1319067)) (node (lf 99135164195684672269221896) (lf 927833887450071080) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1004396186398179364) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 7674638249566820237332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 6567806592340562624548) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 9150539902853831098384) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750395977) (lf 7527172402059630149686) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 747685508200841224) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87420906365067) (lf 927848736225869854) (lf 1153019372953288752) (lf 87420906365067)) (node (lf 133053122240674) (lf 1080947480969347096) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777875) (lf 1117005965339246656) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 1071944681640542220) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5704425477) (lf 116561319460928) (lf 5704425477) (lf 5704425477)) (node (lf 140200551833759) (lf 927828389891932190) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 950357387305697292) (lf 2089183) (lf 2089183)) (node (lf 141304358969569) (lf 765699907113009166) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8191210140627843104918) (lf 9150296708473952649232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262138234951729288) (lf 9372026945722454507560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 950352991003951142) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1153052356423565332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 792727003643379754) (lf 1204359)) (node (lf 1466531) (lf 1116971880478507024) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 116553870213164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 140751649767472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261177481) (lf 89619861864464) (lf 8707718976887310499876) (lf 110512261177481)) (node (lf 12819243179) (lf 6715371531134182948888) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573265) (lf 109955995140154) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 8707745983091911983112) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 26939175854089) (lf 4295327779) (lf 9002947954557074407474) (lf 26939175854089)) (node (lf 135802505322675) (lf 9371873814539030609944) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 9150512912042392404040) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 9002758782482003574796) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 1080976073842098252) (lf 12282224791) (lf 12282224791)) (node (lf 112713432342661) (lf 8855446048566051340318) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 950363984912433172) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1153049057485979662) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 936846589766008882) (lf 4630683653)) (node (lf 15503646887) (lf 1116971880478621712) (lf 15503646887) (lf 15503646887)) (node (lf 100948774286038799349235726) (lf 954876376337989676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 1062965524495695952) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403045515) (lf 107212584730648) (lf 8707745999584586399782) (lf 10403045515)) (node (lf 16040386703) (lf 1008889885857513496) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609906933904) (lf 1008919572671742010) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 6493893502061884063756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 97317584773263) (lf 107214598045750) (lf 1153055658179723332) (lf 97317584773263)) (node (lf 8120623129) (lf 7527028273677414498334) (lf 8120623129) (lf 8120623129)) (node (lf 761931) (lf 8855392031758801862734) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 8781442889593360089100) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134344) (lf 1117015865977405536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13490512007) (lf 7822239234749645635624) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 116011228725310) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8707601874500905631764) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 140751448309840) (lf 4764852231)) (node (lf 97318121824421) (lf 7600977371862391160848) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092016033906830) (lf 1008906378532044854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 8781280757807751200776) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13758472325) (lf 1116999920173121560) (lf 8707800044979138199594) (lf 13758472325)) (node (lf 62126769446953) (lf 918817891968040984) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109332) (lf 1080973869248479296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 8781316788803793485836) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 131954482479162) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356244535) (lf 819741997492781086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 792708306778325000) (lf 1663131) (lf 1663131)) (node (lf 14093884494345342271550) (lf 9002947933666353479692) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1319061) (lf 8264825971336519286800) (lf 1319061) (lf 1319061)) (node (lf 128106595147973) (lf 1116985074618204200) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 950357388916310052) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 7674647256766074994708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 8781415881189735350308) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 8265060179407863906358) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 1044923083607834632) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956871) (lf 1080971123556745246) (lf 8560172052492199690288) (lf 9731956871)) (node (lf 417813) (lf 7600959361861928157208) (lf 417813) (lf 417813)) (node (lf 1777815) (lf 1117009263874179136) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 6272631652368769122316) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268876933) (lf 131954482479168) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 1144001175226941470) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 950367282910494732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248952545) (lf 1062937482520002574) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805829785) (lf 756683906530738192) (lf 10805829785) (lf 10805829785)) (node (lf 5302231115) (lf 918834384642424876) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1004417077522071594) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375433) (lf 792723705108496420) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1062942981286101034) (lf 1335435)) (node (lf 125355601207458) (lf 7379517363785671557136) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912724082829) (lf 139646432968748) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1044951123972915250) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454313395251101828) (lf 927848735286345744) (lf 9003056033251550101540) (lf 7379454313395251101828)) (node (lf 11879637135) (lf 7822176175558769311768) (lf 11879637135) (lf 11879637135)) (node (lf 114912724066449) (lf 123151745286202) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312604388730732592) (lf 9002947931467330224136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44531361882121) (lf 112161125400620) (lf 1153055656971763762) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 9371900836136794882072) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 9372062992111659581512) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 7231889365801174908940) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677910025) (lf 954876381639639118) (lf 1677910025) (lf 1677910025)) (node (lf 117111747289221) (lf 819747494782402600) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1062965520469164052) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 792721505279934484) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 1062953976402378814) (lf 13221568645)) (node (lf 2751782949) (lf 927820693310537744) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 1008922871206674476) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 1099008065611399276) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 107212584779800) (lf 7010555475006696325162) (lf 13624500363)) (node (lf 1071953479747289230) (lf 819738698957897752) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 1080980466318344250) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 8781289767206029213708) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 1008913531129298998) (lf 9003074071839315427408) (lf 114908697043081)) (node (lf 335897) (lf 9150341752166807830558) (lf 335897) (lf 335897)) (node (lf 1007699) (lf 9150666037728258162766) (lf 1007699) (lf 1007699)) (node (lf 2105595) (lf 8707664920497642422284) (lf 2105595) (lf 2105595))) (node (node (lf 3959676955) (lf 1144046259834699888) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 92363272175656) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 127557510103144) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 6494019607249497178132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 140753058922600) (lf 13355835527)) (node (lf 128104984289447) (lf 9150503874056812068880) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843434573) (lf 900819985864589366) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 8707502788712033533960) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43431850270731) (lf 107212987269150) (lf 9003074050948594499626) (lf 43431850270731)) (node (lf 11879653521) (lf 1080947480969297944) (lf 11879653521) (lf 11879653521)) (node (lf 974937) (lf 954875276826345536) (lf 974937) (lf 974937)) (node (lf 7852564565) (lf 747685508469276684) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 139651063988282) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 9371765731446508404766) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 1004384090159480844) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 9003074034455920082956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 7822338313941447966760) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 950373881590972452) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1153025968144105492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 7010555471708161441828) (lf 110510650499207)) (node (lf 26941055131685) (lf 711652306961285144) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 7822347328837284118582) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 7674584199774221926408) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 107213658357800) (lf 8560226095687728234544) (lf 13892722831)) (node (lf 7852154901) (lf 9150485864056349065240) (lf 7852154901) (lf 7852154901)) (node (lf 1827015) (lf 1144037459110920256) (lf 1827015) (lf 1827015)) (node (lf 16712130803) (lf 7674584201973245181964) (lf 16712130803) (lf 16712130803))) (node (node (lf 954846693886673028) (lf 139648916504640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 1098994316951322636) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195139) (lf 6494019603950962294798) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954585) (lf 8264898028930557345808) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980235) (lf 1116992771199516716) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1098994318964588586) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539273) (lf 936838893184614436) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 140748495519780) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 79168729874448) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679437) (lf 123151745237036) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 950367285326413872) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92918464454789) (lf 107212584542232) (lf 9002803831672416895012) (lf 92918464454789)) (node (lf 59926403964941) (lf 7600770210677578252312) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 9371900852629469298742) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 9002776794681489833992) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955783) (lf 1008913530189774888) (lf 9003056039848619868208) (lf 113810124955783)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 7822338331533634011208) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 1153011673955860492) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 9150503881753393463326) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 116009215361044) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 8707655914397899292686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3490135) (lf 936845490254381104) (lf 1089541)) (node (lf 10847144904496058220550) (lf 8855256889685120040976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 936861435992506508) (lf 1080973869248479276) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052578913616040) (lf 140752455090226) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1153055656032239652) (lf 1006739467)) (node (lf 12819194023) (lf 819738698689380376) (lf 12819194023) (lf 12819194023)) (node (lf 123709085524113) (lf 1117002666804314170) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 9003074032256896827400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090457605750792) (lf 123158389325868) (lf 1153055657777070142) (lf 10035389090457605750792)) (node (lf 450601) (lf 9372026936926361485336) (lf 450601) (lf 450601)) (node (lf 14564368537) (lf 8855392030659290234956) (lf 14564368537) (lf 14564368537)) (node (lf 1153058410180968664) (lf 9002776796880513089548) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 119307817394325) (lf 1117005970372755534) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412670172895966150788) (lf 927833887449907240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 122606553661476) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1062937482922655764) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1044942876427747396) (lf 13221666949)) (node (lf 7046766631) (lf 1143993478645547024) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717255) (lf 1144037459110920236) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 5239505895649074839560) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797105876965343236) (lf 927848735823216664) (lf 9002803834970951778346) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 7822239225953552613400) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 1144037459110920250) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 6493920523659648335884) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114910844559497) (lf 10939269178) (lf 1153051262549065832) (lf 114910844559497)) (node (lf 8120705049) (lf 900806791724892190) (lf 8120705049) (lf 8120705049)) (node (lf 1827027) (lf 9150666047623862812768) (lf 1827027) (lf 1827027)) (node (lf 2105581) (lf 9002866868873060663308) (lf 2105581) (lf 2105581))) (node (node (lf 10671579275) (lf 6715299469142098378768) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 1144006672785031208) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 17181696160) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 9002776801278559600660) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209157) (lf 3506545) (lf 8707610890496253411364) (lf 40133852209157)) (node (lf 128104984289417) (lf 9150512881256066826256) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 1080963973643763766) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 8707529810309797806088) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 43432789794823) (lf 107212987432990) (lf 8560090987698906873904) (lf 43432789794823)) (node (lf 1466419) (lf 927825091357048856) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 954876376337989696) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 936836692819181580) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074131) (lf 113260637044800) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216672799) (lf 1144001175226892318) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 1004396184787566604) (lf 778271) (lf 778271)) (node (lf 17249067249) (lf 1153002877996924942) (lf 17249067249) (lf 17249067249))) (node (node (lf 86441664369572064459407374) (lf 7822131135164449013776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 8855446054063609479208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1099000915631702052) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 1153049057888632852) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1044926383753330726) (lf 1335429)) (node (lf 1351843) (lf 954842291477250064) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 109955995140140) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 1062965522348212272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110512261111941) (lf 878288798419763216) (lf 8707664933691781955620) (lf 110512261111941)) (node (lf 59926403915789) (lf 9150296712871999160344) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595529) (lf 9150666024534118629430) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 1153018270757289992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 107214597963820) (lf 1153055656837546032) (lf 9346855575561)) (node (lf 34638307680295) (lf 8265069170114444247064) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 7822347338732888768584) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 7674593209172499939340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546515) (lf 927853686511222860) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 9150512888952648220702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 950352989795991572) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8781587005880947834894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1098975076840013872) (lf 1409392645)) (node (lf 100616656707719) (lf 927820693310488592) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1080976068271767596) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 950373883738456132) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 89620398571544) (lf 7674638259462424887334) (lf 10403029131)) (node (lf 16040583339) (lf 918817891967926296) (lf 16040583339) (lf 16040583339)) (node (lf 8265082710607389065360) (lf 1117004865827602490) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347153) (lf 6051171644292049518604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88520417992841) (lf 139651063988268) (lf 1153049061109858372) (lf 88520417992841)) (node (lf 4362526745) (lf 756691602709479454) (lf 4362526745) (lf 4362526745)) (node (lf 16711885001) (lf 9150593979034708475980) (lf 16711885001) (lf 16711885001)) (node (lf 8255266875) (lf 7231916387398939181068) (lf 8255266875) (lf 8255266875))) (node (node (lf 7969714099905612644488) (lf 1117009268907638868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302181895) (lf 1116985074618040360) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 116010289201200) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 6493992585651732906004) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 1044949473497514064) (lf 2617319431)) (node (lf 7046766629) (lf 8855337954478412857360) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 100059853570102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 6493884492663606050824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472331) (lf 1080953530968047640) (lf 1153019372550635562) (lf 13758472331)) (node (lf 62126769446957) (lf 9371765728147973521432) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 927851479636181056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 7674512144379207122956) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638247921714299016) (lf 113262784528442) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11585104751532957909018) (lf 1080950779504066590) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 950340894362599432) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 9002893890470824935436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269909) (lf 7526956208386795044880) (lf 1269909) (lf 1269909)) (node (lf 99135754527527676485877768) (lf 954855485616947240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 792723699941113892) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 8707655917696434176020) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 7010528450110397169700) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 9371900831738748370960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843418185) (lf 8855337975369133785142) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 765699906710355976) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731956875) (lf 954870333990141982) (lf 8707718983484380266544) (lf 9731956875)) (node (lf 1089971177395601554) (lf 1116976278525181976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1144027563506122816) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1098966279404814348) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 123156241842240) (lf 10268876947) (lf 10268876947)) (node (lf 17114325151) (lf 954849988058808350) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1004400582834143244) (lf 1826975) (lf 1826975)) (node (lf 141304358904033) (lf 792721504877281294) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191210140627843104910) (lf 9371657637358869921808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769480) (lf 9372062974519473537064) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642343) (lf 1004399485067329574) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 1153055654958497812) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 801734202898137130) (lf 1335431)) (node (lf 1351717) (lf 1143993478645383184) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 123151745286188) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 140752455073840) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261243017) (lf 107212047908880) (lf 8707800041680603316260) (lf 110512261243017)) (node (lf 11879669903) (lf 756688304174596120) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595473) (lf 112155286831162) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225344864161882050265136) (lf 1153029265873731592) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44531361898505) (lf 10939269164) (lf 1153035865762168882) (lf 44531361898505)) (node (lf 135801968418983) (lf 8265096191712208519192) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 9371873840927309676616) (lf 8120967257) (lf 8120967257)) (node (lf 141303956300009) (lf 6494019602851450667020) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 1117004870861127756) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 9150666011339979096094) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 950367283447365652) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 738678309751390228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 1062947379332612146) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1143993478645497872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1008919572671741996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1062972121565462608) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 83567178965016) (lf 8707800042780114944038) (lf 11476787339)) (node (lf 16040583311) (lf 1080947480969183256) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609772716176) (lf 1080977167783411770) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314353) (lf 7231763265011608305676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 114909770817679) (lf 927841589735833654) (lf 8707908152260916215888) (lf 114909770817679)) (node (lf 532521) (lf 7822176178857304195102) (lf 532521) (lf 532521)) (node (lf 1007709) (lf 9150539936938691559502) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 9002803818478277361676) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711117960) (lf 1144037463741677664) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15503843527) (lf 8264961092519480180776) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 122608298491966) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 9002749779680795328532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 1062977066146562152) (lf 9597689991)) (node (lf 92919941079177) (lf 7822338300747308433424) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1080963973643714614) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 9002641686692668473352) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 1144021517937393688) (lf 9002947950159027896362) (lf 918813498284261508)) (node (lf 62125695639569) (lf 927825091356999704) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 1117002666804314176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131123) (lf 9002677717688710758412) (lf 8121131123) (lf 8121131123))) (node (node (lf 3422724115) (lf 136352529055802) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244511) (lf 819741997895434270) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 950357387037261832) (lf 2056347) (lf 2056347)) (node (lf 115457101795695841518534718) (lf 1153035863212032012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1319053) (lf 8855121781696298680336) (lf 1319053) (lf 1319053)) (node (lf 110514274869385) (lf 1144006672785080360) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1004400584444756004) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 8707664924895688933396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 9002776810074652622884) (lf 79791760605869319544422404)) (node (lf 10994736873683535806474) (lf 9372026932528314974224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418129) (lf 8855355989767643299894) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 1062937482117349384) (lf 16175194319) (lf 16175194319))) (node (node (lf 113809185431687) (lf 1116999920575774750) (lf 8707746005082144538672) (lf 113809185431687)) (node (lf 958515) (lf 7822320290746845429784) (lf 958515) (lf 958515)) (node (lf 1728711) (lf 1144030862041055296) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 6493992581253686394892) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295441557) (lf 136350381572160) (lf 14295441557) (lf 14295441557)) (node (lf 565315) (lf 7527172388865490616350) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 950373879980359692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956250849) (lf 6272631653468280750094) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10805829777) (lf 7527028265980833103888) (lf 10805829777) (lf 10805829777)) (node (lf 7181295691) (lf 927841584031383596) (lf 7181295691) (lf 7181295691)) (node (lf 66527500509225) (lf 1044951123436044330) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408201) (lf 801730904363253796) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1098971778305130538) (lf 1597579)) (node (lf 1026913085091496068) (lf 7527091316375616405520) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130305886871749) (lf 918844280247222316) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063144) (lf 1062965522482430002) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793297612932) (lf 954852740864573456) (lf 1153049058962374692) (lf 7379454317793297612932)) (node (lf 16040468647) (lf 8264898033328603856920) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353741) (lf 131948912050234) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1153035862943596552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398541) (lf 113260637044780) (lf 1153029269497610302) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 8855446045267516456984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 7822347340931912024140) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315284712) (lf 7674611223571009454092) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677893641) (lf 954876383787122766) (lf 1677893641) (lf 1677893641)) (node (lf 8412670172896167502018) (lf 92362869407784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 801728704534691860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 1071961175657136190) (lf 10000375941)) (node (lf 22542605918217) (lf 954842291477413904) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 1117009263874179116) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 140753327775852) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7231916403891613597738) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 819738699360550936) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1990867) (lf 1117009263874179130) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 720657313635139596) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 114909770817677) (lf 1080963977066709046) (lf 1153051260938453072) (lf 114909770817677)) (node (lf 991273) (lf 9371702681051725103134) (lf 991273) (lf 991273)) (node (lf 1007691) (lf 9372062995410194464846) (lf 1007691) (lf 1007691)) (node (lf 2056437) (lf 9002812825677532119052) (lf 2056437) (lf 2056437))) (node (node (lf 1302683) (lf 1144050657881211000) (lf 1302683) (lf 1302683)) (node (lf 57729259987013) (lf 918826688061063208) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 129756533358700) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 6567806583544469602324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 1071986464424575084) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 9371864802941729341456) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523155985) (lf 918834384642506806) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 1152999579059339272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 17043571204103) (lf 819744752982736926) (lf 1153051258388316202) (lf 17043571204103)) (node (lf 16174686377) (lf 1116976278525132824) (lf 16174686377) (lf 16174686377)) (node (lf 729111) (lf 1008918473160097856) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 765699906978791436) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 109962102112320) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 86865714036766) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 116009215295500) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1153051256375050252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 711647908914774032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455598217) (lf 8855355982071061905448) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1004417077119418404) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1153029266679037972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 7674638258362913259556) (lf 92919001325703)) (node (lf 26941055131661) (lf 711652307900809240) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 8855364996966898057270) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 1153011673687425032) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671480971) (lf 107213658472488) (lf 8707800048277673082928) (lf 10671480971)) (node (lf 303125) (lf 9371846792941266337816) (lf 303125) (lf 303125)) (node (lf 2023647) (lf 1117024657037197376) (lf 2023647) (lf 2023647)) (node (lf 17114800375) (lf 8560027917512914272268) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 139646432993344) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9150485867354883948574) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1099000914021089292) (lf 123709622460577) (lf 123709622460577)) (node (lf 3252619) (lf 7674611224670521081870) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954577) (lf 8855193839290336739344) (lf 123705863954577) (lf 123705863954577)) (node (lf 15772278987) (lf 1144014369366392876) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 140751649718314) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 1044925284241702948) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 1106053) (lf 3359055) (lf 765703206855852070) (lf 1106053)) (node (lf 1008894837821472912) (lf 79169132527632) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928820162629) (lf 131948912001068) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 1004410480854859824) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110510650499205) (lf 13086703651) (lf 1153018272636338212) (lf 110510650499205)) (node (lf 26941055082509) (lf 7822131139562495524888) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 8855446061760190873654) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 6567833598545164107784) (lf 1974385) (lf 1974385))) (node (node (lf 13892837519) (lf 1116999921246863400) (lf 8781713125362212110384) (lf 13892837519)) (node (lf 3691405351) (lf 9150503878454858579992) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 6272640659568023879692) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 1080973874818842696) (lf 10671562903) (lf 10671562903)) (node (lf 46734412128261) (lf 9371864810638310735902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564909216) (lf 950349691261059092) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3547567) (lf 7674728318260832927758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539287) (lf 1044931881311469616) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 9150404794865009737744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 1117002666804314156) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1925227) (lf 1062972120357503038) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 1144021517400522768) (lf 6494019617145101828134) (lf 2885787659)) (node (lf 11476983951) (lf 83566776385560) (lf 11476983951) (lf 11476983951)) (node (lf 132505178546321) (lf 1144024264971190330) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 1153052355618258952) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10035389090457605734408) (lf 131952334995500) (lf 8560226106682844512324) (lf 10035389090457605734408)) (node (lf 450585) (lf 9372062965723380514840) (lf 450585) (lf 450585)) (node (lf 15101272265) (lf 9150539935839179931724) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 1153014972490792972) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 1144027568137027662) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630279) (lf 954855485616783400) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 116009618112550) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 1098966279941685268) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 1062957274937262148) (lf 13221798021)) (node (lf 57727112241161) (lf 7527172381168909221904) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 1117024657037197356) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 5460866824533992112136) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000834017446539126980612) (lf 954870333587488792) (lf 1153018273038991402) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 8264961083723387158552) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 1144046255204073530) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 114910844690577) (lf 13086752826) (lf 1153052362060709992) (lf 114910844690577)) (node (lf 8120508441) (lf 918821190502809630) (lf 8120508441) (lf 8120508441)) (node (lf 2056415) (lf 9372026976508780085344) (lf 2056415) (lf 2056415)) (node (lf 2007277) (lf 1153025967607234572) (lf 2007277) (lf 2007277))) (node (node (lf 10805797013) (lf 684626312090026000) (lf 10805797013) (lf 10805797013)) (node (lf 57729796874249) (lf 900812289283194920) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1004393987374891044) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1153014973027663892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 1153012775078117412) (lf 22541666230281)) (node (lf 792726454291169416) (lf 8265096187314162008080) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412305) (lf 1116992771199598646) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 1153002877594271752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593089371192508422) (lf 900827138461597726) (lf 8707664940288851722288) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 954846689523925016) (lf 3959873587) (lf 3959873587)) (node (lf 974871) (lf 1008919572671742016) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 1044923083876270092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704425491) (lf 113262784528448) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 900806791725056030) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 792710505801580556) (lf 1843423) (lf 1843423)) (node (lf 17249067233) (lf 738678309348737038) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014166282383) (lf 8264852992934283558928) (lf 105014166282383) (lf 105014166282383)) (node (lf 7969930299079227113608) (lf 9150593959243499175976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 140751649669156) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 9003074038853966594068) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1062940782262845478) (lf 1597573)) (node (lf 1368227) (lf 1008885487811002384) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 112155286831148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 1098994319367241776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001391241) (lf 878301992559493136) (lf 9002812838871671652388) (lf 92919001391241)) (node (lf 11068532859376786292772) (lf 9371657641756916432920) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858284177) (lf 9372026953419035902006) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 7674647250169005228040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854093) (lf 10939220012) (lf 7674701316454277955634) (lf 26939175854093)) (node (lf 105015642841255) (lf 8855364980474223640600) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 8265069196502723313736) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 8707610877302113878028) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 954875284275494988) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 8855392005370522796062) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 950356288330924052) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 1153035863346249742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 140749300826160) (lf 2483134469)) (node (lf 127004935774343) (lf 954842291477364752) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806735) (lf 1117004865827602476) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 1062965523690389572) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 107212584615960) (lf 8560081975002093977638) (lf 11476770955)) (node (lf 16040419471) (lf 927825091356885016) (lf 16040419471) (lf 16040419471)) (node (lf 8855378520966094717072) (lf 1144026463994478650) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347121) (lf 6124958620587021942796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 97316511015049) (lf 107214597996598) (lf 8781713136357328388164) (lf 97316511015049)) (node (lf 8120705079) (lf 756691603112132638) (lf 8120705079) (lf 8120705079)) (node (lf 14564270233) (lf 9371954907919625748556) (lf 14564270233) (lf 14564270233)) (node (lf 2089211) (lf 7674638245168773726220) (lf 2089211) (lf 2089211))) (node (node (lf 972865490711134356) (lf 1144030866671910996) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13893181639) (lf 1144006672784916520) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 122607358967856) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 6567779561946705330196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1062963872007028816) (lf 1543626759)) (node (lf 3288670217) (lf 9150485859658302554128) (lf 3288670217) (lf 3288670217)) (node (lf 8781650092566125297806) (lf 927841584031416374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 7231754255613330292744) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940485) (lf 1080947480969371672) (lf 8707718980185845383210) (lf 9731940485)) (node (lf 62125695672337) (lf 83567179153432) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070630109380) (lf 954873077803057216) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 8559955859918876213260) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850316) (lf 116561319460922) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751532957843482) (lf 1116979577059901470) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 116009215262728) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 8707800028486463782924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269901) (lf 7600743184681767469072) (lf 1269901) (lf 1269901)) (node (lf 99135754527527676485861384) (lf 1008898681950699560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 950356289404665892) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 9002803822876323872788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 7674611236765148987428) (lf 79790579942186610048679940)) (node (lf 1044931881915957384) (lf 8855446040869469945872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388905489) (lf 9150485880549023481910) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 792721504474628104) (lf 16175194343) (lf 16175194343))) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 1153025970023153712) (lf 113809185431691)) (node (lf 133052920774802) (lf 1143997876692058136) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777863) (lf 1008922871206674496) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 140748226920460) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 123158389325888) (lf 117108257235091) (lf 117108257235091)) (node (lf 139650796011678) (lf 1080950779504230430) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843297) (lf 950363984375562252) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 801728704132038670) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627843072142) (lf 756683905188560912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443753096) (lf 100059450884140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 950357389318963242) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 747687708834709540) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 882798996190953514) (lf 1597575)) (node (lf 3020234789) (lf 819734300911386640) (lf 3020234789) (lf 3020234789)) (node (lf 114912724082885) (lf 131948912050220) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 950363986925699122) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6198790635083801870468) (lf 900827137522073616) (lf 9002947946860493013028) (lf 6198790635083801870468)) (node (lf 16040468651) (lf 756688304577249304) (lf 16040468651) (lf 16040468651)) (node (lf 123709085556937) (lf 113254932676666) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 8560226073697495678984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398543) (lf 4496818220) (lf 9003074055346641010738) (lf 44533509398543)) (node (lf 855784546461073558) (lf 8855392002071987912728) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 9150539933640156676168) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 6567806579146423091212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6715326495144419672198) (lf 1144026466477916236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111478853765) (lf 9372026940224896368670) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1004417076045676564) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 747685509006147604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 1098976176351641650) (lf 10000343173)) (node (lf 1384489) (lf 900799095143661584) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1117005965339246636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 1099000918584492112) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 89620398735384) (lf 1153055656166457382) (lf 13624270987)) (node (lf 855780697633505422) (lf 1116976278525018136) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 696403) (lf 1117005965339246650) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 7674485122781442850828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114910844559503) (lf 927848737836482614) (lf 8781695128555888640080) (lf 114910844559503)) (node (lf 532505) (lf 8264898036627138740254) (lf 532505) (lf 532505)) (node (lf 761883) (lf 9371900865823608832078) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 1153018271025725452) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 9150404808059149271080) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 116011631378500) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 1153011674492731412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 1071984265401319528) (lf 11208302727)) (node (lf 128104447402149) (lf 8265060158517142978576) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 1116992771199549494) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 1152998479547695112) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171471) (lf 878294296917508126) (lf 9003056036550084984874) (lf 1171471)) (node (lf 62126769446929) (lf 954846689523875864) (lf 62126769446929) (lf 62126769446929)) (node (lf 729171) (lf 1144024264971190336) (lf 729171) (lf 729171)) (node (lf 7852679253) (lf 1153002877862707212) (lf 7852679253) (lf 7852679253))) (node (node (lf 10403094675) (lf 139646432919587) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 7527091324072197799966) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126021966727823514) (lf 1062965519663857672) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 141304358985975) (lf 9003056020057410568204) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1220749) (lf 9150269686876188377104) (lf 1220749) (lf 1220749)) (node (lf 114912455614601) (lf 7527172394363048755240) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 950363985986175012) (lf 7986864231) (lf 7986864231)) (node (lf 3473723) (lf 9002812830075578630164) (lf 3473723) (lf 3473723)))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 1153014974101405732) (lf 84122371432583)) (node (lf 15771984011) (lf 9372062961325334003728) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192777) (lf 9150503894947532996662) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1098966279136378888) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671497359) (lf 1144021518340046878) (lf 8781532981377116962864) (lf 10671497359)) (node (lf 3422855189) (lf 8265042148516679974936) (lf 3422855189) (lf 3422855189)) (node (lf 2023635) (lf 1080987063388209216) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 6567779557548658819084) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235077) (lf 136352529055808) (lf 117108257235077) (lf 117108257235077)) (node (lf 1614019) (lf 7600959365160463040542) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 1062965519932293132) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564758855909600) (lf 6493992582353198022670) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 15100813471) (lf 7600815242275805528080) (lf 15100813471) (lf 15100813471)) (node (lf 13893214411) (lf 954863182198259756) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820872) (lf 1062972119015325738) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424585) (lf 855774099891798052) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 140748898172970) (lf 1335443)) (node (lf 1026913085091496068) (lf 7600878292670588829712) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 927851479636181036) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1098994319501459506) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399558) (lf 954870333050617872) (lf 8781713118765142343716) (lf 7379454317793767399558)) (node (lf 12819243151) (lf 8855193843688383250456) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556881) (lf 136347495432250) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 8781695088973470040072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398537) (lf 116559171977260) (lf 8781587032269226901566) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 9150593950447406153752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 8265069198701746569292) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315284696) (lf 8560054939110678544396) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573011789929414664) (lf 1008919579315667022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7822338331541218279556) (lf 92363272060968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 140751649538068) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 882793497827508244) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 1098982773421408318) (lf 11074117765)) (node (lf 3288670247) (lf 1008885487811166224) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300559) (lf 1144030862041055276) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 140753327874156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 918823944382414872) (lf 7674638261661448142890) (lf 1155085)) (node (lf 1071961176731336846) (lf 7379517368183718068248) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728659) (lf 1144030862041055290) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 6051198665889813790732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559501) (lf 1080971125167358006) (lf 1153052360450097232) (lf 114910844559501)) (node (lf 991257) (lf 819741997224263710) (lf 991257) (lf 991257)) (node (lf 614427) (lf 9150593983432754987092) (lf 614427) (lf 614427)) (node (lf 2056429) (lf 1153019370537369612) (lf 2056429) (lf 2056429))) (node (node (lf 1269907) (lf 5829855753602429288464) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 927833887450021928) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 129757338665068) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 7231889370199221420052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1099008062188847212) (lf 1122313)) (node (lf 97318121808009) (lf 7822347307946563190800) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412361) (lf 927841584031465526) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 720657313366704136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43431850270727) (lf 878301993499017246) (lf 1153055656434892842) (lf 43431850270727)) (node (lf 16174686353) (lf 1143997876692008984) (lf 16174686353) (lf 16174686353)) (node (lf 680007) (lf 1080976068271767616) (lf 680007) (lf 680007)) (node (lf 136905641320661) (lf 792721504743063564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 109964249595968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148511) (lf 918821190502924318) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 122606285062156) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 9003083041655174840332) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 6715326490739862650896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906181) (lf 9150503887250951602216) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1062965521542905892) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 8707800032884510294036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370119) (lf 3473791) (lf 8560081973902582349860) (lf 110511187370119)) (node (lf 59926672416811) (lf 711652308303462424) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553901283135817486237712) (lf 9150512902146787754038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 1153012773199069192) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 92369916002344) (lf 8781587024572645507120) (lf 113810124955787)) (node (lf 958501) (lf 7600977376260437671960) (lf 958501) (lf 958501)) (node (lf 1826967) (lf 1144046255204073536) (lf 1826967) (lf 1826967)) (node (lf 16712130791) (lf 8707601870102859120652) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579607) (lf 139651063988288) (lf 2080579607) (lf 2080579607)) (node (lf 46734412161093) (lf 9371846796239801221150) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 140751649472524) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293443) (lf 8707628892800135020558) (lf 3293443) (lf 3293443))) (node (node (lf 10805780625) (lf 9150341744470226436112) (lf 10805780625) (lf 10805780625)) (node (lf 13893197963) (lf 4295442476) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 140752455024682) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391821) (lf 1062939682751217700) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498e1f88428a4c3064c927525f8972133a92ec839106d496e37e92378ad61cbc91b52599522495e0ba84d2a4ab080c2c351e98c5e1a748f4525382b20ba2923c17f248d49460bf9212a49f07d48ad524d93de13cc298852d15222e84034812501ae06f40f840a18ad60db4339875e813f027c00380a0a4971cbc2b5836d0eb502c629885230a5214b45488ba717522e842af855908f202c2924c72f0dfa15ac08787630eb21d2438f871d0a5a46262ed85bf2311491e9098b9ca48b195434c524389ba15d2920c6790b6148fe2f58722a47b19e433f85b0a47712dc91cc169099148de3398758a46b1da437e856b0dba1b8c39787590cce19ac2d852338a6206ba917c563245d48c643c882ea417158c905522f8aea20bc43c920b8f6a21dc905522d80ee48ae0419182a45314c490240f1832203c20e2c1c501d607a2913c837244b20e43f152098ace080490452238a5a184c3915221830a0624011521f905e487643c8876a433158c37b835b0e9d485e417915ca41b158c37b83650e9d043e08786e5174d206628b8574821f043c9068818a42b05cc0b68022a41b15649064819821e12dc369921510ea206490b84c902d22a44298874324322ea490dc5670b0d486625b921510ea2064369810f242e13240b48a910a62058490391f9973e47e459452178a16483290ac10f10624574906cba90437159c904410f896e1b4c0878b2903e607dc5488ba90a224832087c1d5173e12dc36988f90aca4854548820103fe2ea44f785590a1645743a186e3105e20c441b8b9d043621e443a883906aa06ec3da88190fc60784264837105fa043c7825215866e2e7a906c5592419484e2b283550376077a906c169241948461e787f5903221d43fa481b90de206a907c4b70a164836264917f22b9482e0ef84e70e9d482629491faa40f061c0d75205831606ba901c0e10249480636e86e30b6147fe41c87bca3f32e7429891f9035e062c8fec323173547e61aa81bb0aca14c40b08175174e12dc2ac850b22ba20bc418887910ea1ed43e9881922be13245cd86d305ea1c048fc871ea3f71dc42c351f98ec60d343948baea3ef21e43ee51f58802155a8d5c567235547ce29084d0a3e30e3c26847c180e617a63e088710f11179e2f485e70a0d47be384875aa33b16942d4919ca3db16fc30e51eb8b860f7c31051e98b7e194a8f3c211015e09e2731ce711d1e39ec17e8e62a3cb084c0ac91e105de1b343a2871ea3c714140d84e6383a6398a8f0c2132365464627784f12321477e380852d0c321c823f7c82d0fdd477620f8556a3b70ecc01151d986ea130c1c551c7815e471a8ebc5210a0d47562e0861ea3131a7430f4725808a462238ec71d09e21c923cac8730f291de63bc80048ef71dec002485390ce214a8e9c73f01590e961bb842107490e361ba85bd09860e328a6c20d22991ece20e85568f0f1e1c3d9421f841a087a8d8c37707490866106803f043146b6106821a908b08348d847c5841a46b23c1c8710f811df610685cf043517963be87c4889316443c1884480b70de402d84490bca0ee2318c6310c66155a110c20d044216542cb82ef003209e2110c20d0442002400582ef0b4a09e28d7c20d0b9e1b2c110800b05d93a3e10691af1d1e398a8e8c5cf239b08348e651cf841a08828e6c03f0441472e1bb80470ba20e828e4c377008e17441d151c78c6a09e2111c2090445471610685c504351f2e43887caa35f010c10682210b2e173c8d751c389e60c7a8e0c377074a008c8dfc3fb084d46f600983b302f614bc1f651bb8a42134a3cbc7972373219c3f651b7841a086210ec20d008e174410e51b58c7a02ec13c51b382b23a6e36582ee9d1f0bcc1808e8f1d3646c62e786cb05de002c11051af9d360bd4747815905dd46b617482eb0016165c11051ab8a3e16128d4c20b00a208928d3c7a3234b21e43da51a38b921d228d0c6cb0dd5467e109919d837e0bba89ac46d0bde44d28cdc04d0baa08928cccbad0be6309a8cbccd5066e2bea8cac26f04ce171430d519389da13ac0e080bb0aad46462b3857f0afa1d642a8844a8ff3218c3fc518f8ace149c252858481e303c470346258d66188e31285930c4545d62b3848507ee1132703c1bd03d138162b4917487bf0f7c1e985069ae3381c70285069adf35bc6b88506a31b0aec15b8369231718dc34241c3838607c41f7c1c500450fa61f784ef07d146261bb84cd0b9a0e928c3c20d0ba2088231bc6390c6e155a8c2c52f036145e68bc8776a30706fc0e08022a30314bc0d9517f9062180643a88188bff18042c685fea2fb0fcc208517b87fe114a8bcc5070aae1bfc37d87330b61203e106820f04d91d5e2b585070eae155a3c2c785101d138627384e10e9d45de2b483af07ee120c2265175875e11428b9c3af0ace122c22651718ace125c2c1516f87ee108a367c6cf05dd45b63da88790f5d45ae29881b2a2d315940dd872903c2459e3a791658f7a20e444041b58e1616c20d5c1b509e606aa05cc0b904f1070e0c681c303e1458e32486510b61458604a83eaa2bf0d648ab515d8abe142c2ac8574a2b706f40f55159a2b20cdc1938c66a2b32bb41918acaa2af060c0ef51558ab611cc20851538abe11f428b8578a2a3156c2af84730163145c2b840ad815a02c42ab514f8b5216548a6c0430441) (ReplayFast.packedGroup 6 0x15ac1b592608e831d0421552cb8e524b6c3a78bf103264b2a94dc4b90dd24a6a980c0cf02f2076297fc647174d4bf63698720a5d3119c6084d718faa1eda0e2c56d03890f661ec850690bf14b438b83e107b24ba46b848538ace125c2c247ed90a61fb23fbc85f0fed200e41c8802a5f71b4c38e528d8ace4a322bac55f0ae94be62538091035a4bde28183eca5eb07ec0d752f3890a108a978c71b0e9217ac3208694a5df15940bf81dea5db117c96351fb8ace47ea975c7dd06e14ba62618e0f0a0d4b9e39987310b614b9643787f6a5c7195415c52e1830e07e404881aca46f1d9491b52df88ae30aa96ec72f06da4a922c3c5670ee6161a43bc8790ac621dc3a7525b8ede496a947c7010a6240946d6928f22d54b6e394856306c21bdc3a7522fa45e4b6626e84db22cd4b5e380872289a7134c60952d58ace07f447c52d38e1215ac32a83690ec1498e34984310c82498a8fec56b0ce21d6428080fb23f94b4628a872906c648ba8f7c56d06d647ba967c8070fe5131e25b84c6a59b15b429581fb0b0d4b2e2b6835101ee07ba267c4cf24d20e5432952c980d6049a612c5f10bea3092963c3a90799217e437885ea58b038460852c38a46134a960c7230bbe141a95fc763257b1bf438f52bb80be024450382d50249455e2b292b122ae306c1a89298a57311c423b8465181e303495bd17718211dfe002882d0efd20662b28818a56b16fc2d852b387f6155a958c56506ca455a957c2511cf927be22a846708e630444f78c0ea55b1bb4378850724e3062c5f847e7875e49c23d6c7e70f59201e43c880694230b4c1688a108c671c7c38e84f70dfe1bec2df85570c6616c2955c77317394a962b592a4a553126421544d38972134a934c4b924d147c625c91f0a54f17d428c806b0752118c1e652a58eca19cc3ae486190c62182951c4f30a0a1c7a950c64f0e914a7e2ab87492502193c201529d8dfe180c38d529b872a133a94cc56b0ec61bf43ad44d38dca134a34ec69d0e354a5e32d8698a52b0d8c8b3c56322cd4a4e2f783cca5230fdc2ab528f87ae141a93cc3f10aad0c6606883f70c9e109a18bc3170a0a0c628b3d16703bd2eb60ba818b0a4a06ba5cfc5ef0d3102c60588bad06722e7a8fbd1f706e149360489180a493460c0ec52478c0221aa916c0d102a548360418077004503ae2b681bd03d203c40758131242a06b28ddc4b923751f5643a87d4a41712dc1bf84c4975f00d406a4bab8cf22e9a5d4d22d0355208643c882109d12e9e38187070b612e8e2a0920c974312e40ba852509a52e762b384a30a4e160a3f2c7e70fc92e6e43f880d90c62032594c0d11523193c250842693df19c41d783f7089523ee2af86f10e520d843a7921f0ae923e625485888f7b1d9c2c3410f8ace07dc93c40b1821e2ea43b880b08f6b05a40cf45718a2611dc2b8410f91f202c40878523174e457441d87e70f5a20bc43c87b50a5a2e842988a910f7a2e6c5cf876f175611dc9238bab09da2e7c0fa89ef05ae0d9c926410fa4162a4428b8b9f24922ebc08787bd17361c0439088fb16520d745ce80b10ede2eac9248baf0e5206ec5d1922f097215645d35275a2c6495e25e8556a41723e40ff89ef173e02c4087876f17560b5c23e920b0a162e9c912c4b924ad482e5cf9249175e043c3de8b9b0e021c8447d8b2906ba158c2bc8837a44a20da47dc5eb11f202c40fa81f313de2a4447d8bab0d66184c5d0809f174b11e40348e6291f723e40f98a9103ea27bc3de8b9b032606f42b68b9f24922ebc16b915308fa20dc41c88650d32196c5d2836724e91ef647c8b9f24922ebc1ad87bd165207cc47d4ba3a4922ebc2b1810f0e5206ec905922f10f215642ad882f174e2e8c2bc84cf08ee0e3c5d048f9973e23e419b8a90a3f312fc25c817a91f347e42b688f924f3064c1b3915a91f32e7c5cd88f911f70cb454848f98ada23e447d8531030e06bc0d98e0702da05cc02a927381fa008a058c10f173e02c45d485670a521c7c2c3870103ee2e6c93c8b2881632e7c0588b9ca3fb125422840b1a4922ebc087872906ae02c459487bd03762e6c905870110f21c7c417852322ba2e9a058d249175e0d5c39491fd021e1c742f5856303ea07cc4f78a910a2e0cb45cd87010e3e14b40588ba1105e20cc034847910f221bc43b87f70e9e138c1e651fd821e47f4548832d17361c0438f8523174e457441788790f6a49cc923d247165149ce9248baf23fa2a441968b9b06ce49ca8fec10f0a621c7c38091fca51b12742c1528b8c164a042d8528989ca067a943c069033d4a161d383cca5070dfc82152818c8e1ccc3a4527f8a2611e42b9527d81f645da93ac10703e1490e3ee87e310f220e43da88372486077a40cc81902fe20ec0ef87bf8fce1efa92cc49f0b091ec643787b08f7b49245d78563021e49d49068877110221e441c882f0f7a496429b9156a4f721e49055279a4922ebc5ce92658e5249948b2920ca4ef1f743f1887910721ed441b81df0a6e15d293ad249175e158c08785410a6a455c9189258a3ef47dc43b52738ada49cc8ad505388f2414a939d04103260d6c5cd52718ce2112a918d2310f6949be39b87350b6149b63de9225a44a0dc2935c4b909a549a61c784cea4b3157c8ae8575174e142428b84b924b1499e068848907ee1092932c1832425)) (q (ReplayFast.packedGroup 6 0x4bba072caa90406305428b81f5168605fc98c80e522f2148c0968c0f0ab64cf441987b1033e058417e926b09a239ec373803b01260e82096caa9040630540fa8b4302fe148c3fd85172632245448c80d1045e04b403c808501261074268928f884a05c41fd80228ff7145c3fd878709a7134c0cf441d86fa303420e83cb084e0ea4931c3f7182108be98c92630c2a0b8411751799552080c60a851703ea2d0c0bf8c1304d7156499e88330f621ed2072caa9040630540fa8b432632017c947861505c203946098523045e303c2ad933d105e20c440387ff04d645e492f84d10dce05e49685179a6320b8430a91cb04e109ae2919178845f148c98c89151232034498a925f09a2109436f86e702f205c41fc83fb239e16c4011822f04d54c5698c839b07324b468e7827081cb2aa428b80e4a51f017c5548203182a145c0fa8b43182e4a3c29192d10af220c43009263262248e492f53118a464c6455486e5258605e419383a117e2183c97cc7010e41498e1018c151552145c60b8579105e4b4460681f5168605fc98c80d125f2498c9338c10a5f30e640688203182a305c9688c0d0a4612e455481f5168605fc98c8915123220bc9318c110ad20fdc21386e52586071c3d983270e724b9c5f8870b0e3d498e40391a50752498a968c52326322aa430c930f07d20fb4608837d071e0e9c607855b07e64cf44178831100e1ffc218840f0cb6190460d86e50e5e1d8c3a4528f9552145c60980e58ab24cf44178831234a201c30080e5181a0efc607927f86fe49de0b484c6877f2aa40728c0d00be05fc98c80d124aa131c1be83bf24ce3044931c87301ae0b6c0a6525582d22aa2072c05f155205fc0859319046e245c48983bb0a5a186498783ed07d230441d3837d10e6131c07180e5248700a40b28073241f1dec3c551c1875e0f9220ecc0d06fa00ec2e483cb07420e9c1d4841d089a30428dec037007613428cdc19500b2141a0e1c91512321d443a683510dee070c0c98bf0a2f30fb41f4930f074e0df41c78c11181e0fcc22c840f0862190432a82df0d7d45a60c780229423148c38b83e124bd1ff62078431100e1ff23abc75722f123ee2b0926290bf1c5442f4879808a470243ac18b251d21ce2b09310899f12e426740eb83f203aa438c1f5262921be2af927690db157c9214869800e46f20e1c56d0385219e29792f890c706ec968485b8ab2483a42cc51511f521461b191688fcf12343f3484d858a2842421c55f24fd21062b392549073091c8cd41e18aca07822bcc55f0af10896104822484eb082c13a438986ea0e221c5c375071510ce2b08432899312dc26444c5896e13122bbc55f0aed1d3e2b1874e83cb15940f241dd8aca07720f1c56503c51d462b187508e9b158c3a647558ac61d5221cc561087110de2b084368863158421844358ac210d23c0c8390f011eae41c87aa8f1b219c3c6482790e6209a3bdc8730ef51fae43987ea907f21cc428480190c620023e7c8630f9d1ea643187a8904721bc411483d90de21b2412c87510491ffe43a87fe8a8721e42a147d390f21f4a3edc7db10b520b63ed884c8fe31f6c3f8479f905a1e7a3c7c82d0f1d1be642c86f8905721c4415477990e21de23ccc8710f311be643486f88b2321042c8482b907a1642414c8430b21209e41f85908a8720a42a148259056150a274c82709d1208e41184e88f03209427440058f0200129a0c6ef252b1ca40dd9294844f082411345718abe15c299fc18303bf15940ef533d8a2e15ce2af8572a677006417752698a4249a299cc1bd03e64cde0c381ea8ea7158c3a9515f8aca457a92cc56724b14cd629892d6a5ab1dcc96a52e18a5e4b82952c72f2549494e1099252a3e712e48f947bd8ad61ef21c6c033071903c62b680f09c0f15b470351a18b9e468274dc2131d3545ee2b4917a8d9f084c367439d86ee0e721d1c37707451b4625e86d08173084405c415f897e057a11ac20f046916262b385888b0b159c2c245838ace160a26ac4b909a9134625c84d088070dec201439f86ee0e7a1d0c377074111362b4844c8b17159c2c543b986f20ee213cc21104f1113e2b4844e889715a422544518ad21142229c56908a51d862b587608eb315ac3ac475d8ad61d7273dce8f1cf50bbe10982ee85db084c17642e984260ba2175c21305d54cce0c5916a83df15b40f7515b8ada456a0f4c56d03d107ae2b681ea83db15b40f6475b8ad61d6a3afc56b0ebd214e2938852a5331cbc94c51c78422471a8dac211236945c62939170a66307fc06780c9265f008c90a932d830a06b2995c09103fe03440a580ed01e64854989855323060e4c212530da61a305a47cc567040623e2994c567040612a43b98588a64f03ec8ba5325807610928fdc529040647ea945c71f0e3a4a7437d928aa64705840ec5319a6322aa2990c1bd263f064c98ec36703e315b40f8531b8ad6035c0708c1106d20ebc34184530aa21d82927c56d03260d9c9275319867602c298bc1cb0aad27be2b589eea4c305fc0c08b4324c22fc298ac56d01e203240948023031a381a989c0d103b14c460ee853f08654c3e1d7848f07d94c3623292b901f63042985c01302f54c2697392a107414c1e1fb842689a705840b484d2a60b14b43b786130e3548e628b86d30dca304c25b855924714c0e0e28022a4c3) (ReplayFast.packedGroup 6 0x4bf460d808d0102070c06b9277020e0df460883e50f0a0e9c21b41c3905e4874403852d263218648bb8c110f0a070c29e8431074e4de61f2837d24ed04b60318a072632017c09683ed06fa0e9c1d78c1107e645f40868432a6b30e9c1d79358a6ef14b4281850507ca1c842e691b0a4771b4c91d537587f61092947c82f243a4daa1c3c523071e0e1c8f8808d010207449475373875210ca93bc8310c0249dc55448278bf2209c42452fd8a5a04b41f6837d0a024bf42625359a6b230429b8c03b073d4dbe0c9936d864e2fc29b5c36d06ce4da660d936797e24d9696d8bfea64f0db40f8523b86fa131218cc52d0dfa1c84369923a80c7018c22a8319264e303c9b2918f0b1230343b9846d182d45a60ca9168a64f0c64031845526ca16243b9925909de214c6068c1708c24c9c608536584060c62987c5290eea160a986c5290ee2160a949c0fb089d1d06934838f0e810c660318c150632303c2358c0d08aa4c64049930d0c2e11646088aa90a2e0fa41be930f0a42304c607855b0aea20c430092768633018c60a9293181a117c608930d08aa0c629b1c675089d4a4e98c930d05c24a4c60c8c1500c61154049861707d20e3c60993618c9e1afc36286550eca457460d882f0dde48743a6872917fd45fe8bf84c4a6bf1cfc2ab531181a2499c0ec839323054c3660a930d00c54a4e60a806308aa4c649888c170c2a0b843b786c50c9e303c2358459181a4a4c608531188ee11946068c112597024c9655303a43e15d2965c52d0c324c3a949c0930a5a4c3a941c601106215d2930c37f098e103c924c80110393e862ac88208f0b196c0428c1a8dcf131c30088310ae5018e03184cd899a30622c8c4310d26157e3c2886481cb1d0c90d406380c6039410d406380c6133619f8aa883370ea49494157831a008a031cc1518323e84031408586da4a62031caa902ae164441987b10a2e0394031805f0262157c0cf4063810a2aa428b80e5122a24640318c1302f205c42c888330f620c9c5f892611686066c0bf819e8337246448a80e502f205c455481570b220c9c5f8926116864c644178807234a148c0cd9283099a1b94988925e899b148c247861923be304437384cd239e0fac13883a7027e4922941c49b091203446068c1107524922930c0f103264c0a924c87301ae46ce16d81488b23145c2bc40639552145c0ab80e5263215642b9882f106220cc90e86010f62132426386d306fa40cc606837f181e12242508c11182e1644031819ea0a313cc703406381a2055c072931905b6018c0a480f7168516460be84e702fe49845a18c1b22b6196c1a88752810b055c0729319122a24642c88079010a04ec92445918b22039472f8aa90a2e055c98c85590ae620c430084c9098e1b4c1be9033181a0dfc607931301a206f40318b42a06714b430c87fb8ff60faa7d0cc1902c249542c8d2c31825157e0be817f1c0e2d0a0abc0e502ae0efe554821b2691055e5549349077e03947d0815718262aa448a8179064e2fc4380855f0dce473c7fd82f1236640ca2afc52320a2497c39082ff0b86473c7fd43bf95520cfc98c80e5155206740b08e710126021403c81571826245448c8c190a46460c268926b262609ae2e683a082af2aa419f8c1504d64a0c2ac8aa90a2e157c0729319122a246473885731f4201e4042882f106648743d8819f02fa139c0c0817f17e22d0c0e28bff0046055c96581eb06d6306a135cc19182a156455485170ae64c6402f928310621804263826b181e20bc40391a501ca16441df8b42a507130407293191552245448c8161033a39c403c80850126460c606931325054d761fb844aa507303c1cf9282a6b71ca41af9166a6b30fcc21953578a7e10ca9aacc1924aa15645548517104315cc418860110414d4e2b9917f09914d463fa83ca8b2320bc41888070c02131c1be826b025a303c60680d124ce10942c8814b18220fc406b8432a69f1cbc3ae534d8efe20a29a5c229063d4c5698a871281cb2aa40729349867e30629a3c6d309a94d16114826ea30f011c8c353438e5e1d6a98ac4e30791490e4198578a2f346944178578a2af1cbc3ac4e7b87e610c2410c6d909911fee28087208df3455c958872f18351b2602283a08b230e9c1d48c1101f20e561fb844c870f0e3c096430b84520c5a135c37d06fe04b460641438832155a09ec65b086104b630c83e881cb2aa40fa8203168630540bf851701ca050c09e830b182604b4135430b81ca051c0a18aa92632148c185838726224c6430c8395072e4b42185c52301ca051c0a18aa90406305428b9319093612246068c11075215e441992e506160e1e92f84d10dce05e48e7832704ce08a45f8430b9552145c98c837d07360e641e491cf0bd609c2096caa90a2e304c2ac933d105e20c43008063181e0c2c096927f181904b640391a5096e2aa40bf85650e1e042c98c8237122e244c1dd84a7091e14b430c83eb182e30441d383f310e62084218804b01c6490c26384c9070a0e1c364812c8617304c554822f86fa49da032c5c30739018e5548559267a20d443088310c0220bc40391a5096e145c0bf85650e1e245c489849b091212846068c11182e018c03283a910e620840719255098e13241be8381078a1b2409688fa83730d4494c412d8cb2196c32b85910df220a4185877f0372))) (q (q (ReplayFast.packedGroup 6 0x306c1b2865b24e5134e096808d182e11540318a071552125c2428c0d182201a428d83a909a630642f7936689a702340fb812d011a125c606848518220ea4554851b00c6281c034857d08aa2d0c0bf80e10f6a1ec42695367879a1fcc8d28807264e07dc5a1532782fe038443952fd8eb61d641a8865524e7078c21a81c3901a1eea046c12d08aa018c5548c15040e145c2b681bd011a12cc25a83f724e630640e192fd09e6148c60985590ae620bc90e8107264d4bf61178aa90a2e04b422a9319122a24642ac85731062180491c871d0e3e181c30784f7250b4b9c2ab41c380c604b404684b31552281c606806924e6306425a83f7040e06f42b68c150a2e11543b18579183620bc4188833243a18049729239020e070c27584ef09e6155c22981f10e4e19541a88750838715b40e18bff25b62fc438081930e42141c2f59284838713e4993408d811a2aa460a81c3269149ce60a812d08aa2aa428b8579105e48740318207037a041c9d143d18e4e1cbc9d08c1a83874c6430c81c30e3908be1c38c12838704b422a86e50386304a046c063040e06f42b68aa9182a145c09684552632245448c8579105e48741e8822f011a0f5c040927718321ddc1998bf103264df43848507097e49ca93bc12d08aa2aa428b85791062180498c923906310f4660a812d08aa2aa429685211832304c28b9276845f305409684551552145c2bc882f243a018c10381bd045e12c41e88c190eee1cbc97e833317e14bf69be836b0e12110c3b052418c021d5e36c84c487a304b460a84551552145c2bc88310c0220bc90e93190ec648e460d91df26cd08be60a812d08aa2aa428b857910621804417880700c6081c0de8c1707a230643bb872f25fa1d5c1f5838f1826156411747578ada4c64554891512321844304833317e2064c1b587090ec2141c25e924087a3305409684551552145c2bc88310c02018c10381bd0ada4c6448a891924721864819872107a20e4420b850509ee1d5a9d1c33326fa2fc29d0c65b0e994e7e2808722a73b0d9c9a55163a2c60fe4211539b88624e6629e874ca72f074c935539583be4e4e2a0874ea7231d0c935538f815a0352958d1a5243a2e8c958538d8ece4e2e39793898e124e1e1b4875a825b04b498684cca56f035c07092b6a70b147c2c153818dde1d329bac0d726e94dfe01b8098a6eb038460883f70d06113a9b6c3cf0feb1fd42625361819a4dd29a3c8230f6b1ee44058872883b14443da412d80c6281c5548c15040e145c2b681bd025a30340348479083a4d1c607855b108620bc419883b243a4b943d887ad26c2304c73184b926de30641998bf126fa035c02a812501320b0c00480370076135439e87430e8e155c22386c0a6c3018c503855b108620cc97288310c0211e455480690a2e0dfc93f83cf098a1c4460c5347883a30540318a07025a303423c82071552145c327934718260e1c60c857900c6281c6068479155201a40de882f107648743d68e6306662fc49be80d700aa048404c80bf007610aa9a3c64f00c6281c23c8aa900d206f428b8559108620bc419883b243a4b943d6927f18320ccc5f8937d01ae4d8409085eb017e4db41e7527fa6321dbc30a81c2883b30540318a07025a303423c8aa900d2145c60b841d181e156c42188311066180441e92e50f6249fc609936f183217bc9a3536f8a464b0c372816124be067c1be926389ca0f2a20ecc17182a018c503812d181a11e455480690a2e498c609841d183217bc2bc8833107a4b943d89347879e0f341be84e509c6067c3898161268d10769318c1300c62aa4503812d181a01a460a84791cc6081c0de856d0a2e245448c85790a464b0c37288331076074492f92e50f5a4e0420e5263982e30540318a07025a303423c8aa900d2081c0de856d0a2e4c6448a89190ab2210c419883d25ca1ec49c18c1926de13ac9bf85eb0c0e183c1e692e70752498c2ab537f955230540968c0d00c6281c0348479182e15644218833107a4b943d8938318324dbc279883b0f5a398c9bf80d700aa048404c80bf007610ac3a387450e394e0e28b85ef079e0f3427284e3033e130c389536f923224540318a07040e15b40de812d155230340348c1508f2398c2ac884310761eb49c0936f26fd4e0606b80550242026405f803b085610942a887470e8a18ca9bfcc150ab2018c503812d181a210c417921d040e06f4993537d832607c41a8836b17fe306c9bdc72926f31bbc3a753778ab2193c554851700c6281c2338c1107ee108c2ba88310c0208ba98ec0d726394d862ac8aa90a2e15cc41d87ad00c6281c09282c326c14db61be842a888f18dc2238402a6ab0ebc226412d955204b49a45327a6d607c297ec56d0a060e9c27a83af0aae30441f884310866196c06b932718354a3e60a8063140e305c23e9354a4ef05a47d0412d80c6305450393190c3204b43b783871826070c2398467181e304432783f70f0b0754213438783a64b0a0e1caa90a2e15642b9871d1062180491c412da6322aa460a851700c6081c5038c1708fa070c607855b0ae604b460986e50633477c9b6412da632303c41788070a5a186441887ff025a398c04681bd09824ddc94781f101ae4d649bc41c3982a018c503847d0a5a4c6430c82071552145c48a8919070e304c2ac8573105e20c440386010632) (ReplayFast.packedGroup 6 0xb5495683dd07ae057c90a80cd07f610a43a287470e7e18ca0afd22903b2033401184bf02be141c95dc6fb05d54ab60318915123238248719215019a0fec9af8426a1c7018c9148fcb17e22ffc8db82e720fa438c18182eb0dba440293cc063099a43cc8aacb43030e4602879cc17140e11f42ac850b0ae620bc41d91a5100e1eb4998485f83124cba1f1cc15182e304c2668a0708fa1564285806303e615cc5a1883b106a1eb4430885f183249e4607915509624ab402f809507ba0f8c05882e305aa17c48798127081a1a6a956c3af0ad2305460b84cd140e11f460c92b90a1615642b98833107a20c4031852f24820df41f585eb0db21c4c95684f9230945566099279182a305c60c84cd140e11f428585590ae620ec3d688310c021ffc417880700c6455404a80b105c60b5419892bb22062fc498d8776a2ab303c6098c17099a281c23e80630a5e15642858e6322aa4d649a35279982a305c2668a0708fa142c2ac857310761eb44178807234a018c95b93ad265649e29d6c48318224ddc60d872f27524eae272934903b94ea69bb8c1b086e21cc969818317e149e660a84cd140e305c23e8c192572142c2ac85731062180493c53a79836218c5ff538387ee1a0c225527980c614bc93c934787ce0df43ab52798a06461287dc3e907da0e4c1d384f50766460c93c843290bf305460b84cd140e11f428585590ae620ec3d6882f243a201c8d2806303e62d0c29793312422306c42f8ba317e2062c38081d3230a0f8c99a8e0b8e861c825d1cba30df1217e60b8a0708fa142c2ac8573105e4694403883b0f5a4cc460788310ffe018c29793470346068404a80b105c60b5495d91031f96382c42f80e121f6304412683af20fa08741f25347982e281c23e8e6322aa4d649a3515580c614bc06b80e1021a30441d7844d07ce0fc41be9154a423245448c87630e5e1bf4908928f0eb14cc660b8a0708fa018c95b935118364cc49bb8c1109064cac9a353778cb610dc21a84e526d314fc0ee5347940e305c031852f268e0fb430c80b105c60b548815351a5320d440f0934983762ffa9a3ce63140e305c031852f0ec6306c99883e707da186405882e3043a0b54125907ca6630e9c1d78c110cb610da995c095257602c240dc6550ec104b60969184899b305c031852f03fe024440d84cd18324ae40d6931983164c461948bf0a573142c0b08fa081d7061c075528f8cfe19e490044cd899a018c0ff809126662fc460b881b0a5e15642858573105e20c48d2921d0c024a3c0b084c90da648449b2528f80c607fc048933317e214bc48a8919035a4b840be850503122ffc5a1933106be4b6c0dd81d9183607942aa87632532035c3ac82a1029148463b1872f0dfa1d2438d87590b7e2aa63178652899b018c48a89190999206e03181ff122a246423292b908e2304460780f501de485498844cd89364caa0c0c72f0eca4e22046c36b03d5018e0468063140e2aa49088181099a086c95587731832303490d858900d2147c22a849d1826303c2ae86d926a1133640d84cca4ab12e42ab84d103b2010420f938e9037206c908818126321dbc30a86e50e39206e60a8c1300c6281c9088181103611542399377181d206e92a8559242215cc41888330c02132440d92398db2306240dd21103024c643b78615103548460468aa90a2e147460a821b18310efe406887f0ea508be01b81d8830308bc0c0431986fe157490884c6845f02341df419f81c221420c0cc151552060460b934900c6281c55493470dca067c606806924864b943d8936e833f2aa418c93188303304c9478c151552305c9a385590ae620bc8d28181036e06f45a18bff25de0d441b19299183506065548063140e06042968c0d00d213cc60a8c17268e15642b988330f6220bc90e808d24aa067c0bf822f1685060660a8063140e2aa460b93470ab215cc41987b125ca20f4418860126d230340349383183248e492a81808eff0d8c97741818992067c3bf81810bd64be45f85369982e30549a385590ae620bc90e88310c024da494753a58d061dda9b4caa9263248e430c871d23be1d8c9b45365a6ca306a9d1c04107414c8e05f9322a74319d4225534788aa02340318a0708fa11ec60a934718194df62188b9b0e991ed60bf80e1033e1ec43da4105820a381a9b6c0ab01a94d4624e8491181e30441bf83a926a2131298dc70926354d9e25193478a4e161297dc1bd2513064c93fc36703d548ee1d480e124761ed293bc1931c0d48ee97283cc8eff0f3c1e684c325110b6602281d8845f4dac0f5412d8a5a140c28283eb24761c82046c4cd045e0234096845524fe305404693190c2a12dc554877f181a146c16c812d08aa018c503857d092207dc3918c1116861bb42b083a901c205fc9a347d18aa210a23bfcaa92692023409684a324ee305216cc08d0ede133206fc70906d61d8206dc121024e037c06d82d90efe1f42046caa9011a4d22939c68309a71c248ab408d811a07dc269481b9552144440d92fb0991134e1178aa9168605fc2698c0f011a15749398c0d06fe4d9c37687010dfa2fc460d8bff26b706ec9ad53679552018c50380690a2204b42be858108aa1c8c2f5936d0da61c7a939c4d3181e2aa40bf812d011a15f42c08c1708aa018c503931909161864608872307e6038438086fd17e2)) (q (ReplayFast.packedGroup 6 0x18cc035861501612e8e3b78063122a24642f5933517e218cc1bf8c0f0c9e07cc5a18ba318361cbc879d2350e9118ce031933517e214c426286d30e3607cc37e8633168527be3b486818dfa1c8a33dc1ff00c5071627283a903ba304406b8394834b04b46068c151826305c23b81c518324ae460a8c13025a303460b81c5183215642b8883325ca20f42f781a508ee142c03181ab00be19ea307c063122a246402f808300ee0f3c8c1837f2626303a1e8c08f035507160d28c15025a303460b8c130c1e07145038c170ab215c4417921d00c61a04031850b182e15642b888310c020584263837f181e1324369837d106a218441d87ad10664b94417921d100e46942988477122a24641e88c1107ee43ec05892bf18362e8c5f8818b26661c0403e8721242a0974066831d23ca10a20e2c16113dd03c60c381c501e248524f7cc130a1615642b888310c02131c1bf8c0f06fa20d4430882f100e11dc031926701a230441d489ef11f610dc2f980d70162438e04791b293df195432d8c1b10cf1d8c39786f98dfa1d62307cc17182615642b8882f243a4694031860f0d032d0c9b593388c1f018c9148bf126921be2266c43702261a620d2cc15025a303460b84771826142c2ac857310621804417921d100e46940318915123207cc0ff8b43140e13340b081a503a2071c26384c906fa0dfc36986d9181e306492092bf18362e8c1e88bf118221c042b483f70e3e1c8421486070e7249d2266c06303fe281c0f98b43182a04b46068c1708ee304c28585590ae620c430084cd035206843078c0f06fe131c18084c48c1f018c60a8c13025a303460b805f10ce02c4044807d08ee142c2ac857310664b9441e882f243a201c8d2860f183217bc33dc3cd09c61b64389460f88ee245448c918307a230441fb89ef0c1e4d4460d8ba317e21c045ff81bb256d183e2b489151232035c22986830cf61a0460d920117462fc438085070e4212f430785b093df15a428083a709ea0ed41e685570bd61ccc900872087a30ea407088732752139c1e8486788ee142c2ac8573106a218441d87ad10664b9443344cd940e30540968c0d182e11dc609850b0ab215cc41884cd181e0dfc88080630a6220848799270899b281c60a812d181a305c23b8c130a1615642b9882f100e4694031924121c620840d884eb09da13bc27892790e5e133425983f70aae06dc95b80d713dd4ade0ee81e103060d449a58bf0a48b035c089924508a549e660a8c190ab24e9a266c72f26ea13349c18c10a1c7438c5ff5241940e30540968c0d182e11dc609850b0ab215cc41a886110761eb441992e5016243ee035886693df1a0c229486986fe44a2433c5f305aa0f3c1e681250d320dfc1d383a901ae19546078c1107ee114a410c531036113361d493a88763185c25382e107d209c4022815f8ba246c2096c15f182a0ec409643e38c9e126406691be8763018c04a80b110f2018c309876f266a0c945f8412d982615642858063122a24644f78617025a05841d88c0f07c6133422a88210a5e1dbc91187258a0a06ca266c919122a018c4f78617182604b41d88c0f0a5e1c941f68c19075e304422c92b887c7018c29785590a1607cc0ff8b43140e11cc2b9882f1062201c30084cd07c6131a1d8c64f093221a2096c0630a5e0ec40d688670a06061c50383ed168612640968c0e8763018c29785590a16245448c81f303fe2d0c503812d181e126495b83ed07d213ec1d783b10722304497384670ae643ec8f5c80d106945560c381b293df304c2ac850b016227bc8aa91eb02c2490422a92791043208460c527988aa018c0b0852f0ab2142c48a89190c2649e41f5837d0dcd4ab62728432a4f305cc28084f509f60ecc1d89305242a460c371920125ce47d2920c0630a5e1c9443c521188b239ea392c61307da0fa42808725260947ae4f781ab00c545560588063122a24643278499035621a43098879867a3062434c16d07d221a41c88879019a48524f7c063182607cc0ff8b43140e27bc60781d3025b11cc28585590ae620bc40391a5025a123460883f301c24eac219412d88e6142c2ac8573105e201c266883100c614bc1f3812d06fa44069208c1893df018c0ff8a0718262454327849913de184c09683e910d205b40e8839110f127be03181ff140e07cc5a192b70ab2306488089ef274d440660c84990c9e018c29785590a1615cc4178831100e18049a380630a5e245448c85030a020e9c27a84fb075e0ec4608843307e2108c1c891eb25ce43ea096c0630a5e15642858613025a0fb42b983af25d113361d792c526b10f8e1be83ea825b20c430080630c2604b20afcc1700c614bc60a8c130ab2142c2668a0708fa0f8c0af8c190ae64ae441791a517fe06bc871c0630316061c5f88b431c130d7c43ac1bb267d057e60a8c17099a281c23e8063122a24640af91550116025403f918301620b8c16a8875168615b40c381e91c1212c407f921501aa0762704c9151232460c0318e0921c648548db80b720fa155c17f873d220121d60af8c17099a281c23e80630a5e43cc6d7887517e1455660a815f099a281c031852f26662fc48aa90f3982e11f42ac850b0ae620bc8d2921d242218ce5d18c1a82bf305c2668a0708fa018c2978915123243cc5a1856d037a061c0f4927900aa022c04a80b105c6) (q (ReplayFast.packedGroup 6 0xa347e653e38f1e212a9f0c3f308694f7e32d875282af06440ab413d88da0fcc1d4813ca7bb03dc0f653db8caa1d622c5c527094a162a9ecc49f0b11412e1bf904aa7af169432953d5837e4f4e2018556a68f4d1c0f253198aba0dfc98c47b587521ed29e8cf35050243129e7cf61221a0a1c85253cd8c2e129c1f453cb84f60a1c792530b800e4c2a9e4c043278f173c8e753c5801200640bd53c385ce40c258ac51516291b0e25686c28f6b01a43da53c18a6a15d258ac50f0a3a2c529dfc55d099117762ef85dd0a0d4ef634282baa76f4edc22653bb8ab213229dcc46d063134fe58c85171a7d4ede15a844aa4931574209924909914ed637b887790ee15ca9d9c5cb239d4ec60ac817aa75f0dfc26353ad892216229d5c5370a6a459a9d4c49d0b114e9e293921aa73711f42bb5383812a062c8c051f3893603440a64397872e05e48f94e57813e395a9bac64f0c6521de43b882ea6d748c460b53698c9e108a9b2c10722ed4d6e296861307c94d660048098a4c314349305351820e114a9a4c10718654d1e0e18436a6630bcc1a6532ba56220ba988c487089d49be01d91b0a4870dec2ab4c1b8ce61d7a60cc06b0249305e2ac8572982b19c42254c13a4624572608c5db24dd303e1af81bb105e469499f4c0d83760d8c394922e84d308a413446118c1218442d8462f8c5e16c2414c8290fde0e225ffc0e126d210d25f8c6190e4504860708120968703840ee477f83761dfa48cc6150e39245633e86770b6103962e483a081b71d643ad865506a2490c21b406380c624540ba806301b6305448a852b24d614ac0724915982a018c06d852b2436304c06d93110ee6305c60a80db04363064031852b0f7a306c377850f181e157448a81610db21324300886b0e260cf42f78329016230345f8809525fd245660a80db04363064031852b0f7a306c377850f0b0a303c48a891917fe1b646088b43030e03ac0de932b1c0d304639485630aba12dc06d81bb06c61d3c43d8601104a13141f9837f1822122c606532f83064d6a995c1ad03b200d49b6531b81c24dca98cc4c5249210528bec55d22fa49242625247898a491c3895311982612dc60a806301b614ac4298585181a115424e84850a1a305c60885610752086c3de8c19183617bc377865b24e24ab6405887d273549c69728823079a05f498d524390221efc0f051e586fa10a260ac0db0402018a503d2ad03b90e9e2e6839c838b0d449a540db9232245403180db24860e9c60c81c5175a4c4243cd25d0ae90e9e37291e4838b018c06d8525182a05d40f981ff258613449358b43140e30642e6851510f202c49388c0d08f215e44178833234a4b9498c8c0d06fa018c06d8175248614940d8805f01120f2c1d083a7075230442439349038949c643c80b101b6018c0ba92c324e2306243cc0db00c605d49618878a487018c06d817524854c6e02f81b2a5ff062c0d952c5875e112a921c06301b6305c2928c15258613449358c1906fa1b4c28a92c5181a11dc2f792b724854ba60c481aca58b036c9618c1900c60cf40589271812a018c194927123094ae693584d10da60df498a52b7907a4b9498a528b83fe02440d552838ce21d62325c64b25fd47d60b9853123ca0694371850509ee13f437f81b324024b9c03e9215230647d293cc041073d49d629881a5248314140d752398aa6109a8f2c5310c1d2e8e07081e0922f0ea473d41a58a6204b630a872281b706940968c0d182a304c2ac850b00c6036c0b08ba3183246cc60791e509921804418857308aa11e422f8a07122e30428f2c6d9182546ce2ac850b08d60dfc373516f81ea008a5d1c161181a304c2ac850b17461b4c37184c90c0220c42b9845f08d63044607864f0c66440602283a29747018c29889151232183a48bc3f702e6034493384270c9a0e8a489d28309911d5e068926707ee1a761d185c9084d183e3b7928a879f07c41c1c0fd0206008a06dc12d181a305460985590a16036c607846b06fe15cc4188601098a48e4609812d181a036c607837f182a1564285846b0ae620c430084c50da620bc90e83cf034a018c298876f24522fc45ff92db18361cbc37e87590d3a1d2206dc1a5025a303460a864f01b6115423c845f140e30441fb80d1084d036e0d2864f079e1a1c0968c0d182a304c2ac850b00c615cc41788311066487430092e517461314264837d070618cc60883a90eae30640d5805f0c1e0f342fa80b1011201f45038c110a1615642b9883b0f5a245c48a89131232460c0ec80bf02ce036a3abc063122a2464914875717e248d49b24ba3982a304c28585590ae620bc90e81a5079e1b4c91c87578c9e018c3b792290e922fc439793648cf7121c1fb93628c1f04b46068c151826142c031808f016217d430743cf834a1a1c0968c0d182a304c2ac850b122e244c8ae882f106220cc41d91a5100e4874300883d25ca1eb433d8a0708f20f3c60c875706fa0e0c1bf8c0f0c9e18cc60892a707521b642648ba3168603840b388730866139c1f8871308520f1405f80da974707cc0314757982630542858559025a30340d2915d105e469490e88310c0220cc972867b140e11e41e7875718310f3e03185310ede2e8c1e7837d06fe303c327863318220ea41e6805f00d602c430a90fb904214143914633890e45ba1e7c76f079e) (ReplayFast.packedGroup 6 0x15aca77506b807241aa046c19301191f9e2b587e68dcf142c2ac86e689a3147c26854598402516294dc521253553d6394835726f1535632d94030ea11f661a687d90faa47fc43d94d4a9e749b40f053ff88a2113c1db93fea97f15c423b883510c21a6a8ebc4b923ad111e22f83a9086102de2ab80b7088d481e101918e87ab07cc903405980b20f541dc47fd87e61ff220ac473082a52fc60b54f187e65152a77c4bb06f214c437e8506a8831ca4a2053dd83ea06f49ee54ed811e187aa75c37706f603442508424a9d3148c92f52f386ee0dec97954e78a3e497aa72c37b06f2124c07d844ca9c70ddc1bc85a10b32149c25283e507ce024c30e54bd893652f2a70c37706f603442144fa18a2a3e827dacfaf05e23ed2a6fc25f043d3e4632d80e11f21537646985ef1179536e2ac8876a9b3129ca5e54d786ee0de429783eaa9ab06eca69c36329a31d3ca67c4e703bd4586297837706f2185c8b054cd8ad612ec1bc94b38e1252ca5d1c3631745532e2439368a99311549ad9369298f531c22c846b1305531e4c6845f13014da61bb837b26d153162998434a86b1494a1a54c38e5e15aca60c37b097606f42ab54bf900220d2a5ec37706f2024429783e6a9770ddc1bd864f08514d6e1bb837926b537661308dd8a97306ec9b554b78a461342a5ac53109760de438094b38316141a9b5d36b03bd3dbe0708f6ea963064c18f4f9d9f3a0be47ca54af92c60dfc4b554ad9332262c1bf89ae8fef118496387f70d3552ae07783ff089952a63b486f8a94f124c1018588869712348e04349869615041a454a58a561ef2918d23103c1206629a854110310e9602085c9074919be33786690b61528e114831ca9430e8c212463f8c7e16c241cc2091071527e10882790b4e008aa4ec2071b8952462ad8c0c9bef36946d7827b1b5537662e2803f043d35e66d28dbf051236ba6b7cdd909f613f427f84ed292235ba6b2cdf71aca0a0c6bc4df785020a346fb4dcb9ac6372c1428de0a9370a3471f549983764bbaa4bc08f2689098e2e28262a92b074c0d8426384c600e410f548584ba52125afc35d06ae2d7aa49c59d0ca552461468e26a91f099435b82e2a91b37b46da548b8bc208d2a44c56b0ada251c4bf836311c9521e5b6837f16cd51f61aa8a349b0703846c14ded8ad615b4a3e8ded28ea51cea398b729bdb51f42b5856d16aa31a46e3c363189909261248dd1047637b2124c23f0492371aa42c5e12907015c11a48638ab2218aa40c037013551fe0258072a65f1bdc997547d8ada51f45a9c35d06b60d5c5a9547d8ad615b4a3e8c5906aa2d6aa3ec56b0ada0d4c1ac8b64a8f31564606546b8ad615b4a35856b0ada51e4597947b86c62f52a3cc56b0ada0d54a3bc357167951d61b2836116b951960269464a8e70d7c6505471809a089aa37c62d04e951b60289464a8d72eec596946986ba2f12a33c051044951962ec8224a8c315dc2bc853328c1518e4178c16a8c313642194c178a16305aa2fc4e30e9d51765e78bcb08b22f22a2dc5fb105a1f22a2cc52b24351e5e2988722806300c41c4879701890e868e583a1007609c2a2bc52b040a49628bcc0e108ce45e40f054558752117c2194d119a22342422f8d20a8a70bf41799078a117514c7e982fd2115514e17882f31f61340e2388d02a8a3116c2308d069a07119423b8d029a2311642358d10a89f3ea417e9004a89b148c372925ea8970dfc23691288cdb19b41da844a8c9b0fdc243864d0732108a1f0c3e10b8600ec1d147fb8a5a1feaa24c20126cd048622e8120a633143498c54478b7e171c38d54458a26117c2b954438a2615e295bc5190bde4adaa20c4650cb650fc3a684db09c615cc8f58430a87f21fc440880d24ba10c426c8572a87b196c09e86f7077d50ee292808302ee06b2980c1750a4a134493585cd2602076498980c907420244a1cc85f035950de01d85c307c20e82a1ac17509a1466628a91990af150164308834a333501441a4c25816230948cc8c46a86704ac09f844c8347068c04b53538a164d4aa18c7ad10754dae285936aa85f12142c1542d8c76479a875d0eb05ea0bcc178910d1fa24f2484351a38dd2468c92f542ba0ea428413f9084a8533c0c850828b2109509e8438f050516428aa12d061050a407aa11d1b50c76508605c8556a83f0a0c7d2508f85e23fda835c25f236d3f5e7eb906b05060a0479d506ba11a0a1477b4fd7a19241ac1468f169f5f3f5c84783011f5d3f5e17f82fd1fad5076a0e8ef704f63ca2a0ec28104fa41e2a0dcf1721720a1c83554198b9646b2a0bc51f2435505628a8574a82714cc2b9541189e20282a07c55b0ae550362ad84710ae5502e021804709a150260c186f10a2a0d949d5932ba65615d2a03c4990c9e1b12a02c8610d2d208e3dd880d0f72159407083a9104614e421954038a7a10c2a00c87f101a04f29ffc3ff004547c629091f0807b00f402084d087df01e4079814883234f9c0f781ed03220fba9fecba70ebd4fee07680f300454fe601f93b2a7ef126c9164bab8eb62eac3ae48718a2e15d20a8c0f9029e05440678870a7eb024c0a853f388ca21da9f8c72910ed4fbe279850307d54cfe049849b07d1304e609933ea7db0edc07a844ca7d7169437553cd81264f326b8cd7106994fa62ac8912a7cf06348ad53e5850e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae19f826b15de4f6e9c6917386522af2135c33f04d62b9407086ef10a22b3a135c33f27b62b9c25b855d04d62b8456786ef0aca06ec1b1872910a24de406b887b22e60fc441253db867e147c13595c715c109ae19f826b15d614642f78acf22571bbc0dd83630e524de443d887d0faa20f438982f5069909ae20292ab0ee61244570938508de2b9c1bf912b24f209ac7aa4065867201922c8c55d2a9d0196ad3833f080a2724903820326522b8457585ef08da164457295b5092601945734591a40e2b849948aeb08da17bc10183f307525764577872f0ece1ef4ad784f127b61642aecd20715c2575e2369535159d201623a80c3100a56eaaeac5270916160aa84c47501c2542298ac1e303865742435c4c5103a18043fc886b262901961bf8064ab6b080cada55d381c2048aae8c45d08654c6e23783f32635573e3778850ab9b147c93551db86f2476aae5c46f024d201609187ad100957263d1812484d7030c031403d8a3e00f413555c7a9f6122c9c295c58e864e5aae1c7950f15570638483690ec1306e3848369183556fe3d48124ab7b038472e55bb88ea030c3218412a087469c0914065a086019482651918eda19c424893ad2322160aadcc22905ba54ca26fc56509bd56de384875889bf0fcc070845d2a8e077426f88250f6d56d624991aaab670fcca8755b181c207740e193e080bb0174011553d8192033c8b4422da34a4874a9e40f58652318a03cc48f1c0901768b4822d00f203d41db805cab5f190c03155ad901a2072ad5c3f3100e150c26f8e7aab5356a464d835d198956a61aa836319f50ece8b483b2ab4f0ce419f8ae88bcf179c11a55a58b4216ac386952e8b53083c2d445a38b36168c30d55a38b32168430d43ff86f60ffc90a519b8382153c0c5951d2a5e466c90a534ba69605b411495a1863e0c5c38282eea697062c920934aab3f2a6c03589d0ab3b17bc923559ba43a1d4a0afc04702bd1a7e34f8758ab33190c34d5597a34a5262acac0432765564e0ac82eeab231ccc13c426b8a3e49ac13584d0a3af190c16780c31e610ece1d991d6a7af165c9eb558fa36a155aac6c63504f1562e01f91cf0dd2174426a558989e213cc18e55878ba24532ac2c04302f5559e27984f1063a5474ab34081876602041f5558381c210caac0c055012d55fe58d837f15f955f67d2819d1ce9063e18b831f031e0bbaabdc5cd008246c2abcc17f168555de1788fd486270c4c1888506aaeb1c243af557389da155a2e4c5c70b921352ab8c459281d55be07d8e04aadb02bc06a516f81de45ba8b6d16d293155562e7821ea37746ecaaa556b8dde552a949c4950cea4a4aab4c569075e475aab3c22d004509c6138815327f21b12ab2c2290571558628a855b2ac1470e27891c2aa1b0d8c9bd448d891a5432970c0f125c1558e22c8ce8aac31b648bf555b99ee556caaf95632aca1b4cab08cf72ab6557cab186d92acb14542ad8cd3031610148bf955d19e1558eaad955f031655940ba9562aacb33c436c955b19ee557c0c585150ab615d44188601277e0584ab1c52f067a06c404a8bd0aac32e84678555f86523192aaec52502ea50ac8de81b0aab70cfc575555986fe44aa8bfc46b06fe45fc2b95557889e114c1d784b4aaab472c26a5331a6624efaaa9c473281d29362358a4c899f1484267555190321d3a9f8c36327e1553e36c920aaa9b05d4a1591bd0359552e0bf929496cb17bc9384b5b86b20d5462c4b5396a62d6c5b25549909a0b2c058554787e603840ee81c30865551616982cd016154fe8d2921d2a7d550e89d8fdf098644a2aa0c17102f2008aa9fc35d2a7b4de42a092eeaa7706eca9cc35529e5200e4018864aa6f491c19485ef18c9491e28c855d06fe1b64923553587e653f61d494fcaa6719cc1b482bea77b1bc43778c688b53168c10885a9277954c613c8595239d54be1bc84bb0a0d02ee0e080af01761cec0ec855709724f129eac019097e4f52a96c6430d2d54ae2b584b90e5e02b2996c52502de4cb2a49d1ed0b7e524aa8cc29d05321d82a15d4350a4a09ac912485f89e6217a079c0f3046254628a1c29305220c7a882d42b220a0a2413d90daa20b442414190c4a1af44148a1827f21ad434679a84c31d8942f685e828b04fa434285ed0f5050a42f2a94c5950b3a1882a93c4eb09f206ba920c4f1248154962aa81d8aa4750648d685cf0e9154860e083ff0179547e7688ebf05123b12a8ec213041e0c72a8dc4f7097a0bbc18e5519876601725adc35516b5545e1f683e70b8646c2a8ac055006a026aa89c52f035d298623a847108b62982a88c87b0faa0d32a87c4b70aba20923fac7f507910c6623685ef0631543633a92c4aa171bbca84c65b0ea6541e5cd93e0a87750d4912943b04d554160c5808f036545ee1b4870903164d2a080c10122f5237646e88df0045540e0c4807f035954063a19224a49713c492553eb8b2a4faaa7fc0fb26ab123c9aa54fd8dde1ca432d937ca3471cbc3ad8bab09e2468aa7dc52709161612228c0fb0d0611429fac4a727e953e6249858509de13cc226855303d153de2ae93ae96b70d4c1ab8b5a87df0b6c1f7530183fe4c029dcc50d277103c60fa80f08633143418c548f828a523aa3ac35b28e934466818d10a8a31194a2841a3806e068a9a9c55926a534fe58a8d3ea9df) (ReplayFast.packedGroup 6 0x2b8404991a315ce3e8436c816702d61a84194837d070a2af456780630376190c34985eb0bda0fa42478ae507e6543c209872d0e5602fc06082db2c2e0eb49a651a3812622dc45d856b0a420ca455e870905b60da48d1952b07664e42b26c3392c6a0cfc57184710a2a503c41a88610e5e17bc1948abd00c611c43218693a5a61a4ab25d2d3122d58ce23b8471199509c6b2083392c6609c419f961315d559263ea834eac8f53ac4b9562589720344af793132c4a155a8fec72f030257046698683101f117c674427186725914b1a833f15c6203c1388ae0901f14543b2872f08d6503c417880723fa2b941948917157a1954adb45a38b46203ab22d55b19bd590e3b2872f23f9590619c9638ac7f44ac64a563d85925662affc56f2c1657fab1dcaeb2ad733fcab58c9cac730cfc19e8a96ac6f46dc8d6800b0b2e0bbab1ac06519b958ce19c856f2c161d9c9ec95feac5f37142ab54abac5e077a02ed4ab00b958c61668370ac5f05f4a80520fa41e01bab16c28d205158ae3b393d8ac5311dc2bc55f389420344af956278ba20e8ab12c3fb2a81588e0579621807e54c2b0fc7db0f9151a61aa9468ac3b0fdc594561b8752510c4178807242121e643c87e2abcf010c8db475789121d5aaf2c5152bcd54aea9595e4abcf1f743f1921d24ba579ab0cc2171ff9585e0a4815301ae11542195615854657025adc35d16b5584e16f87650ce6193c25086c0ac2314940ba943b2626154c594560f8a4a50eaa02d4050d3158361aa835d194d582e3b984a90b115826120946497cb55141628be4a7eb024c16d93f684e3024c253876505c2185c138445185c24fd20cac5f105a61a62079c3af08a101ee03d819501e5581e0219554ac0b1d9439792a0ac070ea422b83caac0320443df81dcabff019466f55fd8e1e188c82d94a18bde17d45e84ba981a24c4c0d58ba90aa6020c2cd94a097532ea498955fb90fa20f438955f3811e57caafcc33d179957de31a80b8abeb0b7c0a955f385c2054a992c553264a460aaf8d3fb029157be2a9918307361092af6c4f32a0157ae62d8e09192557a60bf8c952682338aaf3d3c126f1579607681488d3b1a7421255e3893e46aaa99c2292a65410e82181e0abb71664011554987ee122421349fd893a1612426c84d2a9255144fe4ba383762e8aad6c2cb06e154e6070953aaa6f0b5c0709538a37b0e6c8de9536aa7f0dfcad68916aa6f502c024526da4da077a48bc457122d542691e95c0aa0308a43848369063d4a0e28a835d0dde05fca9f881922cf20bc9419166a75f0e3ca1a52e9a60214940ba9435038206fc1cd8023241a4ba299fc38f267d4e0e16b80e129e54c6e242858487670e5c1d99540a50714dc2ba455f8d32157c21b4c9b993611a423d8af29937272c23089ce88831104283431988da326a07ac1bb06aa45e2032c06501ea14aca2c950106720c6407a80650a56080464c94a50b0e33d467886ef06c64a0c6678519262b17bc8955283a31e53ec51e950919c9371ea1a942b02ea00ec0d543b187520ec267dc3651b8d0c6619c8cfb06324ef498a9283065254dc62d528380ca03d467d931506720c649de8201231e53ecaaf9283094a0ca462f8dc72a1112961948c6886330ce403280f50a5608042c2818b035e06cc0b0805f06321294a8284a92bb50c6603280f50402062c29581b300be06bc0b083390aba143c98a938326364ebc18c86d90992205c90e95dfaa1a324a9d7c161067215742878cd3275e205c90e950d1939576eaee83192bbd4c6e19c8cfb263629129c1d31500ca03d4100833919f653ec9c195c72bbe5784aed833d13e5578619e8bcaabbf0cf45e855dd867a2f1aaedc6ef2a120d8caecc33d17754c6e36c8cfb0672019407a852b0402161422a931b19fe326c66b93832b8f0cf45ea531b8946124466b8ced06fe4c6cad6d5ad0d414cc61bf86a0a62b019407a877328b14a0e1948a1899f703d40328cef8ece516264dc55d06fe17bc43546a18a1e157426245918e5e570207ac33901e90ec607083f3262903d607a8c9b00ca45ec38480650b2214bc67783b1179e33ec3505225a5a61a6267dc74327151a860858063042e0b1c350955b05c6190c88687452211326e03285910a5e33bc64d8cfb2b524a0a677c6d30db2489467752838e524de443d86010faa06ec2c88065250633bc2879330a5070ca46318175292e56722c8c5910e5e0ec4668846f0a32571c677855d06fe1b6443584c50bde205c67b88070eca0ca498d8c6319ce1c2494155c780ca1014ad780f48b2333ec668851900ca101464d95a90e524de443d86010652318cad7859119dd56be2928175285646f4843486b8a3221aa843c18b03610ec684383b0ab4f05d494555038a5e07fc0ba83972a06491ea1a8377248d421e19c95a68d431cbc3b287592a46421c3508748ab4f0194194833d18c645ec5e7559d867a2f3aaa7c3af091e545a1d8c3390761525e0c58095230927ee16289faa48f460c98043b1947e33ec03295a719de1bbc0ff83b12ab6567466883292a9e49321d8ccef080a491c6688091067a4a2c1d88bcea48f1bbc9238329067a17ac6318bcf05c2525aad3c1ff12de25b42928175260206fc0e0920d065206b4aa7c18b18c509ae1b7904080cb569c1358064a72f147c9cb426b867209aa0cfc6ef033d)) (q (ReplayFast.packedGroup 6 0x336433895b72af523fe233855b0ae620bc8d2880711fd21ae1bd83f101c2119c1fc8329126216c437485cd10d610ac60b8499105e316c403945492db14dc2b948ff87e616b60708a068b47035c9b1459b871e47c40e8842488a30fdc2438c148733156c28a846b073215cc36c882f15ce565c64c43998ab614542358573105e20c48d2860126622b9ca4c8c9886630cfc570405d81760cc419c805d011e0e64a2b959c87330e6405d833100ee020c076805d06724fc4228859b011e05841dd80830eae203c7d095f88b370eec250864f15224da421583fb0746166c90a4451a7e20e6405d8331011e01dc04180ed00ba0ce422894a107761c3c311931300c646dc2d19183067a24022d1c5ad11fd11466e38a90873302ec0ba8339017601742288525035e06141cc445181760cc40478077010603b419c818b07761c3cb0894351742491c31194a1043a018c47f8743042e4272198c451067202ec02e833107a2515c4b6896f01a205cc0b6918e88a30ce405d805d28ae5674198d1fd02c2168c228833127ea03b402e80bb067203440b9816d213641347d08969231d47f699f8330a13711dcaaf45a388a2017405d8339265a0e66a1a8ba101a20ddc1cc839b1d36018c97491cf0e8e0844498894505ce3f5a228c33101760f440b0870f27ea03b41dd85a32a0a149402e833901a205cc0b68757101e41348c74331a7ea03b41dd805d01760ce422881ab02c248440b98757101e54ac19891fc901f11dc40744518176484419c80bb08a211548fe909b02e606aa8fecbcd1f4205840d5509b867203b49fa94a107761c3c3118063236e58622d6c70f0b3616b44b486eb0db2085c84d504d9f4225aa228c0bb067203b49fa94a107761c3c311805d28ae1144826847723f94fde8f59444a7eb017425093f12be906d60c585250732141c38281b4a7e3034402e518f85b657c25b2c5ef297d0f2628c8cf119ca17bc1d483c906fa23ec32a865b0b2233d2489d64910f503b602e8913093602eca5e8091067203440a5928b02e64fd40488b65249a03b442f4b65867a23fa489c33916ca334c4898ccf01760174a2b8cd1231e05840b98fa10eae4ab62328ccca31f0f44aee4b6596ca02ec02e809105be4fda5b2c05d017657cc5b24dc78aa607625b2c3392bb9244e05d805d275e02ec02e833912be2574974405d81760ce42b2805d1b8e244c28c93f119ba336c29594a52c16161425b8ce319be115424986ef19b20ea432d8b6525590c6636c83189227017419c8913231e01946654dc78672371cabd93f180ba01926e3c0bb0a4a062c6e383bb2a990ed61da85069b8f02ec29295050672244c8c795dc80bb0ce402e957b00ba371c2b7891306725584435c32918c101766e3856f122602ec19c886b12c6258466d93f119c6569c5e4950507a213bc0b0817302da3e8422a845f00ba3362ad3c5150bea58fa9f8c33d17920f440b08fa108ee117c66f964319b14b463b08655122e1a0c672486b8a2a156c2b7891308d60ce46e3956110d633d437793f090d715bc4898dc7067202ecab0830510d64b448bd8bcca5a3558467885ef0a2a156c2358573106a21849684dc78ade244c05d83bb1b8d244e19c89132c690efe32d83bf1cf546368b281e492270ce448995a72af602ec8c695a72bda0ce4048964508e20ca40d581612a5557b604884a70a5e06ac0d985032a2e01141f355a78176062c92653f1a7e232628c6d5a70175244e19c95ed12264632af6c3390176023caee49138672332caf68ccf0db2156c28a80bb0356058448955ed8176062cb07557b86523172ab1c33d179154ae7d08c60a67f0f4405d52d1ac7a018a908c1750355468e2389562a31b0ca462d51638e4a48da435c18118c11c9627887248de31bb427384e30de2077c62e83510ec21954341921118bd1cae95c95ed2c7118266769341192d1426384872f06a21d84341964b15c911461dd870f0eee57f2207c49b012649a41c786e107d218248b1861087df130c20740bbac820ce405d84510e560cfc5778acf07de481c92c8ae10a124c521f7c3390e560cfc5778acf06c61ca49bc888124ba2ba428a886b15ce15642b883ee90d70ce4567912b0bd617bc99f8ae08e570ce419f8aef15c61bbc032855b08e2145443544518176590419c845101a20cfc5778aeb159e582c17084a116520d8c3948ae902a6053c1f883f726f2024c06b8ae510fe2b8440694548bdb33fc9a08c9c88a302ecb2083390bda5914b1a82e1067e2bbc571918d15c2024c9e684510c2e129c39581532af60e9457380cf0d7e1b6403191b10ba20abc882518d8ab61bbc19c851508d621ae9f88ace8e57024c17084a702a6033c30b929b25a117b619c95fe84e333d49a08c988183335c9a08c928177590413880c12c560ce4060833f15d202ec1f7d3f515c102ee06883390e5e17bc23b80bb15ce156436c8fa1182e21ac0b0883506fa4c4c4308553065210a455e86410d2502ee19c88b711761cbc343856b0bda12248b980d107de0b6c25c872f0ad61c24ae08369045219fc3ad872b02f255048c180bb01da46322f6c8b7117617b2395d31323061d0c1cd84d48bdb03441f7962481830ce4060856f00ca104e19f8ae281831cbc19c85652c6a145419f88b9116a2b8c2ad8471281e20bc4188835100e1ffc30088612c9a) (q (ReplayFast.packedGroup 6 0x15bc10396130183145402c857922ba050c06081ff036a193c0e3c1c7275e077a0dac4550856109c1fb81b501260e3c51b84671999024e0498a3c8183016428a856f03b6081c0e880c10a2a15e48ae8cf12c521194667927d19c9030606096292c7503060e8851500b215e4060859b03921194b1d41d183b615bc103851500b215e48ae81d316520fdc0e4845f018247c4573817f04e10726572817f0c110306570817f0181050e28a80590af245742b781db01a207440e482070286071c8f881df947a11f467841c7876628dc23e8cd28287034422a9369028611e40da8893147a15a41fb866d0c9a12e4942414381a2050c6678a3d08ce4fd4672414381a21154a1a91f1083e28dc66b8c9308ce1bbc42885a31999024e2338ce480b3034c28a882f106220cc41a88070c024b94430809303fe077c02c872f03aa072c0c083b3038e050cae086830db20f220a1c3b3077614542b78143077a0df443592b719e1050e3a28142838f074c8bc917b294101660ef83bb012607fc4188601105e487406985150e1e15bc02c86930db221ac9dd837d03aa072c0e387770766050c1dec42908560fdc25941438e7e1d1c72091411c86050a0e3c063243a1a4c36c833d25520df42ac84b7100e15943278633085210ac1f88551236a181495086b30d72435c1de81c68c0b1d0c3029291108a0bf42f646058e1e1c1437582fd0b9e17b683b90a3050a3c120dac47908be28ea02cc82f243a4ae40ef809303fe20cc97280d30a2a12e45d08525286a05d41cd86d306ee0df419e92a9210e47f402f81d523061cf4ae2874700c606d402c83b3256e0f2c27285ec80b3421c0c5878505ba01646c08e3f0516385202cc5570a0e105c02c86050d8906d61bb84b909fa14042ab83f903694ae64bd950d12891a7e356869ea5532eeca868bd4a523062ca5152258b3216ac37551fd80fa421a1d9c47908ee29020efc09303fe20d443088310c0220bc90e80d303be0ecc39781d5030247f4948917b0db228f45e6922519e14a4628a917b2bf24eec0b0851522f657e4435837d0a5e1c242b5818b00c60b8c94884290856152c28383d723094a463a2874728324f3a912c2d508fa17c491251fd867a45ec5e343b381a620bc90e809303be20c4300851507661a4c2ac86d9099223ee0b094970e55206e32792a88e575764a8695c68e0f193c24c84228d2733d4a868c98838f1a4c0dd950d038e150a349ca29192e038423384328767577c66b41df974250d437085cd06ee0e3c4ae8c932a1a335c3979508838f29145038cec812720d44308833107a20bc40391a501a614542b781db040e03448fe870901261cbc0e3870708a206ec19f8aeb15ce1b642f78477256e1c4c1be84e709c6499c0ef8ae506a2206c47d41c7a3fa034c0ed856f040e024c397856b105e201c25c9613067e2bac1d981c70aae0fc41fb8ae525a6111a1d9c4770bde20cc972883d0a2a1caa049d1fd03b615bc10380d101a60ecc383833f0e5e034441a88611062180428a8ae115d62b9c24d86d9067a21ac54b837d0126499c21583e915ca19042f584650d251c1e3a588310c021454250864f2c0a10ac369845106fa21ac38343b3a3fa1cbc06987090ad612e494881c70aae0dec1fd833107660cfc45b5291a3e20cc28fed1fd248b0cfc57751fd905e4874a868450a2f34b9441e85252571384e07d848907ee113a383c1bb105e46945738cf502fe077406b82df2a660d1c5e6469787ee4fb4af744c599ae33342b5872f2521114619f8ace84db546413640d38652034c0ff8339076f0cfc55e40d38672145450c845118ca11f42bc88310c02076c2b782071066384c1db8c610ab21b64262837d106a2184417921d126224cc03182cf189a06eca868c690e5e034c34b91fc81a7286428a8c6508fa15e4417883110660edc63084b70ab231340dd9179243a5434634872f0ad6018c16780d30e0e1d1421451798aca0fc41fb8825140e317a1dbd435174247c41be86d3256e316a069ca1918ca018c167851508fa15e441d87ad126224cc05f80cd01a652fc1db4e1382c205d4a954b658ab221b2435c55909891a5e32086510c921a5c5b28ba70caa316c3b0904d06a245e462f43b782460edc070802318be12fc94847078aae13dc709875b05421d621dbcc651432018c630847d059e457441d88350f5a2184093812301ae038462f83f7076e45dc92285ef18b51c0e23e846718f9114619c84508cf7119cae944518652193c499893108a207fc06884a116522af421583f902fe31349a08c692c0a48dc2e68ba688a311443769237277911466268a190c9e101428a81d50cf631a42b587650e5e581491b845109ee1c0c383886b262d19ee0dd836310a245e406b867b18bd565e1fb8487084d553616582d1016152fe25c91dd2869526630b83e4a6230fdc98854138ad24a42503c46701c2201c8d285410a7a281a9fac3f70919166e1fb84830b354dde0709376a37b034c8de51fd8aa6072421451e582c207448f286e697ff47f45ff53f18bf60e249b1c7eb10912ffe2338bfea67f03849235331859e5662996c2cf2a59491e5ff91fd89ca10da84dc2cf0d3541361fb848325893e8603481248f0b193c1fb84870f09371e3dd91a5101a20bca098432982b05a49a944518e5e305491b85010e1211441948c5e982b) (ReplayFast.packedGroup 6 0x25e44be817d0a861c0418f83f504522f543748cd7101e33fc32c82d50cf60494013805f036205849a985bd0dcd195e41781d106a220ec3d6881b01c20e44594853102161014350818b0e0225b418f850b04521b7c1dd880f16b60d74a34895712b2331c16886590cae19ec092802700be06c40b086e727d216f62de86d710512d6e650865b1939203e3b792228dbf20bc59481d10dbe0e44350870106a2062c18f8229101d268e0e1839b86c60d541af8cf5073631a24b6c39b197e0d7464c484383c6078426e896c9037201c8d2933e901f20bc0e880e110761eb4378946905a23062378c83b0f5a1ba45dd46dfac1a324a1cdc70106a2062c18f831b0a6250d45d093af02ea0e6c36f82ef0362004c114809a8d432d6c67d8ca08c6715dc2bc8533101d0eb607091a5100e07441a8875f0caa491a1c8c10b01c618cc350845508ce11e41d689a51346344c32781d5084e206c1fc8391174e48da350cb2901c61bc43508c171a6a4ebca218d128d431a8459480e319d60d54319882f107646943f28e0918fe45ec5f0872d85a20dc2378c6330e5e1a84594922701c60d7c1aa8c670e12570432a86f123d61cb2374c06b024a0b1c03146a18c662ca40718c9f196e119c07086a103a220bc60b8cbd275e329442185cd0a6e0782350c72f01c2119c1ac8c570e12570432a86f10dd2204440385370f7e20bc0ee84dd0af118ce07192450c66119c8fa463381c62ca49229179037633ac69e8729245e1a842ac882f1a6a19b431951f581c645e48fa9220a48b332464f8cb706ba490e233922783a2488641781c2a2f30d8c8bc51f5a34a2e8c0e8917986aa34025a9cb5b16a545ce0fe94f8a2cf142c9dd486b8a1621aa86bc50d29ed371e09495149a7714649384c7b836a4a7a266c46909992ffe8fa92749047118c41145cd8a2617325ecc4e30ea9173623c80e10b992ca60ed856f0216081a498c38f289923ee23e8467196922e63c28c7a916b13bc9cf487188ce11e4651486f837648748d2872929a520f61ae865b0b4518ce9d78d128387038423386330af214dc29984d903c2070cac1480f89ba1c123a0c17525851cb68ae94430e5733cc9d78cd48e2714dc2bb470581c2580421a46f181c2531437441c78aee45740e346e981c2119c319857706a220bc3b091a5100e19545ff45cd8752371a01dc3e100760e8c2e687208d8f119c1ae85790aee137426d93aa8d430d7493d469788ce0742349c1e103c61504270466d88f2510a319c4670aee0744417460b8d661aa4215460988ce03842898843075220bc6e3880710e5181633994a88b47469490e87510ea61504a67459b86ba1f743f1886f243a49749e084e08a130084007817a88a327e40348bd8882717148a6422b845609ba1dbc37b06ee10a21d6cd3b08fa29921d5ceb702323e0a1d0c75309c653521ccc6d310b50e5e30a9344870b0e144078cd2870b11dc9564331a4ba47fc438853725dd09c6291926a84db182c38e41d1900e469407081c983c607842729356820311f40e840e38672072402c80e303fe040428a826d0e5e45ecae086832bb2578419e81bb11fe27ca136d17b2ac5040602c81c901c61cbc28a957b0ab615d44178831106646944038601107a040431995610db20ca4af593bf0d4231340b0837d03761bc4389833d0bd6181404a8270820301640e480e303fe1454abd855b0aea20bc8d28609106620f4403872f174205d437486e1065228646268931037648f437888ff18be0cf4302826d072e0ebc04a810124424612136cba10da61c4c2f594352aba472c1d08505034209b2071c1c90e5e016428a856f03b6081c28484510662104c194855b0aea20c430083b7067e2b9c36c84c910d6059c0b5837d070a14542ad8575105e15bcb1c93cd2c8a11c445a88b90e12201c0dd856506d203ccae0822915ca19540c783f31cf656ac21a83ab075a038c363872d26990cc6397851508260ca42ad83310aea55841cc882f18c20d44403870925a114260e4872f0a124a6c29084c5067e22ec45b83692b8a2eaa284c1c900b21454b1c8413098a0cfc2ad8ae1159e15d40dd882f234a201c28494aa898b0cfc8b941d1a44e15e20e4c33900b2145426281d10392166c2ad85750b4620bc418921d0c021a4c36c88fb277d07260e8851502ea07242ad85750b4620bca4b921d0e5507260e494972ac50746336859b03a2156c6068c932ac23262336c66d0ab656bc2d1466dab5e07220e8c1d119ad131602c84c50ab611446069244845b20640bf85150dde08b48b340f3891e03ca326d17b13f118ce64c8e0918c118264a38e09126518165dd8e091761168e28a8575105e46941e49409181a31322cdcc9519c651e466d44c5abd22b8a1e4cca11c1231a21d9c03f2ad909c629793ef03610746ab08cf48393338ca048c5c838f119452f41b58976490a0a1c6712621034e1658122818311f42bc40598672145402c915d0af203040ff81c70c9e07540da40c1818215ac28a80590af211548ae80d30ade076c1038143039225a44b58cf10e5e58a42328ccf19ca499c1fb93ed258a0e4c1c8918324ae24520e4c56b0e9615e422a84b90e5e07440e49629101e591c4b8926707ee4fb41cd81dfa306155a0e8c72f01a21c243a09386839312e4068845512be25746698465199a1a5c262414383b6)))) (q (q (ReplayFast.packedGroup 6 0x15e422f880f1491227e0ca8a6d113a1d7c7d08a67145e0d5c39489d1068a29ac3c28a5f0ea219541fa8a4908be447a44ec76f1fb229aa3afca3d0ebe1dbc891475f947a227c44e833914d61d7c4e88bff066a27e2891c33914d5447e363833713ca07cc4e84c4d8cb60d9c6268a5e8d8f1b1c437882ea1374ce44f24195947a0654535903da5320da481cc323144106560ca89e506da4ce426cc34513a106560ca8a670ece51649c689d1066628820cad0390ce629a43418a5f0caa1454232857909b20cbc4178195144246944fc917b13a205fc9098a2ea07328f439795c1144240e43b1832f14d540e639795c114421be41948a6a9fb30ce451e4fa1840234ce3af89d095eb0cdc4e8475f866e28f22e4c6fd0ebd10862e484d524d6108429093a28c7f12ec25e854b0a9a18fa228caf508a201b40338a4895eb567c57a4d13880e0f0c1c44d0d8d1610bc23f4a0785ee0bec80147cd940e401213ac6ab23d9089600880090135000e3e487cd044a000c13a4cb9a23e40f42c09122996b064c33d855503e1162e0fe858a996314bc8ed802300fe0f9a4b6c7ff0c0225b2652c72906ae1d42651c0552901313e0fa8e06989b064c0838c39837a07c260cc77327592f860dd926c977f1494a8181ff128a50ea5d3c3672671188e355862296530bf41788fd8940f3ea417b903887fb0ff422943bf88b60efa4f7c45b2a15268e23980c30dbe266ea18812292fb0834aed821e92f31b2c175496d86fe435c991841092b306ec0c1835f03c9255e1019416928b07fc97449358b7220e41c488fb8fd61f0a45cc1832971077e0d581b302e613e427f818903bd21c62b694c090d7219490f94f490cb14542bc4843900e487421a426d8dfe1bec2d8920104d919c6338872f295120a629485828fcf14c438f472d8a860bbc00c953083db06f40f6472ba0063e542618ff88e270ce48ac46f18cde1af2374c807234a16b2373c48323811b7e2ad84730aed136642e8865100e49742bb85790a66136421846d78e5e1d22350d57f16111a4e7f682fd214919f623c8fa08cf71c243b04435886e10d427193988cef03e48b944398ea62e6c21c465983ee4d9a319c467103620bc38986328a83078c0f084e509ce14fc2a0843917361d52328c82f108516f60fb915a8a87002c00482790b4a0bba246c0270b6a1034243c3c507110f2632a953e873706ec1aa81e083730d742a1414381c6024c0a18b29037219b48ae839b07924cbc3a08c61199e062c38082b28793335c9d78cf48737324c9d78c98837319b48ae872a8287024c0dc814307231cbc3b186830df109a60c587012a39050e41791a5028606ec59481b90a6220d4430883b0f5a20c4300809307ee042c2b7886f0792062c38082b319ae11e41348cff0e8233d41cd86d30e864d4c435933502c20df42f5806303620b3c84d805f024e19041c8439b8e8233d4298848c84d30acc66b83f7090e19d422780d70dd207840e28bd482872ca40dc8531106a21840498947128a09a40a18c9d08fa1bf439787630df2018c32a86770cfa0b3c90092f082871bf41fb81430fce1da40d280d7192611e43784269965232844a28947037214c441a886110761eb4417809307ee15a42b792b1189a062c3808269193a11f415985bd266a1c7c1cd86e30dba0c748cf8e9b097e177494242b3a2ee413415982b5063d16f63a08c99193a14c41fb8743091b1c842f5847d00c6426c32091e503aa06c41f084288737324c64e810b046608a45dd861f00d60b5432885c3024e0e4605f83bc84d31c0429883f7090e19d4246844f1926035c23c86f10c2a4a4416e8269108a1c820dcc82f234a024c0718c9f1c12319c0dc86830b2106e60718c9f10de3402049c391165206e4233847d01264574349809322ba0e4459481b908ce11e423e839b0e8234dc6998d0d265e1dbc309933511710e6e2338871275e457465841dd8c264cd2049c1b902160e44594846708f211f404981dd06aa20bc8d281bb03c2045c41b41dd90761f940dc88fb0722496c0dc8467165221c49d78cb10ab2142c47d810b072211e423e8093073632e49958c4f0e0216f2049cc97199a33a49d786130126485c29889ef0cf506e659483910cb206e435081dd0dad1a4e3a0899d13361a4c69946d7982e0d542bc84dd242646943ee95ad0e8230ca0eec1b90d4219640ee8391165220bc41a91a510c23824909817d29de14c494c925b06d21cbc3b186f90caa1bf449a8c7d251e0b5c97846a1837219640ee8b2907221b5c4178c170d411b5e8d28e0918be195e1b492988373196459483910372305c3a08cb0837306e432c8b29192e0e440ee86fd10761f9432b4693a46a581232cd22703730e440dc81dd96520e440ee839b0cb2305c34986c70e8234da363c1bb0e524b642bc46a18e823392349ccb1275e19b4651465983ba0e6c417883b0fca196433d886f2b5a30e233dc86f19d9196641d87e5105e2ca40ee839b0722325c65c92b1189e1c0432bc5bd196a0b5c1b845bd8ede06943968bbe8a8748748d2869287370e6c1b1835519d90e6e64b835d19710776594839102161d040ee8c1713460e6a1fac4990c26193c35d439b997e1b1c64c41dd81c20e44594853102161594202882f107646940e88a0710361eb41a8865703760e6c7048ba306aa077425b855918d2) (ReplayFast.packedGroup 6 0x3fcc01f80d50032075c7cd803f239a4f1c2cb902d05de2bd28fad02123ab0bec8165175a2ea0a2c1429012a2eb406c13e9028a2d73b7c774827f1db9265e97d899698f3023c8b5499798f2265c1968b08932f0ce46988999132e14c407883d4991f081402e4c8d83fa31d2643c7630d01168e1ae85a29087080442144358f7e220c3dd880d01c2196c21a44e190f61edc39484e12425072640487b703912fc6296870117e132069bf8099006a0762564cac921ad31f6046855501bd31d607b927698db055c2834c658e0214c499a91d50e3d208e0ba852503610d960c186f706ca208a62ac3a908c610da3c2c785182d04963d6812500be46025d7c51508be2ebca2a8807101a20bc43f85730a6a4de25d7c5150dde14f429988768f67061c0f980f71c0d04162ac859a81ff15b497d95a481d707cc421852b01d6161c0c38e07095e041407f92150f652d660f98187020e381a3d9c1f3030e381c07f86770a5606f40d68baf03b1039625c92c30dca51343a480450f660392564c817100e245a512c0991cc5266e2319372858f0b1c964493f807206aa49ec5dd0c3d21464cd85768eb34a3c43341518eb2054437e92208bc7038c02e4151991e05445ac85e323ea49c22f1c5e301ae321c3ac850110a228940708c7d22ea31d43768065191a4824564817f252a3152428c20300ba086c64645e38eb21bb44288c5482a305449238c8682a3323c3ac86ed18ca054464685e3127a31541ab87290e9e220492e915d288632044988c6c927b31d42ad8577105e487463287590dda24f43a7835718a924f63948c548bc71d6428285e3144a1c0e07b8c4e8bc711e4239870318da4d9463a4151837a323c3ac85050e1e24f422a8151127e07d451284730e06178c63a493fa2b60a7c703493d98ca21ac62a415198ca24f449f815118fa1c0c22c8a2518ea07d4911871282a311540de8759127a24fc2f18c7508e628940fa81508bc7140427b935d2826178c398870c8eb31d649105245830e44c414f93388eb349ac298875916b2061c0f9893d127e06bc0c3913102e605b41c147598eb232048fad26b0e8248823acd245190e495c6328c5523ea32342ac893d127e303419b8c8f15921cbc3ac928f0fcd495e92b8c8f0ec6488292bd245190e1d2c3bb925715921d04938cc810ab2303462a5245a48a49ae5649257866e3192923c1f704364882922cc6524120ce464646398c72100a91ac08f07a205cc0b68185231d1eae3d587e2a09b413415a9176a45f170c38d41858a620324067885f00ee483490a81852465217e42f81b2a44703440de80f103b148868fa8c8c928b2514a81942aa3eb0ce463251ed8a5a0fb28a3c213041e0c5a243c5b9090d44c60f98e069d4f3a9c8a383c5226147961c784228ec30db408387610aa21554229850303e1476e04a9180a38353bc4bf4105831204128bcd1b50c6a50828b9c2f1222d448e0dd94f2a23f06f404650f380ae52024bac3fb242925a60c381e89047208c0f2495d801a25744ba896112e250ac18c8968a1370b2c4514bd180ca33f2164c2c917a20b3c4f942c9858e0b24520503d93c6019451c50399dbe04347374fd98fe21e440384fa18ad652ca626c1bd11ca238c8c14af585f64082059c0b3037a0422535ca6b1fe529b6142906894d7404c1408ede94d30fec2574a678a560814a824a55abca0dc2524c6ef2bf6543251ec261238928be1d4846301c24d1a4f2c7630df1274601485b7078a130c1c5889fa6c617f205bc72f037a15b40fb87bd0ece13ac27884f30eb202dc70347d9900e487473d84e30e991d7e10185848c9b062c18d405980b228f2159c72903760d8c3ec42318e02062c29887e7034a0c7c18d8e9b23c208c4005809b0361071e394836105ce544496d4059a072071c41782b300b229b2159c2b314d60d141a1864d13a10ace159889f14d90ace0e3882f00b301641ab8a2e80b32bd402c8a2f10de1d7c4f241c795ea016453385770aea145428b851314d6274452487010316203c53481c708e20acc52a4af580b2299c2ad8c4c90f321e41b8469f8e5e1be4986869f0dfa14a494786790e922886a23865280b328844f2856f00b229540328a6b24122bd2699c491261d313602c8a5497ff1a7c9864be181ae27ba510ca5f14d6043c1978a2094bf14a43b88a0d83ee486a34fc72f0dfa1a7c87949f982fe2f8244fd03d147922761b69338908714ac2c24785908620ba3afca670b3629ac3948059207229543c28a6908e215dc3af882e8f0b1c043b78337066a27440d289f88b37145498194f489b31f742cd886d243a136c9c941dd8ede2ffa02cca3d03ba29ac02c84d8832b064c2de4059832a29b40ee8a6b0dde283402c8a69147a0b3444f889d040214ac42985851492115424285ef14be196c3c28698913f0d441ae909a913b065402c81dd14da28345348a3d14d6299c51783572bca58c23c2d59b10b907760ee8d328ebf4874626875083bb0654536805914d228f45069209145e0d5cb1883570e52299c3ee87e3243a49743a7875109b6195432d8a5f209a58a4524407f831201fc8c04059947a1d7c44e878514be28bc0ca8a6d1f420d5c533889f03e6279402c86c7265e29ac22f8a2103ba292244fc9d1113e0cb4510489f8ebe3e8453389d1068a29ac28b878514be1c0444f888124ba)) (q (ReplayFast.packedGroup 6 0x17fc7b3829b1fdd059611b89350b760dd40b1828504fe082c2e580a923523b94423884910961fac3c7838b0712101421f8e6b009601d43bc81651f2e094c803ced91fe3075c7ca4f979db63dae0eb8f96887f08dc0b1827f0b963fcc804843f04aa042ca3f8e6e9dcb08dc2dd85fd0bf61a247728ff31dbe00fc9e3871120593b967368edd9fde0a748004e6d84a63b6c388803f278e4042735ce6d1cd6094c7344e6d84b2097c7f749358b761f0c77287c88bff08dc1c685bb02c60a1413f85cb0b66227c2ff840507121fa43f787831096088c19485fc913f3fcc76f80390d234f1c0eb902d06023e6a2ffc25f1db23d9c01a813926d916ce7348e49007e4f1c0eb8e770602397a1c6c5d5078a00ac2dd89351072190ca2d41638b963fc43208163091a40748db80431ed5058e11b85b3202e16ec2e58ff10c820e342468a3d20d6094c80e90191cda401c38885d5113e27440b18edc871b172c7f885b3202e16ec1c683bb046e19048ba901322d600fc9e3901d239a171480c86910e2217fc42487eb02c639e601991d88b67172c8c38ff0871b172c7f8838d230e405a1c6c6410b963fc41c68e791cda0df4246901d1ed616cc0eb8edc9edb01342ea8247044d3dae1808f989cf319048ba916b03ae3e642e58ff10c8245d48b5803f278e3db257ac5c523990e362e58ff10c8200e413190190b6a39e48ba901322d61a449e3901d202a08dc12a90070baa1c442fc884710921e0c3f594671ed604a402a8af501322e840eb84052c4e3e641c69016a02b00e48db4e798b9641ac7f847f1880a0e223f6c1cf0aad1e2e3f686448b970a0c2e5901d0e86407a2e5c2830c820a3476e81d70606172a246c77d2792173c9e391cd046e009402380390f1645d473c8a3d04a6123480d8fa5208e409482a957d201e082c05383750baa013403a87890f061de4a388155060a46bc81a448d850a3e6480b9019200e0f14246819d009a1e463f8879100e91e2e11b8ebd22d63ba47718e49147a094c2dd8ee71db60f142ea804d033a01d43c587911dcb1fac41683890c8617ea685c5670ad61dda2e5d41f1f31058e0eb8f98800b0014685828102c5001600284210b9641ac73cce75050a39b22e5c0050842172c77287451cf13b9601c94de9a173fc41428d0a8ba3564c8cf81d8800b00142e882850502342e7ff8745200917460028ff102c70a3480d8745203d057e204811b148d00162e881631a16057c21085b3000a1d1c3a28dab947a1c72002c2850e1e057c013805f208e001451e877d2afa4154812823704a616e480785d5009a31ee2fe93e300e900161428fa502be411c002905e8ba3342c0af84210ba216ce9e4914d0b66172c6d545d19a16057c80b81630e1e017c2108f99035606742e887471dca40722e8c15f202e406c63d85bb147a1df411b8253113d058e2108d0b0ba2058c0af9017207240642e5805f229a1d1c7cc81ab203a130c0ce87111631058e21085d12072172c685815f00be1d1c0b19049208a45347cf81ab033a1c4480a416388421744685959502c6408a81cc6ab04c2524a811c7451f51405658380c313ad058e0138005033a28f4a0c9059046e094c1e29011009a01d43c480618f0620e2002c375014e082c013805f09860164061838d0fe206ac580806102c60012772c4c300b2030c5804c7b80be06ac80d8f99203a405c0ce840d09862c022e8c4211a163b9451e90150b66174463d8dab947a009c0218dab236e08dc129889f050a41548239025201e175402685fd1092212c3f5878f0712030c039489fa036406480b9007091a0f142ea889e98f7017c63d5015947a017c8a691cf008e31ee63d82851f323db6180901c98f706ac63d905f2afa411c7d284c31631342e68587471dcb1d0ca124d0b9dca10846859023202a46ec7b69595147a14842658a4f204a0a142069016a04b41541e29046a047296c80ac5231ed9342e0618d0a9edb46ecac3925e9a1746ec8a685d124be50d4a748521160e01a46854ee5a37636ae6d5914d0b8a172c63d4dab850a40748a685c50e22406263dd05f0e2241522e3d06308871c4482d442195ea108421f86ad0b96171c8a680470072110c13e8f99202e39b408c8747203a130c8dd80588887108457a84430e8e3bb2221c421087e1ab42e380391c92011c7718af50b96453475e84c318f6016416582cf023e3b942218cf098f71b4c2e5914d23751ab63568edd04f63b62356c28704fa3fc22e3d3b315e9110e3568eee887f108457a90131dbe0a047f985cb229a07640df95251f361d14a918747239e08dc8dd902d000e011c01c90231cde130c02c82fb018640e408d9021071a3db481282e90fd202cc22182290f0640aca32900888432bd46d58df7202a47d40eb81cf0b8e18c4329874523a61cfc3a380d518f6155c2108035008240bc13d872b1cd20164089811f1ece10fc7fd45c78b8e47d66d6827b1b45171e0eb92210b8e165c8e980d500160bbc923827b23e9491e80182fb1fe948867cd827b1f2940566d58af51fe2075c7cc8747060640726d5d3f915e936a6329873301592bd68ba916b15ea36a46df8dbd203609ec7ff81d7007e3e949c780d5278e006482f86cf05f640d26d4c28904fe3fc46d58da9007e075c06a938f00324f1c36790151f320bec80e4af5a2ea45ac80990290506) (q (ReplayFast.packedGroup 6 0xce45a74625840214ac2c39209123608043de83bb184a210ca2c86250162018c0c5852b035e06cc48e817300ee015c8db82e3109a42bc11d907e923b08043de83bb184a062c2958bad035e06cc0b0805f2902323ca2b8c47187a4ee4617491b8a5608040c581b3035e05b41148a672a36073403e82010f7a0eec29585871086115490494590ace15bc39d81b50aae0fc448d848507f648544948927123a53f4487491b895e0ffc49480651235106e2ab841b271d227e380889e825b1c040964aab84060172505c36d27b928262d19216913f14a43ba812c8feb21bc97547e988d22ab21d0d21d100e196c23483a08f7b1fd442987bd0ade33bc3f48c31155633bca248c4910a6282c61847e98f7a1fd403194fb240e5124429889f14122b2440d87e8959333bc5054a0980c630b45048c29168e0b5c32d81872672381c14f82b52055227e4218455113e30b45048aad1851227e421845519de15bc03287e90ade2b2410d889e95932ab410d8c36955f423c8184aad86ba1fb2555c0650436312a505d4fb0436282c6058c09168230040c393391c0e0d445f04a0b8a56161422a94fb0436018c40d8c4b169e30dc1ab8729030e196c703875101ae541a49ac329167d227e5048a05142a284c505806506ae27bc4ee80d71073061c898481b8672018a3fac06304360ce461347ed8cb610d407085408f7b1ef4555806304360d1461347bd8fda1fd4429852700c653ec557858508aa2ab42b7821b0f7a2adc55c80650dde196c53d881b10fe20349f080d71c0e064c1978aa48feb1fb4293920729f6161410d87bd00c61fd41a28c368feb018c22a87f510720d1462548399072078e0bf80e106ba10d40f14839868a0cb45a792fb17f5206e3a687530e520d6c5f792fb16811fd650987f1868a018a3f7d1f70ea11fb69b38ab5067e1fa610d8c468f33064c380939c8f1b1b4c8be436581c20d923c5c51b250d1de61b595748dcf502c9e346d58a3601a491d468b8a1a0dfc22b83a90fe9140630985310f2e140438e83e507da1b94371926e8cd311cc9b54651834a185416e826d0c8e19a435e4231a66a184c38087e703160c6c11891e103fe48a231bd1e1063917fe806824d1fdd173607085cd0d2e19422fdc6ff0c061c8a2fbc5230dca183a2e0c5c10bed121e0158486832f005c01081972a5d17de37e85c918221d6a2d9c05b03e110b601b817a883f01141cf43898a46513437292c3253a1c6c2e1930502f24c22107c0e1103657220b1c337157102b60b48ac880e301c422f92de80e3308c22c8c1c8067172c0b182850b663b640198ff904fe3fcc6d28da3039e01c47fd813f085901c61428ed903ae073c13f8ff31b4a368c2fb8e6900e23d9c095842c80e33e54014819d06ee0a1476c827f1fe636946d180a900960454056825104860e247fe8fef2002170c2f0820f085e4b9c07385570f3a107c3c693a3077601c22fbc1cf1b4a368c09c842d8bee0592056cf95009604540ce802900de1e243cc85f701520a1476c8da51b4602b42ab841f01ce10b421784030c6e40021c4c243071116ce0198163050a461c771803f278e41240eb83011f3d01862e985fb00c2211a1c4c29d1fdd096e34585d9085e039c33087db0f41059602091dd271d00ce0b2803302c60a1413f85cb07123fcc76c8ffd0b663e540ce85ff1fde096c14d8f670c563fec348c6b7027e0b8a315c04b005616ec1e18d13022a3f622ffcf95033a0a1476c827f1fe600ac2dd804d048617fc7fd83c30f22344a2ffcf951b4a368c09f82f31fea0e2c246800b1d3516ce2e5838902c60a142d945f78e7640121c4c03302c60a141c48ee703ae00fc9e3905906023e8a1c4c163050a190457a8a3d22d505960198163050a09fc0b283891cde39246ec8e728713098c835902682cb172c73485cb00663ff40b1827f1fe60a1476c826502720b8c01985cb1ffa058c13f8ff30d6a4012019c163050a09fc2e58033078a05941c485b383ae3b621c4c38903ae3b7a1c4d06b03ae39220b2c033078a058c13f85cb02ca3e5472f906b1f3505962e58163050a0e2476c8033078a39a401a83c104fe3fcc0b28ffb1b4a368c1c5848d8e7a10fe9c7841b0fd90e2e1809002871300cc1e2816304fe19042468301205a41ac73b4165827204fc738403382c60a1413f85cb02ca00cc7f982191dbd00ce0b280330432058c0b280330b760dd4142862b0416190424691b720d63bb40218e491d7a39e43f487ef0f06212c41c8edb053a3bac34485d30bee1b54415403382ca058c14285cb1db20e2c7f78033053a40041c484071ff604fc17186b920090e262dd83890d1218ac3c5438b8b960e2c734838d848e0e321c5c38b0b96058c1428ed902ca04e41428ed9006a17542f5837d048a24d48d48f670156371c02a958101aa14bc0eb83d50dce04221c5c5cb02c60a1476c803380663fc20b2c163050a172c0b2802b0066401c1c5828504be16ca1c5c28504fe227c737416582c60a1413f85cb02ca3fcc76f803f0d2105960b285d502c60a141c582531db600fc9e3901106023daa1c5c5cb02ca17542e98edc82cb08dc0b1828504fe172c0b28ff31dbe227c01f85b3278e40b438889d103ae3e6a0b2c1650bfe08dc2dd8163050a0e2c1298e6d1db63da42fe803f015604ac42480d50fd61fc21c5c5cb02ca) (ReplayFast.packedGroup 6 0x1bf42b5929929860da40cb466589ae137c0e1872912de22ec44a85170cca239492789330dee0d84472896f11362f844b1855b27e625cc25394c7111d231641795708ccb135c0e188bb09be19944b7488f8ab621da442c55d12cd19961b181bb0a2e4bbc8d287bf105e220c44d899f0cc920ae1bd84bb0e0b07342ab44d789ae1c1426f81c311360ddc4b7889508ce20ac472818723821ca437b8361286a25ac28594da905725bc233835f244d135e382853109be070c44d84bb06f2007400b896f112a24cc0c58fa1296a30b48e0948911ca04243948d8309ae050c4b14775812a1864a6b44d78ab60fcc2338561037603840e488ff09ae2092382c4df03861c1444d475b85421d6a382c37712de51344b585590e0a257c04894bd29b2535c4b189730c320fcc48094412382062c19289328e0b25bc1bb944d12d615643ba91a5243a20ac38288e4905714c4616818712664b6c8e0477592de117ca31896a8e0b382460689330316470226fd2090386137c52f88e489bf070c44d8775261a115445d84df23f6225226fc377289a25ac2ae817f07e606ec26f87050e4e1ca432a89e512fd137e0bf84de8eeb070c986877512c6127c44a477583b6070c44d801d002e042c084896302161dc4007801722e2026445d80e10ee2257c0348e5c87031efc44187bb101a196c1b18bd9086d070e44d8377066e1dd41c083550376070c294882b110a22c4a26930d0ee21c0446288c708aa05f490987b71082222c070888f118224dc9c188d0911f06ec2b083f32a1e1c9c39492fd11a9221690481c29057070c3ba8381066e482418285290ace065c37e932f11a9070e0e18337119220ac2d580210e020bbc948833512091dd60e183370eea297c464477583861dd42b694b510570c8c49d477583f6086a1c0c89b038623bc19b88ab070223cc00b801d001e00842b394b511ba0d4c2d385a1108633bc22a88f70d0a0dbc223c65b19710e063ba94588387226c1c0882b0a620ddc00784bb00420de400e801703865134476915d105e487422388f3109e23dc7d0832311b9213e1ab899e888f1dbc92d88f70e520d5c3a786ed034a0cd446b41c386aa226c4158377110a213c37e94ef02fa484c3dd91a5101a20bc0e1915d088e15dca2692371341111e1bb85330ab650d402c898f10ce52f432a8447130922161aa889b0d8e303423294c90ab22692427c1bb06aa15bc1bb85ab004251344c1870105de4a4419a890890570cdc1c088ab03760d541bb89af289a1b1c46388d526d64a640c1836911610e06042833711360ddc1b9944d111e221446a88c70e520d5c2858559135e305c9da8877105e22c437a86f3243a30b44cf87510a5a234432e88bd0ede0d9c88e837f07022304415864f109e191489049af91361194a6488d0911f0ddca26856d113614c4a5a81872a5e1bb499c913110e20d4439380f70646250c49c888f0a1615642338876934f061ca7749a586ee51344d5499d89464d6a413c20324b1129e253935a8ccb0ddca26915d133a15e21a0c3a908be19941e585b90682209a4d0c4651355267e394865b0ea12676a6489aa930726d44d78c131285259e1bb944d135125360dd8c128ed301a460040a18dfa1da405048c58e02260a44dc89b118a0cdc4b34937893a4da2475c0691c9d226e44d8937134223ac4ce89a7265e253244dc9671136267c2b394b5067226924d0c99d1136267c295856703f6061ca9789a1126e1c0407f49a1933a226c4cf81fb0a56061c2b38305043656924cec89b19de267a44dc89b134a0ce44b3489b8a620ddca1a899d0ab2142c44d8c17105e46944d089a7186e23ac2b6933910e252d41a88727276a24da61bc53106ee50d44ce889b182e20bc8d289a1134e21bc4a649a192ce12ec1bc856b29863e8439781b511d624dc0db915e931b3ebc1798fb49307159c294952e913753244d0847108ee11f44c68983297a226a618c377286930b6380856d032654ba2a3c54d0a8e141a332c51325d9198e11482e28b1f198c2c78664984b0d5466346d582fe1b5212dc62904b530768c0852f25ed133626692c6982349e420f81d898030ea41bf83f32c064b3c2194bf58e524de490f941497e70ddca264be190e21cfca70478588ca196c3c24b47923a2a9a3d9c7bd0f650e263b783888f6731d43d98aad923a2a920b1c1630f7b0c8c03141638f7a058c03181f704360ce45fd47bd8f7a058c1008aac959312749864aad80c60c8c19b8aa494074a645a849358eb24afa3dec1630436280c3de8935169d1ef602e806304361ef455b832d17f51ef6b05821b188e2fec3de94a50a56515c0318c4b0b0a30bc5648493287a30da501c163168e018c10d8aad14260cbc5014aad8a56161422a858700c6529410d856f17c22cfc0a88bfd17f62ab40328bf5090a2fca5f0c06304362f841978b4e97c3018ca52821b065e312c9978c08968f086c0b18b47156e2a941978062968f086c031832d068a2fea564c35906ba2ff2312c4f1246d058e312938d00c6206c625920902c51fc61d484610cb6500c9c0462580c6189448e8339156e1fc444f89268fe3247431287f11592270c1ae8ab505ae1fd45534ac9840647ec02e8ab6924f0cd405847f18fe207dc3128a7b123b0cdc03147f1a5f6086c5a786250fe229ea312c0630402482497d86251237)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b405981fd1136228405689b3040a0af44778355037607841a187bf065e2414441893b29ea45ec4da42bd93662e9c197893a840b035c070883911dd07f64d983451191067e05689b311360ea40598377080a115c0fe88a1095a08140cf82bd00d20f1446482bf02260b7487842bf9142226c1f980ad13660ddc00e80172ba23e1c406810910fe53d444e89b4857b226c05689b3080a12b422b88a1001e005c512845707e60ea415f9583057a23ba15fc51906ee202c97283cb06fe50d44d442bd830e115c1f983a90866035c898419f9142115c1f9851907520af419983cd0fe6201c90e89170866560ca7a865501ae23bc4da819f05ba0db47319485057d0cce450837700d22324a1a89a90aba1b6434542bd91420ddc893837f13520af4034943511910af61bb912706fe26a400780171d2e50d404c4205914226cc00785a10b32005c3108905013617d40358e9683fb26cc03288ef0e0626cc0c98329127502ee4d988f51312119c1aa85cc816707f405d8895016602b44bb889b040a25bc23382bd12fe0ccc42c882f243a4dec1a3c35126710cce480834711750af6a6181fc840b081467780b3120222ec056834712ed08160fe80bb112a02cc48080ad12ee0ddc2d08599094607dc32c858712be188449b87730a3e17d4a57912c83fb02ec44a80b3120202b44bb889b11ca03841a388bb03fa25bc67795cf12fd07f61a388bb09760de4233922710b20d8c1af883312fe24cc9728fa1254e14bc4af40bb816602b405d896f057a07f44728aab12ed07f63b381fd120225dc1bb800f0b42166400b82050b164f64a0b88bb12be188404e94af0bea01b474842bd815a25dc05d896f12fe0af42b38333030e14ac64695a48667226c0568977017625bc4bf82bd0166240400785a70b42166400b88bb25aa25cca71861d0d0a17c432d895f013a01b474f42bd8dde2394647954b117502ee05689771136137c19980bb0c360af2199c46508b20cca30dc55b17c2258a15ec97712fe1bbc39485150b4e007443b857306a220bc90e80f70e9a195432d897305be09e415e44df815a530c4bb80bb8bc62392059c0ad12ee226c0598895017622ec30d896f09be0ddc9e6895f08be1f6447281f910b220bc383921d12fe4b6c63a893290b30ddc60b943512d51c1e3ec890889bf02b44bb889b0166225405d88bb0c3625bc28a897308ca137c38388e50af220bc8d28e0922f624ca383c70709bf226c05680b3112a02ec45d88590c36169c4bb897312de145404783770b4225fc34284df0cb6568c753895e8e0f226c05680b3112a02ec45d88590c3625bc4b9846512ee492c38348598c3625dc3bb94c311ca1f660ff805c8e0f145425d83791f4224cca6188e5181e15e230dc9770ace14ac5338c8f11ca061c67795a4840b14ac102921a8667591c4b140bb815a25dc05d8333126502ee0598895015a25dc92788e5033202ec47280e3040625ba26fc89b015a1a1ca71896f08ca169c4bb85a112fe1a143bb87290cb64e0489f888109364974a078962833f0dac65a40ed81c603b2059c19f0946137c3978767094615ac1bd84bb0aae15bc4b9810b015a25dc44d800f0b42166400b87d9189a02cc38380e112c63e4c8b8861a8fb315ac1bd84bb0aae15bc2f7895f22e2258c383c00f002e019462644df833e25cc4b784a311360ddc383896b286a22ec8a9882f234a137a383c97312de11a460b882f234a1c1c45d84df911e137a383d17b113a24cc47280e112b1137ea6188e48947226c4b98469015a25dc4bf87290cb64e04440925d094621944b744a392e6226c056897712fe196c394938110fa4b9443f880d10c213344af888123fe11a426f84e5094606ec1b180e103c9128e44d80ad12ee25fc32d8729270221f4972887f101a2184266895f001e005c4728c4d03ee4bec42989330946258a26fce7b086e258c070885303ee2392266c4690a3217bc1d484cc89470d844f780d703d2061c19988ba833f02b44bb889b09be25fc38384a3033e018c4af810b06ee003c00e801711ca07dc2c38773126e4b3428f896301aa22ec04c94af018623aa383c97712fe1bbc39483770b4e00744b784670a2a09e4383895f07522634299855926fa25ac32a943505ba22ec199954b126623941b395648e0f145423386ef0e520ddc1bd91610e0e22ec4b191510ab62164417887712661f641a882290caa0b7415c498d8e5221dca22835106c220bc499921d05ba08a4971874c89470ddc1bc84a289bf137c4c6896e8947149c2519498931b1db4085889b001e005ca2c88bb173a257c04c846300d226344b1849d1d39263644d876d173a257c23183a928b222ec4b388e5130750445064967837605fcaa344df821602b44bb889b08ce145426f87650ae620bc8d28c1b12663824484d2dd11c9137e2b5800f0976156c4b1936929761236246960489af142c8bf41c381c21ca42348380815b02b426f81c312dd02b626b81c3117602b426b8021001e0ddca26817b1136070c4b58467004216ac177800f0b32305436988ffa39e1992447c1bb2af119964c682f51f5d02b633284d7038622544bf80ad01a2538445d8377001e0084a26929910ce1d8c4b5817b2766018c0b48ed71f6e0a841438fd0815b070c447895f09ae22ec44d837712c65134433896b0caa02b2447c4d70a5a) (ReplayFast.packedGroup 6 0x254c15e89490eea119c1a1882f0a5a16ac2d08021003a005c1a3895b134e533408488e105da24bc11a80e10d2e024c7b7830d1ed10d1e40391a526ee0e841a388e0857b15bc0568953113622441dd84b3086622cc15e882f0cd90af61d48467100e0af421b94550cb614cc4ad894709460d7a15ed21d100e14c407088e1134e30b44ad892f057a251a219c3bb1122119c0078017033201a451242d1839202b4448889b128e2444219894906ee0b2c22d816105a252dc459894f0a62156425183d511c1116e246851308ce2fcc4a7855908b622cc29884a311c2269c99c8871185a256c1a88727276a24ba251c48d105e038430481b902fa53bc4ad445b905e201c8d283a908ce4c9c22d81bd11c11236233834386ee0d0a22dc51308ce1ed4470883310761ec43d6878b065a19f40be931d125d0b461bb82d0886712649ad435f934e23821a1cc17289a253a0e4c0ad128e02b40e48333866e22ca168c161296e05a44a741c9815a226c4a394eb12a652f44a4845f06ee50d44a78c17105e487440391a503fe03441d481c9125e0af44ad89a729de23840be88730656035c87188fc857b0d6ca6a41c9a9d6254ca5e894908be0ddca1a894f182e20bc2ac81ff01a214c425d8379185a3e840e48205907a256a0e4c37706f614c4a5e93332a0a239c02f88d70a26117ca2284251066128497288f30be64b1a09ec0ad12a904961bb837b093e109207fc5811fc103d6a8781c8815b081405640bb866e2322059c56d030e4ce41b695a4815b02b405980ff1366226c05d80f511a604f44d6915d105e469492888f510761f9490e8125137a1ca41ab921912820d9c9ee88a52b5a24aa092c0ad016603fc4d9889b017603d4469813d135a457441791a524a20af207ac13d135a26cc2ac850b0a5e0ccc4dc916129b2241c45282d108ce15cc41d8467024a03d447a4125837a061c0f981e901ae0492199c9b308ca305c417921d109e26f4a66894103c60af6a6188f483c70d4c4a640ff815a226c05980bb03c6234c903944919de22944dc89bd01fe1fa447a41e3816602b405d92ab29c6229444d89b908d20af43b389bd03c623d40fb92fb065a250215ec0b3015a02ec95594e3114a26e416b8527113604f44d69171141a265447a83f30aba03844028162833f1ca41ab865b0fdd04f61bb9435066e234a05dc0b3015a226c05d813d033e0af410289b31312144c61888d32c5220bc8d2921d24a2213c47a94c313790afe477806513210af64c389b91362146422f8c3111a221ac2bc89bb105e469492894c311e5067e05980bb027a067c102c3390165067e056889b136626e44d68465182e20bc41d921d0fca213c4de94c311ea0d54b18892a827b02ec059819f027a08140fb80ad25f603fc4a0832d11a5081610280ad2b46226c15e80ff057e53d432d887d10fe4b944068861068a222c26688bc857f0d1446a40ff83ee03fa15ec87103ee169c2cc8be10ca6058c15e89971316190c2f7873b22890af616694f50cb621fc43082bd1302116ca9642bd88c22e7a102c0ad137207dc97d832f02a103fe29580fe827b067c2b780bb016602b444d813d11e626e44dd94f500ca22044c991ff0efe2344a2b8ba3114504f60cf80b3015a226c1028989137a23d41d48461109e196c43f8881101a47fc21b813d0efe03844ca88d328ae2292102c5a7017616840cf8685015a568c059889b040a239c47b84610bde53d432d953510fa21fc89b88e925ca2034430849f099a2232102c0b30b4e02ec2d0819f0d0a02b4ad1889b040a2aac1a285ef1136007400b8109057a23547c8888a857b17bc10090571ee2196c07088a6840b15bc032898b130253d443f8881101a47fc3bf88bd28ae210c44b845526ed067e0598cef033e0cdc45e419f816602ec0cf8203015a166439787672436255c9ec84f122ae2aa4912874883fb428c7ae828121b9067ea618cef002e02b444d801d0212003c00b80992b461d9c0cf888b1156234407094dd1f25067e0cf81fd068a22920fec0692b79067e47a888d11e601a42f78ea0817702cc056889b06f612ec05d8567033e4ca40fe8cef057a24dc39781630aae06dc102888b1156230423182cb06aa03840619042857b1db44c141fd8ee624dc056889b03fa51641d4856f1116230446988d508c60fcca7a806510fe22ac40681f7141a10cc27980d71c0d07f6056889b03fa08161a283a9132a229447a845712cd07f628d80ad113607dc5068589282e13cc22a8e0701ae0d144ca88a50ed226b207fc18701fd067e0cf80b283c30d540dd80e101860b2c821419f815a067a05dc0b3015a02ec0cfc339131102ee0cf81e11136144cab8882f100e53c406b921d234a156c05980ad01760ce40fe894106a64b6c4de94c310ea23d20fec1fd11ea064c62741fd981a06044de40bb833e078444d80b3015a144cab8882f100e53c490e833901ae229405d94c3137a4b6c990894083c302cc05681e1113602b4059819f03fa4da4a5d864f040a0ccc35c845f057e169c00e8279001e16640ea82bd239e37da199c0ad1136117c15f85a7003a09e40078599057a473c71f8de9050637fa15fc92b10d624b215ec00f06f616ac25d80210b32075c0ea81cf05de473c2ab873b0f990816a5d9369001e12ec2b5848c83fb53ac0f0c3391329067e0cf899129d6)) (q (ReplayFast.packedGroup 6 0x42cc7c49609009a0294217824f8f8e1e7c0734235878610244fa8617148d02a635a86a30d521acc40282bb0fe617842e2826304ae053410e821f0c16001c0128043046a0c3c054828b04fa42f48698e831efe102408b824f13e902a642c824f102a0674054827f1d623c743158f1a81533d3c7908f491d723cec08b820b01520dd40258155241d20563f988651da1201615582b1100a1fcc2e28263102a214442c883d10ca4534768486584fe453476148599c9609fc728483d848220f2428cf0704fe3c3a41ec0290fe620f413f8f1d1e4658243e187eb0b9a461c78d483d809a00a43f98f4f1eb2047cb0487c70f1e01cc1e191871e91205640287f304c61714145827d21a63a0c85490d9023a009c0269609048245343e38fc30f1e202e0ce806e900b2014798910721fa42c4219908104c63a240269187238a42f411b83c328ca17a433e4805901610cc14290c320d2429c85f85c504c645347408fbb0052461c8e288052179202e7998f151e5e3c241418ef50b8a098c8a68e4d1d8a00a48c391c51e5a201611b85cd11f651923f9c7f3050e0a2c13e90708fe71fbc77f827b1e411fbe13f82891de51fb6143828b1bbd1ed617f91728f5b1a5c67147758dbe19b4682476d881a38b23b4c4a30aad1d862058e2e8e9b11e423e8d088e4f12e42ab470fa16e45241238ea88e0f143490546c7837220ba361ccd119aa038c5b346ad8d5a11d42388a4a8d5b291c23e8d0682bf0f0c0af4697867234c2345c3bd096919f6013811b00e5096e028825a8cbf17341e191b9102a343212dc0a504b519768688f2c874f1ab4535439d873a0e9c9174659922a219a310c0691d2913661ae84d88c3b1db45ff461b86aa1b1a304c55d0d1502b628d80ac8b9b16ec68943f58ede0fd226bc55b09ad128e25f84a28b47150ca9845a18ab622122c8d4e5012d162e97980968b0f532c04b44e38a364dba26fc549233513361678804882b156c20a44cb88ea4cb2256c4752661129e9cb9416894713e4a8d448d8aba498222dc5132c51111e1ae8cfa886f1d345cd8c54886b1bfc2f0879682030b5c936837109ba0402219c28d050243021d8c19d00e90e860ac84cb008a05ea0aec15d1d350e5e144828b1db10dce83e828b1df50d7e22c8a62868f46b48db8595001209e21a1d11305e63f8a1a0ced505ea3b1a199c4f90aad0b568818f55051644f2168cf55227a0a3484c419783265682059c6830ec102b623187b4814313c48ab40978142025c05680b300ba080c02e80e312a102ce05689470142025c44d88910166254423392270c660d741ac865512b6164449740b39122251c059852b0ade01941008cef1296256c4fe87e912a502860568097014222cc1a2894681430b4405080ad12a233bc2d080970e1e061c2b6852b2a5e16ac38681bd030e07ec93f413d901621f43f840a1812e02b44a380a101670d1445940a1815a0b4404b889b030e4ce4898835101ae02844a48baf2986256a050c2d10a5e07cc04b870f25f602ca04bc0a1015a238416a813d012e065c0568567296a0cca0cbc0ad032e24ba186c4690fd9065e04b80a1027a02b444d818306b2065c1b7930d08aa0c34564899d0952252c4a483b111210c36056895b1136169c2d089530d0a111a0cbc5290ace1bf43b59459032d0af62348434840b00cc81441c981863d3a07fc0ff1fd5028609e8a5f012f025c0568950812f025c05081c9015a282c4ad41c9913604f40e4809701420814056837705aa0af432d8953094e25240fa944d0ede412c4a742bd88b2156c1f9943f057a1d4c1ad892f185a14b4b0d894885ab02b44a342bd88b2156c26d84e30ae647ac73d4205815a252a050c1c9015a252c09e81c9057a02b444d82050dfa15ac4339299128e19541b480a1125e14b419581970eea23f2102c0ad12a6226c16880ad08b2156c2bb882f040a251a168c0ad11c10af605688e1113602b409e81c9012e0af425385ab0042252c4a489470ab6144cab8882f1066487497282df24b6256c32f865d265624bc38082d111660bbc948833511f90b461ae8513110e1a1c1b995510de60d0402f806d072e23f215ec4a701410486a2185a3105d02864a589490a26245c40388c4812f072409e80970142005c00e810905a215bc056889b06ee0de415e84ad0a5a184c1f5805f11c20ddca2684671296253c60b883b0f5a04840618910857b0ddca26846726b623840708f871296253c1bf89488143226c16880ad0142038447040a18ade12c400b801d0212226c1688467015a169c2d089531f1e1d8c3428f8d0cb6256a04bc13d0392025c05080ad128e0b44056894b0ab6226c23382bd11664cf4417921d12b6025c3b78377289a253c2b782d5125e30b42968949095a556216ad2190e4e21c215ec0ad12b6025c3b7856d05a215bc44d8531030e52d4a97892f0dda251c246835b105e48743a9832b0caa23f430a877505ba1b0a04bc89b05a2119c2b780ad06ee003c1bc80170962254c15e8343129220d429683e707ca21842f58619012e23f44d382d5252e256a168c0ad1121072609e81c9015a226c1bb837b0976224423382d112a60af44a48343105e4694403830d11660d1c47080e102fe4ddc5a1895b128e06dc29b856b05ae155c42880bf0e7e10a21a3c52d185a0c9c497430d913602b40e4889105a2) (q (ReplayFast.packedGroup 6 0x156402c43cf8896113432a80d7231a1d521e1c2eb12f21b343f343b186b64ed21cfc7f3210243041408f3086e70b2c16289fe85b30bc417a90a484c302e4ac7423da2ea45aa099c133047a41b41428ef8847b0a341418f1882673d0c8498281219d04ae09590e905e24212095c2ff05ea41e2063cf2905ea3cd2053c53107a9014e0c98367079d013ea7386c92b9900c65288d1501c22dfa016c50706e60e7c0998507025e0b640168045036647e2016c4b9026e04bc01691c9043a09841f6402d853604cc0978d4f005a04cc09581370a96109c14a8051014e101408583b1009e00c41dd8da7009a04cc09b810b1b72368c029823d018d013e016829500a2029c202800d009e369c0268db91b46014c6dd823d078e031e06395c30cf90ec62028053005a029c06387930f9651bc6e042d98a0e0b641cf40539b460a0414a805285b304cc2a7812b026e04bc16c84b92a2e00c21cfc133026e141c6dc850705be0dcc09581370a96109409783e7026616146a78db7078610246848d0701f6340a1b9c12b02663572154c6dd0da1096e0198ee920360a047ff424f8b8a098430f42418a5a0f9a11fd0d31e9e0a0484a42359a7e2c542858511163d089e39a8737247a4ff210fc2f32121000e22480028413002c04d41558b6208cc0c740e9832603dc0f8406f80de1db471940e787ba4dc2054c0a91c7103166cd8e3b098638ba054c7111c75029610884bd097618d495a402f89ee13e415482ad063d00b6017802d1b0d01be204876080a301446e4806f04c601446e480a51bf6012c17a8dee814b12f425c84f709d6173c37587430e4501be0288dc9014a01bc6c640a5897212fc27c84eb008601d60bd81d3036501be02582f31bdd014e0288dc900a61df40378d5100a2372402993c91b1a00a411b825304c237ac6fa804d0baa01d46f883c507621e243c18227060a0c1c8d78dee80eb01448c38dc880a701bc0288dc91bf6014c052823704a609846f58df50b6e1c44ac38df50baa35440268df100560f142fe884710961e0c3c78227064e01d2052c0512bce3722051c1ff00b1014e0378d511b1a00a40288dc9097213e4275819d0362014c11b825304c237ac6fa804d0baa16dc38889d11be247241dd8c7a80a701bc6a8819d00a23724106854d0a9612e427a84f7043a37c42618a9b048609446f58df50b8a0a6c2f0829d2a32014c6fc845316362c5c32d8b0a80df01448358dc880a71aac352863e809f176c027405180a237ec3a18dfc80a312f425f82f905de37ba027c4bd097616fc317404b897a12fc17740318a9612e434e839e804b13acab940018d661aa435186b5100a028c0008f31220e43f47c280a5022210bc01290f50062012c8408433236a109a025c263043a3a2411b8257009608248584031814a50dc744804b01ce1e742f280312102087430b91ca806310cc15290b1047a51b2012c6b50d461aa43598805014600047c290fd220e10bc7988111014a0df4305802504c6420421982a521620144073879d0bca08eca3640259e6243f42048f85220e10bc088814d1d12294c1e18e05148d000605186b50d461aa43598805000243fc7c18f2f050a0a3485f907d054a1714131914d1d1e42b47e58027009a04341a3823700de51b2000c0a30d6a1a8c35486b3100a00047598285051a3dec7bb91b504c6053472c811b00623e043058235046e0d1a000c0a30d6a1a8c35486b30d0e00047998285051a430c84191b504c63a2c01290f70063087430b8626804b0444052840b0b760f0c01840018152000478482a51e2a0a0c77a85c504c6095c10e821f1c9a3cb401281150bd100062178351051a102c0aa8111014a102c21780e701d200040258053009e08fc12080c510a9090620586290cc2163c2eb8241049e204c062c7950189093e240851308fd09062b284e90f021efc4409394847f37341318d5282ab18a43cd87a1107e1f6c330858d0c8902a621786290bb2093c3308857237202a408cc11104b502a611b80a90b8a098c10e821f1c9a3cb401285cc815308ec77a40a38d6a1a8c35486b3100a1a1c05482a50232028c144815506e63ab47808ef10c5210bc11f824e82ab1acc35185c504c6055475b8e8f1ea23c34120804d2c12044c8a687c71d9a1e3c014880a82ab098c2e286b30d521a8c0aa8eaf1c8a3aec8a68241009a582408f8eab236a1f0c3e380290fd61e3c2e680731d6a0eec31341558d6a1acc131814d0b8a1aa4351811702aa3c44729914d04823b4c8da844f0c2e06743158f4b0c4f109c8e5444f8d4608743058f4b080e27d20aac11702aa113a2f4c4070cbd113e21786b50d66098c0a686a3236a113c51d89f70c2a0ce4532424f8bb251b411cd61f0cc1028e7a78f591e1e3ae408b842f00a2176411c82631ca2028cb0442398bb2014477f823928da028e3e387c90f3e1f6c07386610146189c13c411981520a9435a86a30d521acc4028287051604648328f79212a427c02880a5022210bc073879d0bca08fca3641198b8a45342e28119239d01be0ce85e900dd0826127946c82331ad43598263029a0a9435486a3008e182c08c8e631d463a4c72d8117081210bc52991b5089d046608c8155846e471208cc047004a04647c58fdf225244e485a80a500a251b42a1837504121f0c88881550ef5046608c8235225e) (ReplayFast.packedGroup 6 0x324c64b87cb859e1a622d6c0331f491586394856110f61f2a1e6c0690a364b943d883cc8acb159441287b7101216b249bc18725e9246680a91b7008606aa21ac43518c9245e77f82f91e752456a17874506a514e65218a3b146e14e4520490996e22dac5b3853916dd241e321842e920b32640e18ce4920333cc647805880db019c4f9806d146d019e0348067178d1e2e5ad8c96888b0fdc8f243cda4c61e2a09ec4450a0d044e2f7851908f61bbc21b813d07521a649728113079914e6377865b12020ea429c49018dde158c2f7813d075234ea47ec765268523ee55f837f15811a662f7869891e70b2c1668a748fe30fec34e46998cb61a6442e8807243a1fc23f7c06900d62a8a3bac44b27fd1bee38087748c6b18d4335c28b0fdd18ae1bc862a81431d9c05042a98df60aa2074c36701d105de29281768ccf219c333866b0ce2025c900469f8aba25b226fc1ff17510e063b3869e848f1ca41c04061848e01820c2c1ff0309069e0d384de91d711744b344e186c61382473c1f324451b5623186d491af038482148c595be0d5454748a382a231dc63f8c6f192221dc62b45b3aa8a16cc1628c4689331ca43a8916524a105be327849902de47921dac5690e160ed20b7c3fb23e20e3c24c816f1961226e9fb888587e62212315c5990b5618aa44bc2d70fe922461bc837b0b75089e1138baa911b0d549364887a07e3fdc17c90308ca31dbc328488588ae4dca0bbc177237921f61d7824090ef0d5ca00899e889b113404b48758a1a115c6004873866e2a321adc35b06ae315a21cc53d0871216604b93fa90af19d43bc485586ae0d745b147f586ba1fd2428c323066a2ed2315c62b06f64d4404b434b8c2614b41a5483f8da64c62326c7010c9920f61668878906f4b6c59f4803831201dc0d94779890a4d72371d5bf0fc1170616682d7142516ceaa28be883f307e41e84353890a4c1a0f7c35310f10646384836b296102ce1b680b327ce025c0c840b386da02cc083850503dd15f6a2386e30e9115ee341809724790e660b083988aab15ac99a8269296a0da42e088048a8f117c57c44cb9f363f442c08fca8337132c40195ba811b11ec09e92e50a3a01a40cd405b86d6064c384856b092e151c0468c7d03de153c2aa805b23de15ec283454786d6064c38484970b0215f48f787790aaa16cc2a348158a5e0244aa7445188a2395a258d55709610f3e0dd872906c60f3a0e1c1c31745204e07083a908c6036a405c65b041d10de32d84368183303c06044db90de20bc06084dd09b64a52402c7010fcd1406280939a8fb70244a7646c58b8a173c39043f989420fe22ddc453012d0fe6327876f15221b1495083f90b7503b60768cda8a7707dc2c445398a7614e2280c2d7106d03b60768b810a0207cc4024501864631c407692fb170103b63ed8d23102634a41ae85011a4a32a40dd886f0c3604043ee847708ca01641b88d051a3a03b41698d2725962f6a3bac18b2285140665485010672349c3b7880b18e21c044098d2906ba06ec2708729066e1f541a68b0105e207fc99a81a5238a4012280c3391a4e1dbc3ed8d23102634a402c8ca910de0cdc30d882f1602115428087749017204c4058d2890270ce46938657064631c2405d32f19511f6e4058d27068a1f6c580480b8ee25164402c33716011f6e100821b0672349a29cc53926f91f2e1b1899e83f714ac0fd818703591f1e3e3833706462a4a3e3cbb1064e2a5a3dad641066e0cd455047a18cca1d0c10f41b5812e15a40da479b8f421e6c14487b48f430bc417a942885b30b6484882ff22351e7e18190e88b6f3afc2db8fac8f3b361c6e982fb1bc51e6e77b9079051642323cad41d28351e4e09582f105ea18ba366c67d0d99112e1bc837b0896025a383c37906f6025c24a93a08d831b04157942d029d19be2ae870680e301c461a8c2908d6307a315c675012e19ba2b0c5612b6517ee3158fac84db14c42fd920104da1f9a0c8c38303211e26292865e8f03062c9a5476dab420c7c0ac92408ec33e647cd827d1d791cde01987550e6e40a23aac03320351cde13d8ffe872f1cdc1cb8fff050e3ba239bcff32c5a3b7a1cfc7f3073d1cd601c8263278e1c7232fd1870cbd1bc607d86848637062c18d81b084ab00e412a91b6863713c418d46eb851642e2373c6e71f8a0bcc86546e786020bd47de46d185ea1aa2366cfc30d933eec1458ec28d534314792828b21b51a4e13f8f5a8cfb19f413e82851f9919f6762827f1da119868a685972b25197e373925e8c8b1c04951831e8c7f24643a38480873f0e7c31ac635051a29b231acef505063c52317cf0304fa41d2315c44904fe3eca10fcb29043e3eda314cde105163742313c73126765642305c18b0c071c0418f45ff8e5206ec1b18d710efd17a6ac885568bcb179417e82f11f911796a298fac8bc3442c1468f368813102479545d79bc6012c2e6c2f51ba5113e025844e8b7f0bf46b145bb8c0648022dbc27d1f5516c6349858f85fe0c047db458da67609e2274c1692365120636e86e30c2a1bc212bc2572389006617582e90b4a006413c447f85063f32227c15d0aad11267e18fbb05123eaa219d3f91fd110be1f9848c88170b0c08f8113075510267a182891df11016161942705120a1c7ae43ed8bfe091411d8ffc8143028490d43d5981a)))) (q (q (ReplayFast.packedGroup 6 0x5142ca81948b7b1dc45b84561859a11d406183710f56049a273c4692405107e4848b7287430b9415941ed83da04c42de4247806e4ec20cac261073d05ce0dd856081d31dc40748195040605cc3b98cfd2abe31c423d40e9832a481c10181730ee6159c2b787430e8a1cec3b8876700c6091c1d084b92b6a4844ae6804f09ce13140e685930f962e6c8c5864301d10e869038203074218e42498677157e306c6328643155655f48cb8cf3083e512a31cc3a1098a481c10185670ade139c3e58b9b0c8655f46de81cd278a155c31c80e9a0ba196c0748b4297370cfc67044e795da2bbc5718ae12bae2b921d0c20318da24042fd424782e61dc43a281950406127c41380d128ae31d4215923909e213cc0a584c526260e8414d831c832b05cc3b981950402139c0ca81d303ee0754100857f0b0205cc2b787450ee21d9c0b18c0f039230946078163122a10ac8c382470f9611a4731853f033a3b341468fb08f970cfc675453f9d3206747ef44e795d61dc4627419582e6065461b877125f61312123ca2f15dd06560ca81730ee615bc03187430e8a1cec3b887671686091c638847b132a31945cd8ce1193e17fc32182f520bd06563b8819488ff2bbc5ed89c915de2b3c39484e6832b065442981730ee6018c3a2873b0ece2ffc29f8c3708fd14fe031824718e211fe23d833f13922bbc5708ae519361f2a123c063175213141b7824688f7313c575419582e61dcc67e8a4310a6335423d8c9f0e8a1cec3b3841717fe34046798ceb0cb60ea40ca835108fe21fc4068c550862038429f8b71038e043c633419580c6290c0ca852b26724bfc5d48246832b1314576819502d202b46324c75893e48b2638c52b25fd1316262915898df29fc02e8aec98db14ac100915498d30cfc5214c65867e2dc2627c33f19f93136149825a920b241467a4c378a56455255fcaed155629fa550caa1157d24062b7945712022d0e5a18d009203515c60d88430926115429592070406042c4848aab120206ec2b08cea98632da45cd8ce0945f2f6c5174c2d840a36b4ac74a07940e40dc1818ff4985305a47684c25932a33845b48b9b19c52c568da82790852165488045a9965e51ec5dd43658a1a06ec1b2413f8192033c33b81f701ee2c540ab813f0b51307e36291cc983733845558b68982740f452149138e52244a517ca7f061a2b92273ca7f15c22b9451780e1086f139c21b4a2f959e29fc0dd8a7f15c22b9432d8a2e981f290c19f89c89753111ca398c6890bf46d439342478ace14ac42f884283cb06ec12381e497032e044f14447888e2ea25edcacf06c629fa5d4d47516a92566a9c8b1291470d744ac41fb97522c8a0b9cbdb0ee61d1439d877102c6228c0fd9339107221c40b981d702da0aac1c1829f041a0e7a5d5cbab173129a619c8d4a9147210c1008cef0a56159c5349457240e124c97f83390646228a534d2ff16a60dbc42fc1ab036605cc0eb81cd105613e428181890aae46d4099820d230e104c42f83ff07d629a2600c32302a12f6e19b8bda86b7487408788a306b61bdc96d93df196d2ffe98d835307ee073c0124be1971a1fd465b4bdb86721dc40b183231596043c3b9877116460b343b38b2715ba2f663fa8a8c97a3461c0994bb5a5f605425d5cb9106322dfa5d4ca8b00ca2c120e4c4750c8607225aec35716b92e8e0dd9536973f05fc44644178e761d0c2b3851f24be5734ae28585082e07343934b9b8dde0194aa58c9497030d8c5144b6185961fd201ec1d700791d7e3af84f30e052d768fb94f4823b045c08e8e4496b7046c7594b4396e601946714995932a29fa594c1d704b516f60fb85bd09e6161258ac1f720a21612580ca4319aa11bc6704ac1806639d24c7c98f137d2a86550828305023d6255fd0d91e460a348394aa1a13e0a1478048219042081a54dc35f14dd115e6888d191a56115c69c4a93837e155a53ac15b05d126be68189ae94db06f41b7444d86f20dec226401180224d6204dc6150c26026a535c4f90361192e325915694cf11cc5e4475b80725552039c04d00e51be637e875b0df1298e14f934e94bb219c15092988b7716ac1bd857b0b751726151829f0b911ab623d86ac94b359043da833b15d917e62ea85f8949b06a40d08506948f337c5208c9d16de33a40dd95b0944b15b4636415782ae381a4ffc50f22f927f68b4831c8ef31de4277942e808f00fc023842893f7080c9ec49f7a13625ca039c02700e5176629488408b770de42dd42398bb208e4a3249f593ea1d36239874c86bf0d7c52c49f593ea11c452649f594b211dc52349ef867221ca4f2c339232d2746aa689fb141d01862dc8060935f5144687846d1a3d26a62368a56934f2724570806b152d2696541846f1501268644588890701267e4548380911b06ec446499d96d657545b3499797a2337a4cacae300ca2bb24c7c9d700ca27324c6cb8717220dfc5bf498994ee019452e4983a33a155a4b6c035271d259e5418a8706fe2a024acc35713c125361ae947c8acb0fcc2b24753929a1d4c6128cfe8847108c6718355195d25365b78b9706ae2d823a9c35d06c63272211c35d06c632521d1c28b1f3501068da8423084e01041d1859523cd17ee64f805d16b911fe3a987510dde1ca464f44498066417213dc5fb089209ec23f4949a90e2da2412cc9f193a) (ReplayFast.packedGroup 6 0x2aac4cb8901193d013e3b8920715c22b8c101856f132a2bb40f6867706a22b941d48a0b0cee2b9457786ef077e1dcc5754035806e007c04480e90ade013c3b58cef132a22dc0fb81bd016600d4117404f80fa013c3b880e900fa210c01b80e70112159c2b787450e761dcc031808b12ba02346098b43013a030c055899700ca190c66a8cf306fe38bc4b68f48815706345b7409d999633840768b6919be32542869314811b21c4075408b8112018c3b9873b0e8a01f4100803701d2159c2b78095011653ec16482e31056304c5a1809d011a265c32191d71c1a4e3a046cb6b16da2dbc2ae808c813b33840768b6919be32545e4850f0be244aa03ec771006e007c044856f0156265201bc01f011200dc1019457104e127c294875f18dd00de3b387710ee6007c04480e90ace1d1439d84170b160274087852b1086080498d8455092e04fc01b8a431a02335464f8ceb0e520d8c070843703c900de09f845500c605cc902803703ae07340b6819512f60cf45ea807d0452008c25192b2832b06540318539104a06eca86836310f61f541ff827302660e7c1718259054201f42518aa10aae196c1fd8965242905ce09f84a50a722094394832918be044c62d413f83b633f45208cff19a632746788ce90ea64dec28c83290db2038443d887f02a21804406920513360584092c5330991043e0ed8aed15de27245758acf15ce2f6c9bd872903760ca428786d910f62af452487d50bde17c41a68ae1152e0b94185904d145d027604487730e8a162c00f80e9013a14ac42182012636115424b841f105620e499c82c3055616140eb8936813b004453f403d993e043c675401f8332022407485670ee6007c3a187450e76018c04e8203240e049409f84b90a3e00f209fd2070406022403187670ee21d14074856f26e204fc60d8b430bf6190c0c68aab19e633541bf817308da33ac2499128831b16f45b3831916d904fe3b3813f01d1049604e82030ee21dcc0448cfd15560c9c5da8b6e813b022403187670ee21cec3a2801f0ee6066407485670ade02ac6098255168630c432180c3013a36f44b68ee8813b16040ea81c8811b0fcc32d819a803f066404480e9011a080c903882701a2578c24f8125031a13c429480370fe24ec43a2842b162a4c2c0bd8063230e027400f839f098a09644fe408d8ee6066404480e900be00443a2873b0ee21d9c031820f10a62ffc12a808d181e0b3c2138ca1021e33b2213c7cb08d2202a046c5bd16e6278c5b5808d16cd095667e956b16dd083e04480630ece1dc43a280e90332004402f85810afe07542138915085646d48c387f3181e11ec63287cb08d2055e087878b041d043e44791a709cd00460fb8853002102263b880e90112055c19b8203021e0954421808f028a04ec3a28a2502c509563b38b2715562a3a087c76701d2055c098810e831b034498982550aa6001c34e41578ece1dcc04480e900be15bc0ab852b1086080422a885510e61d0c3a2877102c62e844ba87ad031a122c5d5806519920d542b08988831b1eb432188f308aa017c2578095087e06343714975a63625d40c6833914ed0636500818d01c20ce469e4a0186aa0ce4664497586722e62439c77301121dc4534485582ae21cc42a82d7105521560ab877301122154624487382ae1dcc0448a1510ab23cc415443f942a0b8c80a843f14011b8e5a882e3202a2cf421fc21721010f760eb922882af1dc4087c33901120cdc59340ab83ee03a400894fb012e1d0c39d810f0155022607485670e960ce404481570ee616441ee8843011e020c03b814502761d1439d877102c621542d99015073e25d4108836f23061da21eec77302ae0ce43b8816307ba0b34439441b96c62df45c6887717090f7619b8b2284ab4c4c2a99325001a1a720abc08901d204c43b881568263210c098883881130ce407485670e8a1cec3b9877102c617041ee852b10860804415825505c641ac044807d087e075c0e79527083510fe42a8c4d026608448da8295052e22448c186e284ab21542e0874b087e0dbc12a81cf185909562e08855087e09540e69204944b40541cb43ff8e520d3a12ac1b503b21da41cf820d202a09540ca809500fa128c25783ff0aad1da68da82a50ed110fe7018975006a10fa4bad0ed1e5625d41468285038241ec85d80392a6120ae99c8839053e4ce441c82ab0e7621c40de88430e8a1d0c07485670b0a00d40eb841b0e1b012c6c78e0105f6383a2c2c1bd0402058c0ec839f041a40540ca809501d50f7619c87730ee2058c2e0873b0e861d2c0748567157e074c4158873021f00dc2b380110a4e53ec429858507ba0f5c92f817b278a007c25f93d5144a16742d2810f0e192afe19c87730ee2058c2e0873b01d22afc0558872957f0ce43b9877102c617040fb887390aa0dc43ee833710e621bc56e49759c063cac8768557050a46d485d40ab8ace06f400881d910a600d406a938f015613e470345c18b820b2c5394909884e10ac8da8bd08f570a3483d46e39b66155a216c4f70dfe462a0cac037041a40540ca807d12e906568c393b30851063616b86e306e1013e3a18ba0807b197c8d5804f007a06520abc10f0e2504fe33b8097037a07dc09f870303b206342164011837a004400b8c80802306f46408011000e005402a81568c7308a433a82ba832b)) (q (ReplayFast.packedGroup 6 0x39a020c05b2556122c020405b866e338a020c33714722da466f8cd908460c3200ac01f00220104a2c8015240e23e4a53820312ae162422a816300b61eb45938d431a7a346c6a58169120d016e903805b011233cc68b8d411a6a21dc65e408980b6481c2ae808b16462c440448afa8117481c02d81690116190c04e90d7091a205c1f991a519d632dc928835b08350276903919681170cdc67e408986fe196c321807d87521ff202dcb07066e338200ac01f002a0104a2c804f93ae0cdc5214041802a004400f804128b2013c55589ef067e29fa027d4590ade0cfc4c74041803e28340fb81bd09e607a407b801f28b2005401ac339181d005600f94590216004400f803500822bb46808c9f0e5200545808cd500d2013c28d941703ee074c5b884d10efe0d8c1be87b90f7e4b94441945f0795013e01a804115da007c00a8cd500d2042c0088b0119c233cc288837f02d2435c40e881f0ff21e1c1e584e5083900562938b9d2baa283467e801519d5010601a8011003e15bc19f8aef00822b840278ae7282e07dc4ca404f80222b8c237801f0a1e15741bf80630db2030c337917d26322074572864310022bac208849118320fc42c181d50396009439e8f528083149c5ce95d5141a28bc5754037a556575466f8c9d0ea62dbc67480c30376235a00dc3cd0f4e006a01ac011003e0ce419b8add164e2adc1658bd9156e0b2c5838a0d03ee06f4279851f0a4e456c60881e916322bec1bf829f21f1006e03495ca802b327c68081c316e1004600f9459003e27ec00f91710022005444989c9146e146c00d88290a522b2422a8485141a486c5208a3b13c6074c1d492c3145201640b4807d148a196c2ff877f0f6e1eec17a8601101a022200dc011181e0056008801f002a20a45648485066e22244ea89cf138e270c166819f00fa276200ac011066e0ce44eb4011803e45c4008801515c2006c4148529159211542428a0d15ca29fc07083a9006a1bf43978acf0376036a01aca7f15ca03845758aef0cb6315440887bf17b6150200dc011002a2bb49ed801b002a0044576801f22e22bbc01b803508fd00de377917115c214ec50681f7037a121427981eb15ca381c1a883a90cb6044c06b84388037007c8b88011002a2b84575849d251a14ec2788a7f006e2b9400d872f013a2b3a00dc0150022007c575849d0a764ea40ea803715ca29fc9c2917115c22bbc3278bdb00c610ac02089092392022c14f839e802b004400f9171009e00d40b18c9b00b6297c05680e9002a230c03e401590ce195437e8a5f0a52058c01a82d7003e03841d687a310ba048c64385eb0d2a0a14146807d002a006c106821102123dd2074ca5f115201f629486fd003e1cbc2be88670436072c4148035012e159c3ac857b0e9212f403e40ad85ae02b45478a85033e29f202dc04f003e45c40088035193603a402d89ef024a03ac19c8b1081d70b5c07080ff2a762b72074c04f003e45c400880351936058c16b813101d203ac056c10f015a2b52075c0eb150904c60b1804f05ae007c2b3853b141a07dc0de84eb09e607ac03e8e0705560a7c102412595e62e8c568410f85ae1fa407088c522462b7a074c0e915e503fe19785ef05ae0ea4070855f0caa2e8c2698aba81d72a3c34c8a8c81d32bf43f48a808117118c0708f8b1d6e0a147be404f809e004400f9171006a1cbc0458ac914be1bf457c8b0f15b62a2c04ec1bb1025022e0b182cb006a013c008805b01162c3c56d95391515022e00f809c80b7007c29d805b0e25013e008801f006a058c165804f1592297c5928adb0fea2a2a027c2cb009e022c05580ad85961fd44ac40ab86722b72045ca8d151e2d7453e404f8a76127401ec339164500d600f8567009d00460088337006a007c8b8803d105214a422a84852436072c0e992c300c60b3c045806901561bf494c8351015a05fc0598c9719ca45b420e40ad8dfa025c47187590e3d02ae03480ab02fe24140568ced192e039e43787af083902b63438156815714a490d86870ace2dac5b98b6d0cb605a407f8d9f085a462c2ed87228117018c1678b67199a324c66780e1111e05a415e84cb1eca172466b403d803e159c01e804f890a0fdca17858909d607540e5935f06a500f601a833700c60b3c008804f00d2319419f803c809f007c0454011803e283427981bd03ee07ac0f48011066e00d4055806900c60a7c02740ab803e28342948337011745c40564089824a10c201ac01f22e2022404580ab066e334c5b7803519d20cfc36a8cfd0bd614a43404035803e00d2059d23f0da902b619f8cd48157007c045809d8c4a4a32045c08b1592027419b8cfe813b007c0458829090a2b240449171066e334c64e8b6f19d20acc17980ac81170224045833704a9022e04583370155022e00f9171093a00dc9c2808b013a007c9d481d5093a4e148b8864f02c610ac0209187073e0b74b20408b803e45c424e93a903aa00dc4f283450c9e058c21582cb230e022c5f040ab867e340204eccf316e233ac66a8169015902365a98ba88117118c1684089803e07dc29d8a0d09e606f40f481eb09d6159c0b182ab0066418403ec41926bd013e1678e8c806f007ca1784ef10ad00d63418778803f1dc401a9207006e03a4044801f009e020ca158843092612a422a813119de14ac101856f083e) (q (ReplayFast.packedGroup 6 0x28698192da813b0acc172929113a1022e606859b169d02261d3958d072d01f614587aa80cf10142f0942680b73c9c146907680830dc401bc7dd09b2469490e85370a6a534200fc5590a01006e1658878802b00cc8304011803e516400a80370022129c372938d0989004601b8163002a1cbc00f94590022159c020801b0a521bf410d81cb03a607540da8a5d00fa016c03380d915d501f62ec88930701019e0b1801b0bb2297439788670a521bf42be8aa90e921b740da86551052115405b856700b6030c033817f01b225c432c8a4680cf2dbc5b686431851016e4b08380803702dca2c801b15c629fc5768aeb15ce1b6402d89c90406481ca5380a115c20f24572405b8c865164061847526322b84aea806715c9006e00d8b9b00b60cfc5218cf319aa33f4a53816908da190c2178cea80b7481c634401b816e042c5cd80c300b601f419f8cf319aa2c0467e816906fe0b3c00d407d8a4e57542c18455067e33ac67e8067859e030c07083f3024613343d185370dd1016e0618b6f16e22db423a86430a3a05a436c924926320fcc4ce4041806e058c00a8011016e007ca2c856f26524644955925b00822b8c4e48aed15c22b9457380c30a1e11bc1bf80668083304c5cd80c300820cfc675808919a901065cd8b6b16ce2dc45b6894908ba146c0334037802a007ca2c8037094e1b949c68712806f058c00a801f28b2004419b804100b600dc2ec89a0806f02dca2c856f00fa022c04e8203240e529c2c480a108aa19540fd864300ca2c6457d80371621027603289d6811726fc903809c80fb2c1c5418aab1399016ea2c932923224aac02c89cb1116273444489cf0c3a275c36c953f0c1219542f585f50c961af416e89c080830cdc0b180150e5e007ca2c801100b60104414821b2532219c22a81cb06a206d403e80ad01161a0c4618380815b02dc4cf407d917e0e02020c015002202dc00f94590ade01f4020809d064601949c68aca813b2a345438a8106322a2a03ec163002a004405b801f28b215bc29393a72baa160c0ea804108aa030c03e809d06aa022c0328b10813b019456e407d951a2a1c54586d90c863d843a38f5c80b70cdc0b18015002202dc00f945923224aac92d80410186016c4f2846f00fa2c2c0f08ad680fb11bc06182cb0a1a0dfc03e83550376022c04e904306460b1c06b8ac32b722a6203ecadd15aa019e36c917c80b72a345428a87134a259c36c89fe80830ce4583403786fe157403e403182a6098c1cf4015802a14a400f8841002a14a400f80410436516450681cb03a607540b192c300b600c45778a4519ea030c0b4803706de2ea4764403782c629140618015258633d45778011003e036c67f8037113e027c0334031803e5164018833713b100c600a821b03a64b0c0b181d50a52007c506945901860b2c059803116a60dbc764816906462b32018c0150436007ca2c8529141a074c9618163059602cc06181d503964c340088031015902ce58d8b91173e32fa056c0150e02058c061801f28b2115429480110ace0cdc592864301b20b8c5f88afd107e1c7a018c701261a115429492ab0922227c1ce80310fde027c72786a1131a0dfc0598d3680b7005410d81d32586072c294801f141a5164020805b00b202b44e489e3145214443bf85ff02d21edc30082f5277d02b600a92c300b215740b1930d08aa14a400f8567114602b406e8643059a0dc43ef87e10ffe218434d85eb25ae0dbc7148fdb22421d1c9af912507e20fba056c0ad066e26fc4e392651389037619b89d4815b227c19b83351381016e0b18015043607540e981cb0a52007c506945900820044061805b015a1a1c32180db088e0dbc7648f430e8e4f5c7a282eb05f63ce206dc1630c86030c2948011003e159c38080d90e3e1c8c3a38a3d1da20bf477f40d9859e1a1c06191d71ad218c451040ad81864b0c98680ad088e0dbc76480d92556124406d8ae7064e318206dc16914fe2b3c5708ae506ca2af206cccf102d22baa056c0c325864c342948701006e0e740568cd319e22bac1bf81691d9502b622a8491113e027c0568ae716da333c0448ce4815b12dc2ae806714fe2b3c06d8ae480cf05a40338e46806f4c3422a92ab17e20b2401b405b82c6010406180150436074c0ea8529003e2834a2c80ad16a6016a056c163018600542948011003e1c0405686431eba1d1c38f40ad82c60b2c06192c3261a039c05680d90ea603a206cc89f08a102b62948701073a0b2c061845501d61d4c19b8a8b15b6232c4678af903760dfc04e90431e5a3b2c7a082c701b20374331816b02ce0a843bd8f0b015a3d2a075c70108aa14a4248889f013e0cdc075850d06fe3cb472786b700d61c6c3c68a9881d7158c5798ad115020fcc07083570e5206ec07a40e782c60b2c06192c3261a1154955848b17e21d4c1718d671d8a039c074cb17171e27e465d40e78aba05a45458adb161e036e39481bb0ac9034e7188e3d081a35fa056c7c328d902763d286010139022e07081d10f46022a04ec66f0602435a045c0c301a5022603483a901c223ac43a8c988063329c0188b7f2c1a06ec821405b86de3d1a020c0150a52004400f804128b2283457189cd16122a0c5698b6102c5010600a821b261a14a4008801f141a074c96180ed00b6010419b8a3916d2332c64a817f00d2) (ReplayFast.packedGroup 6 0x24745d380630672020a045c323154901de39e92548007000c04e808b037a024403b803b0a161564050928917f502760488063020a00ea045c0630122000c01d855901150246001881b1811000e03b80630076142c2ac8575105e20c43e9921d0c02032439483570e9e1d4437686f50de602742988091030e0cd491981b30162058442d84c70da61b6c17f82f506ea1c841a4826304ba082c31680031fdd024603180910076142c2ac8575105e487496d835700ee236c46c8b3f03160cd405881dd18f22d3400f89dc813b0274064c09100ee018c5a081bd01922a9c196928917dd03260488b41037a243c488803b00ee018c99b83510f66281400f8c0703ba249a048c07700c600ec2858559181a4cac0488bef01921dbc19b8aa724520e6440240c9807615646068c07019200ec0318559181a243c2858091141219542ba882f0372035c448835d066e007c55381851409032601d80630a1615642ba882f0372035c01b8c0d06ba01dc1b885010586551450283370292023c5534091807615640318c0d0672302203bc0630076142c2ac8575105e024403b80c901c2038c1ae8a09181a06e432a8c0901ae224401d81ff04d214c43078a05003e301a070c09103e6018c19c80e1169d032604881f300c6032448d809103e60324070cb41012207fc0f989dd11b2236c01d850b0ab215d441d87e500c60d5c00f8371169a1944aa640c98076142c2ac857510621804369916702c2024403b818b03fe20bc031835d141230340dc865501ae224406482690a6206c4502801f180e066c3b786510e6a079410f40c98076038c604407780ee02440f9803b0a1615642ba882f243a303441b4077812207cc01d850b0ab201dc5f74091813a2a9c04e809100c60cb45f7409d812200ec28585590aea20bc90e92db1559024601d855900c602445a38c0d066e29ea048c03b0a1615642ba882f243a018c48e8aa729ea020e55b8799124d01de9958b408077058c01d407186d22a9201dc3bf013a283c491892503fe00ec0de88e725c220e49808c2b1846035c07c8381186a01c41f988850d3e202201dc09d141e07fc491892501c2310c29880770076075c06480cf287100ee03b803b17f203846218b4b013a283c0ff8c050376071c622872f25321d8c43382b50df2052203bc03b17f20274507808f064a02c201dc0e118862d2c04e8a0f03fe248c492818b266648a45df805f0122020c03b816102da075c1c08c23242a143401d8c2b06fe435c40b881d0fa61fe4b018c3522de54841398c050376018c1aa865707fe311201dc923124a0274507818b177e0e040ff80e118864ccc0488c230a1a48a403b92150a62541405887010076075c02f80f707f64d8461a84290942190462085f30fee0b4c03140e1969602743ec8a0e813b0efc070889d013903865a587bd17f23014031835503760eb404e810b06d245ec4e894f301c230d4341872f0cf5027604e87bd17f1027603183c9013a2d2c19c83bf18861c049149333034e4a221e4c09d169607cc1df409d80c6027419c8c42813b31140318c05075a042c380809d0fe90efe48e8ab287634b0c1c043ad866e2aca1d4c0232ace47f21d1c36312264dea1cec1f718190e061c0816318750e0e0fa87b28703018c1c0833715610e061c08b4910724ce40c381f301ae0d44031838300b20e7461083a31866119c1d4837123b655321d4c7dd0fc6201c92e946087470e045ac8b48873b0e045a4883926920e0c02c80630cda20bc40384790a260e045a4883901ae4ce4a2a853d0a660e7461f83b106ce2fda1cec381113a2d221c1c381169220e406b8921123e4b8447380f9184203b40fb889b18650e061c08c3f07062fdc9978c028707206c61e8701070230fc601838300c60acc1728335252202c21c1c91d15610e06031838106462fda1c0c81b0cae30f207bc4890eae499c02280f686fb09142fc40cb819646fa1b2c70b0b3e564c18e400d831600340078bbe86b72da40718ce086a735946e543199bd2526c6c0430d9de6093478f42eb87463af216bc2ff20c50b4614290c685930a5c14a8890858f4014830828d1ddd0af6852914b051a3d82154c18b0eda0c5a136c701031610d431b880484ab03ec42c424b86ee499c04b413f827e27d452589a914dd08ae303822a8477120c222413f8e9a04fc68c846f1a5505568a38154845f39fc1259066841f390471884c31b3d082611d8e7c83f742741258ea0839314c40e4871d0e3e098c3924199833224f20fbc55b0ab203b20f6ca772922296a0f5c633196d07a604b80fb03a107968f08e9b03620786009820883a316642dd41c9ac0e1d6c0d541c385fe3e520dac3f50c261dbc1519406833f14c433392bc83371c0440741998e2a0f620cac57108ee17cca02418d831a11942a3418d961e11dc57940b7831a11c405b418d960a119457f4177891e21f20b9c8a3170105be1aa95ac82d708dc52c40f58b0e03d2074c28b01d1059e38984c482af26bc22b413f82161ab2098c4bf152504960689548824716bc31541138e620aa2087c76f090104263b7863e81ff0b0c3cd40f7a516137a07ac17702dd03ae3b7826c81d3219433540e78dfe4b0206ec0cd1b51036e9e5862e81b3041c04b8382816f116458740b38dfa14b430c871a80830d7402040ad806640ea01bc35d006d))))) (q (q (q (ReplayFast.packedGroup 6 0x44a6180830a2a07dc39780970ad212ec1bd8557036e16bc34181d108964d3c06b845506a248c42b9408380d20afc4d9407181ae0742034c377289a020c058809900d2092c03880ed13562614289812081330264034809706ee0dec1bc848f26aa04bc12040b181ea020e041895101c203dc1bd806906f2025c04c9433049601c400785a7004200742cc8017016226d416d82c905420d5c4be80030ca604ca07ac4c101ea03dc32a806901320b0c12580710ab2048c4c08993032a0b6c48141238a16130407a8071024203644c340f5813201a41258097001e0dec07a412181ee195404c82c3281a11c409040e181ee195404c82c300d2092c041807112e625bc4b1847101c222ec28b940d024320d4430952d000503de04c8069089604dc44840f58a5a4d54097954e81c3020c034824b12c625bc04b8377001e50d440a896b12be03668d9830109ad0266034824b0106025c2b48377001e16ac010801d002e02644b7896301b222eca5a81ff286a0bb440a896b12be52bc8d984d702c20c0c17d83d112fa422206cc083013201a4125896312de025c1bb837b29fe51344af84e912d5026604c8069049601c400785a7004200742cc80170006194c8e7949f0e6d02662d7800f00d2008412a844d08aa025c1bc837b08a619540f494ff03ea07fc04180990b42036446488ab117a048446a40d9810603644778951136a0d7424c40d9a67a20bc8d2921d01b2238465288f681b30364928895a813301a4125808312c62644460899901b223a2041c59100d101c6383806980d201c4041833712dd01c60388d33012d01a6038809701c201a433888a680d30384038858700d2003c00b80f50132020c04b8377289a19c43b794ad0c42262a070c0e1066e020a07ac09706ee0d2a070c0e100e2048c47240e18106145c03880d9112a161c4b19553105e46943bf894681b3145c1ae8331103222043a886550896224422a80d70d8e15e2041c07100d2025c1bb8d331192020c455944d0ce2161c0fb88b3181a235205dc0d71121020e091807197e601a400785ab0042166400891cf0a1201c444a88bb12e625ac4b7847d182a1b4c177866480e3004403480bb00d201c419b88d080e301a4001808b17e601c42848599001e473c2d58021066e231c00f8351064622c438082ef031e198c2f24071866e222a034c0710b56008404b8569296a01a4176821b06ee51341c8808d06de020c4a193c312b5020e0078021003a005c041893b11ba24e4a3c892e81070c8c04b837b06f2239449989470106060c37b8455079d02c61c8809680d307cc03480b1076e025c2b4837b09760362058c069012e15a4a5a80b1001e169c010801d0b32005c00191cf293e038452e808d06de04cc358865281c3005c010801d001e527c00180970ad20dec25d839f01b3072c9af40b180d2025c00785a70b32113422582af054619d400191cf0ca60e7a050c53121f501a604b8569296a16ac01082ed00d2028404b84bb039e1cf4a0940a183ae166400788fe813b41e484282fb1f59022e4fb82cf059a2252041c96f11ca24cc4b588b9128d01c600780210b5e036441c4069803a003c06a406383ee15da01dd00b05e23fba006c6750895000e031800300d201c40458083001a0d441aa8a02801b01a4038808b010600340c5826900761d041c0850b0ab221e419a80b1012254041618003007624b45a88a15037604240808c48812307fc63c408b801a01c4298800306462ff4485890d126901c6038808b00d202441aa891a81230ce4006809103fe062c0458069007624a44958b4f177e0e042ac850b22ba21e4417833505864694058839b011e0f4406b81d7029102460458069000600ec19c8c4b169e284c0dd81010302311a045c00d00064ce4038836b0672312a038c33906462fea034c3230006302c5f783390cae3022006c063066e018c0068339156d00360318003066e2ae494c832300e1000e0318337000602740348aa705ea0aca001c0030702027400689c300d200ec048808b0dca418c3b78ab509b62a9a04ec09100061d041c040919036000c1c0809102ea247455b40918116000c1c08091014203848c384d5013a1d0c1798fa881c3022c064c0770cc90286172809d80d200ec1598063154e4a0c604409181160034001838109721494a1a8ba10f121b8403b919f03b24e4439e8dc502c901de3a187cc80d301dc034881b169d01a6001838100ee01a43a08a7a80d301dc00689dd00060e0401d8091168a01a423c866d10664b943d8833f09c62d3a048c077067e2d3c19d80b1064e2cfc04891de811701dc045800d007615bc103408b80ee022c001838102ea0274031408b801a01dc0018381007615bc071808b142624a403182071812303426d861b0ab6311c23c8c2f01ea309a045c003070e0e02006c063001a022c03b809d80060e04961891a801b247401d809d001a178c55b400d813a000c1c0943506ee07fc01d80a1265e178c4948bfb001a2512050c05d1811027604580030761022e0e98003070205d403b891d14f6022c03b8003070205d448e8a7b115a22bc0eb817102f200ec031803706e20b0c9fd807714f6018c01d814f08aa186c553409180ee000c1c086e5067e2d3a045c35d00c501de1c18063123a06f42b680030702020c04581f30a4a2e840ba80768107) (ReplayFast.packedGroup 6 0xc3a9801a87531d2c008877707460cd459c43a3907203f408180970592029a100c74b03fe07cc4f4820110761f9400187532b5908063a5820103e62e4c3bb915d0e822e3a1cdc1f707332fb46068bc285730874a0c821905710e460e18e9b01910e2e17882f52005048633287471fae0484179812e81ff06ec1d140f981fe03e2115c22b029a1224342400d801a0ea20aac00d02a903ae00680ea871300341fc410f801a043a029c00d00a504260068108844f00341134387801a17da1c1c00d07110e06006865086f700348b74379801a239a0c2c00d0309077e00681de86ef00345df4375801a103a1b5c00d231d0d7e006953c86970034aa04345801a45a2176c00d0c2103c600680f085af00343ac42d3801a183a167c00d24190b260069214857f003490041fd801a460a011c00d0045016e0fe85ed0506016a15ec4eb09f206ca126c2451de107ee0fd824d255d0ae63e8952281ef03dca1442af864a0cf463342a78f8e0c9419a833b157909be1c28cd119ce118467b41c383860bf41c541c383863e9a134d6410f6a2f4a133c2670b9a378a133c2f105fe387a12ecde905e23892125c2d720090656298872082270654089424385e20bfc79e42359bd236041438e14845f42941408f60843f16fc6ad42118f2a179417882f30421086e51e82570571084e0258982841308bc121820881630e7c3a380b105fe0c042db42119f5609f475f420b840609fc14280c68183082c35480c109861b22105c27f050a19720f7c1ef04060bcc074c0e91f75080e3758f1683df19f413f828505e63ca20f1c1e305e607420dcc1b906020bcc88b41e983c60bd48848f5b04fa436a0f1d0e71e7609f486441dd854e05220dbc1b71fd1074633e8fc283733f9c17a8fd4836f0bcc88c41ada126102414390ec834f0c04882419585fa365a0b6d3e52a3d03de07b828d22120a1c07b41658a9207620b1c70502c318a46b141379f8a0a0476a412f82523eaa095c12320e904a67d982851d7d048e85082851e05048617e957705060bc47de41139bb637742ab41059b9e1fb46b040ff850e0a3488482f921cd03e607b891705f20a2479440f79eb60a2479a40f58cca04ac0eb80fe81cb565449f93b281c31e4c3ca40dba36a02bc0e785e881ab036c06a80e108ba119c69540e19536036e53080db08ca11a452b40db94c2294c23e8d1e81ab34e41af84731a41030685e8f1a817709fc1428f2e8163036c9e89084813300cc8274097842208341098003012e074c0eb825b0e8e1d1416c4097841a084c3d0408bac62000a041c1f3107206f40c3856d09721494a1a8ba102ea076439e81ad02520592034c763258607340344071873e000a00ec1ff003901a62b5872f09721b9436b80e50c62133a032c00d2469018e0068531030a200c0d5922b03b100762988657003a008600688670dfa1d8c39792530eb2044c3a494470af50076006886725321bf43b1872f0a620f440cf86f90eb20ad433f87490e36511c3ed918923e647a200bc26f0826099a006c01d001a0ddca1a8017067e22ea00ec339002f00340348377286a234c19b8976801f11ac434400d812e005c00784910019003e00e80170ade01c40348097001e26f44bf806513320d14242884311a9003e00e80170ade01a404b800f12ee251c37780652a96258c45d84851085003e00e80170ade01a404b800f12aa01944a58345090a210c459400f803a005c007806900420ce444b89b8804315bc0348097114a54340328881113247fc24292511086222a00ec09900d223d419c88e4802f02640388069002e23d447288ed11c223dc08288ee802f01c40348017137a0ce44bf4017802e25ac4a3947912dd005e0078071012e0ddc1ae801d002e4dd405880211142225c4a8402180d2186c19c8954802f026400b8082803b01a404b837b06f21154226844b276e19d4151877721de022c001401783ee30344a3894f00c628244178655017606e2007c24b013201c4034800f040607fc041823503ee15d4417801712aa178c4704017a43a01a400b88f511ca53d447b401780d2178c43789bc801f025c1bd9293049601c403485a70b3216443bb8653001e008400e80170006527c00a409980d2025c04c80f903ea20e493b8166816301a44dc8953136221ac4dd409990e2026439d801d001e03540de80970ad20dec25d935f002e008400e800f293e000c43885ab0b321cf417791cf1fae17b417c82bc813321c404b80990b16121439c853a813301c41bb809726ea026400b8021003a003ca4f8003037a01a42b4837b09761ddc9af81d50029026604b81bd0ad20dec25d935f076d01c62d781e90022530c39780990eca01a42d78003011601c406081d12c2a035c05888f511ca23b447088df0a2a15640f740b18006022c03480b12a762554197892e80e316bc4b7895111de01c4a9d40c181321d94001808b002e008400e800f293e1cbc06080970ad212ec1bd931681831d1410240b18006022c00b8021003a003ca4f806912ee25cc4a388950a2a038c060847d006624cc969919881331cbc04b856909760dec2ab837701324dd49338003011602c40e5902e8163025c2d7868314c6074204cc0112986020c04c8069012e26b44aa88f512ee078c93989408133530c04b800f0042007400b809911ca0cbc93988dc8133)) (q (ReplayFast.packedGroup 6 0x8c40e483b70c8e1ccc12e876900b502ae025853103164ccc91491e12b2606542cb819880d30044124814f04760cdc001803d059a0dc43f1803724ba2b7c8ae8ad700d202aa11dc35104764a6419b80aa84770d740ed826a829f076c11d814f06ba09ae19b88c4829f09ac11d8097066e2b7c19c8037066a2b741b8814f152909ae0088249866e2b6211dc32303020cdc55d401d812e0072100c2d7257d07e62989495266506b616e810881a3025c068418d859207620c1c1d51b86036c00a417f8efa36aa0b8c097070d03460688a910aa20b7c1c4415383a64bea0a7c2c30211053620583ab021a3cba07ac63b04f103be3549109050a3cd206ec03f00720532042c5c50d7d01562dc83c10ba64fc2029cf3f1dae0bec7b04031ac3a0b7c24a8053012e00440188cdd066e2c0c0ff8153029e037402a80ef059100c624a80f5010a32bc5c3869706aa1dbc19b8b0903fe00c4135408596be02140b88339170905c65af8085092a1dbc1918b570062044e19b8a82810b000c04b85e3006e0dc41628085012e30340dd932f09c207dc3ea838707fe2f7c63b827301f618e207ac09719c62da464a85e3037633840e38c5d0e020e0c1ce40dd802233746558b831a5e0cdc932805d01b9014e06881d703aa00440298cdd06460cdc19c80dd98e62c0c9148d2c80a703440eb81d500a6338c5b48c9500ba303467092c303ed014e06881d500a632bc5c3869706aa1dbc19b9041161200c41b7405381a2075c0ea8b5f00a60ce41918b8516ae1dbc96192291f5203b40b48a8280a703440ea8003012e017401b8371058a014c042cbbd021232b2029c1d703aa303415981f705ca562c064403183fe000c04b8805266a1d1c0c286c1006100f60298b2501662a2c5758085007902ce57583b101ba05441978b2300a62c940348b170ec6219c1ac8183119a1a0c16b8adb03764dac195818d01662a7a06ec053164a1cbc06e80f5164657049c686830caa0e84587863300ba275206ec053164a037432b8b2281eb014c32b8b2481bb014c59280e3271a0e82029cadb01ba2a2c997886f02a220bc029915d07610376575833906462c8c0a88aeb0f320cd454f40538e9601f458b83b10e9601f406e805301e22a2a06ec74b00fa014c06e8a8a80a71d2c03e8aeb037a233419c8b23258605c40bc805281bb12e43a5807d012e2b6c606886f06c6156c4179243160a19b45878af90ad2120c1fb83af0a424a6c8f8823b071e45dc21283e701ba01541a540f180fa03c403e80f503b61d4c04b8113066e145c0bf8819066233fc5209341181a21bc4408cfd0ab620bc3a892c30dca337c2bc865502e205e4934845506f60e12089c07d01ea025c5758b2513aa303430d83390566156c22a8b2305ca0cd458292c30e022a7c498817929460634281834501de0e5207ac0f101ea2c94a3c8b1681eb0cdc67f947919e103c664e833715b501f603e8cff01e20e8408981ff03e629045b780f51939044e03e8c9d01e201f40898a4103f2017467e81ad05cd07e6078807d12e22dbc1d6837905ce0f0a089c0f1074201f467f80f516de0eb40de933701060b9c1a88cf119fa15645fa40f5981a15642ad886f19e2337c41793af0cda334a078c56f076101f600880f10eee1d0410083a100061d0c3a2873b022614c403e95e7235a40548f186c480fb076c3a980f5009607e403e81c31b6a02b48da870480fb07fc0ea82e300f907e60ed875301ea0dbc18783c903f207fc0ea81cb109a0b8c1b8839f006e1da41248bea8793074c0eb825b05260e5a07ac66501ea074c0eb83cd04b5044e0ed8753012e14c408981d303ae0f2412d8397236a077c13283cb079b0a4c44343c983a6104c0ca83c90e49044e29881f903aa072c08990871801044e0fc81ff012a0f24332804b079609941f0839f077a46d44fa84b50226155a1e5c531032a4be495d43c98a62098c97c8c0083f314c40e181ab2482098c39040f1a8b20b9c1d083c9067226dc5ca81f3037a4cdc04183511a82142c2ac833517d2000c00d8a7301e207e21e4d45905ce29a419c835d28b20e8401b83710586076c17383c903fe41042d9836f002f023c1e88229002d0f261ae9459074200dc1b885c100050f0e66f955b19f90b9e1d082e7077f1c0499a818b100a14c4001874704da07540e981b104c6019c8a1805a85cf0544191874119fe0b9c678426d800620143a3826c876f494c8f0880486c3193409082930bc909b6380818b100a48a413691e103ae4f24326831d0cc60a941cf42e7993a25c40a8836105ce0edc1df836f078640c21dfc531030e20e407e8103059206ba1dbc1ff03e629045b78143030606ec3348cde858345e4160437b86f61dd21d8c011074109b6298818b2452541413643a18742000a136d24d04d90e861d883a1077e2e4a1d0ccf7076e33dc1e58d4707422f941e643a199ee0e841e443cd8fea33021d0c3b103160f2c6a3870129460e8466043cb87620da494c8cf707930ce46a243b1876205421dfccf7174e0ede19b8b1c87630c8c67b41ad8ee20eb467b87410ec633c467f8559181a327203ec40900fa06b21d6c3b107460ec45d383ad2abe33f21d8cb6f075b080444e82010ec60ce45ca420184022e5c1d4c01107461dda100c74b040200443bb8741074623c45c98b8f0a1615641d4806513d2) (q (ReplayFast.packedGroup 6 0x2f619a8bec8167096c8a183968137007c0328079000606040c580b3035606c441180e303aa0dcc05e809b230e548c1a382b9236e1df439881f700160bbc606831b2b1206e46a182990181026e27881d50006026c02d91932286189c2f240bd8e8e50642d840b3a02a0784112839101361d1c2d8409b8006007c1aa81d50396016c8da80f504f25644a9492810d7a4fac1498d6f0e4d01e6001818b012e1c04055876f0a6202440cd80eb03922014118805d03ca191c1e4831d054a0482018c065003e026c0188339181a00dc03c8559016600f400f800302de275c0b880588167007c1aa808a813715ac39783692b824e243a28079003e0d540ed8011040e36cc81d8003284600ca018c065003e06ec1aa800300622764921810101660b2c0b78b132a7621b433a80d70ab64c445844079800600c6032801f03b6025c03c803d0302026c19c8c0d0c3615642ad8031017a2c645838b110f6a0dd422f89e4817b05c406881f6813701e401e818100ca178c59380ab066a2a8a03cc01f00ca06ec1aa82cd0bc61fd41b8886d111a1f8c2ac817d09ba49742bc845b08ca01e45938afb01e62c4203cc7010cae2c6c57e95691625019600f81bb06aa00440cf80650136000c19b80e107420b3432b8b210e52225c4e98125038a213c3a88b0d0caa03ec709807916062bdc321846d017a09cc8da83ff08a61f5c430869b0bd622d20e2c12500220cdc032801f01c20e840cf809b0006195c590889713a61ca416681bb06aa21ec3ea834d05ca0cd487582db15390496008833700ca007c07083a1033e026c00186571642225c4e98729059a1c040dd8355012e1d0c3a2812504e607143ea834d05ca0cd417a8a9d05b6528c1af80ee817b03ec00881ad01790716008833700ca007c07083a1033e026c32b8b21112e274c394835510f6213c3a88335161a195454e80fb035b08a416d82ba824b1d143a18011066e019400f80e10742067c04d80030cae2c8444b89d3059a06ec1aa83ff0fae1f543e7887b109e0cd45868a9d024a0b6c581864322120bfc14740e180ca004419b819f015602f619a8a9c8157025c0d6409b80ca0c8c0088337158d01960cf81db012e14c404d806504020dba032c3230022026c0328a230156067c298801f012e4a64645889705a60e82055c19f0a62025c10080ab0136067c00f83230022322c0328a23112e0e8430a885080cb026c0cf809703fe019400888508157026c0cf8531003e0c8c00880ab074202f40708a22817b02f4008809b011e214205ec0ab0136067c1918011038a288c0ff80bc838b00441d0809b033e14c400f832301c3225c6438c8a817b1c9407040ab813600440cf80970702214204dc19f0e0202440e480bd0156478491481ff013603863a1879681373a6c005801323c20574025801104c6026c1d080e100060b3405840e184ca0b8a055c0bd033e072404887010fce0654131874501c2000c0e286fb04ca0d4c17181ff0155071600880e10742067c38087e7000606543a281c904c602f400f82e501220d541cf827306921f543ef963081c307140cf87010fce06540488001000502f60e2819f0392062c0488701063a0a9414c80bd032a098c0708002817b067c04881c9038a062c380831d054a015c1588233012e07ac0e682c9017a100415f41eb838a067c0c58701294607243ad831d05320a940488211000507260c581f8838b067c0e2876f04610716001801f033e1934025818b0e020c7c048853106aa00441d082cd045207140e981cb03fe06c4331901501610716001864d01221c04136891901561d146b7419f8672004400f8337163e067c6a48003038a07fc0e440b1816217948da86270aae374417e8d90838b004400f832319120cdc58f833517ce067c0018d4903160724a8284f129460b940e241c996c229c20e2c011056635220cfc011066a2f9c19b8b1f064645ec644409183aa0f72034c3a703ae070a02ec0390d8a473a00fc32300ba007c19c8c56803f0c8c02e8091039201a404b874125321d8c00e819f18a20d4450b801f02a10176034805d0a62024404b820080bb024402e81c50e1215ac034872f000645ec91b95c12712213417186790e8a36b41308204838b072407180910e5e017451995c10caa1a0c0f5405d80d207fc034809100ba45ec19a8bc28123000c19c80690646071411d8c591992062c0488335178908ee03481c503fe0ce40e48323012e0d7401b833506e20b0c166807d0476315c00b8bc2847707fc298818500c61dbc07582d32792191c03341c5867207240348323038a28d44a68a17146600dc298833506e227c4166812d00f907160e482cb00820ce40e4806906463164664818b0a621c043a08cbf0ab20cd45e2812d198e0714280412d8ede04b20e4c011047600440018069039207fc51882cb03aa074c1918c530316025c29881b10492066c3b7812d05a6079439a836084930c8c0088c5300d2062c0e481d30a6206c438082492b52331400181ff14620b2c0e581d507421fa41b883bf19661f8439d874310c21c842f58263095a0d84655804b2825092600880690646314c19c8cc30ec615520e4c011039208ee19c8cc283930044034832318a648a499987010006053c1df87430e8a0654131833517820f243c0414fa452075c0e685310006025c3b7812d01d6) (ReplayFast.packedGroup 6 0xf1463540c58972008c8e48d731ab205a447d409583ae00fc25c8023239202049e380c48103075400f4023a30e008c040809502ae00e400193c72766054409d8d59060235ea0abc4eb09ea0fac04a84f9238a095c30c91850946059a0a8cd9b060238ea09dc28b0e1904766ac8d7b05f635aa04ac20d0a9a152c25c84bf09d6010c0bd809503a6077a04ac4bf0972010c0bd80952bcd020627a84eb20d628f41f5402389ea13ac0118dd920d60faa011c4f509d6008c57a83ea8047008c27a84eb04c60f9409d800307660472011c20d097e13ac0a8803f043247342e2808100450546106854b097a13d427584292766506401c83eb0c920bb209bcde71bd2155a098ceed1db20be4770411d83aa1082087c1d7019b07540e14023819a008a07ac3c5090e00ac3c840d588aa0354702813e80ab1a3402a4063812e018a060c61704be461c1f440bd84320874a0c842a80db01b44d340b381663a3c07a80c11cb102ce05e80b2810b473c9d9808481eb04742058e8e81cb1d0c3a3813702624f1c004918723a21df400893c9041a21140f1810f04f203d48da8429029e03943808bf106160aaca51850307fa055c25582d481cb219c3a1873d0e8e03942ab81bd14da0234890414f9c3a0bcc6cd40e58ada37b40728e26826f04c49e3800923a24f243a3884503c604dc13c81670f124faa0a6cfc705e64332098c131029904de9e380090b461df418582a5026d053632091d12792173c42281ee826f4f1c00485a304f24fac3c4865f2b12059a098c743278e00242d191d1279243ac14581259e7e0bcc76b41219e4e09fc7ae411f89d629aa08ec40b0239045e3a18f3682231b4c06383010cc23b12084c2fd026d0406afb91b526bd03ce0b5826881d703ac17f82f11c4103ae6f282f51ba9032612180c881cb0b5c1b740e1832629d206fc3390646034406f8bb681a3001419c8b3a81933bdc17a8f028183045c0888e4c817b04540a640b38756047c5ad40ad815a276a04ec09d01663f2417c8fce81670bdc3cf40b1940e3e747d340ad800a27ca051c04b1c46379c17c8e40812711b4668406383fe018a048c04b04cd022e2b48440811338946f482f91c8501fe03f8fb10602425a03fc2fd05fe3f8a03cc1bd107207cc08180fd031901de235847108b2115403b800516f655bc5c5407788d611c422a91a32ade334a032c011166e00145e7405d802209bc002805d07422dec22f8b8a80bb0044032805d08c22de2032c47708ca2dda02ec01117120014673404180222e0c0028cdc806f036c0258da31b0a0bdc6d840319b4a36d410b946a804300444f38005147d007e00180332c460a44001803303860324365801900960a4c0c784fd01b500765b4864316dd006e16582cd13d1005e103823c801b075402d4005800a003400b801b2586148c04b80208037007c002800d002e4b0c92986e50a460d540ed836f0cbe074c4434017800a019400f83550646005c0a8801b006e022a00dc01f00ca0c8c002801702a20cdc0dd83550202003400d855910da022a00dcc85158a007402c4017801a0014032801f0646025c19b8335002e30340208559058604245d94017a4b62b341c08bb8801b001419c801f066e00342b5806503760d541918acb0e5e000c00b8c830a161564436801b066a58c45138bb702a207fc0479162802f000c5d081750f1225e43a1874700ee060c0e5885f00b50036032801f06aa0c8c0ed836f066e003419c8c0d05662b2c2ac82f319062e840ba87431fb50036191833919210016002833700610016032801f06aa0014006801700fa45ec9c5874317420174285855910f20ce42d9405d8672350200bc00d003e000c0c5806503760d5404b81012c620b343ee87e3006e21b444687d324ba14d42ac855b09ba15e422d834f08ca09cc00b872f06d24e2cae087430e8a1a0c5d080ad01c634d200bc7ad002e0ddc9d78a50802f0ce46a1400d803e000c002818b00ca06ec1aa87010cae14c40488741039201f402e81012c620efc43687450ab2028c0594005800a0b7c0ff8017000a07fc0c5809706ee019419c83350302053c1cc855917c5001603c80030302062c04b80050a5e02245d6800d00fe06bc16483e30672019400f81f7181a02f2044c06501c6074ca4b8373008202f2002c01f00ca01e40018181000a08a416e84a3001a038c0e981d5039602240589597012629dc5278a6508be186a058c065003e07b416580b1018601043d640b19d8a0c0417980b11e6a3ca43c491a08113000c032801f0c821d1c3278ba103ee30343d68a771a36350c061837f0829003611484a305ba000c00680890e7e193c072842122f2471c04dcda51b5e0a1c6af40898f0208a425182dd0112005415680db0d7a0e5c13184130355003600187430e8a02240068033047a417c0eb83010b59022627684fd1af248143309290801b000c8da873b0e8a1e0411484a3012e036c130876902621c141cb85a504ee467c49f800c800b007c0328079000606040dd8355000a1d0c5d0833906e601041b88b651a8500160328079000606040c5809b03a6075c0ba95e7000a0894879808905520d941e482750e8e193c2e383ed07350016001809b2bce05d40eb81d3003e019403c8181031606cc15e872509da02cc39f87470c9e45e403481f7000a188c6068eed0886)))) (q (q (ReplayFast.packedGroup 6 0x1adc8e2808300620a54006c00d002900c600d80fd01fe027c13982930076006493b80ad006246d4313844f0c8900ee18b803b155e0c245d840ff801a00445e7801b00e6074c59782070286038c0628bd32116072400c40fd85220a6c006809f813200cc56081151ee5020e07e829b0006085c16e91c50d6e1a9435582df00de01cc04f8083042e4714157948b0a620624a4a80d280e706f4922807281fb0b748e286b50411020e00182df0d561a9435b82dd238a085c04f833d031607244118082813f004410380d280db027c0368e62819300445e78b2f0c662f2a041c06f19e6020c06881d503ae1d1c0644083802201bc67c8b7105be029c00d800301be338432781430105037e06184731df503460ea80d081a7020c068cfff03ae007a064c3a50e5503165338bce817b084c13040ad97a62f5459780ff177500863a380208157072c16340a9a2320bec7f4401b80362912053c06f0ce61cbc30295c1055e19cc39795c10c0a01bc16e8bd306522ec204ac01b13d9020e12d8ed91ffe40047fd829505223d9c08c8fee80fb375c190808c80eb0ae435c80bc80df0cd416e806f002201949228337153901be037829f00ea4ce416e806f05360a7c03a8079854e03cc0c9860280eb01bc14f829b000a0b7403a833714f101d600283231656182c068406f800a0b7c16e82c300de006c03a833714f201e441d87e506e20d5c59640798dbe45743368b33166a4ebc5984075837a20e4039d31f054d01be037800500e60b749528b3c80e701bc16e81bd03e24c7c28288fd06462ee2037c2dd00de01d41b6836700e60cb45dc40758542001416e8b3d0e5e181406f407386da20e4551406f86a20b7400282c306e229543f1925d22ba01bc41c8367054d01be59a81711675016683782851df5015e02c8635050601cc778829d00ae01bc0088d6106a601d403c82e305360a6401981a302520bcc7eb815d00fa081c0d481a10bce0c5452681e50e860f5c35d407d81c207c203cc635028200ca03ac0590506048c1808ebf03a600ca039c06f0c6a0a0c2da807500e61a1c34782e3028a3bea039c1230e221754122837d00e6211a03ac74300b501be141806f0e22016c3a1812280df01bc141863504b23bc42ea82370b6a0df4423878300e6088c182830712f23f5a039c12301920c0475f878304460c14929406f850618d412c8ef10baa08dc0088d6106a616d4343868f0d123bec02d8aa1028a0a8c75691a90f9220b439d874302461c4418085fd1d7e0eec382843d0965016613f906b022e04440774051878a212442587eb0f1e121c0618072809f02bc14995910eb900863a182c68037006c0278021037600140e38a188043006c0288021138a0cdc50c4021803601444ef883901ae4ce4010874b0106286402c8107056a156450f878500fa01d4440806f24ba0fcc19c9445143a289c1fa8a1a80eb006c02889df1072025c08180fd0592286402794f5014e289a037c0210a16035c43f8881101a497419c94552ae2289c50d81b514390146028832313c5014602792db11024974010809700a201bc0c381f31072041c08180fd01060b2402c95130652305c527845f14c901be02883270652275a028c32707460c8c4e4404f809e271c010809700de27840c381f3267220e4028835101ae28cc03c810703ae28b4a898baf145501be0028a2880a3013c1d189c6809f006c50b832d1451006e00d8a29009e0cdc4e3404f809e006c514800513c21d2c028404f803628cc00d83391451006e010804f00de01d400180950e8201642ac850b012a14c41ab8005004221e419a801b025a02b204ac005066e26fa03ac06f06ae013c010874b00ea01642ac850b066e000c0288095107a00f204ac74b009e01bc0288337066a02ac4e0405180a20ea41df40518ede0142037c06f009d01d60a992c280df01bc03a89c90f320cec4f94075974e01be01089e307aa278c96185230dca074c32f838b0565013e0278059004201bc5218863067e278c5d389c880df0ce419b800513ae2e9c4f5404f80de2e9c01ac035009d01be0b9806f13c60ce44f5406f8042001452180e3045a2eb44e44021802228fc01081bd0646288c94481f3066e274a028c1bd0e0206940f98969266648a40cd8ca2805b12e425f9584804741ac01681d5005a00fc25c84bf057a05ec15e802d1bb200fc03a84b90046472427b84eb01024f1c60f8e2f1c72355c05483c5232d00b600884b9004647240288075012a152c21480ed00de151427a84f709f213ac25a84ab005a114c06285db049d031627584f7004612e48e4807500a2152c21480ed018a382c03a80510972152c01191c9085203b404a84f500de12ac27584f709f2151425a802d08a64e94062c0230972472406940958972152c21480ed00de1ae4069406f80de35cc6bb84071ae901d6aca87470e8a367c1808e4080a3014403a87470972008c8e48745041d01d6aca80518096014470e814f05ea4f2471d4051812a01d4129829100a2000caf3877d050a047203ac4b9097e13e427580c5008641ac03a40c5a0d602542a584b900464724214811f09ee13e418e8a3d018a0c9c0a8813b1ad5054617983071b1504ee25c8023239238646aa8e1b081a0f1457840c58972008c8e480c5027605a417988fb1c3104ee25c8023239236546cc8d4d081a) (ReplayFast.packedGroup 6 0x4400086b50eee1d0c3a280030e7628f4037801704e2004c00382a700961c5438c82e5012e0d4c0e1814701c60164032803f008a02540bb945d066e02da022d1b107be032c1a2403f86a601241c983d3062604cc3a985a908e20cdc5af88c4802f001c0258743012e0564ac981d7039a074c2cf85a506a6187c3828017007e4ec49e2804501ae05dc24d8402807f53a40bc83db04aa052a00bca11048d001e0258719012e018c0c281ff24a60d4c999818b033100063a180e100021c5438c80130e8a0044001876f0192307c2e282630f8a473c12b91c50392002c3038619002e0bbc2d2800704361bc415b400780160bbc2d28c1f00221f140e48017000e198402580d1007e03740d6822b011612aa01fc0fb077201741898165026a37cc05d8e3480031d14008877700061acc35180c9010a086c01f800081cf00144f740e386760cd45678aef056629fa070c0e1233a02e2070c0030e8a08848da873b0e86012c2ab80e1015e03dc04182ff00e50386110873b009646d42ab874304f21694ac980df1bca0bf46ce40df85fe0c046c440b38b3a167c2c6408381ee0584038c30302d9004e2b681bd002601c4025807f8e76563a009c0b30e2a1c6438b81bd0ada1ad439d804b01c217742838703009628f42b682e30f32186492982e900fe004c1dc407181661c5c3a28083021e01c2041c0030b8a1d1420991cd010502ce0de856d0e8a00443bb874300061cec35986b50096155c8da80c90b8a098c20991cf239a095c3e2800b03b2065c0f981e70166037401a40c980e2075c06440d9a2f61dda03fc0110aae504c21d813f00fd035e215824109f60ebc9e940d38d0a15a409e855681a30c4453a402b9e260c047604029805200ac76540a78372027c14580ac8107039404180a68193069c13d409f813e0d02063d05f05fe3ffa062c34306020bd47e940a98362421c53a405385861014054812101ca3d8402991cf0b2e1cb417a8f3e81530b0c145827d21ba03948a580c50086150c05440c585160b0c072914b04fa43748e785970e5a0bd488c40538086150c02940ad815a0c0417990e8815b3f3c17a8fc8814f03bc180867d1f7502860f480c704fe1b44101409f86020bcc79e4099a1c242ac743838d21c9020e072807d010619f413f83011eb5020e072807d0d520c04761407d84fa0a2c0414059847e01f41468058812b10ac0a3948f00de40cc1de4051878a175402885fc8107436c1808fc303a61d52040cf2505063d6a03ecefb1e9e0a0c78e40798ace5272010c0032792074c0eb802080eb13e403e407383ae04140b1401b8036001404a406f80620b8a036c1d7010101ae11790de80c3391c1808e5480bf0d6c66e40578e1e3aa489980f5229100ee1e38060806300ec16e8031248a4bec1534031800600c4835803b00ae085c802803b006241ac00186a70d721abc0694057807601bc053801105ba2f3c5ea8b2f00ae03cc5e9832917622eb45e688631775015e03782dd0586000c00880a705be006c018805f00ae2f2401d906b0ede193c6e28183058d015e5e780c308e601aa01dc03100be0b7c03780a70036004400182dd058600ec02b8bcf248a2cbc0a180c51792030c035c1270f5220d436f405785ba000c16f803b006241ac03780a70036004410b833d064a015c35b924503aa01b40358c6301322d52036ccf901be01b2035c00305be00c4835805705ba00ec0ea86ab0d6a1bec02d405780de0044192805718c60abc001821700620b7416f803b035206840e9906b014e006c92281d516aa050c62e80c301be358410f806b0d72039ca414057867a000c10b803105ba0b7c01d81d320d601bc053801b248a075403a829100e6030c77e8ebf061a0c04781874700ae3bfa039c01100e501d60ea833d042e004403580c300e701b43b7933480db33e45b8814319c101ae1268efc8077004403a82a68063004416f800305ba00c401d806b054e01b40398075840e06f498f8367053601e2039c21700e501b6037801100760cec0358ae902d600c416f80a700360b7410e877d02fe1fec35c806d08f22b82039ce6904a23ff2035c03b067a000c10b82df00de029c00d82dd00e60abc0c580751232460466a806b1cd101d600d801119f2491441181d316e233cc8c281430d860364670407385ba000c16f806f014e00c401d8073064a085c00d80110a6201d435386b9248a07245aa8c63010606543be80d101a6026606f814318b9020e28294950e4901d6050879703a61c92039c6af283207ea01dc03105be01bc053801b00220b745e7803b00ea1abc35880730106074c92280a1165e038c5e94083979e30748298bc680e703cc54b88b5174a47b45e3403b85ba01bc0188293052a0a44039803b01e60a9c8e183170e020c7c97c815b1d3500ee48c803b05520062039c2dd05be01bc0088bcf0062074c0398b2f040e038c5e9876f014101d616e82df00de029c00d80750caa0a7415086750192491403c4075814e01bc16e82df003600445e780030d0e01d40198ac10eaa112431680150d72027c04c829b08ce08e4807407585ba01bc0088bcf00ea1dbc0798bd303e6020a03ac2dd05be004403781d5014e006c5e7800300b601d40bf80d717a601cc041c0e3165d01d60088bcf0586016c4d18075179100c616f806f014e000c16e86b50d56)) (q (ReplayFast.packedGroup 6 0x42c0a381ff08560fa400f801d00521d8c016800f008203b4aa184772c6600145ba400f802200ac002833715022a240078a86805700ac2388092805714fcaa18ae68053075421581d30022039c02f83c30d8611b489a954319e5007e3b782e101e500763a187450016074c0ea8007230e005c0a3842b03fe042c01787c500260b9426a82c3003e1d8c0168643003a0014089401d992a007467185ff15c5007e00880e700be190c1e140178e861d1400581d303aa0004003802f0f8a004c008820700de0f2c01880d880271d0c3a2800b03a60754000800720d6461c00881f503e601bc11b82530026064400b80350eee1a1c35386b90182007c1808029006601840158f4d1ea63d7c01d8f5680670a14742811b21a900a602e913b02363d6a00fc42b003e0174768811b1fbd007e00f80331c8e3b347698ecf0052101c02a4033850a3f040af8e60805f027c37382850371005e3cc806e8027002c0f981f50e861d140e981d50002001c0b3876f002d001e0038012802f00448c3906b0f8a1fec3458016805b00441d08753007a145c07881f710f22dba005c00b007e0b6c016800b00d21d0c00080f3054e1c0497c84f3228600ca016c07f005e00fc04b802d03b207040df82cf035500b600591b5005a1cec38280430062342a021c02d0e7646d438284fd039a00943a180010e41007e7df82851d95002e03480330e8601a4017800b00021d1439d801f005a0594021807b051607640e09531007200fc0399187044202648ea82ea808718d403b804505160272005c02f003e01a43a2873b0086002c31a4043839a00bc01f80690e8a1cec3a186612bce010c040808f00ca01f2040c043005e00fc0a4807f016a54c203ec20b01420bd414580ee805b00bc01f801f0e8a025c25f854f03b20204082802d2bce010c03e836a8103007c3a180230bad01f60479014805f02fc01f801f00d21cec3a1803300fa02bc0679531005d00fe0348743007e020401980af03ae58840584081807e007c034873b00fb00cc11091e71b4a46d4109403f80d21d1439d874300fa00fc8c380330102021431d863d08520a5411080110062035425880c4810b02e40ec4081806608840378023229e0984149830b291900fe00f80690e761d0c0198da31b4a011401f80b080fb1d141cb807d0e8601fc1108eed05ea3b8203fc03300d101f63a1806900fa00cc145822120420bd4816407d8e8a0e5a03dc221013d01de7818d63020a18d475f82fb008a3bda00fc7430e8a01a4146801f0b96085403b81d90172467409840778e861d14034801f0b960a3403b804b1abe00fa03bc74300ee01f200fc28300fe1d54144804b03ae007c03d407f851208540eb801f013901f601f8d7d05f235b203dc1d701b636441818e1080ef35ac17c8d7a80e70a440ee406980d21d143a1905f1b7e36f47ff83031f4a00fc59440698e8a1d0c82f830105ea3e94330903480cb46d4a9880250cbe4f1202ecea50602399202cc04d0f823db2024c5a9000a51dc5964045a36a02f2000c001000500be05881d70261005e0088045018900063a1800115ea075c02440018002005c51e80e50826027c056828b0e8a06e200bc7450e8600bc00b804980021992017c0011fae1d0c17a8012802f000400b802f0e2e099c075803f839a01fa017c6b5039a342c3a1873b0122563a00bc0010e8603e439d800ba36a01ca000c0010e5e15ac025802f0e86002c51e810f00061d0c0058a3d0e8a004c17f8301025e074c12d401382560204140828d21b5002e00080030eca1d1400b80130e8600fc2e28263239e095c20991c50f8a4734005819105de167c8ca9497006a039c024805d0d5203bc637827f2af901263a2800300b208f201fc0030e8a1d0c06440178216012402e803f147a005a01fc04900ba000c0008743007e1d142e291cd044208f202ec00300021d0c0ea805d007e1d1411080638d5203bc03e869280bb072c0e981d50002000c397856b0e8628f43a2804b0aae46d4084812a80930004001872f0ad601240ea81d30396016451e87450096155c8da800785fe001a02cc1d303aa000c0008743007e1d142e28221060219f407481d08093042c0018049002d00fe397856b00961d14064802f8032508cae040178002000c397856b0e86070c00b802f0d6a0b8c8bd9252805f070c0eb8069072e02cc0529178802f1d0c0e181d7000600042b5801700d20e5c00c803f005e040200bc00300021d0c3a292530e5e447c00b82972b8101262e28a3d239e104c8e6854306021d82022c42b027d00fe0ac86cf2b81004e3b18000800f0c0409740018022000435a87770e2a1cec0258007003246d48a184ff0179001e00080110d6a000c51e87770e32004c3a28743000e099416d80170392494c05440178022081c01980c6800f000451e8743000e165cac980cd0022000435a804b0eee1c640038597233e165438a85930e760bbc0ad80d3000601bcac980630c1a170c51e80130e8a1d0c17285d1028e0254071805900ca01dc5ee847717ad001e00880010d6a000c0378a3d0e761ddc38a871900261d143a18097000e0a9c00b804500f600fc0a08087027207f40ec4045809628f430f859d0b3e177c177815502b60c4c1da835301be01743488e36807f1d1400086b500221ddc001873b147a01bc00b8743019a) (q (ReplayFast.packedGroup 5 0x3c0098e671f721c44003401580061b4c00081d3002a092a00ec00500020c0417f82f51f8e41dc33090cc802b001400081d32b2a005200dc06d2295004600080050029002600481d70002004400481d5289d0046004800327f241ac8e880190602006c008800920d600040eb8fd08037002400193f920d6474400c83010002075c7f440118012000c9fc906b23a200641808005000209fc0eb8fc68013002400880011e0a0bfc17e82f11ec23b5c8f08f3e8033001400090df229609fc88640118022000a00bc005000201aa008c0010022001405f805b0e8e005c2d8828103a6401200bc005000241dc17f90de802700048a483011fc900268358008802341ac05f80098072000c9d98008801f000489983011fb9002e00083011dad0026002800100a6442c1688f36800b000c0098005052a0a4c00087470e7e0a44ac6829700124ecc00580a30581002e00581d3000a563400493b300261cfc1498001236a0a54007874700220b6c04480790f020062008c0052b1a00249d980130e7e0a4c00082970eba46d414a800f2bee04dc71582170091002e002958d00124ecc009873f0526000414b875d236a0a5414887472bee005c08080011c8604dc1818da0800b000400287490c4e0b6400080050e92004c0188627052a0a5c8da8011068e002c16d84b101aa450417a9114800b004c14a8297236a025c00080110e7a0074422877d23a2002c9e4825f04a6173c16d8031052612c406a8227001e0c5c731801b011a0014179910e803b1cf40098295052e46d4000801d0526013c0eb81d5039e0a4400b962e801f15b40de800e803b000418c80130042000414b8293269e46d414a8291002e1cf40558556802f13e427b804b064230e404680751b260bdc70b40138002005c3a380e50026019a00bc013000246d400b95f72b1a1cfc00493b3003a007c11a8556803f012c3ce811d050e027200ec013236a005cafb958d00124ecc0e9873f0122026c2ab401780021d2431380130002014c8754013800202bcac88013238e1d22009c1d703aa471c0728d7903aa039401b400f866607c2005d1b5230e011c21480af2a61001e2dc8050800b3d8c0868ecc8003000c3a287430016000400281d303aa1b341808062800b002c0e9800100161d143a180050442075405340058002002c3a2873b0e8646d40ea81cb010603dc2ab807100961e72000c031000a46d400581cb03a61cec008800120d6008c1a3855705b615b427f88211a15000600581cb0e7600148da802503a61d0c00080910cca011400c92f91a15001600581d503a60b0c3a287430002001c8c3906b09aa00bc00987c5002e) (ReplayFast.packedGroup 3 0x6001400081d30021001600081d7000e000caca8747002d000600380050002000c006800f0016437c7b0800904fa4432005c00500021d1c422812500160a140a64009947a003c8c3800900023fb47548f61229244cc1798027033a09441e2911b0f8a58dc1828253216e013402c80c300ad003e00091d127f2006c00c400d8006001400085b10e8e0032005c001036d001e0018015000e0c04000858f003a3f4413e827f0866002a003c001003a001c1808fe900da0a1400540078002163c51e918727f25064005823704a61b4c00480010602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35847 : (runProg 6 (evenMask 217) (s35847,get4 s35847 0) p35847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h87 h90 h94 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7304 u16 16),(R u1 Z3 1)⟩,⟨(R u78 Z816 78),Z4798,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u109 Z1936 109),(R (R Z5457 u86 86) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2654,Z6450,Z2654,Z2654⟩⟩,⟨⟨Z177,Z3885,Z7430,Z177⟩,⟨Z1101,Z4928,Z1101,Z1101⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨(R u87 Z2832 87),Z6806,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4276 u96 96),Z7676,(R u87 Z342 87)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5030,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2238 107),(R Z5787 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),Z6943,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4592,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1745,Z5286,Z1745,Z1745⟩,⟨Z2481,(R Z6100 u64 64),Z2481,Z2481⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7332 u16 16),(R u65 Z32 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4843,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1988,(R Z5475 u86 86),Z1988,Z1988⟩,⟨Z2678,Z6528,Z2678,Z2678⟩⟩,⟨⟨Z193,Z4032,Z7484,Z193⟩,⟨(R u87 Z1183 87),Z4949,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2091,(R (R Z5716 u93 93) u96 96),Z2091,Z2091⟩,⟨Z2870,(R Z6877 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z375 u16 16),(R Z4348 u86 86),(R Z7814 u64 64),(R Z375 u16 16)⟩,⟨Z1412,Z5050,Z1412,Z1412⟩,⟨(R u107 Z2270 107),Z5819,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3102 u92 92),Z6967,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z596,Z4660,Z596,Z596⟩,⟨Z1780,(R Z5318 u86 86),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6232 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R Z7182 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R (R Z7376 u16 16) u64 64),(R u65 Z68 65)⟩,⟨Z995,(R Z4864 u96 96),Z995,Z995⟩,⟨Z2028,(R Z5499 u86 86),Z2028,Z2028⟩,⟨Z2734,(R Z6710 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z257,Z4092,Z7574,Z257⟩,⟨(R u87 Z1200 87),Z4994,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2155,(R Z5743 u93 93),Z2155,Z2155⟩,⟨Z2890,Z6903,Z2890,Z2890⟩⟩,⟨⟨Z396,Z4504,(R Z7842 u64 64),Z396⟩,⟨(R u28 Z1430 28),(R (R Z5211 u86 86) u93 93),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2311 45),Z5857,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3195 126),Z7009,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4735,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1849,(R Z5368 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z6282 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R (R Z7394 u16 16) u64 64),Z146⟩,⟨Z1028,Z4884,Z1028,Z1028⟩,⟨Z2055,(R Z5666 u96 96),Z2055,Z2055⟩,⟨(R Z2810 u23 23),Z6751,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z309,(R Z4212 u93 93),Z7636,Z309⟩,⟨Z1246,(R Z5012 u96 96),Z1246,Z1246⟩,⟨(R u43 Z2221 43),(R Z5765 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2978 126),(R Z6921 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,(R Z4558 u96 96),Z459,Z459⟩,⟨Z1585,(R Z5264 u93 93),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6042,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,(R Z7036 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4773 u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1879,Z5400,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6336,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,Z7280,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7308 u16 16),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4805 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,(R (R Z5461 u86 86) u93 93),Z1956,Z1956⟩,⟨Z2664,Z6470,Z2664,Z2664⟩⟩,⟨⟨Z181,Z3974,Z7437,Z181⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨Z2079,Z5699,Z2079,Z2079⟩,⟨Z2841,Z6825,Z2841,Z2841⟩⟩,⟨⟨Z348,Z4312,Z7683,Z348⟩,⟨(R u28 Z1365 28),Z5035,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,⟨(R u107 Z3044 107),Z6947,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4612,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,Z5293,Z1754,Z1754⟩,⟨(R Z2485 u110 110),Z6176,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7339 u16 16),(R u1 Z37 1)⟩,⟨(R u87 Z967 87),(R (R Z4849 u93 93) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1994 u110 110),(R Z5481 u86 86),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u49 Z2682 49),(R Z6626 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4054,Z7497,(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R (R Z4956 u86 86) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2095,(R Z5726 u93 93),Z2095,Z2095⟩,⟨Z2877,(R Z6883 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z380,(R Z4358 u86 86),Z7819,Z380⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5193 u86 86),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2274 107),Z5827,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3121 45),Z6971,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z609,Z4676,Z609,Z609⟩,⟨(R u43 Z1789 43),(R Z5322 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6242 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,(R (R Z7187 u16 16) u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7381 u16 16),Z87⟩,⟨(R u28 Z1000 28),Z4870,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2041,(R Z5505 u86 86),Z2041,Z2041⟩,⟨(R u126 Z2768 126),(R Z6715 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 Z275 78),Z4104,Z7584,(R u78 Z275 78)⟩,⟨Z1214,Z4998,Z1214,Z1214⟩,⟨Z2178,(R Z5751 u93 93),Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z6909,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z400,(R Z4520 u93 93),(R Z7848 u64 64),Z400⟩,⟨(R Z1487 u30 30),(R Z5216 u86 86),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2321 109),Z5867,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7018,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4741 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1858,(R Z5374 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6298,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7227,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3855,Z7411,Z159⟩,⟨(R Z1037 u92 92),Z4890,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2059,(R Z5671 u96 96),Z2059,Z2059⟩,⟨(R u87 Z2817 87),(R Z6764 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z324 u23 23),Z4224,Z7641,(R Z324 u23 23)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5016 u96 96),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2225 43),(R Z5770 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),(R Z6928 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4566 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u87 Z1616 87),(R Z5269 u96 96),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6054,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3295,(R Z7054 u16 16),Z3295,Z3295⟩⟩,⟨⟨Z772,Z4780,Z772,Z772⟩,⟨Z1886,Z5412,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z6348 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3632,(R Z7289 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7318 u16 16),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4809 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1965,(R (R Z5466 u86 86) u96 96),Z1965,Z1965⟩,⟨Z2670,Z6488,Z2670,Z2670⟩⟩,⟨⟨Z185,(R Z4008 u93 93),(R Z7443 u64 64),Z185⟩,⟨(R u87 Z1175 87),(R Z4937 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2083,Z5706,Z2083,Z2083⟩,⟨Z2853,Z6864,Z2853,Z2853⟩⟩,⟨⟨Z357,(R (R Z4328 u86 86) u93 93),Z7719,Z357⟩,⟨Z1398,Z5039,Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z5798,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u28 Z3067 28),Z6956,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u107 Z556 107),Z4632,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,Z5302,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6188,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7164,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7345 u16 16),(R u1 Z42 1)⟩,⟨(R u87 Z979 87),(R Z4854 u93 93),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2017,(R Z5487 u86 86),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R Z6650 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,Z7508,(R u65 Z227 65)⟩,⟨(R u87 Z1191 87),(R Z4960 u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2099,(R Z5732 u93 93),Z2099,Z2099⟩,⟨Z2882,Z6888,Z2882,Z2882⟩⟩,⟨⟨Z386,(R Z4474 u96 96),(R Z7831 u64 64),Z386⟩,⟨(R u28 Z1422 28),Z5199,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2278 107),Z5836,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6978,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4696,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1818 107),(R Z5353 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6250 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7196,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7386 u16 16),(R u1 Z100 1)⟩,⟨(R u28 Z1009 28),Z4875,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2047,(R Z5657 u93 93),Z2047,Z2047⟩,⟨(R u126 Z2777 126),Z6727,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4108,Z7614,(R u78 Z288 78)⟩,⟨Z1218,(R Z5003 u93 93),Z1218,Z1218⟩,⟨(R Z2203 u110 110),(R Z5756 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2942,Z6913,Z2942,Z2942⟩⟩,⟨⟨Z404,(R Z4536 u93 93),Z404,Z404⟩,⟨Z1572,(R Z5221 u86 86),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z7024,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),Z4745,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1864,(R Z5378 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6304,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3550,(R Z7237 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z7419,Z163⟩,⟨(R Z1041 u92 92),Z4895,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2063,Z5681,Z2063,Z2063⟩,⟨Z2821,(R Z6773 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z331,Z4238,Z7667,Z331⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5021,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2229 107),(R Z5775 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3009 43),Z6932,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4574 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5274 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),Z6072,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 Z3302 126),(R Z7063 u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z776,(R Z4788 u93 93),Z776,Z776⟩,⟨Z1890,(R (R Z5444 u86 86) u96 96),Z1890,Z1890⟩,⟨Z2646,Z6422,Z2646,Z2646⟩,⟨Z3641,(R Z7294 u16 16),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7327 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4839 u96 96),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1972,(R (R Z5470 u86 86) u96 96),Z1972,Z1972⟩,⟨Z2674,Z6506,Z2674,Z2674⟩⟩,⟨⟨Z189,Z4020,(R Z7478 u64 64),Z189⟩,⟨(R u87 Z1179 87),Z4945,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2087,(R (R Z5711 u93 93) u96 96),Z2087,Z2087⟩,⟨(R Z2865 u64 64),Z6870,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z365,(R (R Z4332 u86 86) u96 96),(R Z7729 u64 64),Z365⟩,⟨(R Z1408 u92 92),Z5044,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2250 43),Z5807,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3095,Z6963,Z3095,Z3095⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨Z1774,Z5311,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6214,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z7175 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7352 u16 16) u64 64),(R u65 Z64 65)⟩,⟨Z990,(R Z4860 u96 96),Z990,Z990⟩,⟨Z2022,(R Z5493 u86 86),Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z6674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4083 u96 96),Z7567,(R u65 Z237 65)⟩,⟨(R u87 Z1196 87),(R Z4965 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5737 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2886,Z6897,Z2886,Z2886⟩⟩,⟨⟨Z391,Z4492,Z7837,Z391⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5204,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u45 Z2306 45),Z5843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3186 126),Z6984,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4712,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1833,Z5362,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z6270 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,(R Z7214 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R Z7390 u16 16),(R u65 Z118 65)⟩,⟨Z1021,Z4879,Z1021,Z1021⟩,⟨Z2051,(R Z5662 u93 93),Z2051,Z2051⟩,⟨Z2793,Z6736,Z2793,Z2793⟩⟩,⟨⟨Z302,(R Z4194 u86 86),Z7627,Z302⟩,⟨(R Z1223 u23 23),(R Z5007 u93 93),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2212 43),(R Z5761 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2962 26),(R Z6917 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4551 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1578,Z5254,Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z6034,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7031,Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4750,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1873,Z5384,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z6320,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R Z7247 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z173,Z3881,Z7423,Z173⟩,⟨(R (R Z1093 u86 86) u93 93),Z4921,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2067,Z5686,Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R (R Z6778 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z335,(R Z4254 u86 86),(R Z7672 u64 64),Z335⟩,⟨(R u26 Z1316 26),Z5025,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2234 107),(R Z5780 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3021,Z6938,Z3021,Z3021⟩⟩,⟨⟨(R u78 Z503 78),(R Z4585 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5280,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6088,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,Z7078,Z3317,Z3317⟩⟩,⟨⟨Z808,Z4793,Z808,Z808⟩,⟨(R u109 Z1924 109),(R Z5449 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,Z6438,Z2650,Z2650⟩,⟨Z3656,(R Z7300 u16 16),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R Z7305 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z818 78),(R Z4801 u86 86),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1939,(R (R Z5458 u86 86) u93 93),Z1939,Z1939⟩,⟨Z2659,Z6462,Z2659,Z2659⟩⟩,⟨⟨Z178,Z3886,Z7431,Z178⟩,⟨Z1102,Z4929,Z1102,Z1102⟩,⟨Z2076,Z5695,Z2076,Z2076⟩,⟨(R u87 Z2833 87),Z6814,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4284,(R Z7677 u64 64),(R u87 Z343 87)⟩,⟨(R u26 Z1327 26),Z5031,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),Z5789,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z6944,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4596,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1746,Z5287,Z1746,Z1746⟩,⟨(R Z2482 u110 110),(R Z6108 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7336 u16 16),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),Z4844,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1990 u110 110),(R Z5476 u86 86),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2679,(R Z6530 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z194,Z4036,(R Z7485 u64 64),Z194⟩,⟨(R u87 Z1184 87),Z4951,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,(R Z5718 u93 93),Z2092,Z2092⟩,⟨Z2871,Z6878,Z2871,Z2871⟩⟩,⟨⟨(R Z377 u16 16),(R Z4350 u86 86),(R Z7816 u64 64),(R Z377 u16 16)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5051,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2271 107),Z5823,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3103 u92 92),Z6968,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z602,Z4662,Z602,Z602⟩,⟨Z1781,(R Z5319 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6234 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R Z7183 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R Z7377 u16 16),(R u65 Z69 65)⟩,⟨(R u28 Z997 28),(R Z4865 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2032,(R Z5500 u86 86),Z2032,Z2032⟩,⟨Z2750,(R Z6712 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z263,Z4094,Z7575,Z263⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨Z2175,(R Z5744 u93 93),Z2175,Z2175⟩,⟨Z2891,Z6904,Z2891,Z2891⟩⟩,⟨⟨Z397,Z4512,Z7844,Z397⟩,⟨(R u28 Z1431 28),(R (R Z5212 u86 86) u96 96),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2312 45),Z5861,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7012,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4736 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,(R Z5370 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,Z7223,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z150,Z3830,(R (R Z7397 u16 16) u64 64),Z150⟩,⟨Z1031,Z4885,Z1031,Z1031⟩,⟨Z2056,(R Z5667 u96 96),Z2056,Z2056⟩,⟨(R Z2811 u23 23),Z6758,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z315,(R Z4214 u96 96),Z7637,Z315⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5013 u96 96),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2222 43),(R Z5767 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2983 126),(R Z6925 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4560 u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1588,(R Z5265 u93 93),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6044,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3291 126),Z7047,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4774 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,Z5405,Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6342,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3618,Z7281,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R Z7309 u16 16),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4806 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1959,(R (R Z5463 u86 86) u93 93),Z1959,Z1959⟩,⟨Z2665,Z6472,Z2665,Z2665⟩⟩,⟨⟨Z182,Z3976,Z7438,Z182⟩,⟨Z1111,Z4933,Z1111,Z1111⟩,⟨Z2080,Z5701,Z2080,Z2080⟩,⟨Z2843,Z6826,Z2843,Z2843⟩⟩,⟨⟨Z353,(R Z4322 u86 86),(R Z7684 u64 64),Z353⟩,⟨(R u28 Z1367 28),Z5036,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R u43 Z2243 43),Z5793,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),Z6952,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4620,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1755,Z5294,Z1755,Z1755⟩,⟨Z2486,Z6178,Z2486,Z2486⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7340 u16 16),(R u1 Z39 1)⟩,⟨(R u87 Z969 87),(R Z4850 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1995 u110 110),(R Z5483 u86 86),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u49 Z2688 49),(R Z6628 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4056,Z7501,(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),(R Z4957 u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2096,(R Z5727 u93 93),Z2096,Z2096⟩,⟨Z2879,Z6884,Z2879,Z2879⟩⟩,⟨⟨Z382,(R Z4360 u86 86),(R Z7822 u64 64),Z382⟩,⟨(R u28 Z1418 28),Z5196,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2275 107),Z5828,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3124 45),Z6974,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z612 u92 92),Z4680,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u43 Z1801 43),(R Z5323 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R Z6244 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3397,Z7189,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R (R Z7382 u16 16) u64 64),(R u1 Z89 1)⟩,⟨(R u28 Z1003 28),Z4871,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2043,(R Z5507 u86 86),Z2043,Z2043⟩,⟨(R u126 Z2771 126),Z6718,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z277,Z4105,Z7586,Z277⟩,⟨Z1215,Z4999,Z1215,Z1215⟩,⟨Z2196,(R Z5753 u96 96),Z2196,Z2196⟩,⟨(R u113 Z2928 113),Z6910,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z401,(R Z4524 u93 93),(R Z7851 u64 64),Z401⟩,⟨(R Z1488 u30 30),(R Z5217 u86 86),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2322 109),Z5870,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7019,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4742,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1859,(R Z5375 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6300,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7412,Z160⟩,⟨Z1038,Z4891,Z1038,Z1038⟩,⟨Z2060,Z5672,Z2060,Z2060⟩,⟨Z2818,(R Z6765 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z328,Z4228,(R Z7642 u64 64),Z328⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5017 u96 96),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),(R Z5771 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u90 90),(R Z6929 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4568 u96 96),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1617,(R Z5270 u96 96),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6058,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3296,(R Z7055 u16 16),Z3296,Z3296⟩⟩,⟨⟨Z773,Z4781,Z773,Z773⟩,⟨Z1887,Z5414,Z1887,Z1887⟩,⟨Z2628,Z6350,Z2628,Z2628⟩,⟨Z3633,(R Z7291 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7320 u16 16),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4810 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,(R (R Z5467 u86 86) u96 96),Z1967,Z1967⟩,⟨Z2671,(R Z6490 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z186,(R Z4010 u96 96),Z7464,Z186⟩,⟨(R u87 Z1176 87),Z4940,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2084,(R (R Z5708 u93 93) u96 96),Z2084,Z2084⟩,⟨(R Z2861 u64 64),Z6865,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z359,(R (R Z4329 u86 86) u96 96),Z7721,Z359⟩,⟨Z1399,Z5041,Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z5799,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),Z6957,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4636,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R Z7166 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7347 u16 16),(R u1 Z44 1)⟩,⟨(R u87 Z980 87),(R Z4856 u93 93),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2018,(R Z5488 u86 86),Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z6658,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4080 u93 93),Z7548,(R u65 Z231 65)⟩,⟨(R u87 Z1193 87),(R Z4961 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2100,(R Z5733 u93 93),Z2100,Z2100⟩,⟨Z2883,Z6889,Z2883,Z2883⟩⟩,⟨⟨Z387,(R Z4476 u96 96),(R Z7832 u64 64),Z387⟩,⟨(R u28 Z1423 28),Z5200,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 Z2299 45),Z5839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6979,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4700,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1819 107),Z5357,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z6262 u16 16),Z2522,Z2522⟩,⟨Z3439,Z7198,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R (R Z7387 u16 16) u64 64),(R u1 Z101 1)⟩,⟨Z1016,Z4876,Z1016,Z1016⟩,⟨Z2048,(R Z5658 u93 93),Z2048,Z2048⟩,⟨(R Z2783 u86 86),Z6728,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z291 78),Z4112,Z7619,(R u78 Z291 78)⟩,⟨Z1219,(R Z5004 u93 93),Z1219,Z1219⟩,⟨(R Z2204 u110 110),(R Z5757 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2946,Z6914,Z2946,Z2946⟩⟩,⟨⟨Z405,(R Z4540 u93 93),Z405,Z405⟩,⟨Z1573,(R Z5247 u93 93),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z5981,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3236 u64 64),Z7025,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4746,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1866,(R Z5379 u96 96),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z6306,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,Z7242,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z7420,Z164⟩,⟨Z1042,Z4898,Z1042,Z1042⟩,⟨Z2064,Z5682,Z2064,Z2064⟩,⟨(R u87 Z2822 87),(R Z6774 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z332 87),Z4240,Z7668,(R u87 Z332 87)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5022,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2230 107),(R Z5776 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),Z6933,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4576 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1678,(R Z5276 u96 96),Z1678,Z1678⟩,⟨(R Z2457 u16 16),Z6074,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3304 126),(R Z7064 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4789 u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u45 Z1892 45),(R Z5446 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩,⟨Z3652,(R Z7295 u16 16),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7328 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4840,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1973,(R (R Z5472 u86 86) u96 96),Z1973,Z1973⟩,⟨Z2675,Z6514,Z2675,Z2675⟩⟩,⟨⟨Z190,Z4024,Z7481,Z190⟩,⟨(R u87 Z1180 87),Z4946,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2088,(R (R Z5712 u93 93) u96 96),Z2088,Z2088⟩,⟨(R Z2866 u64 64),Z6872,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z366,(R Z4338 u86 86),(R Z7732 u64 64),Z366⟩,⟨(R Z1409 u92 92),Z5046,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2251 43),Z5815,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3099,Z6964,Z3099,Z3099⟩⟩,⟨⟨(R u28 Z573 28),Z4650,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1775,(R Z5315 u86 86),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,(R Z7176 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7373 u16 16),(R u65 Z65 65)⟩,⟨(R u28 Z991 28),(R Z4861 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2023,(R Z5494 u86 86),Z2023,Z2023⟩,⟨(R u113 Z2720 113),Z6694,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4084 u96 96),Z7570,(R u65 Z239 65)⟩,⟨(R u87 Z1197 87),(R Z4991 u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5739 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,Z6898,Z2887,Z2887⟩⟩,⟨⟨Z392,Z4496,Z7838,Z392⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5205,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 Z2307 45),Z5847,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z6988,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4720,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,(R (R Z5363 u93 93) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6274 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7215,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R (R Z7391 u16 16) u64 64),(R u65 Z127 65)⟩,⟨Z1022,Z4880,Z1022,Z1022⟩,⟨Z2052,(R Z5663 u96 96),Z2052,Z2052⟩,⟨Z2795,Z6744,Z2795,Z2795⟩⟩,⟨⟨Z304,(R Z4196 u86 86),Z7628,Z304⟩,⟨(R u87 Z1233 87),(R Z5008 u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2213 43),(R Z5762 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2966 26),(R Z6918 u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4552 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1579,Z5257,Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6036,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,Z7032,Z3260,Z3260⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨Z1875,Z5391,Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6326,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,(R Z7271 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z174,Z3882,Z7426,Z174⟩,⟨Z1096,(R Z4922 u86 86),Z1096,Z1096⟩,⟨Z2068,Z5687,Z2068,Z2068⟩,⟨(R u87 Z2829 87),Z6787,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4256 u86 86),Z7673,(R u87 Z336 87)⟩,⟨(R u26 Z1317 26),Z5026,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2235 107),(R Z5782 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3028 107),Z6940,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4586 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2478,Z6094,Z2478,Z2478⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩,⟨⟨Z810,Z4794,Z810,Z810⟩,⟨(R u109 Z1925 109),(R Z5451 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z6442,Z2651,Z2651⟩,⟨Z3660,(R Z7301 u16 16),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R (R Z7306 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z821,(R (R Z4802 u86 86) u93 93),Z821,Z821⟩,⟨Z1943,(R (R Z5459 u86 86) u93 93),Z1943,Z1943⟩,⟨Z2661,Z6466,Z2661,Z2661⟩⟩,⟨⟨Z179,Z3898,Z7432,Z179⟩,⟨Z1105,Z4930,Z1105,Z1105⟩,⟨Z2077,Z5697,Z2077,Z2077⟩,⟨Z2834,Z6816,Z2834,Z2834⟩⟩,⟨⟨Z344,Z4296,Z7680,Z344⟩,⟨Z1360,Z5032,Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z5790,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),(R Z6945 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4600,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1748,Z5289,Z1748,Z1748⟩,⟨(R Z2483 u110 110),(R Z6170 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3337,Z7114,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7337 u16 16),Z35⟩,⟨(R Z959 u23 23),Z4845,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1991 u110 110),(R Z5477 u86 86),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2680,(R Z6532 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z4040,(R Z7488 u64 64),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),(R Z4954 u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2093,(R Z5722 u93 93),Z2093,Z2093⟩,⟨Z2873,Z6879,Z2873,Z2873⟩⟩,⟨⟨(R Z378 u16 16),(R Z4352 u86 86),(R Z7817 u64 64),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5053,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2272 107),Z5824,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3104 u92 92),Z6969,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z604,Z4664,Z604,Z604⟩,⟨Z1782,(R Z5320 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6236 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R Z7184 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7378 u16 16),(R u65 Z70 65)⟩,⟨(R u28 Z998 28),(R Z4867 u96 96),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2034,(R Z5502 u86 86),Z2034,Z2034⟩,⟨(R Z2755 u62 62),Z6713,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4096,Z7576,(R Z269 u14 14)⟩,⟨Z1212,Z4996,Z1212,Z1212⟩,⟨Z2176,(R Z5746 u93 93),Z2176,Z2176⟩,⟨Z2892,Z6905,Z2892,Z2892⟩⟩,⟨⟨Z398,(R (R Z4514 u93 93) u96 96),(R Z7845 u64 64),Z398⟩,⟨(R u28 Z1432 28),(R Z5213 u86 86),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2318 109),Z5863,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7014,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4739,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R Z5372 u93 93),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7225,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z156,Z3831,Z7407,Z156⟩,⟨Z1034,Z4886,Z1034,Z1034⟩,⟨Z2057,(R Z5668 u96 96),Z2057,Z2057⟩,⟨(R Z2812 u23 23),Z6760,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z318,(R Z4216 u96 96),Z7638,Z318⟩,⟨Z1254,(R Z5014 u96 96),Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R Z5768 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2984 126),(R Z6926 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z463,(R Z4562 u96 96),Z463,Z463⟩,⟨Z1591,(R Z5267 u93 93),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6052,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3292 126),(R Z7052 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z750,Z4778,Z750,Z750⟩,⟨Z1884,Z5408,Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z6344,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,(R Z7286 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7315 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4807 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,(R (R Z5464 u86 86) u96 96),Z1962,Z1962⟩,⟨Z2668,Z6478,Z2668,Z2668⟩⟩,⟨⟨Z183,Z3984,Z7440,Z183⟩,⟨Z1114,Z4934,Z1114,Z1114⟩,⟨Z2081,Z5702,Z2081,Z2081⟩,⟨Z2846,(R Z6828 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z354,(R Z4324 u86 86),(R Z7687 u64 64),Z354⟩,⟨Z1371,Z5037,Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z5796,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3047,Z6953,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z551 107),Z4624,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1756,Z5295,Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6182,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z7160,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7341 u16 16),(R u1 Z40 1)⟩,⟨Z970,(R Z4852 u93 93),Z970,Z970⟩,⟨Z1996,(R Z5484 u86 86),Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z6630,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4062 u86 86),Z7506,(R u65 Z225 65)⟩,⟨(R u87 Z1189 87),(R Z4958 u86 86),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2097,(R Z5729 u93 93),Z2097,Z2097⟩,⟨Z2880,Z6886,Z2880,Z2880⟩⟩,⟨⟨Z384,(R Z4368 u86 86),(R Z7826 u64 64),Z384⟩,⟨(R u28 Z1419 28),(R Z5197 u93 93),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2276 107),Z5829,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3125 45),Z6975,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z613,Z4684,Z613,Z613⟩,⟨(R u43 Z1802 43),(R Z5324 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),(R Z6246 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3399,Z7190,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R Z7383 u16 16),(R u1 Z91 1)⟩,⟨(R u28 Z1004 28),Z4872,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2044,(R (R Z5653 u93 93) u96 96),Z2044,Z2044⟩,⟨Z2772,Z6719,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z282 78),Z4106,(R Z7587 u64 64),(R u78 Z282 78)⟩,⟨Z1216,Z5001,Z1216,Z1216⟩,⟨Z2201,(R Z5754 u96 96),Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z6911,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z402,(R Z4528 u93 93),Z402,Z402⟩,⟨(R Z1489 u30 30),(R Z5218 u86 86),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z5962,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),Z7020,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4743,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1862,(R Z5376 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6301,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3525,Z7234,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z7415,Z161⟩,⟨(R Z1039 u92 92),Z4893,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2061,Z5676,Z2061,Z2061⟩,⟨Z2819,(R Z6766 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z329 87),Z4232,Z7663,(R u87 Z329 87)⟩,⟨(R Z1304 u90 90),(R Z5018 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),(R Z5773 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z6930 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z486 78),(R Z4570 u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u87 Z1618 87),(R Z5271 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6060,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3298,(R Z7056 u16 16),Z3298,Z3298⟩⟩,⟨⟨Z774,Z4783,Z774,Z774⟩,⟨Z1888,Z5416,Z1888,Z1888⟩,⟨Z2633,Z6356,Z2633,Z2633⟩,⟨Z3635,(R Z7292 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7321 u16 16),(R u65 Z26 65)⟩,⟨Z883,(R Z4812 u86 86),Z883,Z883⟩,⟨Z1969,(R (R Z5468 u86 86) u96 96),Z1969,Z1969⟩,⟨Z2672,(R Z6492 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z187,(R Z4012 u96 96),Z7475,Z187⟩,⟨(R u87 Z1177 87),(R Z4941 u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2085,(R (R Z5709 u93 93) u96 96),Z2085,Z2085⟩,⟨Z2863,(R Z6868 u64 64),Z2863,Z2863⟩⟩,⟨⟨Z360,(R (R Z4330 u86 86) u96 96),(R Z7722 u64 64),Z360⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨(R u43 Z2248 43),Z5801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3083,Z6959,Z3083,Z3083⟩⟩,⟨⟨(R u107 Z558 107),Z4640,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1771,Z5307,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6206,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7173 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7349 u16 16),(R u65 Z62 65)⟩,⟨Z986,(R Z4858 u93 93),Z986,Z986⟩,⟨Z2020,(R Z5489 u86 86),Z2020,Z2020⟩,⟨(R u113 Z2714 113),Z6660,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4081 u96 96),Z7553,(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),(R Z4962 u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2101,(R Z5734 u93 93),Z2101,Z2101⟩,⟨Z2884,Z6894,Z2884,Z2884⟩⟩,⟨⟨Z388,Z4486,Z7833,Z388⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5202,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 Z2300 45),Z5840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z6980,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z617 u92 92),Z4708,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1827 107),Z5358,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z6264 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7200,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R Z7388 u16 16),(R u65 Z115 65)⟩,⟨Z1018,Z4877,Z1018,Z1018⟩,⟨Z2049,(R Z5659 u93 93),Z2049,Z2049⟩,⟨Z2787,Z6729,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u86 86),Z4120,Z7621,(R Z296 u86 86)⟩,⟨Z1220,(R Z5005 u93 93),Z1220,Z1220⟩,⟨(R Z2206 u110 110),(R Z5758 u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u26 Z2950 26),Z6915,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4544 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1575,(R Z5248 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z5986,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3237,(R Z7026 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4747,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1867,(R Z5381 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6308,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3875,Z7421,Z165⟩,⟨(R Z1065 u23 23),Z4900,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2065,Z5683,Z2065,Z2065⟩,⟨(R u87 Z2823 87),(R Z6775 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z333,Z4244,Z7669,Z333⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5023,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u107 Z2232 107),(R Z5778 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),Z6934,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4578 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5277,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3307,Z7069,Z3307,Z3307⟩⟩,⟨⟨(R u78 Z805 78),Z4791,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u45 Z1904 45),(R Z5447 u86 86),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2648,Z6430,Z2648,Z2648⟩,⟨Z3653,(R Z7296 u16 16),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7330 u16 16),(R u65 Z30 65)⟩,⟨(R Z932 u86 86),Z4841,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1975,(R Z5473 u86 86),Z1975,Z1975⟩,⟨Z2676,Z6518,Z2676,Z2676⟩⟩,⟨⟨Z191,Z4026,(R Z7482 u64 64),Z191⟩,⟨(R u87 Z1181 87),Z4947,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2089,(R (R Z5713 u93 93) u96 96),Z2089,Z2089⟩,⟨Z2867,(R Z6873 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z369,(R Z4342 u86 86),(R Z7802 u64 64),Z369⟩,⟨(R Z1410 u92 92),Z5047,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2252 43),Z5817,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3100 u92 92),Z6965,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u28 Z579 28),Z4652,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1778,(R (R Z5316 u86 86) u93 93),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6228,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R Z7177 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7374 u16 16),(R u65 Z66 65)⟩,⟨Z992,(R Z4862 u96 96),Z992,Z992⟩,⟨Z2025,(R Z5496 u86 86),Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R Z6698 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4088,Z7571,Z244⟩,⟨(R u87 Z1198 87),(R Z4992 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5740 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,(R Z6901 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z394,Z4498,(R Z7839 u64 64),Z394⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5207,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u45 Z2309 45),Z5851,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z6990,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4728,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1840,(R Z5365 u93 93),Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z6278 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7216,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7392 u16 16),Z139⟩,⟨Z1025,Z4882,Z1025,Z1025⟩,⟨Z2053,(R Z5664 u96 96),Z2053,Z2053⟩,⟨Z2801,(R Z6747 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z305,Z4206,(R Z7629 u64 64),Z305⟩,⟨(R u87 Z1234 87),(R Z5009 u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2214 43),(R Z5763 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2973 126),(R Z6919 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4554 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1582,(R (R Z5258 u93 93) u96 96),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6038 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7033 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R Z4769 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,Z5393,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6328,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3614,(R Z7277 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3883,Z7428,Z175⟩,⟨Z1098,(R Z4926 u93 93),Z1098,Z1098⟩,⟨Z2069,Z5689,Z2069,Z2069⟩,⟨Z2830,(R Z6792 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z340 87),(R Z4272 u93 93),Z7674,(R u87 Z340 87)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5028,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2236 107),(R Z5783 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3031 107),Z6941,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z512,(R Z4587 u96 96),Z512,Z512⟩,⟨Z1731,Z5282,Z1731,Z1731⟩,⟨Z2479,Z6096,Z2479,Z2479⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩,⟨⟨Z812,Z4795,Z812,Z812⟩,⟨(R u109 Z1930 109),(R Z5453 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,(R Z6446 u64 64),Z2652,Z2652⟩,⟨Z3671,(R Z7302 u16 16),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7307 u16 16),(R u65 Z19 65)⟩,⟨(R Z828 u96 96),(R (R Z4803 u86 86) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1955,(R (R Z5460 u86 86) u93 93),Z1955,Z1955⟩,⟨Z2663,Z6468,Z2663,Z2663⟩⟩,⟨⟨Z180,(R Z3930 u93 93),(R Z7433 u64 64),Z180⟩,⟨Z1107,Z4931,Z1107,Z1107⟩,⟨Z2078,Z5698,Z2078,Z2078⟩,⟨Z2840,Z6818,Z2840,Z2840⟩⟩,⟨⟨(R u87 Z346 87),Z4304,Z7682,(R u87 Z346 87)⟩,⟨(R u28 Z1362 28),Z5033,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z6946,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4608,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1749,Z5291,Z1749,Z1749⟩,⟨(R Z2484 u110 110),Z6174,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3339,Z7152,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7338 u16 16),(R u1 Z36 1)⟩,⟨Z960,Z4846,Z960,Z960⟩,⟨(R Z1993 u110 110),(R Z5478 u86 86),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2681,Z6616,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z4048,Z7489,(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),(R (R Z4955 u86 86) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2094,(R Z5724 u93 93),Z2094,Z2094⟩,⟨Z2875,(R Z6882 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z379 u16 16),(R Z4354 u86 86),Z7818,(R Z379 u16 16)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5055,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2273 107),Z5825,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,(R Z6970 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z606,Z4672,Z606,Z606⟩,⟨Z1784,(R Z5321 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6238 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3394,(R Z7186 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7379 u16 16),(R u65 Z71 65)⟩,⟨Z999,Z4868,Z999,Z999⟩,⟨Z2038,(R Z5503 u86 86),Z2038,Z2038⟩,⟨(R u126 Z2762 126),Z6714,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z270,Z4100,(R Z7577 u64 64),Z270⟩,⟨Z1213,Z4997,Z1213,Z1213⟩,⟨Z2177,(R Z5749 u93 93),Z2177,Z2177⟩,⟨Z2893,Z6906,Z2893,Z2893⟩⟩,⟨⟨Z399,(R (R Z4516 u93 93) u96 96),(R Z7847 u64 64),Z399⟩,⟨(R u28 Z1433 28),(R Z5214 u86 86),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 Z2320 109),Z5865,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7015 u64 64),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4740 u93 93),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1856,(R Z5373 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6296,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z7226 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7410 u64 64),Z158⟩,⟨(R Z1036 u92 92),Z4889,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2058,(R Z5669 u96 96),Z2058,Z2058⟩,⟨Z2815,(R Z6763 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z323 u23 23),Z4220,Z7639,(R Z323 u23 23)⟩,⟨(R u26 Z1255 26),(R Z5015 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2224 43),(R Z5769 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R Z6927 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z469 26),(R Z4564 u96 96),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1615 87),(R Z5268 u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6053,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3293 126),(R Z7053 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z758,Z4779,Z758,Z758⟩,⟨Z1885,Z5409,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R Z6346 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,Z7288,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7316 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4808 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1964,(R (R Z5465 u86 86) u96 96),Z1964,Z1964⟩,⟨Z2669,Z6486,Z2669,Z2669⟩⟩,⟨⟨Z184,Z4004,Z7442,Z184⟩,⟨(R Z1117 u30 30),Z4936,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2082,Z5704,Z2082,Z2082⟩,⟨Z2852,Z6833,Z2852,Z2852⟩⟩,⟨⟨Z356,(R (R Z4326 u86 86) u93 93),Z7706,Z356⟩,⟨Z1397,Z5038,Z1397,Z1397⟩,⟨(R u43 Z2245 43),Z5797,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z6955,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z554 107),Z4628,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1768,Z5299,Z1768,Z1768⟩,⟨(R u49 Z2495 49),Z6186,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,(R Z7162 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z7342 u16 16) u64 64),(R u1 Z41 1)⟩,⟨Z972,(R Z4853 u93 93),Z972,Z972⟩,⟨Z2006,(R Z5485 u86 86),Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u86 86),Z7507,(R u65 Z226 65)⟩,⟨(R u87 Z1190 87),(R Z4959 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2098,(R Z5731 u93 93),Z2098,Z2098⟩,⟨Z2881,Z6887,Z2881,Z2881⟩⟩,⟨⟨Z385,(R Z4472 u93 93),Z7827,Z385⟩,⟨(R u28 Z1420 28),(R Z5198 u96 96),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2277 107),Z5831,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6976,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z614 u92 92),Z4692,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1815 107),(R Z5326 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z6248 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3432,Z7191,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R Z7384 u16 16),(R u1 Z99 1)⟩,⟨(R u28 Z1006 28),Z4873,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2046,(R Z5656 u93 93),Z2046,Z2046⟩,⟨(R u126 Z2774 126),Z6724,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u78 Z284 78),Z4107,Z7608,(R u78 Z284 78)⟩,⟨Z1217,(R (R Z5002 u93 93) u96 96),Z1217,Z1217⟩,⟨(R Z2202 u110 110),(R Z5755 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2937 113),Z6912,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z403,(R Z4532 u93 93),Z403,Z403⟩,⟨(R Z1490 u30 30),(R Z5219 u86 86),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),(R Z5966 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z7023,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4744,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1863,(R Z5377 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6302,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z7236,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7417,Z162⟩,⟨(R Z1040 u92 92),Z4894,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2062,Z5677,Z2062,Z2062⟩,⟨(R u87 Z2820 87),(R Z6767 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z330,Z4236,(R Z7666 u64 64),Z330⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5020 u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),(R Z5774 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3005 43),(R (R Z6931 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z489,(R Z4572 u96 96),Z489,Z489⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5273 u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2435,Z6070,Z2435,Z2435⟩,⟨(R u126 Z3301 126),(R Z7057 u16 16),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z775,(R Z4784 u86 86),Z775,Z775⟩,⟨Z1889,(R (R Z5443 u86 86) u93 93),Z1889,Z1889⟩,⟨Z2645,Z6406,Z2645,Z2645⟩,⟨Z3639,(R Z7293 u16 16),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7325 u16 16),(R u65 Z27 65)⟩,⟨(R u26 Z894 26),(R Z4838 u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1970,(R (R Z5469 u86 86) u96 96),Z1970,Z1970⟩,⟨Z2673,Z6502,Z2673,Z2673⟩⟩,⟨⟨Z188,Z4016,Z7477,Z188⟩,⟨(R u87 Z1178 87),(R Z4942 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2086,(R (R Z5710 u93 93) u96 96),Z2086,Z2086⟩,⟨(R Z2864 u64 64),Z6869,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z363,(R (R Z4331 u86 86) u96 96),Z7728,Z363⟩,⟨(R Z1407 u92 92),Z5043,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),Z5804,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3089,Z6960,Z3089,Z3089⟩⟩,⟨⟨Z559,Z4646,Z559,Z559⟩,⟨Z1772,Z5309,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7174 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7351 u16 16),(R u65 Z63 65)⟩,⟨Z989,(R Z4859 u96 96),Z989,Z989⟩,⟨Z2021,(R Z5491 u86 86),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z6668,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4082 u96 96),(R Z7566 u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1195 87),(R Z4963 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5735 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,Z6895,Z2885,Z2885⟩⟩,⟨⟨Z389,Z4488,Z7834,Z389⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5203,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u45 Z2301 45),Z5842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R Z6981 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨(R u107 Z1828 107),Z5360,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z6266 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7201 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R Z7389 u16 16),(R u65 Z117 65)⟩,⟨Z1019,Z4878,Z1019,Z1019⟩,⟨Z2050,(R Z5660 u93 93),Z2050,Z2050⟩,⟨Z2790,(R Z6730 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z300,Z4192,Z7625,Z300⟩,⟨Z1221,(R Z5006 u93 93),Z1221,Z1221⟩,⟨(R u43 Z2210 43),(R Z5760 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2956 26),(R Z6916 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4549 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1576,Z5250,Z1576,Z1576⟩,⟨(R (R u109 Z2328 109) u110 110),Z6014,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3238,Z7029,Z3238,Z3238⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4748,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1870,Z5382,Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z6318,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3594,Z7246,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z172,Z3880,(R Z7422 u64 64),Z172⟩,⟨(R u87 Z1084 87),Z4902,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2066,Z5684,Z2066,Z2066⟩,⟨Z2827,(R Z6777 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z334 87),Z4252,Z7670,(R u87 Z334 87)⟩,⟨(R u26 Z1315 26),Z5024,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2233 107),(R Z5779 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z6935,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z500,(R Z4580 u96 96),Z500,Z500⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5278,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6086,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3315 u96 96),Z7070,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R u78 Z807 78),Z4792,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u109 Z1918 109),(R Z5448 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2649,Z6436,Z2649,Z2649⟩,⟨Z3654,(R Z7299 u16 16),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R (R Z7331 u16 16) u64 64),(R u65 Z31 65)⟩,⟨(R Z933 u90 90),Z4842,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1976,(R Z5474 u86 86),Z1976,Z1976⟩,⟨Z2677,Z6526,Z2677,Z2677⟩⟩,⟨⟨Z192,Z4028,Z7483,Z192⟩,⟨(R u87 Z1182 87),Z4948,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2090,(R (R Z5714 u93 93) u96 96),Z2090,Z2090⟩,⟨Z2869,Z6875,Z2869,Z2869⟩⟩,⟨⟨Z372,(R Z4346 u86 86),Z7805,Z372⟩,⟨(R Z1411 u92 92),Z5048,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2269 107),Z5818,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3101 u92 92),Z6966,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z587 u16 16),Z4656,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1779,(R (R Z5317 u86 86) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6230 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R Z7181 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R Z7375 u16 16),(R u65 Z67 65)⟩,⟨(R u28 Z994 28),(R Z4863 u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2026,(R Z5498 u86 86),Z2026,Z2026⟩,⟨Z2731,(R Z6700 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4090,Z7572,Z247⟩,⟨(R u87 Z1199 87),Z4993,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5742 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z6902,Z2889,Z2889⟩⟩,⟨⟨Z395,Z4500,(R Z7841 u64 64),Z395⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5210 u86 86),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u45 Z2310 45),Z5854,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z6991 u64 64),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4734,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1841,(R Z5366 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z6280 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z7220,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R Z7393 u16 16),Z141⟩,⟨Z1027,Z4883,Z1027,Z1027⟩,⟨Z2054,(R Z5665 u96 96),Z2054,Z2054⟩,⟨Z2804,(R Z6748 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z307,Z4208,(R Z7632 u64 64),Z307⟩,⟨(R u87 Z1237 87),(R Z5011 u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2216 43),(R Z5764 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2975,(R Z6920 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z455,(R Z4556 u96 96),Z455,Z455⟩,⟨Z1584,(R Z5260 u93 93),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,Z7034,Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),Z4772,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1877,Z5394,Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z6334,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3615,Z7279,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,Z3884,Z7429,Z176⟩,⟨Z1099,(R Z4927 u96 96),Z1099,Z1099⟩,⟨Z2072,Z5690,Z2072,Z2072⟩,⟨(R u87 Z2831 87),(R Z6805 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z341,(R Z4274 u96 96),Z7675,Z341⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5029,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2237 107),(R Z5785 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3033 107),Z6942,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4588 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1742,Z5284,Z1742,Z1742⟩,⟨Z2480,(R Z6098 u64 64),Z2480,Z2480⟩,⟨Z3325,Z7103,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z814 78),Z4796,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u109 Z1931 109),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,(R Z6448 u64 64),Z2653,Z2653⟩,⟨Z3672,(R Z7303 u16 16),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35847 ok35847)
