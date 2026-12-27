import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s28224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499585720364) (lf 6493884492663606050824) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 14497218720) (lf 93469226270762) (lf 14497218720) (lf 14497218720))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 864785694777147436) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111478853765) (lf 9002839845076273135624) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004680) (lf 7674647265562168016932) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10035389090457605750796) (lf 3506557) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 1116994970491748410) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114947084) (lf 792710504258076684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 663601) (lf 936842186350624810) (lf 663601) (lf 663601))) (node (node (lf 10330573028832560988168) (lf 107215269625920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091735) (lf 116012436684880) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 765699907515662356) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523833403) (lf 1098979471933276216) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 9372062965723380514840) (lf 15503515783) (lf 15503515783)) (node (lf 11732696719620923932726) (lf 8707502788712033533960) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1925351) (lf 1062947379332612146) (lf 1925351) (lf 1925351))) (node (node (lf 10403029131) (lf 3391821) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 102262903357492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 9002947931467330224136) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 7674728330355460833316) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674566190327676371080) (lf 1116976278524944408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 92487031319406406334308386) (lf 954868682440998976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1062963875027648652) (lf 1071933684510588940) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 112434676557187077582389300) (lf 828759092486406192) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269899) (lf 136352529088632) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 950357389318963242) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 6567806583544469602324) (lf 1777863) (lf 1777863)) (node (lf 140204578889967) (lf 1044942872669356092) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 15637880997) (lf 7084387480700872769566) (lf 15637880997) (lf 15637880997)) (node (lf 35738356260921) (lf 6789140484234552836104) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 1044949473497514064) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988683) (lf 3473751) (lf 11610988683) (lf 11610988683)) (node (lf 1062944631225090188) (lf 136347764326452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 747685508469276684) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233612) (lf 801731997163995174) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46730922074117) (lf 918828892922937388) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661834773) (lf 9372062998708729348180) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 936836692953399310) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986798647) (lf 8560172052492199690288) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399830) (lf 837748699420852240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711688377) (lf 1062965522348212272) (lf 16711688377) (lf 16711688377)) (node (lf 8120901657) (lf 828743699323617300) (lf 8120901657) (lf 8120901657)) (node (lf 8389599297) (lf 8707746012778725933118) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 819749693805723692) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 106115624206496) (lf 6789194527430081380360) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 3285391) (lf 10671480967) (lf 10671480967)) (node (lf 16040583339) (lf 9372062982216054931510) (lf 16040583339) (lf 16040583339)) (node (lf 5302231115) (lf 7674584201973245181964) (lf 5302231115) (lf 5302231115)) (node (lf 7449976881) (lf 6789194546121779052586) (lf 7449976881) (lf 7449976881))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 3691241495) (lf 3691241495)) (node (lf 93091568025198314593337364) (lf 950360685840629772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 882783596854083598) (lf 14027432137) (lf 14027432137)) (node (lf 8121032761) (lf 882803388063383602) (lf 8121032761) (lf 8121032761))) (node (node (lf 1319057) (lf 7600977371862391160848) (lf 1319057) (lf 1319057)) (node (lf 138001260109995) (lf 1044951124778221630) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 792723705108496420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211529)))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 9150422813661565763608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11658900736126696718380) (lf 7231754255613330292744) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 876645) (lf 1062942981286101034) (lf 876645) (lf 876645))) (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 1116987273910353964) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 1044909887320457224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 8707691955289546227748) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88520417992841) (lf 878304191582781456) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450129) (lf 9150485886046581620800) (lf 1450129) (lf 1450129)) (node (lf 114912724082829) (lf 8560081960708442816524) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846332147) (lf 1098971775351881770) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954912905) (lf 109964250021960) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322675) (lf 950357388916310052) (lf 135802505322675) (lf 135802505322675)) (node (lf 972894631594852500) (lf 1062937482922655764) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816699) (lf 8560226100085774745656) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 774706005648179230) (lf 12416508069) (lf 12416508069)) (node (lf 12953575607) (lf 666607515668217864) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1044936279357980728) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 954868679756480564) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 8781713103371979554824) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8781587017975575740452) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 107212585271320) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 1144019866925105216) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 7674728317161321299980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641205973) (lf 8707691961886615994416) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550660251) (lf 139651063988348) (lf 12550660251) (lf 12550660251)) (node (lf 66524279119897) (lf 950367284923760682) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023635) (lf 9002776801278559600660) (lf 2023635) (lf 2023635)) (node (lf 140204511772910) (lf 1044949469739221052) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 9371783745845017919518) (lf 15637815433) (lf 15637815433)) (node (lf 4362592313) (lf 8707601867903835865096) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 1062977066146562152) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879669903) (lf 9150422830154240180278) (lf 11879669903) (lf 11879669903)) (node (lf 128107668906181) (lf 87970325954572) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 882796790993616934) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 100066497314868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 950356287525617672) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523155985) (lf 8707601871202370748430) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130743) (lf 8707800048277673082928) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014166282395) (lf 7084369458605781860368) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399027) (lf 1062965522482430002) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368537) (lf 855765297222090772) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 8707908142365311565886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 1116987273641361452) (lf 11611234443) (lf 11611234443)) (node (lf 581699) (lf 7674638242969750470664) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8781415881189735350308) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3228021) (lf 1187857) (lf 1187857)) (node (lf 16040386703) (lf 7600923351756606799930) (lf 16040386703) (lf 16040386703)) (node (lf 13758980235) (lf 747674507984289804) (lf 13758980235) (lf 13758980235)) (node (lf 909393) (lf 8560081977201117233194) (lf 909393) (lf 909393))) (node (node (lf 10671546515) (lf 107214866972730) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 1062965519932293132) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 1071934784022216718) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641238745) (lf 1098976173398392882) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 319523) (lf 1143993478646038544) (lf 319523) (lf 319523)) (node (lf 1126004372998013082) (lf 1062965523690389572) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 882795697656070180) (lf 2056395) (lf 2056395)) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 1324114368157466630) (lf 864774699660869656) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 69823350956091) (lf 720654014831771656) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 855780696961564720) (lf 942187) (lf 942187))) (node (node (lf 13490135177) (lf 3260741) (lf 13490135177) (lf 13490135177)) (node (lf 33538393350157) (lf 864791188308672564) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 7231979435594699227144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 936838887815741476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114908697043081) (lf 1116971880478695440) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460881) (lf 9150503900445091135552) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323589) (lf 828739301277106188) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846315699) (lf 8707746001783609655338) (lf 16846315699) (lf 16846315699))) (node (node (lf 6789122479188201341064) (lf 1144026468625399884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 950373881590972452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 6789140490831622602772) (lf 729159) (lf 729159)) (node (lf 8389566525) (lf 9003074058645175894072) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 900806791724957726) (lf 11879637129) (lf 11879637129)) (node (lf 140200551866551) (lf 792721504474628104) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 114359947362364) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 954873077803057204) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 6493893502061884063756) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 9003074047650059616292) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 864780749256523806) (lf 10403094675) (lf 10403094675)) (node (lf 1089971177395601554) (lf 1144024264971616328) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858300559) (lf 9002947933666353479692) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117027414004498644) (lf 936845484885508144) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10805797005) (lf 6715326490739862650896) (lf 10805797005) (lf 10805797005)) (node (lf 11511308765289750364184) (lf 1071972721200316458) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 2023575) (lf 8560081965106489327636) (lf 2023575) (lf 2023575)) (node (lf 1148555360443678910) (lf 1062977062656868412) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881714614408) (lf 9150449838557864919070) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4362575921) (lf 8707610875103090622472) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 6272640672762163413028) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468647) (lf 9150449851752004452406) (lf 16040468647) (lf 16040468647)) (node (lf 128107132035209) (lf 1062937482385784844) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 1071947978161750054) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408787) (lf 136350381572148) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 936823495659749384) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 792711603769704462) (lf 5436448841) (lf 5436448841)) (node (lf 17114783927) (lf 8781695110963702595632) (lf 17114783927) (lf 17114783927))) (node (node (lf 855771900802154638) (lf 7379562399781945344016) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94902964506261946789871642) (lf 950363987328352312) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885001) (lf 1062930883168141332) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 8707908145663846449220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 819749698503360556) (lf 15772115115) (lf 15772115115)) (node (lf 1613893) (lf 801715504489578504) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 7231916400593078714404) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3375481) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 9371810782835944980538) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1679437) (lf 6567806579146423091212) (lf 1679437) (lf 1679437)) (node (lf 7315726417) (lf 801734196187250730) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 950349691261059092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 8781532962685419290638) (lf 1990867) (lf 1990867)) (node (lf 1121531563521933528) (lf 8781713126461723738162) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368227) (lf 7084324427007554584600) (lf 1368227) (lf 1368227)) (node (lf 68723839311931) (lf 1062977069569114216) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 1098968479770247204) (lf 6241820749) (lf 6241820749)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 1368199) (lf 918817895189413912) (lf 1368199) (lf 1368199)) (node (lf 34638576148511) (lf 639585917903945736) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 1062946279820984368) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3408201) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 864793387331960884) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503843527) (lf 8707745983091911983112) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1098968476816998436) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817673) (lf 1144003925214478352) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225878454323) (lf 9150512907644345892928) (lf 63225878454323) (lf 63225878454323)) (node (lf 1062963875027697860) (lf 882782497342455820) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727597867093) (lf 8781713122063677227050) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 1144027565989544014) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 950367284655325222) (lf 35737953558581) (lf 35737953558581)) (node (lf 581655) (lf 9002749779680795328532) (lf 581655) (lf 581655)) (node (lf 114852565098911132447113276) (lf 1062953972912341052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 7084369466302363254814) (lf 12416589989) (lf 12416589989)) (node (lf 17114325175) (lf 1062937482117349384) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 134151156957244) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 113258019799092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455614661) (lf 8707502790911056789516) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 792724797909237798) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 107212987924510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 1144026463994871884) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 9003074034455920082956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523817079) (lf 1098975073886765104) (lf 8523817079) (lf 8523817079))) (node (node (lf 10738679948) (lf 774698304234946576) (lf 10738679948) (lf 10738679948)) (node (lf 12416639129) (lf 950363986791481392) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 7010564470111323176980) (lf 8120901717) (lf 8120901717)) (node (lf 1040505) (lf 1099008059235991612) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9150539910550412492830) (lf 1400875) (lf 1400875)) (node (lf 106115691389089) (lf 7674611221371986198536) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443547845) (lf 6494019616045590200356) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956871) (lf 3309929) (lf 9731956871) (lf 9731956871)) (node (lf 12819194023) (lf 918834387863830582) (lf 12819194023) (lf 12819194023)) (node (lf 8560262138234951729288) (lf 6789140486433576091660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983758) (lf 8707745999584586399782) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524299813) (lf 950350790235832332) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 8560081961807954444302) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147497) (lf 828760191998033970) (lf 8121147497) (lf 8121147497))) (node (node (lf 1319071) (lf 9371810759746200797200) (lf 1319071) (lf 1319071)) (node (lf 138001528610995) (lf 116012436029500) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 8707908119275567382548) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 9003056057440805912656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338245) (lf 3162431) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538393350187) (lf 7527136367765052981292) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115941660810297348) (lf 7674674271766769500168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 9002803831672416895012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 927843786141843514) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 7674611223571009454092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315529777) (lf 8707691958588081111082) (lf 7315529777) (lf 7315529777))) (node (node (lf 10330428896601853558792) (lf 927848738507571264) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 1062965520469164052) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 8707908115977032499214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531562716496056) (lf 936849882932019256) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10773132750418740527108) (lf 954846689523826712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221977645) (lf 1099008065611399276) (lf 35738221977645) (lf 35738221977645)) (node (lf 1040479) (lf 936839992696242214) (lf 1040479) (lf 1040479)) (lf 3457297))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 9150404799263056248856) (lf 11611185285) (lf 11611185285)) (node (lf 95509714830349899919687724) (lf 6789032397843495747592) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1769632) (lf 882798996190953514) (lf 1769632) (lf 1769632))) (node (node (lf 9740205143286557491204) (lf 3408193) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 9371810775139363586092) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 855758700152324104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 9002812838871671652388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1369129474381414416) (lf 9372062984415078187066) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100344827939109294114897932) (lf 7010555458514021908492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 1044928579018129450) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560971784) (lf 1144019869408149568) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 129756533358700) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 828750302298963988) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255266875) (lf 7674701319752812838968) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 1143997876692549656) (lf 12282290311) (lf 12282290311)) (node (lf 106115691405495) (lf 8781289765007005958152) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 1098976176351641650) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 900825483422728244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 8707908112678497615880) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 8707745998485074772004) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638247921714299016) (lf 1116976278525206552) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031301390908245950482) (lf 9371900858127027437632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1098955282677465100) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 7010591507102250238000) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1532059) (lf 1144050655733727352) (lf 1532059) (lf 1532059)) (node (lf 66524279136281) (lf 950360687853895722) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 6789167512429386874900) (lf 2023641) (lf 2023641)) (node (lf 140204578889919) (lf 1062957271447273532) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (node (lf 15637717129) (lf 7822257243650597011486) (lf 15637717129) (lf 15637717129)) (node (lf 35738356260913) (lf 738665109706276872) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 1062963872007028816) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472331) (lf 3490135) (lf 13758472331) (lf 13758472331)) (node (lf 1062946280693858444) (lf 1144050653250650164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311039013061) (lf 765699906978791436) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 828753594928267302) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 918841537910636588) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299827) (lf 1144030862041382996) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 6272631653468280750094) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 8707746005082144538672) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777399822) (lf 864770297587728400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711622809) (lf 1071972721602969648) (lf 16711622809) (lf 16711622809)) (node (lf 1777877) (lf 7674674278363839266836) (lf 1777877) (lf 1777877)) (node (lf 1024065) (lf 8560226103384309628990) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 864785690750517292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 869299194036617376) (lf 792708305234821128) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449944167) (lf 7674611236765148987428) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 16040419471) (lf 1144014369366966326) (lf 16040419471) (lf 16040419471)) (node (lf 7181279307) (lf 8560027917512914272268) (lf 7181279307) (lf 7181279307)) (node (lf 909417) (lf 792726996932493354) (lf 909417) (lf 909417))) (node (node (lf 10268893331) (lf 927848738104918074) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593222676) (lf 116007872462860) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 936826793187835918) (lf 114912724066449) (lf 114912724066449)) (node (lf 113643491687329514818043960) (lf 936846584397135922) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1581217) (lf 9150539902853831098384) (lf 1581217) (lf 1581217)) (node (lf 855786745484361882) (lf 1062965523287736382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 801730904363253796) (lf 1728715) (lf 1728715)) (lf 3293449)))) (node (node (node (node (lf 548871) (lf 3473689) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 837753101896597528) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 7674476113383164837896) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1071950180540858410) (lf 876647) (lf 876647))) (node (node (lf 13490004101) (lf 3178821) (lf 13490004101) (lf 13490004101)) (node (lf 33538393350181) (lf 9372062976718496792620) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 1062924286098374664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 9002839860469435924516) (lf 16712016101) (lf 16712016101))) (node (node (lf 114910844559503) (lf 864780748316999696) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460881) (lf 900825486912454720) (lf 12953460881) (lf 12953460881)) (node (lf 130305886871749) (lf 8707655913298387664908) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 8560145027595900534826) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349909) (lf 1144024267454660680) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 90165524004900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109332) (lf 1098966279941685268) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315707) (lf 8707800052675719594040) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 819741997224329246) (lf 11208532105) (lf 11208532105)) (node (lf 17114341567) (lf 7674512142180183867400) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1062950677867495480) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3408207) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 1116998268757737524) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 720654015100207116) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 9002947946860493013028) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 1144003925751349272) (lf 1543675923) (lf 1543675923)) (node (lf 133603213598867) (lf 7600977402648716738632) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465358) (lf 8560226075896518934540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004498644) (lf 9002839867066505691184) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 950373881993625642) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 6567833605142233874452) (lf 1728663) (lf 1728663)) (node (lf 140204511772862) (lf 1062963868517138492) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 15637880969) (lf 7379562407478526738462) (lf 15637880969) (lf 15637880969)) (node (lf 4362592305) (lf 6494001586253917896712) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 1071984265401319528) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988677) (lf 3514795) (lf 11610988677) (lf 11610988677)) (node (lf 16040468651) (lf 837769594571014198) (lf 16040468651) (lf 16040468651)) (node (lf 119310502109321) (lf 882793497290637324) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307430383788) (lf 936839987327369254) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10182981059645083369476) (lf 102265520603188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 950360685572194312) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465225) (lf 747675607495917582) (lf 5436465225) (lf 5436465225)) (node (lf 17114783987) (lf 8781587024572645507120) (lf 17114783987) (lf 17114783987))) (node (node (lf 720663361889681550) (lf 7084387473004291375120) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638710399019) (lf 1098994319501459506) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777865) (lf 882786895388966932) (lf 1777865) (lf 1777865)) (node (lf 3195139) (lf 8781713133058793504830) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 94566321913900) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 8560081958509419560968) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 6789194542823244169252) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583311) (lf 7822284280641524072506) (lf 16040583311) (lf 16040583311)) (node (lf 13893197963) (lf 7674593209172499939340) (lf 13893197963) (lf 13893197963)) (node (lf 909361) (lf 8707655929791062081578) (lf 909361) (lf 909361))) (node (node (lf 12282159251) (lf 1144016570873266234) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 1098994316951322636) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 7674701296663068655630) (lf 696403) (lf 696403)) (node (lf 136905641238713) (lf 8707718984583891894322) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 1098994320709419076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 936838893184614436) (lf 1663131) (lf 1663131)) (lf 3244301)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 9371810764144247308312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356211743) (lf 6272532570977943535624) (lf 35738356211743) (lf 35738356211743)) (node (lf 876611) (lf 882802294725836848) (lf 876611) (lf 876611))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 918834384642424884) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893181639) (lf 7674701293364533772296) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 1044925280483246116) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 1116999919636250640) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466419) (lf 918839885421969472) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 7674674273965792755724) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 8560226092389193351210) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 954876383787122766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 1062965521542905892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 738671706776043540) (lf 729111) (lf 729111)) (node (lf 8389500989) (lf 882809985133166652) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 954849988058710046) (lf 15637815463) (lf 15637815463)) (node (lf 12819325087) (lf 828750301493657608) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 127554087092284) (lf 1597603) (lf 1597603))) (node (node (lf 24740152582155) (lf 3375445) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304007577765) (lf 1117002666804314164) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877828) (lf 639588116927201292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389501005) (lf 6567806593440074252326) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 9150539935839179931724) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967751) (lf 8707908114877520871436) (lf 131405666967751) (lf 131405666967751)) (node (lf 134706416615636) (lf 1044931877553012784) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10403094669) (lf 7084261372214724771856) (lf 10403094669) (lf 10403094669)) (node (lf 11511308769138242404376) (lf 1098994318964588586) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1108004269683425430) (lf 8707655917696434176020) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8523849849) (lf 1071984262045827132) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279761125512) (lf 864777998195752990) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4362543153) (lf 6494019600652427411464) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 747687702123823140) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 12819243151) (lf 864791192335286326) (lf 12819243151) (lf 12819243151)) (node (lf 8560262142083443769540) (lf 6272631652368769122316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 1098969576328626214) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876933) (lf 10939760692) (lf 10268876933) (lf 10268876933)) (node (lf 64325255864357) (lf 1062965519663857672) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 7010555459613533536270) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781943) (lf 9003056039848619868208) (lf 16577781943) (lf 16577781943))) (node (node (lf 855771350710796430) (lf 7822284257551779889168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665770) (lf 950367285863284792) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564270233) (lf 1071938082557100052) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 8781713136357328388164) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 7084387488397454164012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734412161093) (lf 7674647250169005228040) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7674638258362913259556) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3408249) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731369614) (lf 7822320309438543102010) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 59928820162629) (lf 6789167508031340363788) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726385) (lf 8707664936990316838954) (lf 7315726385) (lf 7315726385))) (node (node (lf 6715326495144419672198) (lf 918839888039215168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 950352989795991572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 8560226076996030562318) (lf 1728659) (lf 1728659)) (node (lf 1121531563521933496) (lf 9003074055346641010738) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400995) (lf 774702707113295896) (lf 1400995) (lf 1400995)) (node (lf 33539064504365) (lf 1071984268823871592) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369941) (lf 765703206855852070) (lf 8389369941) (lf 8389369941)) (lf 3375377)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 1892519) (lf 927825094444171288) (lf 1892519) (lf 1892519)) (node (lf 69823216705591) (lf 7010402333927667777544) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990885) (lf 1071953479075741744) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3424585) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 900822184887795764) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 8560226073697495678984) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 7674701308757696561188) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559497) (lf 878304192119652376) (lf 114910844559497) (lf 114910844559497)) (node (lf 63225878470707) (lf 927847084676726848) (lf 63225878470707) (lf 63225878470707)) (node (lf 936861435992506508) (lf 936825693676208140) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727597867061) (lf 6789203556619568693296) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959676955) (lf 1144027568137027662) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813337) (lf 950373881725190182) (lf 31339772813337) (lf 31339772813337)) (node (lf 974871) (lf 747678906030800916) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 1071961172301299772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 9150404802561591132190) (lf 11879620745) (lf 11879620745)) (node (lf 17114325151) (lf 1098966279136378888) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 936853186835775550) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 1117009263874179124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147973) (lf 720657313635139596) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824868412175078228012) (lf 7674638259462424887334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 1117005965608026190) (lf 31339638579221) (lf 31339638579221)) (node (lf 936862535504150670) (lf 666610814203101198) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 7674701315354766327856) (lf 8121147447) (lf 8121147447))) (node (node (lf 10335977612) (lf 7084324422609508073488) (lf 10335977612) (lf 10335977612)) (node (lf 16711622839) (lf 950367285326413872) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 7674647256766074994708) (lf 5973385241) (lf 5973385241)) (node (lf 8523817025) (lf 1099009158747635772) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 58827831861259) (lf 954849990743326750) (lf 58827831861259) (lf 58827831861259)) (node (lf 106115691323553) (lf 8560054936911655288840) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 6567806592340562624548) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892722831) (lf 3342697) (lf 13892722831) (lf 13892722831)) (node (lf 11476983951) (lf 9150539923744552026166) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769480) (lf 738667308729532428) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976937) (lf 8707800042780114944038) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 950352989259120652) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448525) (lf 8707655914397899292686) (lf 14027448525) (lf 14027448525)) (node (lf 8121131113) (lf 8707691962986127622194) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805780625) (lf 7527172381168909221904) (lf 10805780625) (lf 10805780625)) (node (lf 105015911211163) (lf 127557509644348) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 8781713109969049321492) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 8781713142954398154832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3211583) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 7600923344060025405484) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115943859833552900) (lf 8560117987306438590472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 6789203550022498926628) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 9371873833230728282170) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947140) (lf 8560054939110678544396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860241) (lf 9002839863767970807850) (lf 860241) (lf 860241))) (node (node (lf 10330573011789929414664) (lf 1116998271643877440) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 116009886548010) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 8781695092272004923406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121530463204868280) (lf 1044936275599523896) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10773348927599370608674) (lf 1116976278525083672) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 68723839311925) (lf 5239505895649074839560) (lf 68723839311925) (lf 68723839311925)) (node (lf 778271) (lf 1062940782262845478) (lf 778271) (lf 778271)) (lf 3522833))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 819738703387082776) (lf 15369347237) (lf 15369347237)) (node (lf 11658900736126696767540) (lf 630578718649188360) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1704096) (lf 936842191719497770) (lf 1704096) (lf 1704096))) (node (node (lf 9731907719) (lf 3440961) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 927836089560449068) (lf 33538124898317) (lf 33538124898317)) (node (lf 7822338331541218279556) (lf 882780298319200264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016103) (lf 828752495416639524) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389090457605734408) (lf 3539327) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450157) (lf 1144016568390221882) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 7231916387398939181068) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679219) (lf 1062942977796046890) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954929301) (lf 1144021520621748288) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 950352990869733412) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 87970862825492) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 7674728341350577111096) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 774706000816341022) (lf 15503646887) (lf 15503646887)) (node (lf 12953575611) (lf 6567707497755597504520) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 101165807665208) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 918839882200645684) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 8781695088973470040072) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 8560226089090658467876) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 1116999920173121560) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92487031319405306755432466) (lf 1116998269026631744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 7674701295563557027852) (lf 61028331806735) (lf 61028331806735)) (node (lf 112434676557187076642734132) (lf 7674674293757002055728) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671579283) (lf 1144050657881211000) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542169) (lf 116009885728810) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777815) (lf 765693304540315668) (lf 1777815) (lf 1777815)) (node (lf 140204578824383) (lf 1071964470836232252) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 9150422816960100646942) (lf 12416589961) (lf 12416589961)) (node (lf 4362592317) (lf 7231862342004387381256) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 1071971071261786192) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021453) (lf 3391835) (lf 11611021453) (lf 11611021453)) (node (lf 11879669927) (lf 139646433460276) (lf 11879669927) (lf 11879669927)) (node (lf 128107132035269) (lf 792721504743063564) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 8707691956389057855526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801122309) (lf 94568939749420) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 1144050653250683000) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 738668408241160206) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 8781532981377116962864) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777367054) (lf 954842291477315600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116998273120780440) (lf 116010422599730) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564368585) (lf 8707691946493453205524) (lf 14564368585) (lf 14564368585)) (node (lf 991297) (lf 8707800055974254477374) (lf 991297) (lf 991297)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 900814488306352172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 106115221553312) (lf 7010555456314998652936) (lf 106115221553312) (lf 106115221553312)) (node (lf 7047274535) (lf 8560054952304818077732) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892837519) (lf 3178869) (lf 13892837519) (lf 13892837519)) (node (lf 12819161231) (lf 7379562422871689527354) (lf 12819161231) (lf 12819161231)) (node (lf 13893214411) (lf 8707601870102859120652) (lf 13893214411) (lf 13893214411)) (node (lf 7449944145) (lf 7231916403891613597738) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 950367282910494732) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 1044913185855340558) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 1044932977064640562) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 106113677861009) (lf 954842294161932304) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126004372998078634) (lf 1071972722542493758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 828752502127525924) (lf 2056403) (lf 2056403)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3490073) (lf 155659) (lf 155659)) (node (lf 1324087979878400006) (lf 7600923333064909127704) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 35738356244535) (lf 8559919828922833928200) (lf 35738356244535) (lf 35738356244535)) (node (lf 942183) (lf 1098971778305130538) (lf 942183) (lf 942183))) (node (node (lf 10268844169) (lf 3195205) (lf 10268844169) (lf 10268844169)) (node (lf 26941055082509) (lf 1144008871808827436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 1071931485487333384) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 855774093315112996) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520417976457) (lf 864770297789153296) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953460909) (lf 9371846814931498893376) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 8781442889593360089100) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846348531) (lf 8707718980185845383210) (lf 16846348531) (lf 16846348531))) (node (node (lf 101715094446217) (lf 1117004870861127756) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 116009483075620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 6272631656766815633428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 8707908139066776682552) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 837756396002246686) (lf 15637733541) (lf 15637733541)) (node (lf 140200686117023) (lf 8707529810309797806088) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 1098979474886524984) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 105561438289972) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166948361) (lf 6051171644292049518604) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 8707908128071660404772) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 837759151492251678) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 9150539933640156676168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929432590) (lf 8707800028486463782924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355885498596) (lf 855780690384879664) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12550627467) (lf 9150269686876188377104) (lf 12550627467) (lf 12550627467)) (node (lf 11511056563710617616408) (lf 1044951123436044330) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023623) (lf 6789194534027151147028) (lf 2023623) (lf 2023623)) (node (lf 140204511707326) (lf 1071971067906097212) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 7527136360068471586846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 35738222010417) (lf 747672308961034248) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 1099005863165591656) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472325) (lf 3195235) (lf 13758472325) (lf 13758472325)) (node (lf 12819243175) (lf 9371783759039157452854) (lf 12819243175) (lf 12819243175)) (node (lf 128106595131529) (lf 936836692819181580) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1044926379994873894) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 105564055535668) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 116007604027400) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523123217) (lf 765690006005432334) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880247) (lf 9002947953457562779696) (lf 16577880247) (lf 16577880247))) (node (node (lf 855771900802187414) (lf 837748703850086416) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064487979) (lf 1098976173398679602) (lf 33539064487979) (lf 33539064487979)) (node (lf 2040025) (lf 936830091722719252) (lf 2040025) (lf 2040025)) (node (lf 3219847) (lf 8707800059272789360708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 129205167038635) (lf 1144008871808237612) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630403) (lf 8707655911099364409352) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 792723698397610020) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3309941) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780697633505422) (lf 9150449853951027707962) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15772246155) (lf 8560036924712169029644) (lf 15772246155) (lf 15772246155)) (node (lf 7449747505) (lf 8781442906086034505770) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 950352989393338382) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 7674728318260832927758) (lf 1745107) (lf 1745107)) (node (lf 136905641107641) (lf 9002866889763781591090) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 417827) (lf 9150296712871999160344) (lf 417827) (lf 417827)) (node (lf 35738222026805) (lf 1062965524495695952) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056347) (lf 1044925284241702948) (lf 2056347) (lf 2056347)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 7822320290746845429784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956087) (lf 6493893499862860808200) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 936845490254381104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 1116992771199516724) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 8560145008904202862600) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 1062939679261163556) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 79173159247888) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 9371864829330008408128) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323533) (lf 8707691942095406694412) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 8707800044979138199594) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576584) (lf 1117005970372755534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 950352991003951142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 7010501419716539875348) (lf 680007) (lf 680007)) (node (lf 8389369917) (lf 936853181466918972) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 15637880999) (lf 86869740519454) (lf 15637880999) (lf 15637880999)) (node (lf 17114325179) (lf 87970057519112) (lf 17114325179) (lf 17114325179)) (node (lf 8929278100447367282850) (lf 129753110380604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3391829) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 109959484866612) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485877768) (lf 7010402336126691033100) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389500973) (lf 765703200144965670) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 1116999920575774750) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 954875279510765644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858267791) (lf 8781695091172493295628) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355885383892) (lf 1062946276330930224) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10805747853) (lf 7379409277394614468624) (lf 10805747853) (lf 10805747853)) (node (lf 11511308769138242387992) (lf 950360688256548912) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1777753) (lf 6789203541226405904404) (lf 1777753) (lf 1777753)) (node (lf 1040509) (lf 1099005860212703292) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432230536) (lf 9371810767442782191646) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11806208975238779568176) (lf 6789167505832317108232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3178857) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583345) (lf 9371810780636921724982) (lf 16040583345) (lf 16040583345)) (node (lf 7969930299079227113608) (lf 6493992581253686394892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911055) (lf 8707718977986822127654) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295441557) (lf 139648916504628) (lf 14295441557) (lf 14295441557)) (node (lf 64325255864341) (lf 1098994316682887176) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 7231916388498450808846) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957968363702) (lf 8781713125362212110384) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10805829777) (lf 9150449830861283524624) (lf 10805829777) (lf 10805829777)) (node (lf 94905178124558541550665754) (lf 1062965522885083192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 1098959680723976212) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 8707908152260916215888) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3244349) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 837764097012875308) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 828737102253850632) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 8560081973902582349860) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731336846) (lf 900822188377571386) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535388872717) (lf 765688906493804556) (lf 44535388872717) (lf 44535388872717)) (node (lf 893009) (lf 9002812842170206535722) (lf 893009) (lf 893009))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 950357387842568212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8707800029585975410702) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 855785088431390776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1466531) (lf 819738698689445912) (lf 1466531) (lf 1466531)) (node (lf 68723570860085) (lf 1099005866588143720) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369933) (lf 792724804620124198) (lf 8389369933) (lf 8389369933)) (lf 3408145)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 9150539907251877609496) (lf 12282290311) (lf 12282290311)) (node (lf 69823216705567) (lf 7674485120582419595272) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 97867272781874) (lf 1876163) (lf 1876163))) (node (node (lf 5033287691) (lf 3457353) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723149) (lf 927843783054671924) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503777927) (lf 8707800026287440527368) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 8707718976887310499876) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844690577) (lf 864780748853870616) (lf 114910844690577) (lf 114910844690577)) (node (lf 63225878437907) (lf 9371873836529263165504) (lf 63225878437907) (lf 63225878437907)) (node (lf 1062963875027697804) (lf 1044912086343712780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528305913909) (lf 801737494722134064) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302683) (lf 1117009268907638868) (lf 1302683) (lf 1302683)) (node (lf 66524279136309) (lf 1062965521677123622) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038938879508502) (lf 8707610881700160389140) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523735103) (lf 1098982770468175932) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 15637815461) (lf 819742001921966110) (lf 15637815461) (lf 15637815461)) (node (lf 9371810785588751548574) (lf 6272631650169745866760) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258181) (lf 1062957274937262148) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 116556554731572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 666609714691473420) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 8560081975002093977638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 1144021518340046878) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325255864371) (lf 1144027563506499662) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 792721504877281294) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986896951) (lf 8707718983484380266544) (lf 7986896951) (lf 7986896951))) (node (node (lf 10738630796) (lf 774698309066784784) (lf 10738630796) (lf 10738630796)) (node (lf 136901614297241) (lf 950373882396278832) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 8707664924895688933396) (lf 8120901705) (lf 8120901705)) (node (lf 1040449) (lf 7674728344649111994430) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 1116979577328959518) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 106115288670369) (lf 8707628889501600137224) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 6789167521225479897124) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 3244397) (lf 10671480971) (lf 10671480971)) (node (lf 16040419495) (lf 9371900852629469298742) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443753096) (lf 7010501415318493364236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 909421) (lf 8707908129171172032550) (lf 909421) (lf 909421))) (node (node (lf 2080579607) (lf 864793393975787578) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 950356287794053132) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 801718803024461838) (lf 14027448521) (lf 14027448521)) (node (lf 8121131065) (lf 9002839868166017318962) (lf 8121131065) (lf 8121131065))) (node (node (lf 12953329817) (lf 7600959357463881646096) (lf 12953329817) (lf 12953329817)) (node (lf 138001528610987) (lf 129756532932668) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 9003074038853966594068) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 9003074071839315427408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3244351) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 7822284272944942678060) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747322053) (lf 8707691939896383438856) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258185) (lf 801730897652367396) (lf 7047258185) (lf 7047258185))) (node (node (lf 44533509398537) (lf 3375485) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 9150539925943575281722) (lf 4362477613) (lf 4362477613)) (node (lf 100344237589254090412032012) (lf 8707628891700623392780) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860209) (lf 855777391849996330) (lf 860209) (lf 860209))) (node (node (lf 10330573028832560988180) (lf 1116999922857476160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 116010289201200) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 8781713106670514438158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1062950674377441336) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923200854310916) (lf 83571205636120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311917) (lf 720652915320127496) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564335777) (lf 792727003643379754) (lf 14564335777) (lf 14564335777)) (lf 3178773))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 15369281669) (lf 7084387477402337886232) (lf 15369281669) (lf 15369281669)) (node (lf 11658900734477227950124) (lf 7010393326728413020168) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843877) (lf 1044928582776586282) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 3506497) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723179) (lf 954857687324721196) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412634141899923931268) (lf 936823494652952584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 7674674287159932289060) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 79168327147536) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581233) (lf 7600959383852160712768) (lf 1581233) (lf 1581233)) (node (lf 130306155323595) (lf 7674638245168773726220) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577896691) (lf 1071950177185005610) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 1117002671837872200) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841239) (lf 950356289404665892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 936836693356052500) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816747) (lf 8707746009480191049784) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 7084324430306089467934) (lf 11879637157) (lf 11879637157)) (node (lf 140200686117051) (lf 6789068426640514777096) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892515) (lf 936849888300892216) (lf 1892515) (lf 1892515))) (node (node (lf 10403045515) (lf 3539277) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 927847081589604404) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 9003056017858387312648) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 89620399226904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816619585683) (lf 9372062987713613070400) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 8707718963693170966540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320661) (lf 8560118009296671146032) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671579275) (lf 139648916504700) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023605) (lf 950363986388828202) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728711) (lf 8707628896098669903892) (lf 1728711) (lf 1728711)) (node (lf 140204310388927) (lf 1098986069003108412) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 15637881009) (lf 837756400431480862) (lf 15637881009) (lf 15637881009)) (node (lf 35738356228145) (lf 7674584199774221926408) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 1098992669026058320) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 12819243179) (lf 7084387493895012302902) (lf 12819243179) (lf 12819243179)) (node (lf 114912455598217) (lf 828750301762093068) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833036972) (lf 855775192826740774) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10182836929063844724740) (lf 107213927448620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 950352988990685192) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 7674584203072756809742) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 8560226095687728234544) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 79173159125008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 950367285460631602) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9002839851673342902292) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 8781587032269226901566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 918828887084269612) (lf 12550774955) (lf 12550774955)) (node (lf 565315) (lf 7231916385199915925512) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707628904894762926116) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 3195253) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 7527136375461634375738) (lf 16040583335) (lf 16040583335)) (node (lf 15772262603) (lf 8781388846397831544844) (lf 15772262603) (lf 15772262603)) (node (lf 7449944113) (lf 7674638261661448142890) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282175639) (lf 102265521143866) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930803) (lf 950373879980359692) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027399313) (lf 1062927584633257998) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554745) (lf 1062947375842558002) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 1116971880747565072) (lf 303139) (lf 303139)) (node (lf 1126004372998078618) (lf 950373883738456132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 90170691387428) (lf 1728667) (lf 1728667)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114369164140578) (lf 9150449835259330035736) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 35738356244511) (lf 8707493781512778776584) (lf 35738356244511) (lf 35738356244511)) (node (lf 843843) (lf 96767761154096) (lf 843843) (lf 843843))) (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 837769590141796404) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302198343) (lf 1098953083654209544) (lf 5302198343) (lf 5302198343)) (node (lf 16712016073) (lf 882795691481989156) (lf 16712016073) (lf 16712016073))) (node (node (lf 97316510998665) (lf 878307490117713936) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 7822338327135587500096) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871693) (lf 801717703512834060) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 7674728333653995716650) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349897) (lf 112163273277516) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 90166329311268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778329) (lf 6567779561946705330196) (lf 778329) (lf 778329)) (node (lf 1144052310303654074) (lf 8781713129760258621496) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 864777994169122846) (lf 12416589991) (lf 12416589991)) (node (lf 12819325111) (lf 765699906710355976) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 107762877497404) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 1144019866924613684) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 6272532573176966791180) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 8781713118765142343716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 878304192522305566) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322978) (lf 1117002667073142856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967755) (lf 8781587004781436207116) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355885498580) (lf 882802288551755824) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10805797013) (lf 684626316519211024) (lf 10805797013) (lf 10805797013)) (node (lf 11511308769138242404404) (lf 1062965521945559082) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1630359) (lf 792714902304587796) (lf 1630359) (lf 1630359)) (node (lf 140204243271870) (lf 1098992666072973372) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 7822284265248361283614) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4362575929) (lf 7674593206973476683784) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 1071986464424575084) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758734477) (lf 3228003) (lf 13758734477) (lf 13758734477)) (node (lf 11879637135) (lf 7600923349557583544374) (lf 11879637135) (lf 11879637135)) (node (lf 128107668971721) (lf 1044923083876270092) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735119) (lf 1062940778772791334) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268876947) (lf 113262784528436) (lf 10268876947) (lf 10268876947)) (node (lf 64325524332597) (lf 950373879711924232) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436465169) (lf 8707628892800135020558) (lf 5436465169) (lf 5436465169)) (node (lf 17114783975) (lf 8707908134668730171440) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771900802187406) (lf 9371783738148436525072) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576115755) (lf 116010825252920) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777817) (lf 1044916484390223892) (lf 1777817) (lf 1777817)) (node (lf 3227907) (lf 9002947964452679057476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 7084369473998944649260) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 8781442887394336833544) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7010555471708161441828) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731369638) (lf 864793391358541882) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8634004080183119200394) (lf 6494019602851450667020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893033) (lf 6789203553321033809962) (lf 893033) (lf 893033))) (node (node (lf 12282224791) (lf 900825489529700416) (lf 12282224791) (lf 12282224791)) (node (lf 93694038668630720082395158) (lf 1062965520066510862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 8707745986390446866446) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 7674728338052042227762) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351843) (lf 711652312329994264) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 1071972723750453328) (lf 35738222026797) (lf 35738222026797)) (node (lf 137453047988378) (lf 1062939682751217700) (lf 137453047988378) (lf 137453047988378)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 1499303) (lf 900803496679899160) (lf 1499303) (lf 1499303)) (node (lf 69823350956063) (lf 6789041405042750504968) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 1044931881311469616) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 100063880069172) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512007) (lf 7674728314962298044424) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 1071946878650122276) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559501) (lf 107212048400400) (lf 114910844559501) (lf 114910844559501)) (node (lf 63225610018867) (lf 7822347334334842257472) (lf 63225610018867) (lf 63225610018867)) (node (lf 130305886822541) (lf 855760899175579660) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528306159701) (lf 8707908131370195288106) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822190145161560200) (lf 113262784905294) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 116009617293350) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 7674584206371291693076) (lf 974919) (lf 974919)) (node (lf 68727329366077) (lf 1044939574134423612) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 6863008537417445982238) (lf 15637733513) (lf 15637733513)) (node (lf 12819292319) (lf 936836692550746120) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 130852622024764) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3473749) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 112158508154932) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 7674485122781442850828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315497005) (lf 8707628905994274553894) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 89620801880094) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 1117004866096398412) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405666967695) (lf 8781713105571002810380) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147507) (lf 1071953475719888944) (lf 8121147507) (lf 8121147507))) (node (node (lf 10738679956) (lf 711647914283483152) (lf 10738679956) (lf 10738679956)) (node (lf 12953526455) (lf 116010288382000) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 801722101559345172) (lf 5973385289) (lf 5973385289)) (node (lf 8523849793) (lf 1071986461069115452) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432214152) (lf 918821193724297246) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 106115691389105) (lf 765686707470549000) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 8707610890496253411364) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 900819989354315830) (lf 16040468623) (lf 16040468623)) (node (lf 8560226109437932765320) (lf 6567779557548658819084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718415) (lf 7674728331454972461094) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 837769597188259894) (lf 14295408773) (lf 14295408773)) (node (lf 33538661720085) (lf 950349690724188172) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 7674638246268285353998) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 9003074054247129382960) (lf 2039929) (lf 2039929))) (node (node (lf 12953329823) (lf 864770301614358544) (lf 12953329823) (lf 12953329823)) (node (lf 105015911276715) (lf 116011630624828) (lf 105015911276715) (lf 105015911276715)) (node (lf 778333) (lf 8707745989688981749780) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 8781695128555888640080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 7231952413996934955016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 8707655926492527198244) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3539321) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 918836586887086138) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 59928820162573) (lf 7010528436916257636364) (lf 59928820162573) (lf 59928820162573)) (node (lf 892977) (lf 828755793951522858) (lf 892977) (lf 892977))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091763) (lf 116008409333780) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327135043605) (lf 8781587005880947834894) (lf 64327135043605) (lf 64327135043605)) (node (lf 9187586568371679461560) (lf 882806686598266936) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 864774695634239512) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 1071986467847127148) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 91270203015206) (lf 778319) (lf 778319)) (lf 3440913)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1116976278794076184) (lf 15503646887) (lf 15503646887)) (node (lf 69823216672799) (lf 8559928836122088685576) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 936846589766008882) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3375437) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 954865381221548084) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486430125394151096454) (lf 8781587002582412951560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 9002866882067200196644) (lf 16846266603) (lf 16846266603))) (node (node (lf 6493974569610265067656) (lf 878307490654584856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92484965266054652776169490) (lf 9150539929242110165056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1062962225558880396) (lf 1062926485121630220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329169461) (lf 8707664940288851722288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 136350381604984) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 950356289807319082) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 6494019607249497178132) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 936856480001851452) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 9371765731446508404766) (lf 12416491657) (lf 12416491657)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1098986071956291652) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1062946280693907596) (lf 1144030862041055284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107132035271) (lf 738678309214519308) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497500845) (lf 8707655927592038826022) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801122323) (lf 94562496708652) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661834789) (lf 1117009264142909524) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 87970460172302) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800631) (lf 7674728336952530599984) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 819734300642934800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526425) (lf 1044951123838697520) (lf 12953526425) (lf 12953526425)) (node (lf 5973286937) (lf 9002812830075578630164) (lf 5973286937) (lf 5973286937)) (node (lf 1024121) (lf 8560172060188781084734) (lf 1024121) (lf 1024121)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 1144001175227432990) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 106115624272048) (lf 6567833598545164107784) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074085041038983332) (lf 765702100633337892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13892706443) (lf 3342701) (lf 13892706443) (lf 13892706443)) (node (lf 12819193999) (lf 1116992771468492854) (lf 12819193999) (lf 12819193999)) (node (lf 1663051) (lf 7231862344203410636812) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 8781713119864653971494) (lf 7449976913) (lf 7449976913))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 93091568025198314593337380) (lf 950357387305697292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448465) (lf 828740400788733966) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 855781789896507442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319065) (lf 900799098633388048) (lf 1319065) (lf 1319065)) (node (lf 102816351084699) (lf 134154579509308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 765702107344224292) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124898341) (lf 9150449846254446313516) (lf 33538124898341) (lf 33538124898341)) (node (lf 125907840344261) (lf 8781478916191355863048) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032777) (lf 7010564478907416199204) (lf 8121032777) (lf 8121032777))) (node (node (lf 10035389073414974177288) (lf 3416479) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 954865383906115642) (lf 3288702993) (lf 3288702993)) (node (lf 100344827885064449117683724) (lf 8781415867995595816972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047094321) (lf 882798990016872490) (lf 7047094321) (lf 7047094321))) (node (node (lf 84628054252196339615170568) (lf 105564056027200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 14161281084) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 738678309751390228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389615675) (lf 1071957873766400056) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348927598900822020) (lf 6863008534118911098904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 68723570810925) (lf 6051162634893771505672) (lf 68723570810925) (lf 68723570810925)) (node (lf 1769680) (lf 828755800662409258) (lf 1769680) (lf 1769680)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p28224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac108800b000e000441c87d1119e20d43e487e7205231cc81783170406081410382b7190e302c1a08343185632848418c97200213c405e50838fce18f430a8693210302f427886c0a0ef40a4639907700a630ac83fc341190d41de8148c7303de082432d8ca10686321a822c7d1105925060f782090cba325c32b8c9d080a31a4605852109f2250241fd0710d3220fc469c6150fb2234a103c40518d207bc13a8207208a3162103c275080a31a40f782070412195c83b8c9c840f09d42028c69009e081c6058295193a41f635186c2a0f709d42028c6903de004c05182091816195c14a8c9ca06707bc19d833d185640cc6505079866e321a819c0530cb60822814c40518d207bc8198c2b00a640a410486510cae409c64d50778526321a838c69904bd40a62028c69205231e4120906b8dfa326a814d033185607bc8148fe30e1640aa814d02920d631641028275206630ac0998053080a31a45a78365065240b441a87c90fce219483882b7190e302c1a7844d013232843968757076605d40ac85850346325c01e80bd09e241d636090738d3e1a842f75071993a41be20286f718d141b623c8c96a05b09d4202902d18d140a68359033185604cc0f7903f065a32841b2902f205231e2817cc5904ea10148178c68a0d740cc6158133080a31a40f782ad190e3274133903f065a32841a7879718f20edc1bb8c9308862bba834c82911f2211a832c171072541861a6905998f209043798c9aa0ab415432d8ca106b6321a82ac1ef0412004c00a9055066618a4139505583de0824027813b07be06ea822c27b04fa302c64e804f20a940ee0f7865b0e16082400a8330a06740cc63c82411936101437e8c68a05f08a41208c4f19361994107882b0f9a20dc816c8e704be302c34c82b71939239e04c827b04b910160f78305205a101243ec82b0e4b23ec41b4405844e321c3928c93080a328432d830503de21f41e383c9205e31ca43ecc4f0e4a324c4738c59047231e4220836b03d20b2c1648c9f183a199c0308215105a1f4443e879d084123a60d183e691cf0c1411c8c790e4a324c2208c4f080a328432d81e903de0f2c3e9887381320a14200825d20b621ca472c1ef04111c96643872511ca0b1c62c48e5880a328432d830503de0a143e9cc0b009e0822392c239203240ec1828a62880b313c4728405047a326a202cc870f2208e463c875f0c764114615866511ce1a0425090610e4a23ac3e9889111d21f4443a905918e61014832506788d6015c32e8486a0cb0c1483286ef1939419632b86c50d3a1b8c64f4405a08a30ac2788405192e119c020847a880b0c1411c81ef0cba1bbc64e840520c718a436150618aea15dc64b905f88d6015c32e848891cf0c1411c8c790ebe18ec8228c2b03de235c3e688e720be1c92202cc8706ca145c6059019080a10241e38285066a316401186a304e523968228c2b060a07bc472905f8aee417a472cc4f060a07bc472905f992e015c32e820891cb41146158041047a326c3328305047231e43af81e911ca1f2482ec829041d2396233863b1116239423d872509e21acc3638c9c8faf1f5c401505b91f220d282cc23918f20da40f48705208a30ac0968323109e1f34415823d193619941075045860a07bc029904520af327482ac6570411414e415905191f6213a827c113186d4116822904d9816412e0da8c36a08b411414e8c86a0930024191504580a60c1411c8c7903de082432d8ca1208a321a823c5a5072541163cb834f14d5410e7fe81ba8fdb23243f650418b8a162a447c7eb11de223a81fc70b066540f604c8289017940ee22d8c36a07323bc41050378c8600fc10050358d5a02b4139502da05a30ac819823918f140ce1a68c86a063196c817c70b06660054104502d80a6082411c865b18f240ae6509029869e321a4a0c9410412195c813c6f319394096196832f002a186c10446cb8b861802363c6c70c321b2a811c1eb00c20842810c7f3203f240c408501d8f7e1ee43e28b28a037167440a88f5117d2cae385873093bb311c64383571855276e4ee85570aa2276a4eecb2b13b6151c4ee4b2b8aaa153c5954f83a0363e0c2228f78a03711242278f94a033321c2278c7893c307d40cf81a30665276e4f0854b13b5405e02f86650421405612a824d0ca21a42809c0ad0bdd2276471889ca023172c2b38600a01f15b42e185b2a01b1734301500b8ab6139429d41cb833a072a728c1e903ce07ac7285009899212ec2d94f279e4e1bfc37c8f8c9e4f3c9c3788f28a00f3ffc36c50058b6617bc38686350f0e1d52801c3eb09bb1e343c58634834f069c01644d789ba168426b500188d6161432c848a9fff1a9c35285ee9ffb067c0d0802c8ba7174c0ca4ffb91fe22d227ec4e109f93fe62e5855d0bfd3fde249855d0a753fd63c487ac9fe715842ff43e58f121c4419943bd9022240c4024197877a17540ca4191832e16940c843e387ca17b41f14ff18c9a1a427f7c399081a3fb618a83728baf1b9436f8fb08b1f15ac2c785d70af907360ce81cc93f727ec7f68ad107362aaa4fdca0f14060e644fd4fed874a0e7c54a4feb993e32743708c688143028405285ee9fd318b430c8fe780a608227f2c1eb0796097a7f1c133066131160f381fc9813311401d80351811311666f803118893f8632086491d5d) (ReplayFast.packedGroup 6 0x4cc6158c79040e31a41308699193a0adc6438c0b007211343fe83030fd202da3fec40518d203b482b405b8016241c6278c59106e1f34415902320ad002e2028c79189e31a43058667193e002c1b58c930c1e20d43e4884700b6113464347d1801e00e4615460f920e31640f5820704c2026c82b405b98f2313c005836b192641243338c9f080a081c634830305d63074076805a80174124202890718b231a4005809900b7302c15b86f71939002e8248203189e199c64f86610c1e182c3038c790016241c2028c5903d6081c18b8c6903de1f441308c73106a20dc3e487cd10ca222c415820d0002016c0308c1d05d6324c22387fd075e0eb4615875702ea04cc0ac9015005a15d4250846b20d91ff66278907080a31640f582070c16098441b87cd105608340048001106a1f2443287fd0fa231cc12a865118f20c5c6348447075e1d743ab8ca10e1641dc3985049989e199c64f86610c1e182c303840504aa194463c890718b207ac103831718d24124017804f00ae014c60589b9192e30ac04c82eb0fa209846498c73106a111c1b587c910ca222c1d78757202a128423c85750aee2cac6505049880a095432888e4919f1ee41d7400ba12641244678c730016008c0098907189e31640f581ef0482326c10486650c36083c1b28330a127004c0f7800b080a09543288208a0df327c82bc2eb1839412600580950026241c62c81eb040e07bc82448cf80160254009890718b207ac10381ef119e412641587cd106e098434c9056919f02543e88907080a233a3e8c907189e31640f58207062e182c306866504c2326c41b883904821f343e88c7910562144824400b920e313c62c81eb062e002c639887b106e20e43e687d110562144837860d0cca326c1208c7920930da4824820ca0df241c202800b18e621ec41b87cd1056233e6278c5903d631a4107902306d20db460e8c7919260904175908b193521ee4838c5903d640ac816400b812a241c2028c4f18b207ac103887b0016327415f8699013e098460e80a790724114811400b90f6321c10280950046241c6278c5903d6081c0f78b4f056e302c4a0820f0422408c1b2800b183a0cb419880a7078e1e2c1f486290e061c2c12e82eb194220e464f87d10d36233c30a8645192e23b43604941920e31640f58207080a31a40f7882910561f243e68847106e40b413083c707961a6c1968c93193e0ddc1758c79183a11344a0487b990e02544838405189e31640f5820718d2182c33086670cca098464f8c9b106a20dc12087c90f9a31e4423887b089a0c0c8378c9d056e1a7460580ed183a037c17586d919261e6c1e5836b0841423634d8c9e8f8f1f1c00744038f22100a4a0c0ed0605241e483840503de25043288209009e26e4171907d1fd526e66058207062e10146348c1d024603b44dc4941928210146348c9b04aa420e16e908a938307a41b48320920f1014156890705c63faa483c40518d2250463c8c87089a0aac60582ad040e0c5c60e812301da241c18188470f9220a44e08c4f05ba3faa4e0d07f00c2324c84182109283081c2028c69045209046278c9b03d2199484689410556321c60582e105c6324c60e844300c203b4108882911f2211c1814941a11a1aa44e083c70482326c10381ef04e6004c0518940a1231f2c007508f8e1632824e0c9c1211b090464d840518d2422e3738c9e9383090464d840518d21aa417189c10de63274844c6570d85270660e8317080a31a415582671816048c07689c0a10f32843cb8406a10b07a4107821106da018464982df1839420e33382e1193d41fe0f4836b041e08343338061193e0b8c60e507b88d641e628b848aa0ef15d40a5506188ce19142bb847a9fcf07bc7f348ed8a1617ba407c8f910991f763ee880e8faf1f5c47650338e4613c4819505985ce324a819c5750aee122c64b503180e216ca817c46b0915237e233847b0e46224441fc8e111d51fa63f4831991f6212218bc83f062e0f1c0f788df063231e48198c731fd232841aa902e9fd307bc818431991be20fc18b83c703de0c6432d8209002a014c81f8c2b20fe31ca18cc2411936237c41f831703de328418c8c73190e41841ad8c591fd230aa18cc241193618ec1148c4f0cca237c41f831703de0c6418a83491856014c10486570cba327464b84671fd2316434c820f0c2a20ac47d88cc9fd33fa4029883f062e0f1c0f78273014641ec4a0502f9856014c09982090c360cca812c1ef2049237e41f831703de237c62c902f18e6416463c8c8720c30f1c1e58c9306ee0cbc196870b026632841ad8c2aa0b340bc639883f062e0f1c0f78c87069a0d3c6158ca120ab04cc81f502f907e237c18b8c5920570f3464348df880a31a41568c9d190e40ac639907920b11f663ec88dea0571014634902b02664184615502b907e0c5c1e3840518d207bc81f8ca1069e4162814c8f9105120fe0f781e903d607b46278c5918e608a463c883f190e0d341a78c2b194204cc133903e907f07a4627822918f207b463981eb18b207bc82a8c2b00a6082432d902a862f40a4639831720f231e218bc40518d2090464d9077062e0ab48134317a0ee081c1208c9b0452313c332902918e63164817902d062e20dc3e6882b0422002c8418c9d0c7220fa841c229189e090464d866520ee316481688370f9a)) (q (ReplayFast.packedGroup 6 0x207447c893e91d7002c62381e703f623ac0fe493f8016311c0f3905c920f091c0cb48eb83ea002c623803f185604cc81f8c8706b2328243dc00b188e07d40cb887b18b209fc643487b990e002c6238297053221ec60548e7852e09fc14c8c0b18b221ee64e80a30d461f6a439c0610429211e1e5825f04ba182c00382148ffb1a6435d47e98cda18d23edc2a704e51f4e381800b188e079c323803f0402208c47088eb0f221c82104c4670aee11e20cbcc6904121f4c62c8197190d1f4e634820905ba1f463758c9e862f026c18b41978016311c13b8197103a23e441a83170136307417482e5193e324c3e6c69b1fc90c5e0058c470516079c13087730d360f2c82c8c9e841331a410488f9103a321c0cbc1f50016311c0f3828b0806328438583170f9a327432181fb03fa2774017804300763f8c0998c97181619642c281590e6206d40cb47cd83ea1c2c18b800b188e079c5a786530c1e07e40fe89dd0c9218fc7f18c9719360df423580550b0a4024244460f8ca6002c623802f008600fc01d8c971856302c235858520f1100e0f3864706b207ea104cc4f18d2082441a88290016311c0f383650c1e08343058667000e018464f8c1d0f9a098420147cd8016311c13b840385c63162104cc4f18d207d40058c4704120cb4198870b19421f2c0058c470c8e0f1c0f387c918b20f5c6498c8708860d640fd882111de21d420147c9906a20a412f825d0c16001c1084209906a31a40fa800b188e079c0118015005604a409b8133185600fc10487c9065e186c31487030e221c2c650864706ba07fc410882311de238446e880111d61f34643800b188e0d7432387d1193a1e5c81986ba8fa3002c623835d007e2d3c0a585750aee325c245c8ed09151f360058c4704ea09dc1398c588f93002c62387c90f970a2c64347c9878e002c6238c2b007e079c12f8c5907ae324c64389dd08861dec0fc42098016311c0998c2b007e20d44148c4f18d2079c304860b0422001c0308c1d04120f1c3b98c5907ae324c64389dd0516110c0ff877b904223bc43a84008ee7079c13b825c841304cc615802318d207d4197861b0e1632843b98c9d0016311c1ae800b188e00fc0f3860903fe208447787eb0d261dec62c869b04ee327c12e82eb0412324a3bdc00b188e00fc13982af04ea420460547738d321a5462c82e3193d183e0058c4703ce0d941bc820f189d0c4e04c800b188e00ec0f3881d062609843048c44862f0dec09a833086270c4c62788370f9a20ac40e800b188e00ec6498317193a190c62244298c9a10a218bc00b188e079c18b8ca10ca63114303863f041e326c1b6836b18e631e4214c70b0ed61cb218bc00b188e191c6224313903a002c623803b0626326c18b8c73085231140058c470c6e191c3248ca1192e1c2c39687330ed6161463c8351185510a60058c47080b079c0fc4317903a002c623803b03ce07e41898c9b0016311c19c823518f10c4e40e800b188e00ec12dc63f1889081e02a900080171014634800b045a41aa0d6c7730b461dea0d5c69d0d85016e0d681ab005900e621283e28017241c62c81eb040e0c5c2028c6916a2313c00583970482326c33280390626016c643825b0886324c1bb842914c240941e38433086a097c5128a6d106e058439f87cd06e620ac43090230fb620540e24429880a002c1208c9b18d210a415b902688531014634800b0482326c8458c4f0016090464d8665120e316420281eb040e016c605809904c220dc3e6882b204630746348c8704b6110c307425b990e081c4838c59189e101400582411936199402d80b70f92211c63483030dce1bcc64f8c9d08520adc60580ed04b63074307c2eb192510a600582411936101463486e7193e1bcc64e869d2111016e2028207062e31a4214805b1926183c2258a628c1f0c5c00580390852081c1208c9b07820edc534903b0eb63282214c90718b21a6c64f8699193a184c01c8c4f0016090464d866503d60adc6438c0b0132096c64982eb183a0184811882b12821f3409481330f961f4212dc907080a31640f5831718d20f2c2218872807331cc627890718b207ac202800b0482326c3328039106e1f34415820f06da324c8118c1d18d20bac8454039989e002c1208c9b0cca241c62c8207062e40ac01c405b920e31640f786990d36327464f865704b500e60f5825f04ba1844003800d0422414c192400b920e10146278c5903d631e412a8651001600e46398369041e20ac3e68837109e21ec4838c5903d6081c18b81ef1fce30ac09683230c22098404c87d28073002c63c8907189e31640f5803919260dac107882b0f9a20dc02d902d04130f2c643405b98f2313c01c8c9306d60c5c2028c69088e241c62c81eb0016083c41487c910ca0ebc3ab820710561f3441b888b04aa19440f7893f04120bbc017804f00ae014c3358c0b192e30ac80a809911ce128413083c70c123fa423c8577194100e620282550ca207bc01c805b04b70824175804f137102de0f58829106a08440038260807300e402dcc9f080a1bac63440398016101463c8907189e31640f58207062e31a401c8365041e20ac3e6883705d6307404d82610d32327415b8c871816048c22680ed0852270a01cc90718b207ac02d902d0072096c307403983de241c2028c5903d6016c81683c7065a) (ReplayFast.packedGroup 6 0x199c0cb41f9800631e40058c47069607e235dc3c7000631e40058c47026e31a40f383d718b2321c13b834b03f2207447c883514da000c63c800b188e04dc6348c870696316413b81f9103a23e40f382e70f92313a189c0ab0bdd04de0fa8313026e239c6434137826e0b1c62c8c87062621dc0fc881d11f220d409b82d5211a002c62381e705a6098404d8c1c862704dc0018c790016311c1e383d718b2321c1a5827f03f2207447c883516a104de47589071372302c0058c47169e068c643829904fe327462c83e10916413c48389b918160c4c0018c790016311c0f380a3190e03441a5802f00a2325c32486bb026d241e183890692830b141dc8c58927f07e4643490799260c4c0018c790016311c643834b0882298a475cc930626000c63c81f510ee321c22088e703f2207447c8829060e29cc1e5813718b1239e00588e7188d23762ea87450eed21960f3886510d223e447088291046083c1068607000207fa43bc00318f2002c623835106a630ac650887583ea415205bc69b016d1f3664f8c1d08071a6c203432783ea0cb2189c403189e0b3c60e832718b2026c2018c4f000631e40058c47190e0d2c166831283f3002c62381e703f10c4e13a800b188e079c64983cb04ba20e441a88ef11f2208418981fb1816190c15a8c9c88070c9c62c8275000631e40058c4708060b4c60e86090696321a304c06103ce182410886070c1607ec48384068c13079c414882b11f223ec40e883703f6182420344038016311c13a81e719260dac643834b0f9a23e440e81f983f6100c0fc86431942183c64e484780da16ca204c8e110ed101e04d8260816f199c05b4327854e302c6438275055232743c9800b188e079c321803b000631e4643834b040220844778875203210220cbc1e7041d04de16282c7189e41fc6494003832e24fc0018379189e0ddc6498365032e002c62381e7026e30ac4ee803f064e316420382cb0592327c60e866700c21f4e10a86bb905223e440e81fe880f002c623863f11d50c9e0058c47185600fc64381e704fe1f3447c881d108d04de643800306f2313c1bb8c9306ca065c0058c4703ce04dc193827505520ad462c8c0b0f9a23e41894327826e321c3e9800b188e2d3c1938c970d76316413f8b4f032e1f4c09b8327192e1aec62c800306f2313c1bb8c93190e0d940058c4703ce1f3447c881d080e211e53488ea880f002c2038c468d7719541ef83e10d4623b43644327990e000c1bc8c4f06ee324c1b2800b188e079c3248043064e316413f86bb103a23e43e6c829106a211a35dc00b188a311a1dcc00b188e09fc0f387cd12820972193c00306f2313c1b28197064e26e482643278016311c021864903ce0b2c1648c9f183a199c0308215105223e440e81fc826f321c0018379189e0ddc64987d3064e0d940cb800b188e079c64e8643053204dc40e882111f223bc414883511ba412c4238c0b18b240541dc8c970a4213e453c8a6705960fec64f86950d750ee602a902507720562812cc870016311c64e82990b0a32841ac9024a02b002c62381e700060d946438c9d053204dc40e88f9106a0de46278377192620a44238c5904ce1f4a512c60b0429101e01d904c826f321c0058c470532190c0f3904b181600ec0fe40038016311c2038c9d00060a646434003990e002c6238003181600ec2038c9d026e402465086470fa60f1c0f390150f2e2892001c407193a002c62381372012328432387d3078e079c64390150f2e28942038c9d032e409c1538c590d3204dc8048ca1190e40540058c470c8e1f4c1e381e70006098c41c88ef104207ea813c407193a04dc8048ca1190e4054812c79714d5241e82d881c880f1f4c48381a3080d40260fa870b0661241e09b880383ea1c441984407832e002c6238b4f080e13c4476848b192e302c3248043100626e448348939192224a4dcc00b188e0a5c64349078016311c0f380bd13721faa401c099012e31641648c1c880f04dc3e983c7032e002c62381e7100609d415482b5190e3164605803b0132241c13186932002326c534882111de21d48048407202b07d40058c4706b2423c19850098d82194c3c88ca0a003192c36049078016311c01d883911de2084534890719353f96814881c96a3002c62381e705aa29b6846825e94d3002c12d8c46944b080441088ef10ea101a401c13703ea0cc40a5c61b0c521b2209bc1370296321c13a87d30016311c5a7829704fe0a646058c59193a0f84363848b8a1e17ba0a5c00b026630ac3e9832b026e04a40158015078e065c0fa8c8713ba289464e848b1942194c0058c47007e079c39687330ed615d464d814b0c7e200c10088c91049122e0058c47007e079c32382011042208c47788e110ea20040a58147080215d42bb848b02ea10fc64b869f078a195424486350ba2091c24a84da944b04cc00589dd190e30ac3e983c7188e079c81b882111de21d48438133001627746158129032e28945348175060e0f12534c00b188e079c81b882311c2200401f8146944b1dac3778c9a937323bc41081fc9283026c64f82d71839122e5a785750aee325c32a848a927f117461b47d3832e1f4c475c247193521ee326872c8fa7321c43d81f5001623ac197832d0e1604cc6508c2b13ba1d6c3e948eb8016311c31f887b06ca0de4627866511d6))) (q (q (ReplayFast.packedGroup 6 0x233e02280d090bf240c42f48bd8b9e180a45ac6d1113122be48188bd0b3922663a5874f0c69221e2e585fe90f3238c457487780f60602439c73b073a3fb23e4c4dd085e0f9c1f483290f91219e2cc817a90c301ec0bd481b9112206a429ce251c720d4c6f3485191ea2182404c8f51011213e3a387430c6910b621681cc909b1e1c3c28634909715c43c287128b1715b42c5483b8c961b0a2c3c56d0b0d20de0f0860285cf1a74173432d82660cb241ac3bd02f920b60ae8610905319ec1cb877890431b44369863490230c547af480d87360dca3e9c3a50fa5111e2dd856b088d201e46588868fa715ac2dd815d028605f44028807120623fc40888b50382176c2be44318b9a10c23e8c155036d1f2e0c0834d02f51f2613886348ef708941ca443183c6180a002c43100091dce0cd877f0bf6058418a841907aa21b447f88130381053e0a9814f005918462fd840f033607021b0c31506c1183e25b84ed916a112e47f8898888f15f40be8421916a23fc40343b98cd61ea2192c0d502050c7e2b687291ffe18d218bc8cb1031097e40889031101085627685ee83fb171c3ba41f9808607f209bc5c50b1102de23e8588801b020441488f90fbd00163c487510f55000e0058c47000a31a43e58215000a31a40018c730016311c0f381f9026e0c5c627893f103a23e441a884d016e0c94006812d0ee60c7c61540b7826e0014634800b188e02dc64d893f103a23e441a8317189e08540f3861104be420c62c431f98b20b6c60e80ed20990c66465880c816f04dc10a800518d202dc649800318e60c6463c8367088e24fc40e881f11f223ec43c8867119e108218cc137062e08d46274137800631cc0058137188d07e60028c69016e324c22581f8862f002c623800318e602dc649836d042a079c49f881d11f220a4426820d00120c7a0fcc00518d202dc649800318e6002c6238317183a07e462782e90fa107e61b68303109623bc3e981f8862f001463480b71926000c639800b188e079c18b8c4f06da0184181906904190c5e10a800518d2002c62386eb193e0b7462c809b0ee620dc47d8849000a0c0c63442e78c961b1210ac0b70403324c00187c918e5001605b8c93000631cc0058c4703ce080465083470c8e1c1417383cf18b20b2416282cb183a313c64f806106da199c10a8829105623e447d881d109e0c8c00281fe85cf000c639820119421c140058c47068e02dc64981e7063231641738c4f059e0c5c60e809b04ca20e4477885106420d9c30742e7863231640018c7304023284382800b188e0d1c05b8c9303ce0db4190885311c220bc41d83b9183a0b5c64f869b0cce0b9a1dcc09b00c228941324319800631cc1008ca10e0a002c6238347016e324c0f382c9058a0b2c60e8c4f193e0db403086670642414c10a42018016311c18c82010c6e190c64e83b9055241f21dcc319040202dc649800318e6002c6238c590ef630741678c4f07720db441c88ef0fa50ee605b8c93000631cc1e783b9190d1f4e30381e7105a083a3bdc0b70ef6002c6238319040218fc64d80d304660bda3bdc3190402181c05b8c93000631cc0058c4703ce0b2c16882d718b2313c60e83cf06da018404d821510fa099218cc0b71926000c639800b188e079c349860b062e313c1b6877b193e0b2c16b831918b2307464e83cf00c2026c3298215105623ec41b825d0f9b09d4361477b800631cc05b8c930ef61f261e48c868ef7002c62381e7062e313c305800318e602dc649836d0d3631641648c1d00c2085441588fb109e184409b8320862f0b14168908d18b1080605b8c93000631cc100831706da0d9c627860f845e31e218bc0b71926000c639800b188e079c18b8c9f05960b4416b8c59189e30741e780610136099441c88ef105a083218bc6670cc6313c1198c9a8403080464e8319062e327a18cc0b71926000c639800b188e079c16582d105ae31646278c1d06320db40308839208a085218cc1e7079e0a0c838431784021b7464e42018c1e02dc649800318e6002c62381e7190e0cfc100827f18b20b241628c1d189e01841b687d28403000c639800b188e0cfc05b8c930792079c100881d11f220a441a825f1282316462782c906da21cc60e42e7842a001c13240b7800631cc0058c4703ce02dc62782cd05b20b9c1728c6918b2327c60e8277080620e44778821127e0d141a383391856328463c83170c6e192431f8c97193616143b58734862f000c639800b188e24fc1a38ca103ce07f43078fea816f02dc64341f983ce208441681fd0002083205bc1f918b2000c639800b188e0cfc13f81f9016e31620fcc00318e6002c62382c705c231a464f8667210a20a447c881d0f96000c639800b188e24fc09bc33f190d02de49f881d11f2002c62380b70c1241ba001c003001604dc1268317192607e443b8319127e207447c88350016311c0f382d905ce0b943e68c58863304dc634800b0f96311a18bc00318f204dc634844703f207d418b8c5905b60b7460e831918161aec7f5431983f221dc0058c47026e0c6463446bb8d46028c1578272862f04dc63481f910ee002c6238277127e207447c88350d760ba460e8317190d1aee3e88c6886330a34076893f06060c6440f41f9800631e40058c47026e31a41e386bb1926111c643834b05161dec0fc419786d6) (ReplayFast.packedGroup 6 0x1ee45624abf95762afc3d98abc995732ac60880f71a7941c60d19070a12f12040ab81368f97057c38f87caa05740ac1de8a7ca12b02a401650898d464222849d0530a591f2e1cd844682f705ec3e5818106760f52848c17d06e6217c402508f88de17ba251c4a30ec5423680f8a7ca11719ac42650878f561ebc49f87790f0e1e14335864d0c69421642687a8a107195c840c04f11c91a36343868d0c6941fe10c824ca0fb194c83cc69d0c6941de183845ea0e31e241f345dd81aa1774295506f8d1e1de2836c27107d141ae06a81be94f3066c53c5069912a209a276c4ed0b9e180c0ef84eca0c31ea43d586cd0816418429650658af23fcc28144fd8be213f47f98578a0c322c440d81c294ff29fc0df505d9a260d4c67050598c461cb282bc7090e5940de3c487b09fdb124c29c47138e861c4a293c05109090386247852681bb0374070802c988f1d143d4408d811a06525a8c3290e252a0e3458634950319748174a7f8b3214a253ec419033607022eec5dd037d29ee34e86c48c1f11cc2f8860f0af529e620e889a94ef170c30148c79012231a539c09f01a113b654084ed14fd23e624780d511f2231a276c4ed201923e640c84b490cf050c47c8a628d2f12dc25a857710cd185634b861494df172c3014a638be6050c38f857c944f17a428f4a258e921de24f8c04b012526ee347868b090d13b65408a7f03b213b2468c7890f5513b64f88c47137629bc53b807b150240dc2fe8a2702ba289453d855b14f21b1c35985f50f6a2a0c3a284ed14fa15b45318b5114e60fd464588d10126126c03385b296a3068c3c48fec89db29e44f88a770b7e311c4dd807b206e17f42a1857508e62d4433d868b09da120c38a8c9904961dd2512c9f102ba29bc53b85bf188e26ec03d8a81206e17f42a1848f01aa231c5128819101212d4414818094df2a0453f81d90d1e40dc2ae8a7b0ac229e42708a810bea1acc36385fd0a86311c4dd89f1144e057406a8a250ef21dc45a883bb14fa1c9c53787b515061e2482a4a6f94c629bc5408a73065e0c541fa8f66a0ab1eac3d4840b0d9a0714295905390f2205a5a8c9f116a21de2827c143088d413602580450a41412e2108178a09309bc1f448a3814203422cec4fd11461672820c3e10bdd40fe0238092a06f2a0480c8a7f8f7e29fa81ac0450a3513b625b84ed0af113a606184e8918f205445688c6a0670114068801b012540b60af839b030113a6274851aa057057c1d18180a04f194c361502589ce17ba465c171119540662e685fea02b11cc2bd84fb1fe7228c45b4fed8f5214bc2f749dd8be211cc4ee857a988f3fac623444b8966112c27d4feb8b9a20da7f1c169005923862e8868f11c213625a7c659090d1cd627285388e5f1cd430d872e94d3078430249038bba14a247fc169027118563ea86148923124430a48fb8c9e121a47cc42102f523d610e906491df170c2ff48e380ae1974472452789c2149a470c5ad0eed237e2d6877891b7141c2f748d1808e012c2c448cd80d616ca465c16b005923262a386b309f6149c2c9889e863f1c9c18f48c78bee2d3a462c64511bd1f4e2fd87d291130d6c53441f98c9207e23edc1f30fb5101e0f48406838717ec0e1420d83d20832191c1ed06450c860f68320842307a4108420f83d2083a130c1eb04c109760f5825c84c707ac131426583d6099223bc46708ed11e6233847888f7119c23d457f8ad615fa0fdc1e703f514a62fb85288afb15ac2be45798ad615e20e3c5fb038d06fe2fd81be838b17ec0e2479f8bf21e7a296c5f70a59149e2fb85268a5717dc29541ff83ce07fa42ec88910b9178646585e08f9f232c3e7400f91de003a460c8fb1181230e47d9090911b23ec44647ff91f61ffa40fc8fb103d228e47188a28ff3238c3fc489791ea225a42cc8f510b122fe47f88be90af23fc42b484191fe2102435c90310d521fe43f88da912b21fc44a4491919212423f8c8c90fe11f8e46487e290d32384434480191c220023e3c8f90f8d185646886149183233430a45e1918e178245fc8c50bc11676460859c912f22fc2ce47cf91861672248c8970921003e3e7800e99431994109c1e9042507060b085fb0381327e385813506f60cc2216c1d708590cb60fa832c826f15b409b4c9d80824182201c1eb0805326e32d8b2a992f07d481f43e583ea0f92241c46b0905122623584888e2715c438941398ae604e22c6c56d0b1916262b6858889df11bc277448588d61212243c46b090d127e236849e84e707cc139433383ea0cca19ac1f506690cc60fa8330865f07d4197490183ea3f8a425c5cb12011d2e3a5884a8d7707cc35d4c7383e640d2627c5cb1fe5311e53f87bf150130ae025851a96a31dc438a8397088e050c5314b4f837e17742944a6d803a05621dcc74f077129a61aa835d1d0928963a287b5150524062b08600914b232c45248a191522402225c44b1141277627684b2937313944a0c55b0a31226e2fd815d0381206647a889a900f206440384548af715ac2bd493f8e8a1dd23eac00f11921f5244ec89d101522e62ab8f469153232c45c47fb91121fea3fbc8090fed164e48188a8830719ac36c41798306164c0bc48859012221205bc56d016d241e2d285b10ee923ae3a287aa871b13942f7438b871616c41c648e78ada4102436c8ff10d9)) (q (ReplayFast.packedGroup 6 0x347c74a82811e0921c64388285052e399a438ccfd04fe3392437c86f10e23a741498e8c90e30a2c1478f9890df39bc79e82991e5921ae43583cf07923c0a435cf97079a3c2a431c55b0bfd217e661827f197d21767488d1b051a3cc242cc29b1cbd20d633687548e9f1eb43d7874f10991f3e02980570b111f2e0d181ba8ee71dcc35a86b314cd1dce55b86b714d517060f1873c896f170433f807b0302227425b47638dae3fd239fc5c102f91cf653b80628e77068c0dc47398ca61cb234bc32f0e221c3c3d546698e5a19642c44615843619e2275c4eb005902de2e280b68bf31a8427745e1827200b22cec04d00a2162227ec19d0371138e3258250834f05a40e881cf02da069a259c8990f5d1246027909c88eb2134234c7ab116a1eb2223c5e90a3110b6314873086eb0fd43b94373a0d211da0d2c1a511fd05a60b481cc86c31f8c46c435f89c214aa031c1e300c50c6e0a1842c862f057c0ae8a2a862305b47f1417f867e36e20a2c8190eb612ca04ec5650c09018e1e08397077e05fc53687cb013a0c441af8145062e1cbc302854314de13c42dc81b7037a0664058852700c628d418d8a3080c702c4302854314de1cec2fd816100c6157c22385f10b7215ac23983610e322ae4247859c86c311cc4ff8fa709fa1e4c55c431b88e61c647d3879313fd018e20c81610bf617c42dc856b0e7629f440988151ff620644048851112e0dcc1ba80630cd207b418d836108e615e438c875b13fa271c03d869686c311a42f8856b156a1c643bf8e3f117e11d427084e309210c5e1af85b90ad61cec536860514de0c5c2fd816106c21c6455b8ab50ab62ae453e848f20350d861b08a6f088f1efc55a43618b721cec1cb908d11e219fc3b143178f7e28d20a2c3b7077e0f040bf87cb013a0c441af8a210e3a0c5418b81430e5e051218bc71d06be16e4536872f0bc217c41b084730af222cc42f831713de05842234317862a288418b45e18c0a0c5438e85b90ad629b451085e1062e1cec4f78a190bf6058420c855b10e6286c431848f0f9d178653787bf142d0d8618a871d144229bc18b8a1686bf2884397835f0e3a1efc1b045b58286427a1b0c85d14150d7e3df8aa086231f2c04e817f14420f041db831106be1cbc1b087bf15790d865108315036e06f40cf80c5018e0c9c1b086c7150e2cd41f986b71ecd0c4604e87cb02fe29b451083c1076e0c445198a43062a1cbc52d83618e360c5e1fa81b71ed2067c19343118f96058404e873b02fe28841cb8a6f062e2bcc1888ab0862f180c2da809d0f9605fc51083bf062e271454f89f900f640aa18bc09d02fe288418b835f8f7e2bfa18bc7cb02c2027439d839706230c540cd841906e6218c18b81c0813b1f2c0bf8a6d14420f041df809d15762bf450e8a5914de180c59685b50622278c53e807b102a20248164311878202741cb83bf02fe29b43e58abb14422bf41af831116810d7e52c841903360c5450e90ab0e7e0dcc4318317113502761df83c102fe1f2c04e8ac10f6a17e4561409d94da28841cb872f013a050c2dd835f0e3e2c0439c8a5c86bf0e5c5108a6d10ba02720a2cdbf064e067c0db409d8ad642ac4918921141227b450f8315033610642fd85f30e3e1dfc1fa83d510de21c4435885910a20c5c2f088fd06c20d7c1b78373038e1e640a2813f0e7a1d0404e80610c8618523e5c3b7078220d456d83bf14062a540a1817f14da0e5c3e54835876e05fc41a86030b4606dc2f68abf08562b7255fc3b70f562b72536c19d036d20d60bf8a21076e20d43df8a969443068c0db49ff8be211cc83248358e3a05fc1e083bf076e1cbc41a885d140920d638e83bf076e20d44ff885d8286362a41ac71d07ea38e20bfc1e302fd111e20c8872885b17cc2234311862210b239cc19b0832058441a81c082ff05fc2fcc307085b10ac230432d95c20d820ebc1d714da10b20bfd0a102760f041df83b7072e05fc1968b01168a2cfc56f8a1f15820c5420d85bb0e7e057c848432d8f6a04ec1cb8ac31682288438f885c82ff1efc1df81e30c06172c2da83b70782428409d8abf0e5e0cb41cb87390bf21ee45a18a2315c62b14598815f062a2f340bf45f98e722b2c5828a0b15ea2bfc0af85f902fd1ce639d873915c529b62d2860291e723cc80a8a6d1dc60a5c677501584ee0a341458cf494db09fc1408d0091e723cc7368cd5050a3962479c8f319a60a4472f49dd84ee0a3c1458f0491ef09fc1418f3491e709ec13c8cda9177004453647dd80a6129e32d88e48947004c011815882ff15ac25188b311763fec45787dd11e605fc25387628b1f0154817457f8be213844ee86ef2029128e2b5858f0afe42b40bf88050fba22bc47b84a2a15b129425788af11e21d8a855c16102be27b2854c4cf097e16ca84dc66f0cda16ca711c65b0e612b763dc8adc9bc7388c84d83431bc5427632b82b711c9388e71c909d1c451f2e5018adb0f962b7a853c4730af542860f190a0a14b1c3c48050a38e162402850c425060e11823e5c5f30e3e1f2c223815d1475427e2f987ca84bb026c12e509d867e37c26f1c3591bc5426e70e83471bcd426613383e884db09b431a4b03809a0562570c8a910b521762dd8a631176217457083610f6a2c0a1b0c3f506c12b863da8ae0957f2afc38e871b0f722d0a55fcabf0e32) (ReplayFast.packedGroup 6 0x177a10ec21d00e944960fa81f1072928fe20b8a3ea24707d40f983e2a24310d47fa511f8caa194c2c341bf9162206c0df511d8caa1b0a88dc6210d8530ae2f58c2b1ff9446631686c2908f01c4423511780ca00b2502c15d02c2281288ac03503fd43de57a90f715ed444e2898526a1df43bc0e151118ea210e43d5510f814213ba2bcc4730af203862a280e0a1d72084875510d842e1d4421c839295b722ec81f48b7819e06e21d5c15d06350e9e29985b287430e841d383ab13e916e620f8ada8af322dc2dc85f10af1404e80985eea20b03542709104a2170aac859510984ea228a883c6550905419621790648a53138406a85288fd741143f550f1842e0942453c555016a229c8785105838a414c29450138f12404c1f491038d5a13ba294c5490a5144062d487a8a1ff170c2c545538aa60412453c1010ff6229a87ec3a907462a4287dd01500a2135287cc7f302012d3e2e1859d169d43de2398afea1eb030446550f38efa1eb2878c555016a1adc28050efa0420402876c30509d916562fd8594a1d71d443d4459589c203542a49091037e165445f8812a1d3192c34850e7967e017c00650e584320942871c5eb037522de43c88b6a1c317b40dd50598c2e416286fcf8106ae3a2a504ca091d0a3d641a28dc0a1bb1874317872c9de318bc315846f1de1436e30e86250d2143667b5814e9503015c54050d780a642d286ac1330665434e7dc8f5705163ac25a7c5c30b162d3c7fd50d1836617ba853c6b705fe02d468545d98d4609ca281c1ef03e60ae227fc4ff0bb2140a78dcf2106823c6a213c427214e180a47dc4c511f53f9e32e8fe6a19f068c3c483e8a19b1a8c36050cb80a60562864c7090f1d431e24b808909b1431630c86290e591ce685b8738a18738ac6c4817718710e2e15986c682d70e2c1c9816b0665088e1118392a1830a9c85950bf8cb242f6028902ea16342dc858438982ba41aa1c3c389070e16ca85dc7510f5d0ad615a86c6a17331cc05185ef0f0e09ca85bc61b0c521b0285ac65711c942ce05180d0843f087c12a509991ce4262858c6530e5542be13382ee8cd319a42c5505581aa4152856c0e3005942ae32e9080939f168c82341cf939e035457d416d833a07340e7809f02d9429e2d188d08b1f19542c750a18cb61cb2809c78920260fa284fc3f71f31427682b872d06520f9a84cd0670b192b362d185a51b1528fe209840f159928de51b8a3f1491424627080d5037e414c294508d86660e520abc15102ae00b2843c3ed07e20fbc5354b03836e2c0c0dc507b9cee23dc775471b886a1e248324719a0f61c6c38c8aa8a0f72ab438e8b20a0d32f045f886e717ed41960d190989a9f359c6a4827f1a9d3dae0d080c103713bce7798f0d1ed60f347cc4ef3a0ca3c141e48ef2a0cb0f3c1e58f66a05b09cc30c88e491ff11b42b785b28b930b4416687b082ab23fc2e48b4f02a9058e0b18138a0573cbc73882991e85406e2d4857106660e4280bcf2f1e7215dc6d74a3f881e28fa80ac4db09aa193c817460f8aa219fc307501184de099c068415582aa162a216c61908593c9e2f890a682db05b4097802c947f10342088a3e92473c9c491431b8e3e0c6a433c5bb10cd183e2db860e9c971a8c7254abb882a2aea4e0c33d13810dc61aa837091ef09dc47b45df8cb2177a49fc5cd127d298e2dd8a6283f3079c0fc4ffb8b861622275c1df1179126e29f853d093613aa7f1c1e12021232627085f511913f5e78a8f4904f23eaa7eacfd51fae0d3c1ac8e889faf3df47dc83531d29250e4a189470d6e263a7eacf911d620d2c7dc4f3d836621624a1c6b30d6a250a4a0c46b08de2502792c5c30b0d036e237846d0abe036c29d4ef18f1e17ba737cfd51e8e1b847eb4873913a21ca72dc1f710b20a6443843db87b617ba47fc5c911fd17562e3858882cf17542b7846d0e92059c2d94e4b85521b1271fc6c307ee1ad478247db81461f6a71cca030d821a7c3d44db98abe29a26c5c217085e0e4a2efc58509110f4e21a88d087a30f4c2ef83d095071a1454146a58cd61a9431a4cf18b9a1d148434cd78022006c0684bcd80a2195483d4b4183ea07cc1f54b3f83d2405a596cfe503fd2bf60f982730c5600b2570cae103fd2bce41287e300f92b863f1882495bb01a403282f095632ac452a4adb883a2b1a561c05d01012afe075805d00f92af67f28a668e43191c3828720946f105c20a8411146d2aee20f841b14812ade02f8a5a956310645784a9f8e0a0c8254ac36b041d2a1e02f821294cf018452dc6670421296635e86349487027c0734a3380c228c6332821094570194073459b807610121b8c34d06a23a621b7c3710b360dba50ec4c720cd285e44a87e4941328246da83571cf528261a0833f1b21280e34e86c093ff1334327804b091127e632586530ee127b606781ba938b3404736829b1e69270638289c092473e2c79286f31f1124867278e1b0de6392a47fc1550b1123f6250869091e323c47818e9304ee3cca478c8f104f20a2c73248f19cea09fc77448b5916a3a4c68e828d1e6522d645a8d090516338a45ac297052239d2459c8b3116a3bc414b8cf0916b09fc1408d0e9167396c73e828519ad227644e8e910502346a44ec28504fe3382439cf0119f20a5c731485990e6216467a828319b52166144885890e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac48958ddf1982331c11c823d1c0e380461784af1bfe2a1c706834f0ebe06b45594ccb8ca24202660ccc1198f37f41498e00998344ac11d8dde912332740208577112105562638155012532ee0048146950f09d43ee865b094e42040178057009232ec8d791c5047a089c11c8cc11c12362471e91b91c92430c6fd81eb0132119c332805f01061f7c81487c7150e04b41b2903b1c4133061448d811c06381c6ff8df3095e18e40bb805f112a1f940414cbb997646b46688ccb17fa08f411382390c82333c6608cc7095e017c0bb80830fc2223435b84769c5338a46648cc3050e33428e4cddf1bde0a1c6f348e780a2121c473902ea38f471c895c2992255471e704827f1c69471661c8289185d470e2d68770a38347046ef82971c01470614282811bcd0d863408361010546fe3ef91bda0522cfa8ddc239035946e672484af1c79393670382851c6538a67148e09050a38d2714c29d051238023adc75b1c5a1d84726475b8eba1d6c71451b784f638028daccc904f2330a448c891029946ce2508092a3631c4419948c58aee01043828349118946be8d78295051237f28d7ce0904f638628d6ccc519a209f46614885910a11520aac155090941be2e88749077641ba8d5c48f0a9a14b25f9c6e10de62fca8d4c74511a141061ef9040a34f1c9c394882084bf115412f882c8d4f01ec3eb8453020513be35384ee88c710c40f18dc7147e118a6e3c1e314ed35ee30b866b0e661dc26b8c5a5230d182e31e8dc6800f199c34d8006880f40a482d90230c16101a60ecc1d1ae5308e6bd8d71095e308a60ecc1d095e35b262ccf0f095e3162604c0371811469621d80e50f6217a42f685410b5e074a2e9c0910ba50c4e63986a3062609ca564c413081e2b228d1c3f107da2b02516d1a1146a0fc451651a187da0fec523519f8d32029a8cec5710665223e66280eb186101fe44a87e500fd02f644780bca337443c2f751998512396288dc6172235465e38c8b25163e1c7c5555195898201ac24f51158c8e44526c8cd9121bf175c7d486db1f5536467d68fb30de23eda47bcd9113ba23dc7714d919cda3a5413e8e5e9113364444490de9cf70d6473d5193868606428c8d191067a0d4c73e51919d0a0d1c7ac5135806618ec257857708f244d4340518d806a2a1c7f28c4493cb279475386411d41279632486431f99278e0f0860082db01340b649d393c6463421889d293c7278c3df89e4a31f078c231518d8f8627928c5d0250c6914f62ad853ca31317348c3c1d90c0546163118732a30705bc0e64185830a04bc0ac483d833607023eac7d5107946062e687450ee107061cc8807038145fe32581ac814f029c203517d8e8a1eba8bdc64f091145e627984ab08ed45de2628482a17b192c3e646c584ea1b12741c64f2179098e34c8262957b2af40ff4dbf8a8215a2438ce8310e245dc1ac833f1b7d3a0e8bc8e831d320d2473e4e8386820d6c74151799b1e364c1a18d98a2ef21c46db83471ba921c61ae8357068a3da242cc85910e20a741438cd2a2eb45d401f80431b9545d66c980411d1d45ce323835d007e07fa8b8c09b0806035c3f8883ca1f318fc0ff40078422001c130504b8bda074a43bc16103891f5e2df88768bbb03542ee90f88e47412c7934149825a15dc38281490fae1c8a8b7c149112211ea8b6c12d028d45ae0ee8152a2d3009c00c80d0804b009400b80d08ecb19343b2872c942f285c23b51678a220afa8b2c70b065d458e0f08a7682db06d40b6514980ba00c40758080a27b18f459f901388ee223441549c5938a45227aec78920253a2e3558272832306447418f6906963d720c8c1911d320ce47c04191866e0cfc7454153832206540a985ab02ca44f28b0c19d211d457e3a483bb1b15457639985d50e5927168ae89c505160a3468f49c5a2ba342c14b89c4a2bb0a6414d828f1a0145268ae914919aa0a744e25149852645228aece7719ca0a4474a43a1887e0e844fd515b8b26407c53f51598ada15c439941cd83b207328abc629066518e6018863909f2371e25784769b2337046e383591b2145563a886d708721eba875c84d21d544ce344868310992bee57d841d081e2c7257dcae9082e2bea88ec6cf15e117762c9901f2265070e06a901f0b26070c20587af0d9a177251fc063078928de51f8a3696a31d345a84f278b6e3c9a25bc557096d15fe2a5857ea08f411c3bc4fc7a23a146a3cfc5970f3d3f16385873291bf168446f452b9f8e3f1436d8fc2837f03540df852aa2a7068c4f651518376144c2c4514f874a0e6c569514d8e8a0f4a81bc435206d452e32d8732a2930a5466d51478e8e1de28a2c02b003205628a1c133219516662c28598a283194c399513f8f161e3454184dd0e8e1dda65bccb701ee355a481c5730ae20cc22ccd0270a3d070e2c9901f01aa07140e18599120543f60ae81c4873b43f44fb839d1401442e027910aa11f15bc847513d9ffa17ba1f9c3f315dd44ee30e862f0e6114f6272853c9123200444850ad8436093a06fc0df215944e62f581b10a3d44de2d68074a26b223446b513381aa17762ee85990a5930ae61581baa26301ec0014a7f81aa29fa824d0e30a35016e02d904900591dee217877aa25f085c126512d8caa40ba5a0c1a3168144ae1418e00a25300d432181fea24f190c0fd45df80aa) (ReplayFast.packedGroup 6 0x257e2578478928300dc89e457f891e15fa3ddc0430f7524f60188abe927319048bc4721868e1c82492c573124924863248920926b0ab4844483b8d3a20ea499c0771811082632282088ecb1c1c3b240db81b6059a056c0ad220524be4a08166914f0bfc453457f8b6e15fa492c5ab20351dee3a9877a8b73105c2dc4921808611ea3c1c6170c461d1c3c14225844a0e4a48dc78b16a1244e4e2890f85860702484c1770105232604c80bc8f7719241b981f88eb731f436e8c7e8e3b0934127808b0d21189678f8e77068a36ca296c9210a5a1b843738e488a5b386436d8e1689db190c55e43ad90ca0eb2235c4a1093d075e36b91a482cf11ac27581670eae258c0eb81e309d911ae0eb81670a5a260423589788a5b075c0b389790f121eea0ebc1d702ce1efc4b4446b8f120efe3d98984811b0efc046416788d610c429681d702ce24bc312893d12661edc49c416782ce1c74464875b0c4a2612464c1670eb622163da89808eb710c4235471d82ce11ac0eb843112bd059e23581d70e3a22143de875b12da059c48d85cd119220dc48448c98e9203542a7830103861fcc081807b20de2582442c52d08d6075c3ad888512d21edc4b648858b9a1d1427588848eb711ac8a689888c4b1e244bc454b91c23862296d18908d7075c4b2846b03c6258c27584ed834600ac581446b83ae25944bc8789134a26843db897c83af13ac48781e30eb614b438e8019004e0084492846b1096261c27681d7126a0274489809301ce01ec06a8c1089db1c74296875b121e078c235884b130e152c1e3862b0c5e15bc31289a50db21e3c77886cf22c2066449a815d1c8a13b42b2891288d714b43ad890f12c626740f189a10e3a18ac30e898d0d821acc2358a6f21b6261c46484730dc63f424c8c7b313211d6e487852d0c5e18740f1896314de436c39585c10eb5264e7808ee70516398a487c90f0a5a1f0c4bac7c5134125c621d89299ae207323ddc7bb0f8226a248fcffb0fba3c92487c52d12fa1efc4c0490583360574848487983360e2242cc1c11cb62162353c1910d4e39ec8c846a783220d3c8c8452d89d61a9c2968431231224ca296c6a70e3a14b421889810336247c3bf85f50b2a3fac487459582ba1652296c19b0d4e1c7449480d5120a10c448f815d0a9e41ac40b88790ff2313c2964929920a17342188993121d241621889748a5b25c4247807b0a5a1bac081479f9036241440b88790d9e10743cf852c8d4f1a9c3e184eb1251264e2b285fe93131ef43e189a88d4f46243e18939105a205c3fc881510121c743de81750b9a406441b85431352245c3a286a7110a41bc4c446a782ba035435349798346423a38ec71d12f21f0c4cb494f834610f238ec9970e3a10c44ca81e3084e264a38ec71d129d264e3d9899a8e3b1c744c9843112c743742358f248e3b15d4015862f0666258c4cb83f514fa1c7427591448e3b10c42ba913b132a1c747c08dd506763da253ec57500c523fe2e688fe94eb471c8e44a718bca16ca22cc15d08b129ae839883a947f0d4c88a48c9891e11cc4644a298cb63f124f9ce4d199d26f60768bfc91a707a433388d2886f10dc8c1494780f6251a47cc5ef0a12228a406c5eb0a3116f60af831510190ede2e3858a83830edc0e085bd0f7e2a322dec7b9076d0f4603d85bd02ba23e43b088c6876f0edc1e844ed891e1b3c06a909320d50ede1db84310f7a13b24a3c3a507a921862df886087a3070454587b5151107060e084ed0f360edc1e848c781aa1534247815d118e1f5a4a2ca7d077a1f5a0e0c307038210ac8c744598b7e01ec47c43b78862116427685cd230e0edc3e18a28876f070449f85cd0e8a1de432684ed106e25143e18947137a1df4180840b07a610e45358a75076e29c24a2c7c312891166218845909d9182e82e8d30828b051445641e5806e182a046c1e501192216010802b02e623fa196c71f0286298c1cd832c907b0e7c44287d690231d142e891330ef11e0e39985c70d0a1de23bec74522fa422c3d54723808e05621eac1430e450ede1f6883c838307041db83bb07a9070627581c086df103440841c183821d041e0836e88b31f0c546436f8b9a13b48c384590f860dba22cc4ed0e8a234434b87c314e228a45358a75082611623a0c3c51b8e28fa22cd087102107060e083bf07860f5627683d18f861f1454441c1872e11641e083bb09da1f0c4f981c106df1ef454641c194e2057c53584ed081610ec21a8745145229d453e908703360c544098815102e0704436885110f20f541e88fef06de1df43c185970e821ea405386cd0dae1c042968a8488b3116454485c10f8a13b222ccdf300c6116453b4df389da0f143db87c108722a2a6c4c69d204d2386358912b11c24722660c51311f505ae85d875105a205aa470ccc111c20a1c35882751c5242ac7174d8182ee00cc041407f80ba00dc32084ab22f203cc03f4ccb8e1645720a4c5770c82052235cc2751995052609681490d7245ba660c8e104fa0a1c89586b12392383c11d823d044e30d47198df7150f12bc01b86b7227923868958ddf11c237fc7008293047237f2470d12b1bbe1ac4543912b1bbe38041498dfd047a381c6c0823b19820e5c70688e1069e1e5c3af8ac0841301041044d81a256377c663c27511c533068958ddf04ea33044718e029983)) (q (ReplayFast.packedGroup 6 0xaf43ee8b730066089c11c823d172a2e8c5d6805f0cca0ba45d484af12121f7c814821306ca0da481d8ba085d300044718b84857b00240008b850b52167c5d982bd044e08e411e8b9517462eb43bb863b0ebe3f9c5d68665168e017c2d3859f1752136401b84af0d02235446c90290fc6084c041839b15650af60008b85057a08e45d142bd80122d1c5b9803300022e142b68177044e08f45ca8bad00be199431d875f226a2ea482f84a106c10026000823b170900060008bad0b921bf45cf4001801200041258ba2841320944498c9c83f70d7455e4009968e00d40fb85c9173e0c2c41287e30c0e07ec5d680090b362db412882e90dce2ec2004c00903ee0ad420482bc83f72e7c01a830b103a40a40008ba303f6191c01a830b104a1f8c2cd8b6d0c0e224c004827500022e8c29b8235172a017c04080e901ee2dec5ad81b516e6082453e84f10a261eec5d4420980022e8c2628ba9041202ec5d941fb894207ea323c647176107ee01a830b104620fc0008ba30ada1c8c5d8866b0f3a07ec874806303ea1d5c3b58ba117660d1c39087c312991e7600481f705751c8e01a830b103a40a40008ba30c8f2adc11a8b948c0f167c2ff45c9860a0022204c56d094212bc5d48511220d0c2e004827500022e8c62286470c7e2ecc05d8bac860719ac0fd42b58ada181a12bc18d0e45073e257894080132e940e080090b3e269414b8b5b0bfe145415a410d85aa1eaa05dc5710ada19343b5873080132e7c5d2828b038100060008b95174a073c5cf844d051602ec004881f1092043418141fb8ae215bc3259078821b2e7c0868b6d05d21bac5d8410d81e208dc5a34009839e2e7c5d2828b001210140fd810d0c862eba05dc1cf173e2e9414581f701760aec0e040bb821a02ec5bd410d8ada010c01d8ba9179a2d6a05dc001172a095c5a38069039e2e7c0048ba505162eb431f81fb104a1fb40f8856f0ada15cc086804b0812131c8968bcd005a2eac2788b5b012a03ec05d410d84ae2d1c0e78b9f174a0a2c5d681f717520434105c2b9038104360008b9500d2073c5cf8009174a0a2c31f81fb104621a4022810d036a2dcc18584a1012605d4105430b839e2e7c0048ba5051618fc0fd8825112600045ca81f10ae215bc373820917622ecc33b907c84af073c1cb81f700ee095a0e7c001172a179c2f285e30b4e16a42d582d10b920b3c1668bb10a822db45d381d307d2203c185893d039e209c52441cf8f3a073a49ec5e70bca00045ca82cd07d22e9c5d285710ae60f241998ba0904f00045ca82d117620b343ce8ba6901f2e940008b95059a2e9c22085e70bca0fa42d582cf03a62db42d385e305a215045d885a90b92203c413879d14a9209e57d841d16f6149406a8bab023a2762407d11d15d11ba65d38441072e16a42d58ba1071e0f241b38ac68c0f128425784b11752444c5d5459b80ba03c40404409809615b424486550de62eba200c2bd0381082e3b0845307690006000800986962e92000c0010ada082c41287e30012192432186470c7e2ea45d78bb3175a2f344ff8b5b168e00ec02f8323010201f425081770bbe2dca004c00100120b4c105859b06d22e842b883650ae60cd45d283c71046102420040098416166c1b48ba10ae20d942b98335174a0f1c4118409001210065cf844d05161002004c20b00122ea40218b6d157a2ec416a80008b37082c40e90290002083c106866700c22ec41758b6c817f011c2b7856d0ae625240ac8a610312021c86c4009904a1f8c3f6800103ee15b40048b5b0076166c5d282970c0e2d1c02f83230102128424284f1017d181e2b689ff175a181c37d8baa8c0f15b426384850a220b040e0432381d60c8a2cdc001009601545a38b7300be05dc4cb893d064703dc5b682d3173d0026413887f104a1f8c2b680510b362eac1918bad13fe45ec5a384a1006a017c484800916e5166e028856d1982144c5d690bf090a19945d984a10ebe1a02191c56d179a1bc45d7420b8c0e18dc32391591765000610583970ada16a42d5839306460004415881f101e1924321863f17522ebc5d68bcd16b6166c13a86c7107614445d886e91755203e000882b103e16a41cb85ab04160e4c191860783fe00fc01d8b7316b600260da8b7a800316a41cb85ab04160e4c1918ba706d615b4004880f103a00046508213175a181c0ff8043006a2ea44ff8b46800315b4000805f03fe43e45a38649175a27fc5d4460d80c20832191c33912062e82004cba706d6083c5d3836b0c1a2a245d0832300120832544c5a9072e16ac105839312052a16022856f0ae6027c88b4a7d8ad2276c5d549a9934a2e4c1438b84934b0a6413f8bae933b2ddc0bb8b4c9337167c2f74997806a0d440bb8af303fd1fc629280d794ce20c43f880d6932b09e468f4987930e265467782871a01265614e82891dc5261e6858eeb050a3cd24bcc979051a0a5413d8e6692f325e4672827719f925e613e828f19a525b627c8be689ef13dc5f448898ada17ba43ec7bd0f862d12353c88910fa0dc46c983531ba906463539191032125a64b48ac10f862aaa4b4c7c50f7e2ab2353d1930d4d21f6444837106960d3c6cc43219056414419047e98cce4632130c69b156e21f413043db87ba0f6a3a6c74d0fd125961dd832e92c325847a886ef1ea9258636e86e31e9d) (ReplayFast.packedGroup 6 0xc1618281c0961f3b343778ece881b291c2068a3c86bf151c1af4b0387a6168c2ff48ad82ca065240bc6f31c8103fe40b87f901fd20663a289f91c711fee0d687430e65040e2ab85bf00f603540818458896b0354247854d20c1040e3718557091e46ac45688b110321fec25a86fd02052bee335877895e73df41478e8495931b947994ac18bd2146a55fc54102cd2ace35e826b057d0b0e28982c2952f07643024a9195222c3c59a84310f7e2cca1e8c54d07a12a463e18b34951f2a3c5488e93053a338a548c29905363472547cd331d5a0a5c7d84a8d815a0f6a545ceaf1f6e0cfc7b8403983e607d401c4a899ff6298628988ee949307d40f788709327264c530827f149129865308e908eab1c1c3aa4a7d9dd234241428f3294cb09ec1488f0294c3264c13c8e7294933c0413b8f30948b2914524827f051637f2524cde104f2377a522cde71c0209dc7074a3b88da11bc29c816693bb070447bc8f713ba28ec13c82931ccd28ee73b82871cb1277647b89dd053241ea4c3c987038127d60518272937f16848e149a58c922af24cac9a5132a36b24d2cf1b132b26541a6833b1e3926566d783371b55261e4c389a5137e09ec4ca49bf934a3c141488cfc934b0a4c14a827d19e9069e31187532119037606e81a68aa3154423984fe92f32384704484992f221224cbc9971b463bec1a48eee932f265c6d4833b1de9265e1aa833d1b4125b629b8474909321244b6829b233125b666a828319dd252632d908092830be407e80f1196d24f67248e3d0952390a133c267038124965378568921329dc483c4eb02b1200e1f1880307d123ce4798e251bce0d446c248f391e637941ab8d8291e70d2c1a68d7e90a7214c4798359069e3792479ce2d069637c246ac5e90f4a1502435c5cd10c521264bc8e771dd60a04685483f959228ec2068a44904f1b7c3768e18901f16a47ff884e8fdb190401e84768f771eec07a80fd18211eee61880f31a791e76140828517191e4e01890e68e7f45643b847238b8e16ca390c3810b6511d60b384750db11ba66418c57079e31c2259c7850f0e2084259464783e207cc177463b8f7e2c4231cc5c70c721ca43b8431587360c522b7c5a50ade241a31cc64f0c9a161a303c5ed0b8e07f43bc866b063d17261d4873e8b371d142e6893f0adf19343bc44f78b8619a2271c86b1ec91136207841315950ae615c844391e60702211c65709c510267e386c6871f15cc8ce437f887233c218ac3151eb107760ee896d17d90d9e327917686170c2c5f8432396f22fe42bb8be886172fe43af8bd485d30ab40e042bd8f2e2fd215ac3af10d220ba0eec4f509ed062e2b8856f20f902362f2910080131e5c5a64001974a00045c285e70bca15c42b685730b56167c04683e907d60cc41bb84230012062c0ee805302b2077c0ca41dd8bce15b42b9804902b206240dc418b974a15cc2b885e50bce02341f5833107d20ddc21181bb001300245cf8001170a12445d782e900022e140278009173e2e8c226856d0ae62d1c05f815916e605dc1a689f6817f16ac2cf8193036a0652046cba500122e7c2b885730b5216ac1998ba1011a2e9c22183c9017e10240c58ba3071e0cdc1b38a8e83172d1c0008b850ada09045d6859b056a018c57240bf811a15c42b98333174a00045c285e70ada0d840298159037207740c586e9174502362b88573066602341b280bf06162e8c1bf8b9516b600245cf8001170a090411f8bad168e03dc01882bc86172d6c5d08ba500022e142d485ab072e0cdc1c8832304562d1a05fcba1174a00045c285a90b56102405f8ba307220cdc11685c8817f00045c28491175e00245cf8241017d02362b8857306662e845d28001170a15b40468b5b009e181c19b834106862e8c5b9830b1765181e2b8857306662e840468b5b081200045c28ba50c0e2e8c12085c88c0f2e942048001170a12445d785c9045a2e541b48793152d17265a38009173e00045c28491175e0a4c5d682b50b3629941029159156a1e5c5d9459b8ada169c2cf84d909b6144c540440980122e7c0008b8509222ebc174c243017f1bcc5d6408d8ae215cc1998ba1174a00045c2808d168e08ac11f8b9517460da419b800901622e7c5d282910bce02fc0dd408d8ae215cc1998ba1174a00045c2808d172a0ba4114832286c3179c0dd432380122e7c07b807701622e940008b850bce2e8c22681bb03de17942f1856f0ada15cc2d5859f00a605640ca916b03b6270a174c001170a0cdc1148ba2811b00c40048b9f01ee2e9414880b10ae215cc1998ba1011a0da41748ba2861705641e18e2285d3002403b8001170a15b42d3859f05d20c2c540905f11c6459c26d430b975a199402f8ba9095e02043ef902904210ba60008241170902360008b85057a2eb4046824117450af602f8001170a15b465088310fc6020425084af20be2ea2046c009173e00045c2856d0ae616ac2cf844d066e29844df8a91040602340ac89f502ee2dca004c001170a15c42b98009168e0af41588b5b174a089c11c830d061e2e545d182e9066624945d086e9066e0da419189be85d300245a38001170a089c5ca805f047a2eb415e82b116b600c41598baf0bce17942b8856d0ae60fa41f5832306620d94650882b106222343f1863901022ea4250905e857b00245a38001170a))) (q (q (ReplayFast.packedGroup 6 0x59a080c2ff016a03542708101114e1fcc2ed915a961b09143bc4a638d1e46024ebc9d71615097e207825e93af275c85d8a1081c311cc2db848f01c11d8e21a876293d31ed455648af8f6a2c8227dc4e1091e1514457889f09f527660198bb0914327a44ec47998f322284531455380f6154a51bcb0d0f6a2c2a4f4c7bd0f8627a24f3c7c513cd288e3e18a22918f10e4234483d907a1efc3da8b26907b40d45944829918e20a422c441382ba104c41e45b9946e16e285dcb2516360f4452950ab9c1a284a854ca0f0f7e284281ac7b9164927c64f89034a12701ac805502190f2408419246158daa1852848c06700d6403a1b9c37303fd0c962a783248b2b17d40cd8594a11f2ab48a78a109577284c557839b15a927ee06a8a38873b0e744fd4ab181ee03f46924a7f9366274c4d589c30756275a2dcc5b915622b523cfca7f1651107e529841f15a5071e0cd879f038d29fe53f8a528b7316e455d8a38947b155c8984721882a105c51e438387061c82280c5f10a01420e6188e13095e385a5fdc0f501f62fea658c0f9196107360ec81cd0b4a180277dcefb210517860608ffd036a1782846c1a307d135366a682811a8941f683e8c0492bf00dc4af508ba0ba2cca062c0c7018942261a88f789c471b5c0b381f31c45421e32b86c0a10b04d419350839f52321c2578f9ea0fb315c1408c42a0f733a468e8c05039e346283ccf0305023a4a837c27b1a3541ae2e387270ee1253e0ce894e8e9f07cc16f874e855b1a8c15686570d91233e05188cea0c72e345db828d16c5340668080f91e61031606286c69a7b226469e41938b56064a830c017005205623cec0010f3a2d8a82ec65322fd3bf67498d1d05023c0a68bce8d1dfa0a0468b4e09a38233225fac7072141261e5fa8e0918c505264c38148a07716c489b50319ace09f46a64e099c123cc2667cccf1c1d233603388cc8063017c018410d8e8a043462350259ffe19cc3d086d8a037315c64582891809404e5cb8bcf06d22f124cec99d179d3fbe7d88fe78dba3eca7e3c6e30dde3eda7b8c5d50e653da677b8f7d05063a127b1c3531f5d3c6e1e391649e0f3a5c1418f069df73bec7d084b119093bee25484ab19113bd616582c09cb339647d84ef19886322c1418c569ddf36dc73e833b1b2536de19c83511b6d061e097818702b138b67168faa9cf73bf474682831f3139de6b38cb30536351272dc29b1a2d38a67148ece9cb33a4c1418f0290b335141418d4c8e4715b439142c185822162726cfab1d220a6c68d4e2d9e020a0c7484e299ca637ce1418eb49b0b19446f940cfa01a013c0678d850f4a33c412084a72301388e17084689c4306c47ff8da29c1b1ed43de8a10817b13e405e458d826e3fc42c6414982923402704c0f31aa137fe3b485b29be71b5c0b381f305c21df26f8ca770e6535ee31186731af537564ea87bf13ad371e06281c09b5b14bc22f4dab9ec63a441a28dcc93b327643da89d69b531e0c0d649c993ae270c4e485b51355117e0da915922ba1c245f643c18782117a188c3110395074e18881d29b47443c5f64da181fa03dc68d4d998e1a16ca6aecd451aba0d1469d4bf597ea321c07a8c18999f333c69f4d85809e033c0d888f89b071c241ee88aa944b0eec51240b9812e02e26bfc1d70b42218a672c0e719ca40c204ec1e1013935c610d884c806300c40404d3d8cf24212135c26b0381342e7698ec90aee366a67eca81098a23ba4c3ccfd180a03b460c42bf857e261a67ec0f101ee32ca677c19f02b1339603680e699ab10e485d4cd397be2f5c2bb8b76800f416c0034ccf81e230d2660c28f1f6132ae2508568994306d453b4c458cc6199c7664c11819e0702604c2db1d9d2ff6250848697eb03f40788d6297db06c42f74bb383e613747454bb182ee45b25d7cdd1036a38d205cc03101d602e23f5c6490086017c255901314b502e653387eb01712eb626290669757101c40e81f8817b00f405e8476975301140dd4ba784ea0342526ca4d0d66294a5d2c4e10bf529fe20e841715dd22fe30d906291571aac3c745fb8bf622fc40988ab14fd2e8e4708e3497430a346f34b9f9a223a141408ef694b338d452c8de6844b1d4c1124a198d6a1adc50c4b959d2a0ce47b34adf8d6a1adc5894abf9d2e34841408f0686bf1b3c1af426d89ba09b22bcc6b31621081610281c08293318c0758d50808301040a4414584ea09dc13d8de721063322070c579028a0382348d0a90d2128ee35882a091a7234c41949bd8c9207fa136c26d07d1126e51d849a92bf18f44af425b806a096a3f6c4f90fd915be2d8856e927300dc49c490580a233020b5c00502d5016e891805a8f3f1e043cf454d8a922412231c4eb08c511662a68458911f32ac44780f11379238e06a90ee8967238c48f439f943e0e7c56f430f861e0702237c46d08de2afa234c4b308d12e163de8ac49137226c1d2880696f7171c3b84ae388262b8a5b9c6b703812db626e918a96b71d1c42784dd20492d462b6911f20e92d1e0f881f305d92d1683986c2966b1d242e6877494b30a6c66449dd8cea401a0ebc55b0e6907463e189e682d31afc52c40dd887607440b4816701b9074621d81d701ca16c40e848498a1217ba229c4531c490aee15d89dc88032124200445388a6383a410c6d702ce2082599c84d188d) (ReplayFast.packedGroup 6 0xa6414e8ce088af115c7498cc11e65115e22b828b05323d3a22bcead052639d2221c2871dc910de74c8eb1052639e220dcf211e560d647354417882e3d8c748441786960d3c75544158ca63f12209c01922361b0c316869d16651046734829719fd0f2e05581b8877f3a9c14b8d2c873332fc52c43819c620a74666401f8d6a007a1b7c4af0f25070e3148f71218905ce0b981c31eb60d247c841c382e60d5419d8f7283230b6c08f41739bba36f419e8dc4807f00fc0a641618d6e1ad456c40d1871e03444518023236100e635b86b515ed00a65c885ee803f1adc52b4017802e007c3e18952803f0584275801703e607bc0fa83990b86461c00f8789007221c4870845b00520aea01cc161003e1e24275839914ee170c8c3801708ae00a617c80290f86249c0b7896680531f0c49b401f89d60e642e1918711de29dc0f981ef003e06bc0da88890582141c5a8401f873223bc3188029003e13dc7fd874511d6311c01c900f03220e040b9419183de07d41df40398c4e007c29984b9093d005e01c836f12160584275891d002e06443a29019201a150c1e5801709d600e44a6839912fe25cc31681f303de187c36086b3058202c40da8b4f1ff63fe4238897709fe070c44f43cb8b9a15842ad896f105225da0c8c03912f61efc4bf4017807200a400b819112610dbe01c894d0052005c0f0916307962424524416182c20dbc01c87b512fd0efe2218a08873318c430f873320c229221b7c7bd02c105be1d283ed04bd05860b783bf0052005c208819112b600e44c1895503ea05844b5843d06dd05864ad893b02c2255401c898307320be40f981ef005207d40d18803168217a44d382d307f61f044d185cd082a246422a8881203e0714209892b03be1f441e58de2882b07844f181170e75104e20980d513163fdc4cc4411807225540b783bf082224ec20a896b085e448a20ac98305f20fb40cd889b09d624aa208c029002e06420b7c03903e607d420583e302de25544c1896b06de103c4ad9183127505be0f981f508160f8c01c841112ba106c20e8959126205bc89287490f7225ea208c1f303ea102c1f18417082a1044496843712ad115e0da8424877f00e40f981ef0576109422b81b508b629241df894c88b718c4316861f22ba145c36043bf94920efc4aa4457807218c430f86030b9e170c2e6873320c229244a689530f822542221c1ef03ea10fe6db8eee884b07cc0f7850308850f2e318861f0e650efe3db89528323059c0ec8908807318c40f78029002e187c0fa8039077e064422e8a77121241b20c8d077007218c40f7861f03ea0efc22d84571be206421dfc141038218b40f981ef0c3e1b0c47b4039807210ac4aa87b90862254201cc039129605040e0862d03e607bc30f81f5077e10941e583cf1cfa0a0c3618ef2884b00e44a58141038218b430f89530d861ad484f43bf8072252c4a98141038218b40f9861f1c7d0e267b581c081ff035407f838881bb07640158167009a03720ebc43f12d1059e0ec8a6c81b71c6c0e04027803207cc84a4021852e399200cc0190042258a00cc0190f8600640108974803300644c08141004e18ac30e8424804f006406d8917004e26040a081c10c5e008430e872b0c561b244c79169016a250c69c402782ce36e400c8917130205040e08021134218ac30e86c3125e250c4c79169016a11bc853875d0472345200cc0190042075c01387bf1319075e315861d03ae0efc0a084258d8624ba1dfc021132226320ebc021077e25f200cc02100321efc4be40198c3a13c431586c101b60504278861d003245a4212402b833a07640dc402782ce18bc319846d0c3a20840eb4021804e40340ec8167004213ac015874511fe45540b94027804e262444289848a9712a464a4027860e009a212c8e508dd0f062a58ba2804f009c21283c0804f27140a081c1003200ac013861d00422bf447288f6938b0504315861d0d8511be0e082c108de2712836c73310e1380615583e295cf14542ff48e195d62b942398ae6828b238471a8e01028a383a7edc4e720e6146248dc3bb12353d561dd912e976310d48384acd878a095248dc91b159a2ec23e4c42f044a1f226f7c2f91bde39ba6d4cda91e8e3d3c36f8f509b5336a437886e51ea936a66d48f489cdf39bc37686f91fbd37be37386ff1fb5352637586f71fbd350e1438d42997332e4656829d1a9132e614c8297197132fe65f8299052e334265fccbf053a37ba4bcc4e70a39152e2a5827912f141ae835828b05323862835cde1052637ba704ccc519920a2c65f4af395e63c8242fd1c110be3822237c2cb059211ba10fc685043d36de5048db7069a0cdc6c74afb8e8e2bea05ec6410179218606590f486bf0ef4430430d81aa0d7a0a0c1e30619003e0a0813d001d22b63788f328ff71a148a345c18ff61de2043c087115910862108860861b0c342e084648b77125424c856885871444161457d8b7615f281ace8d068a3d7a7a5c69d0db136a636d8f4a81c3151407041018a8e04020aac04b02a91cfe3428da8874316a439f4041869201021cec3a1073936de1a58db699fb33f4833421d82e208723a1c74320d52d6e2d48b5a8e7f167c39f48c9851223220b5c43902d50dbe1f6836e8f071e0c82c4bb195061dda463c78d20d9229e6d98f430aee3d5a2edc8c722aa)) (q (ReplayFast.packedGroup 6 0xa647314ba19e2a09fc7534b93987a0a1c62447599a86353a27dcd4d0eb1008677e8021050a13ea5c8ce5d19e60a5c77b4b739e323edc13f8eae96db34dc7db82971d5d2d6e397909d0c3613da0b6c16d02cd1d666578cad04fe32ca27dc27f19c5116e22d8e588897112c3ac84fa969f12cc0a04b4984f234225a2ccf304fe33625a0c96321d12cce5518a2f13ee270c22c8aa68043008467d4afd997239da57cc023002a2e9a54ec3c1153a0a4414582791bbe12446614a9d9bfa0a1413f8cc50922378252cca59050e09fc74e4a599cc20a6478647b3955e2aac3d98aac93b32ae41f88a9c939702b42fc82ba89fb0ff41f78aa083ab075427e45519e4e3fcc2a848d384ee124457b46a591a6084a226c0170d491036226840c838718640e1422382e2088a463c1f30bb50cee19d89d891031c444e545f783e229622a4c1f31101041e0f0810686fb0df48524329885e448c26e83e7118e0ca40e541f583ea1c2c0e540cf83de033a27dc5f709f510762a48ba4838f10740e345e1819617822c6c5d50b1909b6891826c842b137410a81ca95ef000457b8279050e2f0257bcbb704fa2f72574c3fd07fe2aaa559cc19050e304a524c0750059291e3538ffb0e5d275e63e828718a927367b489cd1cba0a6477c49cd84fe0a1c74449cb87c222aa1e8c9cb13ae0fbc52389cd1602282c57c83d115e9272e1fe83f715d22bb452089cb15ca0f4450349a993522e1c5c98293171926a64d4828b05322f024d4cbdd051e2eda4d1c9a900022f741418b8c857b17942f18a49057a2f6a4c5c065004d1eee3dd8e151a8203c461b49419316002c4a089a31829243e0658203121d27c64c58003134627c460a49a195663d224c5c98b13412b8681f8ba901252a0e5708af7150630fa57bc28f0526310a570cc6d18920a2c6454ab3853239ca541c29918c529ee53d8e0905222e8253dce091c1e0a5c6f04a73828243b2536c5150a223412535c69b0136099252cc09f00de00b2006c05f001a2ada4a0c9f11282002a52bd14b0baa4282524cbf10bdd28f65a485ee93eb2efc2f741938b3e064a4f8c94117f52206335888093db050c04144ef8a5e13ba4f1c4a101d205d4272855b147a278c4f8809293c7019484949c58c4e1ec20c6c3c5031a09424d3c4af095231e24d1c0f501de30024c5c0f31315268665b80fd196125b6175896c8fa318ac3e887a893331d441ca49919c3e0d1c723498f8b8e0c7c2c5498d827200b2202c0350809262e4a08cb701d6341a4c4c6a904e5261632b87cc93073d5c7a686f11ea525f62b2897c9303195c0d547fd8c821ff24bec5210a36195c27387cc92ef36a46f786f31cdd1c8e3ae872292eb19e40e5497384d202ba38fcb1b0e3e2c5a451c2f505ee0c4c154427584ea228a4b7c27513e9070683281c0835709d40d5441384ea104a236c27508d9034613a80d092d738040e0486190c20702161c2c3038105060a081c092cf09d4539496384ea446a2f0c5e10381257613a8cd6919f09d446742e784ea0b9a45fc275117d1f0613a87c0896709d4259426d84da07020b4c1690381256e13a8b4492b309d45b949579566070248fc275123d22de45b81c0929309d44a4431384ea0c4a204c2750811176613a85d892ab09d453548f984ea23e24a9c27514f520ee13a883a92a309d46c4494d84ea42024a5c2751d15250e85781c0804b09d4012459984ea1662253c275094d24ee13a9026926f454c0e0493184ea42d2497c27521ad052e13a814a925b09d4859492b84ea42e2493c275205924764f681c08ee709d43b947dd84ea1f7248dc2752065239613a8c72906f09d47f446bd8d7a070215bc2b703810ace15981c08407080c0e0480784ea2392155c2ab03810ac615881c0855f0abc0e040cb81960702152c2a503810aa615481c0854f0a9c0e0426984d20702060c0c103811b1e13a86c684e709d413946bf8d7e0702064c0c90381041e41b86050b4a041c015461182ae162a207c40f100e184248cc42f00b6088e217822284ef000448c827904ee2e3248ccbb704fe2e1a45ac4570a2a22d248bc1670b71242e7638c831f263e5c5438f98914701340d9848b114523fe662829319a123de7be875f1f61227e47b889f1e9d23de13c82931e2d232e7e48f0b050e3e5a44fc2871dd1001e814800691373eac748828f1e6122660bb8ae1010522168358e351bce0a3c70748818d52072a00cc01912351f2600c87c890c3006443040df8032037a427c01921d5178600c85e0909b0064845474f80321d3a408c0191a79033e00c80ce901f006461547d1803235c23e0c01917650c4600c831083a700640e947b980322cca136c01904d91ede00c8b6c82d300640b4477d80322d6a3aec019109d1d3600c880e88d3006423446078032181a1bfc01906fd1cae00c874c8e37006440846c980321df2361c019234d016e00c805a82a700640a946a5803244fa0b6c01902d9055e00c81568d1b0064465463580321a92319c019150518c600c8cf08c5f0064346414f8032053a18fc019063d18ae00c88988c4f0064426461d8032410a299c0191ff9137600c84dc8a07006480244ff8032400a0e5c0190c6900b600c802c820f041c0e5446f8dc63222236c61f223106562cf85ab0329116e22d8ead04fe3c5a22dc299050e39921dfce4d077e) (ReplayFast.packedGroup 6 0x1d144fc84311fd61c5400b88192282313c35e85070c461e142f787b908ea06640e482eb229a176c20583c30726057e18183c902920f5c19e815d02be28e21ebc3fb140a46821e4c19502ba057c4d84393a29a10c47f587450b9a0e141c887c3138d0e460a487c313b228b425a8ab4870b29fc51789f7154620a45534303860629fc0a4833d06f6294c58d882916150dee18d83f515d50cf650889eb14020dd45034303867a0c0c0ca814906d31f0c1f68a0a867b274c0a483fb07da2bfa181c31b0fa626dc51681488317098c2b68571229602342e68263002e062c57d86770606179c2b6857304a2095c0dd43318b9a1d144fc8412864730f48318291052e2e1a185c8eb05c2311a136cfb11d5a0d5c6ec4263927e460400b87450b9a298c13182410d0a1a2c1dd86c90f720af4319914d0ae21d2c193837b003a127c170886304d90af6354869d057509b640c82ba84c724fc12391808427304428f41df978a2e341a28b7683bb28b4520416d82da00aa0cac19513561f0c4d74195886226b43df89ae8327019401641898bce233429940bf922a02fc3e1890c817f245421887bf122102f62b685732195002611d80bd047202fc05e8189056208f402781ef036a065400482870002089c05182c91491002605e8189036a08f40c98009047215b40a9905f17d22f545f88b5316f212bc0bb8a14832b002411c856d02a6417c5eb8b4d133a2f6c2578a14831302f402782390ada15cc0ca815904d902f62f381bb0476014c2b6815320be00240c985e30a3e2a440ee81ef0ae6062408e856901be178c0c9856d02a6417c28f8009152207742b481ef0b4e150411382cb017907760ee8b6516d213cc5b34193856624bc0ef4009832600240efc5e7092206ea0c9c009125e0aca0c4c5e7037102f62f385e303bd002611c81ef0ae215b42b985a90b5600240c9805302b2435419880bd036a0624109822707ae0e4a109c5e70bca178c846838505a6077e0578a488327002411c85e50ae215cc2d485ab071e0cc41b0804f123102f611c823b032900260048bc90616179c5ee80bd000206ec1138b9d04722f5415287dd0d5e0da416582c917ee2dbc3338061042620ac82889c1058e0f245f140bd97ba2f2411c8bd50ada054c82f8be90bc6147c2f385e504b218bc1e683eb0282113c4704009844e08ec2f1856d02a6417c185851f0bce179419182a500020fac3f6800916ca2d8c5af8193079a43da004c5e50bce0a941f580010b5216ac11c83910bc615b40a9905f0a3e002405e8bd711a62f4a05ec5a90b560e4401e84f904c6404c56c40098bca179c15283eb0ada054c82f8239000202f400481df0bce12bc11e82bc864723242d485ab04720e442f1856d02a6417c185851f0646129c2e987dd06d21e5c14e8bd717be13e419e8a928f2f15b40a9905f16ca064c56c847315ad098e04c903d0fce1fbc82d87d904c61ff41e687971795232618583608ba72d8414e8bce894f2f1414e8b5e86472e5c14e8b58861707bc2f385e5009e0c2c11d83eb07ce089c05182d314910c2e15888f500020c8c3ee830b050e174a185c5a90b3e08e411e877711ea00045e4830b17ba2fe41e6879116010c8e47a80010562013c2b6815320be2324253832291930ac414388c891eb013c0f7822701460b2411d8a4891930ac4027856d02a6417c2538cd28fdb196c8ac462f8c5e2f741448b628d5f2dac14e8bf882a715b40a98c4f15010e8e56983a3142100260048b548ba706d45bf40bd8ba62f5c05e8b628ba716a42d583910d5e1fb43cb88d30ba62d7c4648b5891a72f1c5cc88c9879a0da456547ed97d6174c5b546af96c2174c5e9462f850e0a145b445d3807a13e446487ec89ab0304016426d8bce06da0efcbeb0f2e2f5a0c9cb630f2e2daa0a9c1930bce06ec0f785e50bc615b42b985a70b3e014c0ac826d09b209040ef815284db15cc2b680530122056205ec0990179064e2d3859f04da064c11e823b09b109b6027856d0ae6169c2d5859f02b206d404885d3048213620c9c4d50b4e167c0c98141129a194426c808f11a5064e248804f03de17942f185710b4e167c65684d90ca209043178687045a1a3c4a682ab0d5e064c2f385710ae616a4658809f005a1b44175826d11ea245c1ce8bd0996303045244cad89aa169c2cf824309a6044446981ef009e15cc06090c70059234e88588d289ab158426a4b5d800232b45b1827916b932b6142827b176d13562d3859f09aa090c2694b91847a1de25a2cb45050a2e425abc27f16ad316e6568e61052e316a657c6c7028130f661e906283db07a40f581ed1d6532b668b828518b5325664a8281050a364a64acda5052e3632639cc7319fd2d2667d8b491a3931ce68682791a41316e68b8cf704fe337261ecb5d05162d5a61bcf31052e39ca55fc28b19bd2a76780906f1e61264e403814088232afc208828504fe339a478c9930df623c21bdc76f0b660dec8424145953a05125a2cb451a2130ae74e8d27052e3e62609c6f10dca2db24ebc9d718e9269e6518c89050e316a476c4b1134e3e12098c573026223b25fdc053009e06f25d9cdeb1c860a647184ba9929617ba524c5ab0b4e15cc5244ba59bca38ac14c8e2494b33de47c582991d0d21961b58865075d216652c8e7a8eb3353c42c82990eb12e867168ba1050e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5061ce89cc804b04340688cd5011a13ac08b802515f202bc11c804f047a442c1138ba712ce442417b87890f0a1e8c36383350392189c32d865d1e4a128c4b4899702e60a1c01c8a19062a0582068c4eb021a045c01280af05961b4c16a86d70da2433c23a85690c36172c5379187036a1b1c131818b0cb608e402780d102d60e744b4899702e60a1c0a08f7483172be40c542638c3619a20c5c1b5021a268c71080af12d21cbc1f2887082bf20fc57641418072058420c801e821b062c086814104c6057c15d88c70856118a131c04f132504360af810d0316244c5a780628317062c0864141821a05040c5c45d0e79050630c815f0282078c213896f0781057e0f18caf0282180c30285a30a2a057c32b842b0f5e1184165885e82f3045c302415f8f9a06ac3c387a8821b10ac83b40af886202bc13180170e8a173480c900d021a218c0af81790b361de4318915905a6062c29787a505c208f45f682c082f317343a280af02f204341dd815b04c61dac0af86d70f5e40dc1bd410d815e098c00b87450b9a0c0c1c28d7b021a27e42cd865b02f20dfc2758397060617341c29187015e406416b86cd0a860be47f5914d05aa0b2c18282c10eb22164058833d072229fc198831b06be0cb452943918f86103219ec195067a1f0c1c8437f8776005c1bf4391943617744f7431b8bba057458b831b16350e161818179015e098c62387850e66452c8a0864d0e8a1ebc81b8cd506f70b1c8b2830508b60d8e37786e315150d7e4fd8ace865b0dd41968a4e86632bac57785b5158d0c5e1ff83f28607173400b87450c720c5c3dc83030ff50c5e13180170d8505e605780170e8a05e431c810d0b9a1fec1318179002e1b0c181cfeb015e098c117876b0c42403480c85cd0e8a311c0e485e90bda454418281b50b3105e613181790c2e46120bcc3030b9a461c27580af05f23fac3a28331229a0d7c1cb8179062e0d8c3e18aa1146a103c1f7830486c717345568aa9070a29fc5178a99154e15ac2f98c4f0efe066c20e8aa486bf02bc00b859b021b189c0864331860640642a185cd230e13ac05782f91fd6098c00b874519aa176c1bf86cd059627e432d8397058202c419887c314fe28bc2ee8aa6860740642e680af1fd6098c00b874510c6057c36b87af188e0b4c46a818b0b761dac3dc865b058e0c1422d877304db1b8c5b941df887e28220adc239172103fe0ef80ff16ea0d5c5c440ff86820cfc5b840cf84922c32057c01704c602bc06783030d860aec170863109d61dac2e687450ef20e5c18180af019e0aec48980b10bfe150c80684311fd635ec17182e111d646a43c281b504da461c36b82dd02b60eec128896500ee03fa0adc15b14e24654128431985ba0942136c5cd0e8a1de418186cd015e033c15d89130bfe150c80684311fd60b8447591a90f0a461c0da86d712ca244c058826d06320cc655c89c70bba28d218cc6250dde36c473a83571e6509b618c86f70dfa09b218ccaad0602271a181c0af019e0aec48980a30b9a17fc13187450f5e40dc623894b05be30440c5876b0417258437e8d4881ff1f0c53f80ff067a0dec4338d5d162e035452740ff82f22a645538a2f033603fa0e4c5bb0cf1062e62385e91fd6005c3a285cd0b361de438d87b90cde36fa067c5cd0bfe02bc7f58263002e1d1432d81c90ef2033c62387b90bd217b43c287870e6612cc11488110b76084c2c29150819f1b5c131865b031640340578017019e082c15f84690f4a3882105c65b1c45033e131865b031602bc0678e23057d033e2e685ff1fd6033a0e4c2630cb6062c80685cd0bfe02bc7f580170d0a1a3c3dc8d85057e24146d680cf0ad1062e13187ed0bca23ac04680af05c20aea057c5cd02be02bc573881882bf17344318818815f13ac2e6801704c6062c19880af04162064627815f0ed61a8c3a289f91fd6388c3e88c4721c20944466903e82bf0cc4057820b0b9a1d1400b87790c620b84342884c815f17343a28017015e1de40af87850f0e18ca0afc0af0b9a1d143bc8243201a005c2e687450ef20ee41318c470d3a45343618631087617fc0c589f91032236c0d78c4f03320bac2ed81f5081619ec2188feb0e2a07240af839109d62cca0afc1490b9a0c0c275815f07260d3419b807b184907262e68819189e005c318840b0e8a10c47f582630e2a0d7c27589d302be06541d289c8815f098c11f876b072e0cc417481f7031617343a289f908623fac00b900d0bfe072439387cf103213c462781690a22141c1dd83c30452175409d9189035e17bc057878902f20c641afc9c70f86270a18cc3190d8611a4178840b01a60d8c516835f156a0fc454d4363945e0d7c55143198d8641ec0be80f703bb11bc646417d9e5e318c79981cf1d7105e64fe87c313ed02be8c4813b04c61c9c80684311fd61c5400b8745015e034c8a68469081605f40ee836320f6215442d8857203e0c644418179067a0c0422a4179a1fa05e403d80f708aa292a0eec30307260d7c51681dd07ea294a1c9c36906790d7e0ae835f21f90c0e1818b0b07ea2b92181c3fb07da2bd20bec19507920c0c1b1839321fa2054404817d0b7e27441fd89de872728b44d9430390aa216c80f831921fa05f42df89b4815f05440d780af005a12744108678839340342e685ff04c608fc1cb818b0662) (ReplayFast.packedGroup 6 0x1c9446188c114d604a438283c706663d92368cf0301363ec434c81e911960dac306882b0e4a230c1328129078e0ccc27146c9822638ca2e7c4910d723ec425386b909223ec4799827d1e06028c0278927198e3e844a48fb517b6173c5d384f1034623e43c488811eca38cc0da8dcf0d6a23122e7c6b9022a38ca21fc6b9092210fc7078e330de638d221fc1450922331c35c843f1c26385c70c85cf022230c45438df505ba1b6c70d45cf8de2385221fc1450922331c35c82931c7a392421f86ff1c8510fe14980e9022230e421f86e70b9e0b7472746c38c9a1f040fa83e68d5f109c4424193808a027c0c946978e92411a277c50909dd0f160c783c48cf73cc45648f368c3f187c31686c10791075e0eb80af0cf31ef43e18ac48cef0a6401a8d63157a3b2a0bccfad05323aa20b0c16102f119a66e58d9b1b9e2a1c6e846398a2601444964635814606c45f68849220512ce345865e80331d2400c4389922612cc0f083888c630eec181462f8776428a1c4c4eb17f618921bcc38902ae0de2312c1bd19de06e2311c65308c917ce5718a5e860f01ec810406383c629dc031830688cb1a8c3e64307860e11922f4c6e30dde2db22edc23d2375174e3268634862f0c5c54c83f71559152e2a58c931f7a12bc7e1454b8a9632442588fbe8a9712ac2a545cf9bf60a4c6fa45bb91ca2ea22d5c3db1751166e8348bf3177e1b6c5e1459996a60a4c5a6456f97e20a4c5ed452797d20a4c5eb45199dce0a1c79844f985260a1c6cf44f384f2317225acda704f236ca253c4a70df222b2253cfa90de63cc2251cee7050a341a24fcb4914ca29f2245c2190915127624e849f05220a146fe449fa36e383a24ed1b519890a7614e8e351c320a44668429d893a0a7447f449d9c1e0a54664449b9502212c82f448b95ba095223ac6f10dfe3cd2237c6bb07c2122a234c5ed0bce0f7c189428f851e434a21bc78912950d6e1ad835d1d290a3e21b8299051e3ce2231c727076d118602489308787137433a8a70871f0e3c1e140318c7a00c222ec5a70ae225d222acd2d1a561b6c6974191858a064221fc05f095e00dc8df808084e7006c00e915704e510ee121866b057a1b62215c42b1b760d5c740442b86820cfc6cb41618346077c06680c30d4e10ac2b9870b1822005c8a6886b0f06173480c8ae70f6e401c424868b07c20582215c017005a40243a4822282f3068c0bc85cd15f21fec30181b503be1a9c804915f0ade0ca2213c0a311ca252c5f64031895e19940188680880302a404f8400883f0b0415f87dd0609107631584199c461ea2209c68d1331103e032806905da262417a43958d1a0e52206c4110dc600821fdc69f0f1d0fce00b87270e521c8c24e81ca87cb407443e883c82f307840bc43d79e120a04691434387ae3a7c1a18e7e87af0d6419f8f6c87a7316c68b43d197c22f9436d8be2879307bc0f982ba878722042f743938a2a1b1a1c8c43d122e21621c2c89b13420a4c1458ea686ff30dc683437b8a9e155c5834379837a06dc2ce853286ef27a455743499ace13cc6b0433d81be126a19ac04f12cd0cc65b9816b050e0a64734432d86ee0de417b431b9de22e4c14c827f18b90c5607980ef181e0a645ff43038e9217343bc42cd883e2ca2136cd651a962acc5438d6084c7253c0dd42099caa0a6476d41fb8c561ea20e4c51300a243020c5c3f9062d05ce601828518a905ae7838b7282bf30ac0af829d053233720afce5b1d1903465a28b9e806312bc46b88d9111a1f8c0f280b5006100960af883f14a21064568401f92e2007c08680250aca14540688c4f0ab6142416a81730f12062c28984eb0f0a07240da8a89015e005c397882103f605ac34b839d1f0237047ac834912d107ee11c82470cbd07261658ba282e71eac2d185a917da180a068c10d004a448400f85650a2a156c01c8173189e062c27580d0831702bc27583d082e708cc113816182c2116a068c10d004a00e466a801f0a26145405780d082c31bbc13640d189e2034411e823b161e05844d38c8d0db6322a0b0c1410dde3f9a0a0cfb1039e3e8a068c16101a2050412282471de2116c0e786ef1f45058674a86dd1d2d03466f98ece804b007c62784f1021a02bc47785ff0c0a167c2d185a50b9e044c5818025019a06d40d8892b02c235fc3d787a907a20b4c16685e90f0e034428b893b12b62d0432b863722ea05cc0c581fb041207243728fba84131b946e941fb8dca3a5a0e4c35d22e620944498c9d1ac23e9455e8ec8831737347658d631f5e3a440fd8fac82c3007c2ff859f021a18140898b030b9e168c2d28025036224ac0da80cd11de313c27880af05aa1b5c3d583d10bd2034428b895112b62d0432b81730df637347cf8faf02c23a420b9ce931f423ed46e78161841245ca068c51922f6417c5d086fb08b5009621d87af0f560b5c825401f804a17fc2d185cb0b9e034436382f9021a02bc54b860503c20f4c16a86d707a2276c7d58f9515be112400f40d1804a23bc2ff85cb0a4e173c2d185a10d8e043405787af206e1ea416385e90c0a14e408989db12362a5c1668ba100160f4411e8fab1d963e7c5438fa8804b034401c86c7004900e605182c70f5a3fd44a54025821a034466a84eb015e0f14012401f95be00e450c801f07de097a012c025021a034466a84eb015e)) (q (ReplayFast.packedGroup 6 0x322c02f81411efa03940aa823d009e3ec4084866512ce359c0da90231ba220c401981770fc6020c25084af0061055671a80b9191605040078ecf1efa00347db8e9504a600d416a82d71f32359c1b580f30c1a3eac4158905103e3e8c324818f03fd03960078ecf1efa017c0068fb705963c141588e9501ca3ec40aa8d6705a63e641b5820d1056207c202818f86a21c6a0aacbab01e63e8c4828faa8283091c05c8c8b0da608e474a80351c6a00347db800f1d9e3ec4072810915f206c40da8dd105aa2cfc415881f22e643e47dc83451ece402464b83bb16b5042605c8c8b001e3b3c0068fb709e20b5c6b3814101e6144c7d540e584b646f440e40b9801a3edc0078ecf01720b5412282d7003e09247cc8f7d1ace3ec4224836b0ec2183441780e510d22b541d783b30f6a453a05cc0b91f56092437d8fb081cb1a5c1f240b9856200347db82cb1e0a0b5c6b38e95048a101c3048f7d103a3f541a881f91ba23e8c26385de801f00341688fb6801b003c7d58195001a003c7d5823d0bad021e0bb807c8063419c7d1400f810e0034007823b1915003e006800f044e3b3c15286d3047a3ec40188fa30c72015c32e8d1f0172121c07240b9801a003c15286d300623e8c31c8d1f044e3b3c27882c901710396164879301d6359a018c00d047a3ec41138ecf006213c40e74031801a003c15286d3047a3ec411c8f7d044e3b3c8858d1f0ec200c2007c00d1e0a08e411d823d044e3df46458fb11d9e311402f800f156e20c441987e310fe03947d1863d095e1a046c088f71ba21f747dc40e5998e003205cc0b91acd003e00682b104c2026468f400d97ba1b4c007800d03ce0aec48984011c6a039464583c90326069403282df1f32089476786671e6a3a540d88c1102aa3e8c0fc881d20522a547be818f021213443738fb0834b01140da88cf0362109c47c83e1034a058c5158559021103961128ecf1c6a003c0f389130576003474a86d317ba00d455b81e310560cb40da881f1f46374432481ff068a3d9c1ec84df01ca0d6c21344df92260aec3698bdd148614c4201cbed07c2109a1ecc0e304e60d6e1f08634844b003c0f382db0575078e0f38913001a3a5455b8fe503c5079e74a8785191600d4006800f03ce1b4c16782c905a63b3c78282c10cce2adc34d809f1056207c0f1832d1f46119c32488c103fe1c0c00b835b1faa3df41298b9506a219346e8804d120221d44f0868d044a0ca21adc6e3048e3ec2196c51300a2259a0cac6ed1e6900360ca8fb1001a322c7d586ed04923cd20cac6e51f5500360068f351f56003c86f82c91d2a08cc7678035058201f40ca82471ef901f655b88310fc6017c041855700f9003603b800f05f20aec00682db04a1003600782f90576302417c89131d2a3eac07e8035001a12842558fa30c9e01444778488801f003c04342a18b560bd20cac177175d021e3758f3480771bf47d8400f8076359c0078c8b010e0a9c7828403107241141188732810f1b340078c8b010e09246c84087801e322c01d8d671d2a079c3698249048a3ec41188f7d0c7e198c7678a6710561c9404388cf15f2257478281550d3629ac7d183c708ce010c4608abd0e060ccc5ca40879ace3b3c533882b111a3df401d80451d2a1b4c5ee84f10186144c2848fa3008611dc4908abd094215d47ea8351172a005c6e881330e160ccc80481b521a22b6c01683d9139e021a007c0771ace00ec06b8e951916003c0798fab032a0a9c7828403107240e40f1c25b1f6224140fc8fa2832b00ec6458d6701ae003c71a81b51ba203cc7d58e95006a06541238233120a3df47678fa306a226920cace951ace00ec64580d7001e03cc71a8195036a37447d5803500ba3ec431f81e3045e3df40bb835103fe226441184a1095e20047d1803f0aea444a0f1ce951f6218fc7828c8b006a359c3668ecf04a6299c55e882b068a0d6c3928f671f7229ac1968f1a832b06d46e881b11f560be401a80b10da62f7412c81c9084e0a847d18845058a19244528ecf157a299c1a2835110563d9c7be888d07c2091c2f78fb10282137c280895e817f0f1c64b400f8076359c74a86d309d60654007801f1141003e36980bf00ba079c1538c111e0a026c8b884030a46149441c8fab207215a412d85cb14de3ec40da89051ba2162400789d281af078c71a403b9ace3a5468f891305821d2c3c38c8b00ba03ac01d80970da60b1476780d714ce148c41887e3010212842b484f101711e1e489878584921b347e38fb08e97359c7d58d1f01de025c3728fb11f56359c39e82331d9d13d625584f5142e452206bc06101ad1cf603087f08e67299c767471b836a374238ac64d03e91b4e0f08e34890f128425784871f450426032810915c10c86332806106da0c84108437f86fe2172364cc3f052e30021efc87507be0f8446d437f86fe0a2c1488ce084ef15c413b81f30d46072a22ec5a908b918de5f68a44885710ac6d545cf822a221203fd0311aa10106027849112921ae44038cc71f6a186430d86371f42173c11c823b044e3dec64486c91c6601fc0208d6512ce13c40da8dcf0da30d54448407f82ee06d46e740419f623e843648ecd00be00dc2338bdb00fe3ea436890c10fb644e40da88f907c2373c0208f648da33b340f48fb11e061a6404d86d105aa3ecc6228a671056) (ReplayFast.packedGroup 6 0x15842e7c38903a2261c00685cf05760b8c36f45cf84f61ae43dc445385fe155c7984389871229a2218cc6304fa315a1c4c3890ace126413d80c7022a23242e7438984f6031c08a800d0b9e1f6c1208452852b10c4790427b852a0e2413d4295852a0ae466382950d8e09ec4be82b88f73331c27e4295852a1ee427e88d38caa1192435c7890346236a3dcc27b0aca1b1a14ac27b052a0784093429584f6192c35185650d8909ee0e880fb029209ec43584f111a614442b08499052a1a8c16d90bd113603dc83d429583a209ec07d886b11a614442b0849900f613ac14a82b90cae10944c089630fce2d043dc8a231079234e0e88149057e0b8c00682ff0b7521ae0e881490d8e003415f82e30fb60bec2ddc6dd1e6d0a5617f889a84f7318c6028295051a09ec0068c43126a315a213c0a30b76109c43548cb9ff21262464d067118f30d471984af1c5d226e631889b1e650a566318295180903ee07d8da11a0103ee6318c8701f63012462cd65095e3582457cc651a0603ac6a9488f9226194c3f7411f823e223a456c19f121122960c882db111f223c0e848a181e6357a36fc8a10df21b7c79b48a19e621b847d6484b90961b2c87d489b895e3cba441ce311c5e12a471948819eee3de42548f7a90fb3cc479984a91e5d21ae5fd81a10346249a431cc8d1f4a12bc7d9485f989a3b242578ecc88873cbc2218f4289fb135c77d8498862f2df45bf82931705062e18b818b09f918ee36983f70c75126e365849a90bb12bc24c441f84ce107a3f7c913219a0ae2044c089093107460e880af0fdd216e1598520909b10cc0b64493892612620e8c1d10f8a213242bc5cb09311eb6443849883a307443d6485585c60b5c15c461591da3e222bbc5770c291ece17182be80c7018c3d9484d80c637521e2c0630789058e0318162859b018c166431780c60c5a0c5c06303150e460318390804b018c012426380c6098a1bdc06306f50dde0318376907f018c854483d80c642aa1afc06306bd0f9603183e49073018c574418d80c6063238fc0630e3d20a603189169043018c80e481980c622ba2dcc0630b711e7e031879e9023018c55d439d80c60e723fec063211d1fc60318a4c8fdf018c45047e780c638323edc06315bd15e603185788fb3018c4b447d780c6465a38cc0630e311f4e031897e8fa3018c4bd47cf80c62b523e0c06315a51ede0318b148f5f018c58847ad80c627523d5c06316311e8e0318b168f43018c553479d80c62c723cbc06314191e1e0318b228f0b018c58f476180c62c6a3a5c06316411cce0318b248e37018c58946f380c6283a369c06314211abe0318a128d2f018c576463b80c6281a31ac063155918560318aa88c1b018c4fb460980c62aaa2efc0631651175e0318a508b57018c527456980c6294a2acc06314a915160318a2e8a6f018c4f5443d80c610f2298c063164d14be0318aae8a4b018c568452380c62bc20b2c06315dd01ce031806700e60594566443f83460c4a1cfc063073e2c9214ec56d02a6417a0a2c145110a0a7421f910a8a03135c24c40918122126227fcc4f093113e62728fed093113ce031863a89bf0afc84382b889ab03044e544998932137c26a87c31661137e24c87c3093202bc3e28b2e89ab1ef424cc063161612640318a36896b0fdc00644998f7e02bc584448f819613521d1c063074511d6031887112d103060608474890f07d427f447584d20ae2237c19d03a511a6299898c889733ec69a826119d910ee0d184fe886305dc70781b51b5d104e2ba8daf202e04b45148f1c880301f476443e182ba1f5a1ecc15d209d0f2e04687a920e618aa0f3c5ed037104de39d81e6816f02dc09b848112590ece6a382991ae90d6e82e87cc86830a14776432d8a0e239415f428794c2247a12dcfc71fdd08966b486e31ac907e64c18fd90de63f720f3c6bb079617620f1c913057626a435741a5930a24d434f86a116ba17ba0c9c193001a369413e8dae832b06542798c6c832b0a1c1498c52832713e425a418f831e0a1c13c8f28831f3b841498ef882ff3c4413f8ea282c716e421e83d282ab0ae428a82ba829f00043ce828516ad050624c8614821b043481a8dc8821b04346ca83411cfd04361ab817e8213153c47140fd81ea3a1c1a68e9081eb0d5c84440e5837a44e448e40d78222233a05cc46908dd024e2a284e1091e15ac2f88473089500ee21c84128063053c0b1400f99d20a2475a400d80621f0c007800d0da6279a018c6d3001a00c4086800f1ba900c600780d707c9003e36980af001a10c4450400d81ca003c79a80b91ace03b468f8e35036200c42fe80f119160114275800d1f6e1b4c5ee80f50076024c2b488cd0f42212201dc0b91ace00c40078f3501e2322c268803a81eb003c79a80f1191600347db843b007503960068fb717ba003c79a80b91ace03b468f8e3503623ffc01885fd01e2322c02284eb07921b4c297855b1ff21b5c36a85ef1236024c466870d0396081415d9011115502e605c81d91c6902e6018800d1f6e14dc00786d317ba0b8c15f809f09de38d42fe81b117da40946724031801e3cd40068fb71f5603d407e8d6719160b8c15d824308ea3ec2007c0d7001e00347db8031191608ec77a4031801e347c0068fb701d60b5c6b3400f801e3b3c0068fb70da60b2c7828e350172))) (q (q (ReplayFast.packedGroup 6 0x18f4278882b106220cc362888d0fc621fc349895f0106360434088c10be21c5c2be409980fe01e404e800f013208f4017807f09fa04fc42f813d0216231209ec02f00fe074403d80b3016a08e40c88fa1027a35947bd8f0305ae0b4c431869b156e20ac3928265078e138c49788371b9e1b447da4191805e01fc2578d6105ae1b8c431413f827e08e40e880b5016606447648d4b1d9a3b0c31e82d705920b4c0f28ed11d6a3b1c44588930cc61a6c82d88d904ca1a041e383cf0ebe3b0441b8ed28323017c0c88d651ef60b5c7d98ab710621f8c6c0892f1b9d064602f81d1016a2cfc0e788311eee1f8c6c0892f1b9504fe074810b1ac235941b78d4a813301e404e802f00fe03ac0e8813f013213f408e81911bee03ac3c989f2832301fc0e8802f032213f209fc935001f00bc04c84fd001e003404e807900fe04fc24c856703a20b240bc813d01d602d46b081cf1a9504fe04c800f00fe01e4017813f1a320774107c1d101d60b246b041dd805e13f403f8191823a231a09fc099001e01e403f84af1a3a0c2409ec1d101d60b246b24099847a01fa007c07f047a00bc006813d013a003c03c8a87013104f668c82891dfd0276113807e81333c0c1448d1c80f3026403c907d005e01fc11e809c8133301403c8c57013241f480d802f190a01fc0e880b5047a089c11c8c89189a31d4332813d18320b5c1698c8d19061a6c1b5820f10561c944468265078e0644374413d80fe01e483e823d1912089c6268665005e321431e823918ea30140e880b518ae02640f5901b08ce00f48118061105620bc828888d118621a423d81dd191a0b54641836b027a31c437489c1025a323c3ee8c28827b15d40178c85125e30a464e813d027e323c1d8875719350776446872503d600bc64284670d3629ac46083c7063a31c40c8c92f106e30a464e8c8e80f301e435190bd00fe0b2c0ee409d89fa047461a407980fe3014006829b188608f464486ef001900be03f802f001a01e404e8c0520360a6c621823d19120b2c36d8c8c813b01e403f802f001a02740c882c1047a1bbc68e4191813a01e403f802f001a05e616586dd1a41027604e81d1005e003414d80eb032205e20eac2c915f9064603f82cb0592351411e822482f300bc006828900f201fc160823d0dde3c0a0afc0f301f232ca03cc09d005e01fc028815f0a1a144c0c881d504e6126403c801704f6028c16282c914922fb203cc273093207540c8807f013a057c289850d03a200bc00685e504f60b2c16282c9080606d41438179190e3a447658d63085601e427642878932155c0e8427b83a2155c5d0427382be144c44341d580fe02740af851303a207541648c35045b38c40798d3e83ab00bc5d1419182be313c143905e82bf331c0af417d803e0f920afc051013a24b401781d10636259c3ac80f31742003447d86ef08b504860068d9105962e84378845a815704741cc409d813a014402a81e1037902760558fe3013a1212055c02f00fe07840908117021607540de81e70e7606e400b8cc71e7a02ac299819104e60b2c163903b02be1ec41ca85b882430784365402f8d8e1444477802e80fb0784090402f82fa1954116905f0912120c01780550a22119424c807f10e641f425881ab0042091c208823301a2021c11a807d02ee325465e42359d6a0a0467440879b26021c729422d910e144436340b781e603ac68d407f80fe09ec05b817d8a2e1b1a0a6c4d9093102de05b84fd00fe09ec30285ff0362167c4aa40b784f60e4c03fc27b0712173c05b8235029a08b40be828f1136126414a807f0ac2442a14ac17d04f602dc11a814d045a0a3c44d84990b9e0e242b0833480ff05f4771807f0136318c02e838903a2333c0f5828f04f602dc11a814d045a06d41a2827b02fa318c02e828f1e5e00dc05b8235029a08b444d808304520a521a2cc631e5e00dc2338f330fbe1f843e3888d0826257a147ccc7016d08d61c481d105fe2eda0a6c14d016e05f411a8cc71e663ae40068431150e3cba11ac0b70d7209ea0bec38905fe07420a6c27b016e013c2e7838903a20f240518639221613c42138271034623e421b878b029a18cc1f2414d85fe05f205bc38903a20bfc05b8389057605342a48daf068a09ec2e786391e5e39b454181d1001a133c24c807b046a0a3c4ac835d112108d633887691fe102de1c489a9057605342a48daf068a2a0c736803504f6173c31c81d10b1210a441188251002224c36f88c9046a3c748b6807b016d08d633881d104f61c54356840304691b7e6d78f2f001a0a3c2ddc9591939152613d81d1036a08d616d8cce816f12640068e6d0c8600d479782bb1b5e02dc2148823104a20044498479202e232411a800d1cda190c01a8af3052a32ec44c4429801a39b432181ff22e623241474345801a0aec0a682dd1e6e1b6c22b414d84f6173c1c482bb0c721b7c24c889b15063ae40e8800d029a06d466782e30b7505360e8849900f639b46d7814d068a0d441ae8f1d15e610a4147414d9b5e39b401a82bb001a44a440e8823205220040a6916d202e3c74326870b0a922adc79b46df95063ae402f800d1cda190c13d85cf07120aec31c8f2f0146128436f8ba7009a425c6d786b70f7123263268e6d068a0d4478e8af30ed62caa3dcc03508ee2a444498895104a1f944f681fe8dbf) (ReplayFast.packedGroup 6 0x7ac34c809b0cca28cc4158725111a23041328703078e1ba441b90d5191e16ec6144041807e003c020894c80bb0294277404180fe003c165803f005e08f411382d7001a09b45d1805d05aa242c11c861b0cb60104043809700f2020204bcf77150e3b0a043ceff150e3ad203cc09b00f1020601f800f00fe00bc11e8041044e20ac3f08b3f10be36040da8d9a80f3003434c80410ffe1c944468265078e0f3c03c8fa71ec243541998669025200cc0bb8355028d01e6543895f1d824354685403f80fe00fc168807900fe003c01f82cb1076268c006866b005e091c16a89cd10b22e8c04089b9003e020e89c9006810311243ed4079801e00bc27e8393005e01fc01f82cb001a0c6c22d8e29150e3a3c1418efe807f003c017803f09fa0e4c12d404d8a12100c0db403f801e01e405181f3005e01fc1238233007e32146218c8d18ea313402186490592306455e835106a60ce46148c8f18e2013432690a310ea06cc34687c8807f01fc04e8233048e01e4007802f058e0b240408393007e3a5c7d28d691fc23dfc7688f9b006a01741b58e37041a0264596403f848e08cc164808107260034163825901620be434a803f1d1e2e2c5c7829f1a8a3a147298e8d08ce00dc320884300ba199c55b836b1bce20ac41788310d4a06d43ff88690fc6364c0bb8d81094a12b404183b10e6e225c0958146810706d404b8370807f091c11982c901020e4c006803f1bee2adc415881f2252028c5d28b7f11e6214c19c804d1c3a2e9c43a8509208100fe1238233059202041c9800d0c8600d40da808301322af41238099072600348948823100206d41198d9b1d8605dc19d803f1d82021c6854099836a1a9c04bc1df010f1c2c32681b522b9020e01a8d611a96357c69d8649156e0d44596408183a208b40da8081001a1a8c32586c509e2021c0798d45010635a2043d1751f3e3a447658fad1ac6373432480f5157902063588081010e3a444f28fad0cee0d446e6408781e635146b48349010735843f58d4a8103228452c4079801e00bc03f80790102021c6468fa5012e192401a86c7048e08cc27885151efe3b447d6805f0956020c23b4097805e020403e800e810f020403c800f005e021c03e802f190a010c3248b4d001e01fc04b8247046631d462690bd0d3e09d46148351157a07fc60c881d05a640a40cb8c82812f003c03f81131869021e0408079005e01fc04384fd012e00d412382330d8e13c4085809906a23e7c765864900be2cb452d4099806a042c1a88177080200d432484ab06e5025e040802f010e13f4325800f012e026425587ac81332f646e681b312b5025e6e581b51c5d021e0078393010302040b540799d2e01e4040c6dd001901e60178e8f1886003c03f807900fb0e4c27e407980f20e4c7484079806e08cc1238de71d0a06d4043400f805e01e40078099010202ac05b8d4501d6025c03e80b309fa21cc325811d1ca606ac39e8410823b00bc05984fd046601fa059c0b7001e01f404080790156351407581d1016601fa03ec08100f202ac00780b71a8a03ac0e8807f00fa0262085cf791eee3dfc3f58ec2816f042c04c80b70d46003c03f82c5217a094a085c0b70156020403c802f00fe042c0e8820f01d602d4123822f1a96073c6b2410b813202dc03f807d80fa047409b407d815601f205bc08100f202ac00784fb01d60744140802f1dfe1924499807f09ea21cc059c11d238102ae040809900f200bc007893300fe0b24167885505a610441e980ab0216074405a80b3050208d477f81cf156e192483c882b048e207c44680d1147e07fc49083d7067215d420a88b2816702cc72889331d1e397c72984670d36017c3338ab710561c94461826502520f1c1e78e7d016e23043818332816f191464b8e988157003c03f82c9010201e443980f906120742040c07f015632cc167807f015632cc0408d1d05ae1b8c690408180f2003c66d8ce900be026403f80ab19660b2467a802f1a3219245b189330c9620ec69086670d3608444158831103e1c943f181ff05a602040e882471a2228fc1a883391a4632f4687887521460f1c4e78265012a02dc44e86c712b61d940d4855b19c902de2aa87ea810303a408580810956346a055c02f1a32003c66d8649013201e4499807f01a602ac05b813d093212bc68e864b0466091c6748d11027e2af40d58d20827f192c5b1835306a20ce400b8d23197a343c43a870b214610bc09f82f70d3a19ac0e5413f87be392a09ec07f00f201740178d19001e336c32480991266128409e864b0466091c3478ce91a22020c23b847909e215d40a582e71a422af41a987311a45020e4458893112a40a441287e5041a07fc1cd8082827b01fc03c805d005e34640078cdb0c9224cc68e813f03fe04f44458893112a40a446c87e5167e020c67482d1045e3484688866307521a0209ec09900f200bc68c813d1a3904fe04c8079005e346468e8825112604f60f284f10d8d02ae0e8809d861201fa04cc079005e003c499807f001a0b0404c809d077e24e425588950fca0b240af8ac315f90276007807900fe027405582c103a203ac0ea409d801e0b04006817900fd026668c829b1d1d003e03f82f903ee003c3588099054621144548079013a33a402f81e9005e346401b84670cae08f411c8d1d1a2241ec59f84af0cca)) (q (ReplayFast.packedGroup 6 0x2074814813f1bf201845338a33041a3914720824b1c4e0dac1708e3a827f08dc37c8816827b04fc09e8332827f05140a382ad0922127209ec13f027a051e3638884827b04fc0a2813f027a0ab432b849d009e2ff40a3827906c9051e70184a90956381c1218c2e827b38c409e829304f2390c1568e04827f04fc718813d052609e472189351c0904fe09f814709360d7c14983659106090c007435f927a38f412184ab1871051e09f865708ca26043768e3704f2382a09fca4514f622143518517217a04fc44184a9028d0d4e42b8600810f021c4138e1b0df2393a092c7bb0249087e1dd821e824f0784093416586a602bc0b287c30f7a2c120b2c353015e148c3da816486bb0354186905310ed0d4e1ae8b010f860d4a1aec7c506a50d560f08a7686a71a5c3df816486870c240de432d89ca0cb2093c85706850326064812686a312bc0a6434985e6036408f43478316003a07dcc1117f901c60a480fb00e214d40734085808e02140164345892614fa1a1c0f90c010cee2b6803e867321342199122866b215c8c3433381e61812196c4930a750c7617d81e10c090c563bf859481d303a48d9430f81d232aa0e8c0e9174d039e07480e6824f049c0e84125824a074213bc27703a1023e04781d0819303240e843099b8e074217dc56503a10bde2af81d0818f031c0e84115822a0742089c11303a1045e08b81d0823304640e8411b82360742088c11103a1076e0ed81d083c307840e842f3861e0742042c08503a1036606c81d0820f041c0e841218242065a173c6150a01024e2db809285a30c54007413f827e38ca09ec13d1c610b3e60e850082e30ecc6b14031833e00c2039c17100e502e605c82ae854717cc2ef420984123b2a01cc2cb00710a7e00d840e82e705cc007429b93b21e8214ac2c5114900a61388028852314241964195832a003a087c10f054d0a3e38485d28393045c0e4428d8942120a145c4a109110a262508484850f136c24c428589a61262141c48109310a06262849884fb131c24c427b88fa126213bc563093109d6264849884e7130424c426d897a1262132c4bb0931093625c8498811f023c24c408b8116126211ac687093108be23f8498845b1a0c24c42278d121262112c4bf093108462668498841f134424c41ff898612620fbc4cb093107ae2e2849883d3125c24c41e5892a12620eec5d109310756347849881f312642b381d081e7158424c40ef81e6301c0778c1a81e703cc07c8cb4839f35ac69280eb192506ce45781b301e203dc65a41b3980e03b460d419d82e2218430e4197894e00320c8c9410247048c0e840fd81fa06446cb834b1b99064607e8dc282f3227c0068f3304fa3c0a0b5ca9d09460a4413c8cf882a70bfc45c40018486169c0a98001150a14ec24c816b05f609e41bd8bd882d7179c2f28bbb177a12a44fa415f8a4e2eea0a5c56f177d010626b84990296057c0208c6882bf12a42588c668297135c0a58498800712a42578002813b057c04e8abf1a09057e68c8e8f051a3cba03cc07918dd052e7a38c6b09563d020a3c28b1bd104fe6f6828b1c2d04f66f5828b1c2904de21789008217135c08584988257344c6928ce119d634c43af844110c904a6220836b06bd043e08788ce823b0d5c55e410b801e042c071828518b1042e0858fa881eb03d47d4410b9a560a1478940f59d4a0a5c69540e587de003a071cd29181634ac26b885c819714647eb40c58aba126205bc3431f3a3a341a38f5e816709ac00340ab8b7e10842bd409d85220a5c738409998220392003c2bb0d3e1a8415e862d057202640038add013a123c2b985ee800f001c15c82bb013206cc065869f0d4243444448573120d001e15c8099019618b415d8029000e1a7c35082bd0c3202ac0d8816717da15cc05b85f701660bba05bc2f301670f2c21e40ab85720264065862d036e067c0ce8533057202640658029000e0af427580ab0bee0bbc21e80af0e820932055c2bd04320bc204cc2bb05721a7c35086210c32026204ec045012f2b7429940298c4218b431480290c3210ec0038901144100a615c86210c5a0aec350869f0c3210ec003890317d9001e15d82b90c42186434f86a1012e001c608827717da1812003c2bd000e085c17840078c5a0ae415d86c701960af40038add150a14cc839400785720aec36380c5012e18b41b2869f0d420af400380290ae62fb2014c1b11336032c247833d0bee01c401489db16a24052014c1b1000600a40d8899b17da2d445cd8bef179a1fa43248be6800f0ae415d86c70196031404b862d0d3e1a8415e809d091e0cf42fb80710156000c7028b811c8a38c46f58df921a2001c6c3881d06ae1012055c9db0b96212a04ec573033e17ba04cc2770c6d025e15d82b90a2a1a7c35082bd018a025c5f6821705e202640718924813318b41c9869f0d42032c29985ee812f18b415c82bb072618643148621109e0af42b9848f15ba41fc1dd83e4810f390c72286e11c290206815829320560a2c751407f83460faa03ec54b0a0101e67a884af1e89010679f84af1e8d00fe2e3884702ad00be3898632801f01fc01f823d0082096c007807f005e00fc11e807c808300bc03f800f007e08f427e80410cae14544a9404180fe00bc01f823d05aa0b5c1658227001a09b40208c8518ae313464484670c82) (ReplayFast.packedGroup 6 0x42843b3830504a900ee10a84eb1176160430181e1042a13ac45d8581007617fa0a3cc110a3a08242f7403b89d606bc10a88bb04f616042c2865d00ae0a740f785110a0a17bc01d823b04864244105870d039100ee608830503de0afc355803b108e1c343158267115500ee15f801d003607bc0a482212362086481d81fd0fb20f940a38e23007601ec3a0839d0eb508860f784dd0f1208841f2903b03f9085602b8c110cba07bc30e84ff0516160410a85fe826b05940a3813483fb2dec12081fc823303a408c421583de015c608865d0c3a13fc14581570a220c1413482be84131c340b441f98c560f920f2c1f9032e0d3c49141dd943a17fa0e7c1eb0bfd07267ff8673039506b60f081bc81f303e447740398bda00e414389770c4e124c4ee4173854a0b8c10541158392045463a817318820a5c601801f186505ce0e7817313ae045411e838b072606b20e7c115047a31ec49a8c7d05961b6c63f41c9860a04520d6c5170391045608a81ac839331e463d8c77095214020d6cc7b0dfa318208acc61022a1bac63f41159866073c0d681c9022a241463b8c4118c20c0402e866b18ea2d2c5f681b5002e309c2c6828f06ae15dc6404115839e06b408a8c32839331840e781c903b9073e63081cf03bb1bdc63e41cf83ba073c60b41dd835a318460180ed05f6192c50141cf8c9606b434e84250cd625b20d6c1ad18c1072641d82b6835b1c0463c418b8e1a22aa0bfc6550f9905c633d8fa90dce3eb20b0c2c905ae0c1420880210dca21ca056c0ad0bf20afa09ac60d07e227f2063c9131822031c2ab8384825317fc090c8570b860a2a08ecd771ae61b6c6ba411383ca08d40a64005800a0592087c26702c904162b985e30bce25cc01640c984ee0322077c0ef039d016e3a288dd0eee03a40ee401f836206d401a811303b205f42e69019003e0e4c4a489a300b6091412383bb0ece0d1c22d86e306620b5440183e907c600740118015026a074453883a709fe03f633a846a80b740641c98949015e273402d868b0c62116c1c886ef02c20034227837680b717343fd9019072625244d180af002e016c31885c107221d0c544859d042a074202dc249120a0d1c0e18486803f06d40be83b70bb640642e680af002e06c401a83931346016c00f82470ee2116c3a386e306623ffc3a686d90cbe03140288288803f06d40d8817d0b9a40642ed80351346016c0d686a704921dcc00f405b8bb6005c28988490966016c0d6844d04920d1a02dc245048e1dc43be8346809b0e8c1cf403983ca0a1a01bc05100b500d601b834704e204141238009007200d41f281f30b9a40643b88393039212cc3ae4035807200dc00784eb058e07cc0b681b1068e04141238009036a0b2c311810f0776406401a804d0d6a03f2026c3ff07f20b341e8810d009a1f6a087cb5b0e8104161628009006e094c1a3827101460b1c01c81b107ca018e0f9873f0b9a1a2c3ae86c30ee900de05882f904b20b2c089824900ee043c27f8557020a1fd4420811d00720b2416381f302da091400481b5058a062c1388063006e07240908161148d048607e83fd0f6a14ba07ecb850c6900de29e85ff139e00da031c51506b63e0c07e8062823b28ec12d407d80fa0ff41ff87a080fb1d841fc8ab8806f048452c852b02e204a41044009858e044c11c80a300120b2411d823d006e10dc4a6865b00c3176c1f240378146013c0d881f308de0744007838d17da1424286850100fa155c00582e7059e01ec22084eb0f2e035429b403583920b2c00f800f058a0b240da817f006a312464c8c21185a010c0308357049500d601b8ea31fa23f4c6b78dd7006a18fc08e4037806e3ab43718eae806f00dc02f8257137a092c40e82331af1095e1ab8dd90dc6376a125c649137a2af440e8fdf046740a4518417f9dba1b8c76f401f801e091c11989050496007c7628e571db209fc01a834b1d6e26f41638823036a3b544348d9d088205dc1da875700720f9200fc24704662414125800f04ae05fc123800f120a08cc1258257139a017c01b801f05aa0b4c198875914b620ac40f872504f2399c1a589bc84f329ac106c3c7068d007e01b824704ae273402f885906d6007c1064257848e0b2c16381b504ae09e401b801e84f3017c55b820d1f1e0dac7e542579f823a8c7c38dd706d611041a581770759007e415881f048e007c74489bd1faa0cfc1ab81b50c9a332c6da401f848e007c1a58fd5066e0d340da864d1996363a00fc82f10d220ac40f89bd1d3a0dac22083af003e2082125c00f0636312463e8c9918a20b24165834b0c92010c6108abd1951047e08f8602828f05941b483f50da5047e2d1811f0b9a0f940f387a8823f051c08f86570356080c53b88bd0c49047e3d9811e828f047c15c82db1226047c15c82e308461d3c0a2d00d07c904fe2d285af050904f615d8517057104960f488cd050d021e0438381126a390a043c13f1c2a04f4157812505c6021a09fc2c9024b35040a280a303e62e047188e15024a04fc09e8045055637ac1ac833f06ae0d2c7238e1f1b0e389c099837d005a095c2c188cc828b0b141658e45054e2e046fc81450d461aec16383c70d8e261485e86231c7602e46f58e411c8e264470f8705064105167218bb3047a1b6c720413f9a823854092813d05560abc6f58e43224e)))) (q (q (q (ReplayFast.packedGroup 6 0x14544b1814f02fe156c0578f4b019e068c4aa840c819f13ac0b68515005605fc2e680af0ab603cc01a831d02ca058c3a480cf032105fe01a816d0a2a0f940a7886b09d605b428a802b0ab603cc17c831d02ca05fc0c680e50f8a01dc52e8a1f20422cea0bfc7c30f7e20fc2eb83070f5505b601a806f8582007c53a4063803e40340be4035863a07cc16582c701e6156c0b6817f04e209bc89081a307ca403401a80190bd22a3c123806280330b2c89083e5201a00d43e585cd04e207cc163816d08ca188c1ad89f9003209141be805f00de003c1ff80b682ff13ac0b2817f0bb2006c00980e90323003c07283f7031905fe275817302fe0fbc0c6c7610ad2040c369417f84b6092400741738d6a12d20b8c599147905ae17f831c82af1e245f641518486082a0a3c3bb061616e209ec46510e504c6019885a825b42f40bf850082470d04639411f86fe24d40b54105886606a45a381d281b3178c28d40c98ede17fa003c64b0f9a1194003405780ae1482056c7231175026e3ae86850c660754389846b1bfd01ce1e38a2d0a8a0fd42b440578066244a02acc110d7a25e201bc8cd01d100461828010804f1f2c0b240118076406401b805705de00ec0088977025a191c17a8269006602cc22e82af007600cc1278251009601944c585330c3a01cc099818d0b1e0e542858753028d004601980b3007604b402b86470022009c04d823502a20f92013cc111d06026c01d822d02e6118c0e54011806602cc01d812d006e015c177864705ea09a400880d9015a244c082805502ae163c01389ff051603240c2857304ea09942d94105802206b2056c9130b4616c43ae862b0cda1cac41a87550e1a1c3c30880ad037a11a40ed87410e3902b602a858f0262009a008c105006e015c177826905ea191c01d812d006602cc091801104ca05c42b6811f04f60a0c039802d067a01b405681910eba19b4395813d0a0606bc2c5419180da403a0b8c03b04ca04b40918033122605c42c7873501ce01b407c8a710f6207541f24171807604b4091836121c614e4073884701f31d740fc40118066041401b805712860594177826905ea00ec09680f913fe0a2c00880550b5a19bc47e90e10f62155c7aa82010b722ac479d413d8ada01b41f98847213618ac3958754823f0de4032811e8247168413a85c300230a3414587350022039a082c0570076073202bc0f9007604b4082805700a230448174105807604b4025828b03ee17fa07cc03b11dd015e01d803312260ae415782df01dd00de019803b020a00dc172803b0066041409682d9027a2ff41a280570ada07c4059821b0432072c060853302ae135407c87090bdd0416028804b011f0ae416d80ee806f00dc0f8803b006605c415c82db011e187403480ef93e2048a047c03305720b6c489803b025a03040f8821b0432055c0168533020a0a2c2c7812f0a16023c077826d03ee051c2d9408f811e048a0b8c03b02e205ce0da860482e300ec0968c11205e00cc0f880b30436072c0a8846307c900de01b840b125100de10d840b03e200ec09680330166072c0a88217043216e413383e309ba0cac01b82b882a318ac4e2412d8caa193c4bb40b7859a1c84151403b816e00ec140827d00660c141058319057502de01d80f30caa02dc13586c0816f00cc05b8121860a0ae207dc2a9052a094205bc03b01e607fc5e680b714ed03e647381ba816f2f340d88b50814f068c7ae405785762f3415c403b80ae144432a8033060a00ea04dc05101f501be05b805f8cf20dda02bc30500660b0c489805117fa0a2432c85c31942162a01dcbfd00a21fba01cc1710cf61bfc3768fb2806703e403782b106120aac15b865d00ae00ec5fe8a81053a07bc01c80af039e287412680c5201a082c3a181b5036238840e490991ffe263c30390c90436403c3308c9f078e25ac0f682eb0242054475f8c6d1dd6356c6d98f1f014e097404d8033025a184c02f87d482a305443778d5882a31bbc774919f1d79048637b812101e21bf465141218dfa35e201cc03b1502197402b8bfd03d6077407c806f05620adc01d8a810cba015c5fe81eb053a07bc090897700720a1c1a984931c41048614e865d00ae00ec5408bfd00de0adc15880f9018a29dc10581b51c42415c84c40f9807633f203aca0305e20864299907480df01bc01d807501f2197402b8a81053a26ec39c9075035e426207cc07500de0acc02b865d00762a045fe81eb053a0ab40f790b7140641d429981af0432122c84c84f705e21d9c423407580762a0432e805717fa07ac301406f8cba015c01d8bfd150203e4182806e80e700740a8861c80df048401d8a810cba015c5fe82bf00de07a40b98191043a2eb410582dd207601d403980af16f6081c13382e1044105ce01d8cfd02e501be15f803b1502015c0f7806e824300ec540865d00ae2ff40f7823b01120afc037c61d04d2055a01dc0570cba07bc6088215007601bc11d808900d6019c145900f21fe2fd44ab875c80df00ec60881bd00de067409081e0833b0acc28881908243197402b803b123a3044090806f0bd6085428e80f30516162c10481fd0b163044870893703de0c1415f841907ca0fcc0ce8263044320a40d94209a18a07f40ad895683fb086481d406f8076085432e8057053a01bc090884709fe0a2c2c587070eca) (ReplayFast.packedGroup 6 0xfdc1f780f913c6063201ac0071822015c32584ff203223f43358011158200d20a7c007029e0b8c196807c829f001c27c807c8107001c80c808307c9052e42b8284826b0f1c09a40cf878e033a00cc01902c9051e0ab8164820b04140b240a7814e059209bc41f02c904be1e3842681fb0ce40b240f9878e18ea079c48702c903b61e3838e804b0f1c01240e791d2059206dc32902c903361e3898881870f1c18940bd878e25ba054c1c102c902765d8816481371d8c0b24099878e1e7a04ac3c7065d02367ae816481072c0c0b24081951a059203fc73b02c901e61e385d880e7036c0b2406d9b160592030c8d102c901261e386ba807b0f1c47240378f1a0592014c32b02c9008e1e3878e803b068c0b24013886a0592003c0071822004a00ac2430492244a009c00701e60c742758023060a255c212855b0056004c00e803d1226055435f80f90092180c03683e500c201cc01b8015008e00a4318805f087a16e4193810c80530f9401e8007060a08dc0c1868505ea465402f8029087901ce2b886330741018600386bf0bca0182036c0070d7e388c20e808d00c317b403040498bfa17340f3841d07c9007600380f3063a13ac011830512ae1094024820501d2007407c909102b2247431285fd0311018627580f3000e0c7445b891d11b617f402380370c56062a009c06501d2004c0734059907a1f9c5114029870e0e0c46d81af03bd008e0118029007b001c133830502a900a601184eb0056156c0798007063a00a4182891302aa00f435f80a905be0b6c073907f21ca00740368741034e23f2014c007060a005c01184eb0056156c0798007063a244c0aa86bf0d7a1d74014803d01520cec45d80e6807b01840b24029800e008c48986bd0d7e1d742e680af0ab600ec870836100b218747aa821921ca211c13181831145008e275802b0ab603cc003803b063a07bc01485fd0046026449b90e106c23fec35f86bd05660594101861d007a1d744238061829201cc09a810305360fd41f6818c807b00d43978165007a19fc01f86fd113500fe8d1860907ea1cca01ec165007a01cc09a807b08b231ac653829b06021c7a01ec89b191203dc68e402f83de08143ae815a8047008c00383048047014c01485fd09d6156c07980070076008c1098a270bc6139c01782410ca200f447e909b0f06161c0c2403d8ca2090402981ef0eba1dd43c1863303ea1c9c0c288bb013500d647e83b907c900be003803b00460afc51384eb00560c7410582dd04aa0b8c017826705c2051c0d9402f8e8244441f24023805206bc2fe81ef09d600ac2ad80f3000e0c7405e88db006a0074011812f0266039c01e802f213611ac6cc8168805f0c740798007007600bc37e86eb184632940758d34807b409407e8a70805f0c740a4802911b6001c17486bf0bfa07bc2ad80f3007600bc01e80eb18d6314c62f86e3079a31bc0b29025078500d601481af09d6001c05e88db05d21af435f80530bfa07bc079803b063a05642ba8f250e121cb40b480af0ff618cc3ae821f07f608a44018035007e0bac04a806100f21b8c6358ebd04c23ba2030c6fd00c21bac652406181ee112a01ac4eb01e60c740a48035007a114437e883d00f6303201ecc0114da12bc684403581e6001c01d831d09e200d407580ed18ce31ac6298c4b007a18f423d8407111500d601786fd01ee307a017cc151aaa12bc6ac4029800e22dc0de8bfb1159001e01a8029000e244c15f831d01e6156c01584eb05fe00bc0d081a313120544067402f89d600d4014800712260afc21281bb0fba331c513851f123e139c148914307ce2ec417083e5005e082a003c029006a0c74288850705fe03cc2ad84eb00c2055404e8323000e22d4257807f037206ec46d85fd01021b240074081808e03a401b801b00d2019481282a080ff17b421f406189d600ac17f81a503461184067402980520d1c27580f3019a030c01a851507920c74074806500c207641884061805200d4275831d019a03cc074829f0a2a030c2ad807f0a2604dc21e81e30486018446687530416020c301407f85fe13ac1e480dd019e03a403f81e3053e090c3d3820a80ff13ac07481e30486018446685fd0a5a26241e0406195ee26242cd4029819a00d428a831d03460184014824301e6156c27580e9045608fc03f8223010210d43c4907112062122040c33909d604dc040407f80ca00d42d4807f204a2b741ee82f481030bfc0748223010200da09bc5cd07c9020657b859b17820b8435a80b7177101fe2d48848805301840d180cd006a145428481551352212482083db01e61e2401a802903460c742ad84eb01d201a4032806705ea1b6481281830ef600dc85685cd0e8101860d185090a2a144c01a831d001e01840aa8a831352020442490410f121e2c07984af08ae0bfc44281b500be2654438876b10f5018606680350a2a142428980610d7201fc13888070c2e04dc2ad86d9041504de0d1878902ae266c2d3815f02e20d440a5407f8a2a144c01a819502f205ac22184af01e5018635c8513006a0c7407982ff210500d603180f3006a01fc16382cb04760c7417c855b005613ac06787cb0fba3fd403040cf801e059407283f70ad218ec183876080ff00d411d8347006a068c0dd8053125e201c0d181bb0c361974513908d026e01fa01ac03502da)) (q (ReplayFast.packedGroup 6 0x82c17182e1029206cc1fa83ed0131003e80681b1001e008e02580412281003e80681b1015e017c275805903c24064105805d001e0aec15e80a300363fec22f8d7b0c361b64062807b007e043c076802301fe2fb201fc2bb00fa2a0a00dc03b00a20232007c65b129200cc22f4009807e078400481b1009e059c275806d011a0bfc00d809f0146029457b80cb03262fb42fe800f0232090c062823f0456082c81282ed0ef21e941f2400f83c20bfc0368009009e023405180cb0bfa2bdc04f80a5036213ac007819500ca051c02c807b02ee03140c78cc70452044c80382f080cb01b40b980e50ad21b4c00c810100f603143b0403f809e07bc30181b70b3e17ac00e819f0a6600fc036812f078100fe30188570b4229dc8068605009e13ac18482b7011e00fc03285410dae0f9201fc08f03de00fc04e80df199d00fe053872f007e1f1438c8c3a814f318c37b800c813b01ec09a40978612078403f40918f7a1f0c02c816f14bd000600080a680eb000403a408f80020c3a046c00103a1022e000888e8113000426a408780021fba041c00109bd020600084f280fb000406b40798002466a037c0010c3d01b600086c680d70004710406980020232033c0010fe1016e0008da280af00043ed4055800215e2025c00116a101260008080808f00041b34045800241d2021c0012001010600090b6807b000439c4039800242c201ac0011c7100c60008206805b0004360402980021eda010c0010f5d0066000871a8023000459c400b80022cda004c5570a861eb2003c0010c521c448cd4003800201441448bfd0cb243fa000c4eb0006000401a8007063a0024019813109fe155c008800b008203dc071401189fe00240018007000200cc8248053063a03a401085c31175002600380010006002400c80290022012c16580570d7e04a2014c019000200240f9800700aa000c18e85211582412435f804709fe03a40358067015a00842d1841907c9008600385fe803300240018001006a001c00c80110a420aa404782508033000c0038855059603ba004c0010242000e6088001800200e40008029001208ec003800310e6006400380290002002411d8003027a195443984e900f1000e0038003063a0004004823b006a0584196802912c602240458091048a00b401080d10dca10440d589511e96195402d813f221a0e72016c007000600040048035005222fc2368089048a0b1c2328655158204fc06c814b0b5a203c06180e700da2402014c001001208ec01a8007007a0efc54782c10596304a004c00100c600040018007006a1404117802908ca0b24004831d077e0b4457e40298012000c00380350a0208bc2388001005201bc28b81ab00421b942084009800e000c01a8cc70a01000e000831d006a001c2ab80030476002c01682c9059624d408e80eb00121152016c001063a000c11d8557006a001c01e8cc70215002600480868007000418e8557006a001c00180f5003e3902001c001063a155c0038003006221ca001c001063a001c016800304620914238867d0aae00d416482cb008a3a447658d631b223eb44408043157a188c20b404580020c74003802d000608c412284710cfe155c0188001058e0b2400385210c46011414b8d471d0e395474d8a33082e0dac22082b4808b182c095402d863a155c014802d00020b2c01a80071f3e234c6c8402d863a155c0148007005a00f446983be807b000401cc0070063007c302402d800200a416282c70592001c7508be71ada3ef476b8299052e28cc7e68d2910561a8c31180bd017241447e78f6f06b20db454f4029800e21cc5d085171d423c3c13f8f9e800300d4003831d05fe0004014855702a61bbc7a44029800e0004014802d198e0e12016c31d000e00d40008977005a0b8c19681970a9e01f2016c007006a000418e82ff005900a6003803500020c7417f8029005b05e437d80ca80530004003831d05fe00d4020904d088e25dc36683c9032e00e405880a305c60334170832d020a039c018802d005204cc03e854f070a3d242ee8a57047e1ad40f28a348063001c01a809d0081000601c831d05fe00d40038517008200c4035814b000e0c7417f80350072145c020803100d201940008623126a155c0a9887d1e9a39cc79f8d571d760d640218a331fca26f2018c039000e0c7417f80350a2e01040228001014611b40168573007a03a405c8030807b00e428b8035000e04fc2b980010092007405c8139036a0cca000c007006a23c401c8007063a0bfc01a851700820114287846d130a260400080971fb500e618e82ff006a001c041811f007a0ae424f89810dca048c01c403d863a001c01e8083800e244c6638520807b047c2ab854f12c600d423286a30caa04b420484e92092011c272803d01060276035814a8107109418e82ff006a001c016813300fa027436c867a806b0c7404180c9048e00d40038241018e26a41c2854f019e0844223880d071a01f437a800c819f0c7404180c9048e00d40038241070a153c15d80c7029e003a064c0350106001c608824700ad00d604180c9048e00d2064c9630c96020c00380c911fa13fa041c0f909fe001c80c82490bfe168418e8a9709d60be4041815105a6402c067830482a30c742ab800704023e0c03d883e81f3020c003831d09fe13ac54b803508a6) (ReplayFast.packedGroup 6 0x1e00088cb002213ac003800f0f7e01343e08a05107e004c4a281e08027002c007800700021efc41f8a05009a181453b82f70e9611cc25b4011800245541f2400f801e000c29891550001003e00080070a4a000c298809b0e660dd43044007800e170c8c38022800f002c00088cb001e175c3c28167005604ec05880070e65003e46587bf001e004c03d80110e95004e27586d28023002c307813b02ce15a2007c1070ad1001e35985508003009c005800f002a004c00383e509d61efc41f860302ba0784000874b0ad617c40088199033600a40344011801613842a381bf0bf61b348794001801617fc30181e1020200ec0ae856d0b12000409d802f10f20ef42e4400f800e003c1f284eb0bae1ccc3d587d10de6006401b81e1002218043c280390ada0004106830906920de201bc00b062a0004014c5a900c1006600584eb0de61eac399800f0bae001c1f2859f0b8600043c283150021001e00784eb000e170c42b80150bae1ccc3d586f30f0a040c0084015801e0064005801310ae170c27587bf107e1d2c0ae80e10dba024a009c7bf0ec1001e0058015000e034c20583e509d620fc013860302ba07840e288150872004c4288029220a0c542cb87c10b7a00ba00ac3e509d616a42f2883f0c0617fc0f08543004e0054014c7610f7e1eaa013c00f0047175c00cc7bf0ad1005600584e102ba4152008c00b0046049c09d857e800f001c3018011002a0f940368439060a0ae4059808705b2010c21183c5049d005603681ef126a0acc32b820300e9004630181e10bfe023c2758011000e003c1f28015057e0b04182823b00ca00da00ac00b03e60b8416390a70416244c135865103f608d4313401180260f92003c3e500260f943018029036a06c40f085ff011e00540038019050219347fd872d085a1c2403c4007801e02c430181e1008200542ff808f09d620fc1f28029036a06c487f8011004e09cc10780070415009e87f85ff0032011c01340418016155437b86b300ce1b742ee876080531e9403540278bfe023c00c8225000e229c3758ca901e235f2003c17d056211d41c3800701290066105817d0609005630181b503620f940208491004e11d421c80948023002c2d5874b062a1e8a007c1d9020e181404783348007000c3cd84eb00b1000e00580190f3607640f0800f002217343da90190ad2000c062820f0ec228943e080b706b9000e005801903c207643da856902ba00442e68015036a000c2c4804f10310056005800f00320784014806d00ae02d485380151a6608ec77a85e88053003c0ba801903c21ed400881d9031a00a42b4815d0fa640642e6803b14e6014440c85d5007e3c940d78015063e082a028c00b009f17c423980ab028600ba007c79b001e0f9201fc5d5035e012a007c01903c200fc027807b0b7e05740ec879b0f6a00dc0078781013229e40cd8813102a21b4404817b005d00de005806d00ae0bfc05a8c6d00c6303a007c5cd0bfe00ec01b8175005e1ff40074037821e17342ff803b003a1f4c3a480a9005e00dc00783970eea0c0c326878301e5003e005807b07aa04543a5800f1e49013e005803f02ba00640f0855503b21e6c42b87b507ca17fc062876109c21b3c18680d5020206fc45881c70076066440d8045038a08b411380db016d01160a689bf0036237a01fc01903b21ed42b440298e8e1a140a040198f360512008c79b07c9002e00580290031002e3de87c500520044057800a807b078404b807f00da0bf430282f7022e0c5c1e080491c2100a63e180288047078401181b700da05cc00e403983c204440dc81bd0342067c042402980721ed40144039815e020201ac91301f60ae2018c06d0d6a0ffc006402180361efc3e184eb006200bc01c803d001a00fc1f2874100421bcc00287510bea1dfc01a86551e4a1f5c3cc8784807f13ac3e187b500360e5c80c9189015e00ec792855900b20eac3c3403d8f861ed43df86b300aa02bc01440398f8600bc01884eb0f6a1e543c883f500720f940028740807313ac00d839720324624057803b1e4a156402c83d90f0d00be01787d880631f0c3df806d0d6a00341ff8839005f02bc1bb401b8036091c037801b0c9a003c01e872f20b21d9486280bb20ae23f412081eb01160aec2ce80a309d61d0434686910b661b2c249805a8037003c00d83550e5d006e00d84eb001e0f94017808b0e8200140278304805f003c32d905722221d0200dc01b001e3284397401b801e13ac00b872f0e8213dc2b685c30b12167438587070e12000c050808d00361a3430081250bc1009e32980390ada0112011c1e10685003e00b87670ed61db480c900d015e078400781b5006206bc01180270116082c15f823f0fda014c354802f063e044c36a808e805f061c6bd83a70db1009e3b6900d001e06bc011876702b6403400781b5015e1dac16082cb0c5e017c1b18a8f0609003e007802700c60c12013c00f2032009c027803b038600bc016c653005900be80c800f004e013c01d81bb033e02fc05782f92312017c27580910ed600bc52b803f0581013e122820c805f18a401381bb033e02fc057800f05f2462402f84eb01221dac3b6804f005e0b02027c2a5007f0b2c12d82c707ea0264086400f815e017c80681e123121dac3b6800f004e022c11f820d0066295c0e180410106))) (q (q (ReplayFast.packedGroup 5 0x6c3f985930016016c2c8801303010026002801500ee049c0208009119602bc03990210041005600483050029005e275800500b202bc00b401b824e010400488cb100a202c80f87f900960c94039801c801f0044002800f015e001a00ac009003e0304059806f024e010442b85ff230e00ec0128015176e006c43080290b66089487840298e921d441f2401b824e215c03889130086053200ac01f001202cc00d8083002a043a00dc857003e180c012802b005e006c8c380b100520eec00281270082002446583e5001e0084039819b021100a6093804108362cd43ec401b9196002404480b3024e0104045801b005a06c45da8f23057617bc21c8d82804b002442b85ff0076461c00f80b3024e010427588cb000a00a40578073002e003c0108025009e066c2468109029a02c402189128053002442b85ff007600a41f2401f90ae0024019801f00530754022401f807a007c093804109d6012479083e500520e7421c8f2c80930024028403d80120e5c01e804900a30f9400a80728093215c8c38127008213ac004800507ca005c007805300e500f642b8009006609040224015802a016a00fc3050013232c42b81270012180c011806d004e003401b801f16d200ac0178d151a4e08e402482c0801301b4013800d006e00c470c8bc100a206d4017800910de012415d4001807a0002005c5290015000e001839e80b7075c000405782de000202ac5530015014e12f800080a3429c005404f8a9a002a026c001128e002a025c82d0001011e001899e80830c04000403787de0002018c2fd000100be22280008057113c000402988920002013c6b70015008e05a800a8043000c59d401d80062cf200cc0031685005e0018a1e802b0fb40004013874a0002008c7bd0001003e0018a5c800f000c52f40058f8a0002001c7c30003002c00280010006406480680af0b9a177c359800f0f0e001c297803b07ea00fc006400f8006000405785df201a078427586af2032003c3ce80c500f646242ac815d10ce14ba007c00b000202bc00184eb0d5e46242ac8005201a078418a85de800b001c002900d0001001e0008003015e14bc01885de800b000c003800f000a177c0108011000600142ef801d0c9a00843c180da80232cd4000400f89d60004057800b003a0004001852f0bbe1abc40887cf0b9a078401085b50d6615543c3804b001a3e2c3c8803b1f2217540da8136800f002c00b801d0002000c00784eb000e14bc2ef86af10221f3c2e680210b6a1acc3c3804b001a3e343c886e31f223e3c3bc87290e99003e00087490006001c2ef85cd00421de2003c0af00030004003809b07c9) (ReplayFast.packedGroup 2 0x4405780070032013402f4007a03200ec0089189015e001c80685cd002e002c0208ffb0b0e00fc0da805f00ae04da005c30903c206e400582f300de0d242998bfb121e02cc0218034801707843028039023604442124009866a003c00b88cb0012002c008801c8017005c0ae8127002a01dc0208011064a)) (q (ReplayFast.packedGroup 1 0x3c000802307c21fdc02a400389d600240058041000a005c03d800707ca011c06e8073001e012c8108815004220248aa800307c1001e004800b002e) (ReplayFast.packedGroup 0 0xb800300da009c006803700620024017802b01fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28224 : (runProg 6 (evenMask 217) (s28224,get4 s28224 0) p28224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h87 h90 h94 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z4992,Z908,Z908⟩,⟨(R Z1540 u14 14),Z6719,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R (R Z7323 u16 16) u94 94),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z164 u20 20),Z3614,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1101,(R Z5471 u126 126),Z1101,Z1101⟩,⟨Z1772,Z6846,Z1772,Z1772⟩,⟨(R Z2652 u20 20),Z7438,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z377 u16 16),Z3878,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R Z5750 u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1967,(R Z6973 u94 94),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7599 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4584 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1392,(R Z6270 u16 16),Z1392,Z1392⟩,⟨Z2196,(R Z7175 u16 16),Z2196,Z2196⟩,⟨(R u45 Z3121 45),(R Z7739 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z972 84),Z5055,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1594 u23 23),Z6744,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2511 113),(R Z7349 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1119,(R (R Z5606 u90 90) u126 126),Z1119,Z1119⟩,⟨Z1837,Z6872,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7468,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,⟨Z1276,(R Z5777 u126 126),Z1276,Z1276⟩,⟨(R Z1995 u110 110),(R Z7006 u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2968,(R Z7643 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4724 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1420,Z6406,Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z7216,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3248,(R Z7777 u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1030 84),Z5258,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1626,Z6783,Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z7383 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3721,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1146 u94 94),(R (R Z5650 u90 90) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1870,(R Z6918 u16 16),Z1870,Z1870⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7513 u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z474,Z4338,Z474,Z474⟩,⟨Z1313,Z5861,Z1313,Z1313⟩,⟨(R Z2048 u111 111),(R Z7062 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3019 43),Z7668,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4827 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u84 Z1457 84),Z6478,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2252 43),(R Z7248 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3277 64),Z7799,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R Z5431 u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6819,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2575,Z7415,Z2575,Z2575⟩⟩,⟨⟨(R u87 Z343 87),Z3823,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),Z5706,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1892 45),Z6940,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2844 56),Z7568,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1330,Z6062,Z1330,Z1330⟩,⟨(R u112 Z2086 112),(R Z7138 u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u64 Z3070 64),(R Z7698 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z4876,(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1510,Z6610,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z7295 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z934 u90 90),Z5009,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1545 u14 14),Z6724,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u49 Z2491 49),(R Z7328 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3620,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,(R Z5506 u126 126),Z1105,Z1105⟩,⟨Z1781,(R Z6851 u94 94),Z1781,Z1781⟩,⟨Z2668,Z7449,Z2668,Z2668⟩⟩,⟨⟨Z384,Z4008,Z384,Z384⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5758,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z1973,Z6977,Z1973,Z1973⟩,⟨(R u113 Z2924 113),(R Z7603 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z602,(R Z4616 u126 126),Z602,Z602⟩,⟨Z1399,Z6306,Z1399,Z1399⟩,⟨(R Z2203 u110 110),(R Z7184 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3147 109),Z7754,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z5220 u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u87 Z1603 87),(R Z6755 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2515 113),(R Z7357 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R Z5611 u90 90),Z1125,Z1125⟩,⟨Z1849,Z6878,Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z7476,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R Z4116 u126 126),Z406,Z406⟩,⟨Z1293,(R Z5788 u126 126),Z1293,Z1293⟩,⟨Z2018,Z7016,Z2018,Z2018⟩,⟨Z2986,Z7648,Z2986,Z2986⟩⟩,⟨⟨(R u109 Z660 109),(R Z4732 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1429,Z6422,Z1429,Z1429⟩,⟨(R u107 Z2233 107),Z7225,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7782 u94 94),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1034 84),Z5267,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u64 Z1632 64),Z6789,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2532 49),(R Z7388 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R u87 Z1177 87),Z5660,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1877,(R (R Z6923 u16 16) u94 94),Z1877,Z1877⟩,⟨(R Z2785 u126 126),(R Z7532 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,(R Z4422 u90 90),Z483,Z483⟩,⟨Z1317,Z5982,Z1317,Z1317⟩,⟨Z2053,Z7078,Z2053,Z2053⟩,⟨(R u107 Z3035 107),Z7674,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z753,Z4839,Z753,Z753⟩,⟨Z1467,Z6518,Z1467,Z1467⟩,⟨(R u107 Z2272 107),(R Z7257 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,Z7808,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R Z5440 u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6823,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2591 49),Z7420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3845,Z353,Z353⟩,⟨(R u87 Z1193 87),Z5710,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1925 109),(R Z6950 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7573,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4548 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,Z6086,Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R Z7142 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3092,(R Z7703 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u94 94),Z6638,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R Z7300 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5019 u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1576,(R Z6732 u16 16),Z1576,Z1576⟩,⟨(R u49 Z2499 49),(R Z7335 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3637,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1109,(R Z5588 u90 90),Z1109,Z1109⟩,⟨Z1807,Z6856,Z1807,Z1807⟩,⟨(R Z2675 u120 120),(R Z7455 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z392,Z4039,Z392,Z392⟩,⟨(R u84 Z1244 84),Z5765,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1981,(R Z6992 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2937 113),Z7614,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z612,Z4648,Z612,Z612⟩,⟨Z1410,Z6326,Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z7192,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3171 64),Z7764,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),(R Z5238 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1611,(R Z6767 u16 16),Z1611,Z1611⟩,⟨(R u113 Z2519 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨Z1133,(R Z5619 u90 90),Z1133,Z1133⟩,⟨Z1856,Z6889,Z1856,Z1856⟩,⟨Z2734,Z7484,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z437 65),Z4214,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),(R Z5816 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2026,Z7025,Z2026,Z2026⟩,⟨(R Z2996 u90 90),(R Z7654 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u78 Z699 78),Z4772,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1437 u20 20),Z6438,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u107 Z2240 107),Z7233,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3263 u111 111),(R Z7787 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1038 84),Z5274,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u64 Z1640 64),Z6802,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2552 113),Z7398,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z3773,Z296,Z296⟩,⟨(R u87 Z1181 87),Z5669,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1882,(R Z6928 u16 16),Z1882,Z1882⟩,⟨(R u87 Z2828 87),(R Z7536 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4458 u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1321,Z6007,Z1321,Z1321⟩,⟨(R u56 Z2061 56),(R Z7109 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3044 107),Z7679,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z775 u111 111),Z4859,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1487,Z6538,Z1487,Z1487⟩,⟨(R u107 Z2276 107),(R Z7261 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,Z7823,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R Z5452 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1731,(R Z6830 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z7427,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z3858,Z359,Z359⟩,⟨(R u87 Z1197 87),Z5716,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1943,Z6960,Z1943,Z1943⟩,⟨(R u56 Z2852 56),(R Z7579 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4556,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1382,Z6174,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7155,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3099 u128 128),Z7727,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1523,Z6674,Z1523,Z1523⟩,⟨(R u45 Z2334 45),(R Z7305 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z5034 u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1584,(R Z6739 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2507 113),(R Z7339 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3653,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1113,(R Z5598 u90 90),Z1113,Z1113⟩,⟨(R u107 Z1827 107),Z6865,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7459 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z397,Z4046,Z397,Z397⟩,⟨Z1261,Z5771,Z1261,Z1261⟩,⟨(R Z1990 u110 110),(R Z7002 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2958,Z7627,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4670,Z618,Z618⟩,⟨Z1414,Z6374,Z1414,Z1414⟩,⟨(R u43 Z2223 43),Z7200,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3183,(R Z7772 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1026 84),Z5248,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u87 Z1616 87),(R Z6775 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2523 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3713,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1142 u94 94),(R (R Z5636 u90 90) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1864,Z6897,Z1864,Z1864⟩,⟨Z2754,(R Z7503 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z455,(R Z4248 u126 126),Z455,Z455⟩,⟨Z1309,(R Z5837 u126 126),Z1309,Z1309⟩,⟨(R Z2043 u111 111),Z7032,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u43 Z3005 43),(R Z7658 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4800 u90 90),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u84 Z1447 84),Z6462,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2245 43),Z7240,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7792 u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3566,Z87,Z87⟩,⟨Z1042,Z5300,Z1042,Z1042⟩,⟨Z1657,Z6812,Z1657,Z1657⟩,⟨(R u113 Z2556 113),Z7411,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3799,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),(R Z5685 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1887,Z6936,Z1887,Z1887⟩,⟨(R Z2834 u120 120),Z7548,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4474,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,Z6046,Z1325,Z1325⟩,⟨Z2076,Z7113,Z2076,Z2076⟩,⟨(R u64 Z3057 64),(R Z7688 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z4867,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1505,(R Z6578 u94 94),Z1505,Z1505⟩,⟨(R u45 Z2299 45),Z7283,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7835,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z154,Z3606,Z154,Z154⟩,⟨Z1097,Z5465,Z1097,Z1097⟩,⟨Z1755,Z6842,Z1755,Z1755⟩,⟨Z2626,Z7432,Z2626,Z2626⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨Z1201,(R Z5736 u126 126),Z1201,Z1201⟩,⟨Z1962,Z6965,Z1962,Z1962⟩,⟨(R u56 Z2856 56),Z7593,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4564,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨Z2176,Z7163,Z2176,Z2176⟩,⟨(R Z3103 u128 128),(R Z7735 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4985 u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1530,Z6694,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7314 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z921 84),Z4999,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1541,Z6721,Z1541,Z1541⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z7325 u16 16),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z165 u20 20),Z3615,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1102,Z5472,Z1102,Z1102⟩,⟨Z1778,(R Z6848 u94 94),Z1778,Z1778⟩,⟨Z2662,Z7442,Z2662,Z2662⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1222 u20 20) u23 23),Z5751,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1969,Z6974,Z1969,Z1969⟩,⟨Z2893,(R Z7600 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),Z4586,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1393,(R Z6278 u16 16),Z1393,Z1393⟩,⟨Z2197,(R Z7178 u16 16),Z2197,Z2197⟩,⟨(R u45 Z3125 45),Z7742,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z979 87),(R Z5056 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1599,Z6745,Z1599,Z1599⟩,⟨(R u113 Z2512 113),(R Z7351 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1121,(R Z5608 u90 90),Z1121,Z1121⟩,⟨Z1840,Z6874,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7470,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z402,Z4111,Z402,Z402⟩,⟨Z1278,Z5778,Z1278,Z1278⟩,⟨Z1996,(R Z7007 u94 94),Z1996,Z1996⟩,⟨Z2971,Z7644,Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4726,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1423,Z6410,Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z7217,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3250,(R Z7778 u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1031 84),Z5262,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1627,(R Z6784 u94 94),Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z7384 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3722,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1147 u94 94),(R Z5651 u90 90),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1874,(R Z6919 u16 16),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7522 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z475,Z4340,Z475,Z475⟩,⟨Z1314,(R Z5862 u126 126),Z1314,Z1314⟩,⟨Z2049,Z7069,Z2049,Z2049⟩,⟨(R u107 Z3028 107),Z7669,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4828 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u84 Z1459 84),Z6482,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7251,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7803,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1067,(R Z5433 u90 90),Z1067,Z1067⟩,⟨(R Z1676 u128 128),(R Z6820 u94 94),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2576 49),Z7417,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3830,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1190 87),(R Z5707 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1898 45),Z6941,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7569 u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4528,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1333,(R Z6066 u94 94),Z1333,Z1333⟩,⟨Z2088,(R Z7139 u94 94),Z2088,Z2088⟩,⟨Z3076,(R Z7699 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z4891,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R Z1513 u94 94),Z6614,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7296 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3436,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R Z5010 u126 126),Z936,Z936⟩,⟨Z1572,Z6725,Z1572,Z1572⟩,⟨(R u49 Z2495 49),(R Z7329 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3632,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1106,Z5507,Z1106,Z1106⟩,⟨Z1782,(R Z6852 u94 94),Z1782,Z1782⟩,⟨(R u84 Z2669 84),Z7451,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z389,Z4010,Z389,Z389⟩,⟨(R u87 Z1235 87),(R Z5759 u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1975,Z6978,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z7607,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z603,Z4618,Z603,Z603⟩,⟨Z1407,(R Z6313 u94 94),Z1407,Z1407⟩,⟨(R Z2204 u110 110),(R Z7186 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3150 109),Z7755,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),(R Z5235 u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u87 Z1607 87),Z6758,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),(R Z7358 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,(R Z5614 u90 90),Z1127,Z1127⟩,⟨Z1850,(R Z6885 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2725 113),Z7477,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1299,Z5789,Z1299,Z1299⟩,⟨Z2020,Z7022,Z2020,Z2020⟩,⟨(R Z2993 u126 126),Z7650,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4741,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1432,Z6426,Z1432,Z1432⟩,⟨(R u107 Z2234 107),Z7227,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7783 u94 94),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1035 84),Z5268,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u64 Z1634 64),Z6794,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2549 113),(R Z7389 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3763,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1178 87),(R Z5661 u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1878,(R Z6925 u16 16),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7533 u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4426 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,Z5990,Z1318,Z1318⟩,⟨(R u56 Z2055 56),(R Z7086 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3037 107),Z7675,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z772 u111 111),Z4849,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1468,Z6526,Z1468,Z1468⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7258 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R (R Z5441 u90 90) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6824,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨(R u87 Z1194 87),Z5711,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1931 109),Z6953,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7574,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4550,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1365,Z6094,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7146,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3093,Z7708,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1517 u94 94),Z6646,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7301 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),Z5020,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1578,Z6735,Z1578,Z1578⟩,⟨(R u49 Z2500 49),(R Z7336 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z189,Z3639,Z189,Z189⟩,⟨Z1110,(R Z5590 u90 90),Z1110,Z1110⟩,⟨(R u107 Z1815 107),Z6857,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R Z7456 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z393,Z4040,Z393,Z393⟩,⟨Z1254,(R Z5766 u126 126),Z1254,Z1254⟩,⟨Z1982,Z6995,Z1982,Z1982⟩,⟨Z2942,Z7618,Z2942,Z2942⟩⟩,⟨⟨Z615,Z4652,Z615,Z615⟩,⟨Z1411,Z6334,Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R Z7193 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3173 64),(R Z7769 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),(R Z5241 u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u87 Z1612 87),(R Z6769 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2520 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z250,Z3707,Z250,Z250⟩,⟨Z1134,(R Z5622 u90 90),Z1134,Z1134⟩,⟨Z1858,(R Z6892 u94 94),Z1858,Z1858⟩,⟨(R u56 Z2748 56),Z7490,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),Z5825,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2028,Z7027,Z2028,Z2028⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7655 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4774,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1438 u20 20),Z6442,(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7234,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3265 64),(R Z7788 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1039 84),(R Z5275 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u64 Z1643 64),Z6806,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2553 113),(R Z7402 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨(R u87 Z1182 87),(R Z5670 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1884,Z6933,Z1884,Z1884⟩,⟨(R u87 Z2831 87),(R Z7537 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4462 u90 90) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1322,Z6014,Z1322,Z1322⟩,⟨Z2062,Z7110,Z2062,Z2062⟩,⟨(R u107 Z3045 107),Z7680,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z776 u111 111),Z4862,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1488,Z6542,Z1488,Z1488⟩,⟨(R u107 Z2277 107),(R Z7262 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3324,Z7827,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,Z5454,Z1093,Z1093⟩,⟨Z1742,Z6833,Z1742,Z1742⟩,⟨(R u113 Z2612 113),Z7428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3859,Z360,Z360⟩,⟨(R u87 Z1198 87),Z5719,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1955,Z6961,Z1955,Z1955⟩,⟨(R u56 Z2853 56),Z7584,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,Z4558,Z559,Z559⟩,⟨Z1383,Z6182,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7158,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3100 u128 128),Z7728,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4964 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1524,Z6678,Z1524,Z1524⟩,⟨(R u45 Z2335 45),(R Z7307 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z5040 u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1585,Z6740,Z1585,Z1585⟩,⟨(R u113 Z2508 113),(R Z7340 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z5599 u90 90),Z1114,Z1114⟩,⟨(R u107 Z1828 107),Z6869,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z7462,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z398,Z4080,Z398,Z398⟩,⟨Z1267,(R Z5772 u126 126),Z1267,Z1267⟩,⟨(R Z1991 u110 110),(R Z7003 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2959,Z7633,Z2959,Z2959⟩⟩,⟨⟨(R u45 Z634 45),Z4672,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1416,Z6378,Z1416,Z1416⟩,⟨(R u43 Z2224 43),(R Z7206 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7773 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1027 84),Z5255,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u87 Z1618 87),(R Z6777 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),(R Z7371 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3715,Z270,Z270⟩,⟨(R Z1143 u94 94),(R Z5640 u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,(R Z6901 u16 16),Z1866,Z1866⟩,⟨Z2759,Z7506,Z2759,Z2759⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨Z1310,(R Z5850 u126 126),Z1310,Z1310⟩,⟨(R Z2044 u111 111),(R Z7044 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3009 43),Z7661,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4803,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u84 Z1448 84),Z6466,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2246 43),Z7242,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3271 64),(R Z7794 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z1062,(R Z5301 u126 126),Z1062,Z1062⟩,⟨Z1659,Z6813,Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z7412,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3800,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),Z5695,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R Z6937 u94 94),Z1888,Z1888⟩,⟨(R u56 Z2841 56),Z7553,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨Z1326,Z6050,Z1326,Z1326⟩,⟨(R u112 Z2077 112),Z7114,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u64 Z3063 64),Z7693,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z814 78),Z4868,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1506,(R Z6582 u94 94),Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z7287,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z7837,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3608,Z159,Z159⟩,⟨Z1098,Z5466,Z1098,Z1098⟩,⟨Z1756,Z6843,Z1756,Z1756⟩,⟨Z2628,Z7434,Z2628,Z2628⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨Z1215,Z5737,Z1215,Z1215⟩,⟨Z1964,Z6966,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7595,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4578,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1389,(R Z6242 u16 16),Z1389,Z1389⟩,⟨Z2177,Z7164,Z2177,Z2177⟩,⟨(R Z3104 u128 128),(R Z7736 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4988 u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1532,Z6713,Z1532,Z1532⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z922 84),(R Z5000 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1542 u14 14),(R Z6722 u94 94),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z7326 u16 16),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u84 Z173 84),Z3616,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1103,(R Z5492 u126 126),Z1103,Z1103⟩,⟨Z1779,(R Z6849 u94 94),Z1779,Z1779⟩,⟨(R u84 Z2663 84),(R Z7444 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z379 u16 16),Z3886,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5752 u126 126),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1970,Z6975,Z1970,Z1970⟩,⟨(R u49 Z2902 49),(R Z7601 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z592,Z4588,Z592,Z592⟩,⟨Z1397,Z6298,Z1397,Z1397⟩,⟨Z2201,(R (R Z7179 u16 16) u94 94),Z2201,Z2201⟩,⟨(R u109 Z3143 109),Z7748,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z980 87),(R Z5209 u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1600 87),Z6753,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2513 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R Z5609 u90 90),Z1122,Z1122⟩,⟨Z1841,Z6875,Z1841,Z1841⟩,⟨(R u113 Z2718 113),Z7474,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z4112,Z404,Z404⟩,⟨Z1279,(R Z5786 u126 126),Z1279,Z1279⟩,⟨Z2006,Z7010,Z2006,Z2006⟩,⟨Z2972,Z7646,Z2972,Z2972⟩⟩,⟨⟨(R u109 Z657 109),Z4728,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1425,(R Z6414 u94 94),Z1425,Z1425⟩,⟨(R u107 Z2230 107),(R Z7218 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3252,(R Z7779 u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1032 84),Z5265,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u64 Z1629 64),Z6786,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),(R Z7385 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3735,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1175 87),(R (R Z5652 u90 90) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1875,(R Z6920 u16 16),Z1875,Z1875⟩,⟨(R Z2783 u120 120),Z7527,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z479,(R Z4362 u126 126),Z479,Z479⟩,⟨Z1315,(R Z5872 u126 126),Z1315,Z1315⟩,⟨Z2050,(R Z7073 u94 94),Z2050,Z2050⟩,⟨(R u107 Z3031 107),Z7670,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4832 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1462 u90 90),(R Z6498 u94 94),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2270 107),Z7253,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7804,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R Z5434 u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6821,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2579 49),Z7418,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3842,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),Z5708,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1918 109),Z6942,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2846 56),Z7571,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4544,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,Z6074,Z1360,Z1360⟩,⟨(R u112 Z2090 112),(R Z7140 u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z3080,(R Z7700 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z820,(R Z4892 u126 126),Z820,Z820⟩,⟨(R Z1514 u94 94),Z6618,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7297 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z5014,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1573,Z6726,Z1573,Z1573⟩,⟨(R u49 Z2496 49),(R Z7330 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3633,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1107,(R Z5508 u126 126),Z1107,Z1107⟩,⟨Z1784,(R Z6853 u94 94),Z1784,Z1784⟩,⟨(R u84 Z2670 84),(R Z7453 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z390,Z4011,Z390,Z390⟩,⟨(R u84 Z1238 84),Z5760,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z6979,Z1976,Z1976⟩,⟨(R u113 Z2930 113),Z7608,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z605,Z4640,Z605,Z605⟩,⟨Z1408,(R Z6314 u94 94),Z1408,Z1408⟩,⟨(R Z2206 u110 110),Z7189,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3151 109),Z7759,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R Z5236 u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1608,Z6760,Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z7360 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,(R (R Z5615 u90 90) u126 126),Z1128,Z1128⟩,⟨Z1852,Z6886,Z1852,Z1852⟩,⟨(R u113 Z2726 113),Z7479,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4210,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1301 u90 90),Z5804,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,Z7023,Z2021,Z2021⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7652 u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4748,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1434 u20 20),Z6430,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2238 107),Z7228,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7784 u94 94),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1036 84),Z5269,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1636,(R Z6797 u94 94),Z1636,Z1636⟩,⟨(R u113 Z2550 113),(R Z7390 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3767,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1179 87),Z5662,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1879,(R Z6926 u16 16),Z1879,Z1879⟩,⟨Z2787,(R Z7534 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),(R Z4430 u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1319,(R Z5994 u94 94),Z1319,Z1319⟩,⟨Z2056,(R Z7098 u94 94),Z2056,Z2056⟩,⟨(R u107 Z3041 107),Z7676,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4857 u126 126),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1471,Z6527,Z1471,Z1471⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z7259 u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3320,Z7819,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1077,(R Z5442 u90 90),Z1077,Z1077⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6825,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7425 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3848,Z356,Z356⟩,⟨(R u87 Z1195 87),Z5714,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1936 109),Z6954,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2850 56),Z7575,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,Z6118,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7152,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3094,Z7710,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4934,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1520,Z6658,Z1520,Z1520⟩,⟨(R u109 Z2327 109),(R Z7302 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u23 23),Z5023,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1579,Z6736,Z1579,Z1579⟩,⟨(R u49 Z2505 49),(R Z7337 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨Z1111,(R Z5595 u90 90),Z1111,Z1111⟩,⟨(R u107 Z1818 107),Z6858,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),(R Z7457 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z394,(R Z4043 u126 126),Z394,Z394⟩,⟨Z1255,Z5767,Z1255,Z1255⟩,⟨Z1985,Z6997,Z1985,Z1985⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨Z616,Z4664,Z616,Z616⟩,⟨Z1412,Z6350,Z1412,Z1412⟩,⟨(R u43 Z2216 43),Z7194,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3174 64),(R Z7770 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1024 84),(R (R Z5245 u90 90) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u87 Z1613 87),(R (R Z6770 u16 16) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2521 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3708,Z263,Z263⟩,⟨Z1137,(R (R Z5623 u90 90) u126 126),Z1137,Z1137⟩,⟨Z1862,Z6893,Z1862,Z1862⟩,⟨(R u56 Z2749 56),(R Z7492 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R Z5826 u126 126),Z1306,Z1306⟩,⟨Z2029,Z7028,Z2029,Z2029⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7656 u94 94),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z708 78),Z4775,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1439 u20 20),Z6454,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2242,Z7238,Z2242,Z2242⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7789 u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1040 84),Z5276,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1646 u16 16),Z6808,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2554 113),Z7405,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3793,Z309,Z309⟩,⟨(R u87 Z1183 87),Z5671,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1885,Z6934,Z1885,Z1885⟩,⟨(R u87 Z2832 87),Z7542,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4466 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1323,Z6022,Z1323,Z1323⟩,⟨(R u56 Z2065 56),Z7111,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3047,Z7682,Z3047,Z3047⟩⟩,⟨⟨(R u78 Z805 78),Z4865,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1489,Z6554,Z1489,Z1489⟩,⟨(R u107 Z2278 107),(R Z7263 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3325,Z7833,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3601,Z139,Z139⟩,⟨Z1095,(R Z5462 u126 126),Z1095,Z1095⟩,⟨Z1748,(R Z6839 u94 94),Z1748,Z1748⟩,⟨(R u113 Z2613 113),Z7429,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨(R u87 Z1199 87),(R Z5723 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1956,(R Z6962 u94 94),Z1956,Z1956⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7586,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1385,Z6190,Z1385,Z1385⟩,⟨Z2155,Z7159,Z2155,Z2155⟩,⟨(R Z3101 u128 128),(R Z7733 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4979 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1526,Z6682,Z1526,Z1526⟩,⟨(R u45 Z2337 45),(R Z7308 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),Z5044,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1588,Z6742,Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3656,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1115,(R Z5601 u90 90),Z1115,Z1115⟩,⟨(R u107 Z1830 107),Z6870,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),Z7464,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z399,Z4082,Z399,Z399⟩,⟨Z1273,Z5773,Z1273,Z1273⟩,⟨(R Z1993 u110 110),(R Z7004 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2962,(R Z7634 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4684,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1417,Z6386,Z1417,Z1417⟩,⟨(R u43 Z2225 43),Z7211,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),(R Z7774 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1028 84),(R Z5256 u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1621,Z6780,Z1621,Z1621⟩,⟨(R u49 Z2525 49),(R Z7379 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3716,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1144,(R (R Z5641 u90 90) u126 126),Z1144,Z1144⟩,⟨Z1867,(R Z6908 u94 94),Z1867,Z1867⟩,⟨Z2770,Z7507,Z2770,Z2770⟩⟩,⟨⟨Z463,Z4252,Z463,Z463⟩,⟨Z1311,(R Z5852 u126 126),Z1311,Z1311⟩,⟨(R Z2046 u111 111),(R Z7056 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3015 43),Z7663,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4811 u126 126),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1449,Z6470,Z1449,Z1449⟩,⟨(R u43 Z2250 43),Z7244,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7797,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),(R Z5310 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1668,Z6814,Z1668,Z1668⟩,⟨(R u113 Z2558 113),Z7413,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3813,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),Z5697,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1889,Z6938,Z1889,Z1889⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7557,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4514,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,Z6054,Z1327,Z1327⟩,⟨(R u112 Z2080 112),(R Z7119 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u64 Z3065 64),Z7695,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4869,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1507,(R Z6586 u94 94),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z7288,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z7838,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3609,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1099,Z5467,Z1099,Z1099⟩,⟨Z1768,Z6844,Z1768,Z1768⟩,⟨(R u56 Z2640 56),(R Z7435 u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z372,Z3873,Z372,Z372⟩,⟨(R u56 Z1216 56),Z5740,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1965,Z6967,Z1965,Z1965⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7597 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4580,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,(R Z6246 u16 16),Z1390,Z1390⟩,⟨Z2178,Z7167,Z2178,Z2178⟩,⟨Z3105,(R Z7737 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4989 u90 90) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1534,(R Z6715 u16 16),Z1534,Z1534⟩,⟨(R u112 Z2479 112),(R Z7320 u16 16),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z925 84),Z5002,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1544 u14 14),Z6723,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u49 Z2490 49),(R Z7327 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3618,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,(R Z5497 u126 126),Z1104,Z1104⟩,⟨Z1780,(R Z6850 u94 94),Z1780,Z1780⟩,⟨(R u84 Z2664 84),Z7447,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z383,(R Z3997 u90 90),Z383,Z383⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5754,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R Z7602 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4612,Z594,Z594⟩,⟨Z1398,Z6302,Z1398,Z1398⟩,⟨(R Z2202 u110 110),(R Z7182 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3145 109),Z7750,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),Z5212,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1602,Z6754,Z1602,Z1602⟩,⟨(R u113 Z2514 113),(R Z7356 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3679,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R Z5610 u90 90),Z1124,Z1124⟩,⟨Z1847,Z6876,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7475,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,(R Z4114 u126 126),Z405,Z405⟩,⟨Z1292,Z5787,Z1292,Z1292⟩,⟨Z2017,Z7012,Z2017,Z2017⟩,⟨Z2975,Z7647,Z2975,Z2975⟩⟩,⟨⟨(R u109 Z659 109),(R Z4730 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1426,Z6418,Z1426,Z1426⟩,⟨(R u107 Z2232 107),Z7223,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,(R Z7780 u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1033 84),(R Z5266 u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1630,Z6787,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z7386 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3739,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1176 87),Z5653,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1876,(R Z6922 u16 16),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7531 u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4364 u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,Z5978,Z1316,Z1316⟩,⟨(R u56 Z2052 56),Z7076,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3033 107),Z7673,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,(R (R Z4836 u90 90) u126 126),Z750,Z750⟩,⟨Z1466,Z6506,Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z7255,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,Z7805,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R Z5435 u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6822,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7419,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,Z3843,Z348,Z348⟩,⟨(R u87 Z1192 87),Z5709,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1924 109),Z6943,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2847 56),Z7572,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4546 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1361,Z6078,Z1361,Z1361⟩,⟨(R u112 Z2093 112),(R Z7141 u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3082,(R Z7701 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4901 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u94 94),Z6630,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7298 u16 16) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z5018,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1575,Z6727,Z1575,Z1575⟩,⟨(R u49 Z2497 49),(R (R Z7334 u16 16) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3635,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,(R Z5587 u90 90),Z1108,Z1108⟩,⟨(R u43 Z1789 43),(R Z6854 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2674 84),(R Z7454 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z391,Z4012,Z391,Z391⟩,⟨(R u84 Z1239 84),Z5762,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1979,(R Z6983 u94 94),Z1979,Z1979⟩,⟨(R u113 Z2934 113),Z7612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z608,(R Z4644 u126 126),Z608,Z608⟩,⟨Z1409,(R Z6315 u94 94),Z1409,Z1409⟩,⟨(R u43 Z2211 43),Z7191,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3153 u126 126),Z7763,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u84 Z1020 84),(R Z5237 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u87 Z1609 87),(R Z6766 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨Z1131,(R Z5616 u90 90),Z1131,Z1131⟩,⟨Z1853,Z6888,Z1853,Z1853⟩,⟨Z2731,Z7483,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1302 u90 90),(R Z5814 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2025,Z7024,Z2025,Z2025⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7653 u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4749 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1435 u20 20),Z6434,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2239 107),(R Z7229 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7785 u94 94),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1037 84),Z5271,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u64 Z1638 64),Z6800,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2551 113),(R Z7392 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3769,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1180 87),Z5665,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1880,(R Z6927 u16 16),Z1880,Z1880⟩,⟨(R u56 Z2795 56),(R Z7535 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4444 u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1320,Z6006,Z1320,Z1320⟩,⟨(R u56 Z2059 56),Z7103,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3042 107),Z7678,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z774 u111 111),Z4858,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1477,(R Z6534 u94 94),Z1477,Z1477⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7260 u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),Z5444,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6826,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨(R u87 Z1196 87),(R Z5715 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1939,Z6959,Z1939,Z1939⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7578,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4554,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1381,Z6154,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7154,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3098,Z7712,Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4935 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,Z6662,Z1521,Z1521⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7303 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z5027 u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1582,Z6738,Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z7338 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1112,(R (R Z5596 u90 90) u126 126),Z1112,Z1112⟩,⟨(R u107 Z1819 107),Z6863,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),(R Z7458 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z395,(R Z4044 u126 126),Z395,Z395⟩,⟨Z1258,Z5768,Z1258,Z1258⟩,⟨Z1988,(R Z7001 u94 94),Z1988,Z1988⟩,⟨Z2949,Z7623,Z2949,Z2949⟩⟩,⟨⟨Z617,(R Z4668 u126 126),Z617,Z617⟩,⟨Z1413,(R Z6366 u94 94),Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z7196,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3176,(R Z7771 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1025 84),Z5247,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u87 Z1615 87),(R Z6773 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2522,(R (R Z7367 u16 16) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),Z3712,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1140,(R (R Z5630 u90 90) u126 126),Z1140,Z1140⟩,⟨Z1863,Z6895,Z1863,Z1863⟩,⟨(R u56 Z2750 56),Z7497,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4246 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,(R Z5835 u126 126),Z1308,Z1308⟩,⟨Z2032,Z7031,Z2032,Z2032⟩,⟨(R u43 Z3002 43),(R Z7657 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4782 u126 126),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u84 Z1444 84),(R Z6458 u94 94),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2244 43),(R Z7239 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3268 64),(R Z7791 u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1041 84),(R Z5290 u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1656,(R Z6809 u94 94),Z1656,Z1656⟩,⟨(R u113 Z2555 113),Z7407,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3794,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),(R Z5678 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1886,Z6935,Z1886,Z1886⟩,⟨(R u87 Z2833 87),Z7546,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4470,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,Z6042,Z1324,Z1324⟩,⟨(R u56 Z2068 56),Z7112,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3052,Z7683,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z806 78),(R Z4866 u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1503,(R Z6574 u94 94),Z1503,Z1503⟩,⟨(R u45 Z2297 45),Z7274,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,Z7834,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨Z1096,Z5464,Z1096,Z1096⟩,⟨Z1754,Z6841,Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3864,Z365,Z365⟩,⟨(R u87 Z1200 87),(R Z5730 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1959,Z6963,Z1959,Z1959⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7588 u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z579,Z4562,Z579,Z579⟩,⟨Z1387,(R Z6198 u94 94),Z1387,Z1387⟩,⟨Z2175,Z7160,Z2175,Z2175⟩,⟨Z3102,(R Z7734 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z883,(R Z4981 u90 90),Z883,Z883⟩,⟨Z1528,Z6690,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7311 u16 16) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z971 84),(R Z5054 u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1591,Z6743,Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R Z7347 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R Z5602 u90 90),Z1116,Z1116⟩,⟨Z1833,Z6871,Z1833,Z1833⟩,⟨(R u113 Z2712 113),Z7466,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z400,Z4084,Z400,Z400⟩,⟨Z1275,Z5776,Z1275,Z1275⟩,⟨(R Z1994 u110 110),(R Z7005 u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2965,Z7639,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4722 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1419,Z6402,Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z7215,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,(R Z7776 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1029 84),Z5257,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1625,Z6781,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R Z7381 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3719,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1145 u94 94),(R Z5642 u90 90),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1869,(R Z6917 u16 16),Z1869,Z1869⟩,⟨Z2779,Z7508,Z2779,Z2779⟩⟩,⟨⟨Z469,(R Z4319 u90 90),Z469,Z469⟩,⟨Z1312,(R Z5860 u126 126),Z1312,Z1312⟩,⟨(R Z2047 u111 111),(R (R Z7059 u16 16) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3018 43),Z7667,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4826 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1456 84),Z6474,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2251 43),Z7246,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7798,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R Z5312 u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6818,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2574,(R Z7414 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z342 87),Z3817,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R Z5705 u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1890,Z6939,Z1890,Z1890⟩,⟨(R u56 Z2843 56),Z7561,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4516,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1329,Z6058,Z1329,Z1329⟩,⟨(R u112 Z2084 112),(R Z7128 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3067,(R Z7697 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R Z4874 u126 126),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1509,(R Z6594 u94 94),Z1509,Z1509⟩,⟨(R u45 Z2311 45),(R Z7294 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,⟨Z1100,Z5470,Z1100,Z1100⟩,⟨Z1769,Z6845,Z1769,Z1769⟩,⟨(R u56 Z2645 56),Z7436,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3875,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1217 56),(R Z5741 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1966,Z6968,Z1966,Z1966⟩,⟨(R u56 Z2859 56),(R Z7598 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z589,(R Z4582 u126 126),Z589,Z589⟩,⟨Z1391,(R (R Z6258 u16 16) u94 94),Z1391,Z1391⟩,⟨Z2179,(R Z7173 u16 16),Z2179,Z2179⟩,⟨(R u45 Z3115 45),(R Z7738 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z907 u20 20),Z4991,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1537,Z6716,Z1537,Z1537⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z7322 u16 16),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28224 ok28224)
