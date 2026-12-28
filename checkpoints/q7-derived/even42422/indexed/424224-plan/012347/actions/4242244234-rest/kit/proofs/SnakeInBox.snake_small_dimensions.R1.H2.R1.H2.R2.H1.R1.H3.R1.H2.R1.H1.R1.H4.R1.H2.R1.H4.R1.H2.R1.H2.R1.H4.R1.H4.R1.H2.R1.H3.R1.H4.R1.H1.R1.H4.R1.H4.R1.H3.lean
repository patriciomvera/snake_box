import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s35070 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204071) (lf 9023448223373416) (lf 3589)) (node (lf 14642600485) (lf 26862452760) (lf 14642600485) (lf 14642600485)) (node (lf 20223499) (lf 17622155460628) (lf 20223499) (lf 20223499)) (node (lf 123625) (lf 8599300335509524) (lf 123625) (lf 123625))) (node (node (lf 26879528068) (lf 213345) (lf 26879528068) (lf 26879528068)) (node (lf 6697148857535630) (lf 14589768017950) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 29663817) (lf 17620555333692) (lf 29663817) (lf 29663817)) (node (lf 32409231023) (lf 8177090014781476) (lf 32409231023) (lf 32409231023))) (node (node (lf 14433815) (lf 32255041560) (lf 14433815) (lf 14433815)) (node (lf 33738816187) (lf 24981304372) (lf 33738816187) (lf 33738816187)) (node (lf 115417) (lf 7330462296989704) (lf 115417) (lf 115417)) (node (lf 65923827) (lf 8598066337709098) (lf 65923827) (lf 65923827))) (node (node (lf 60115589) (lf 16522790363232) (lf 60115589) (lf 60115589)) (node (lf 17071677) (lf 17482160576576) (lf 17071677) (lf 17071677)) (node (lf 120549) (lf 8316450161850382) (lf 120549) (lf 120549)) (node (lf 6886012574028577854) (lf 8316592432643122) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 75399) (lf 199987) (lf 75399) (lf 75399)) (node (lf 31859237549) (lf 16520084232216) (lf 31859237549) (lf 31859237549)) (node (lf 31863445189) (lf 17622159654948) (lf 31863445189) (lf 31863445189)) (node (lf 61707947) (lf 9018628733160484) (lf 61707947) (lf 61707947))) (node (node (lf 27425576068) (lf 209261) (lf 27425576068) (lf 27425576068)) (node (lf 10703754299202604) (lf 12804924929068) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 16522794080456) (lf 17623919951980) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195757137) (lf 6626366559638566) (lf 15195757137) (lf 15195757137))) (node (node (lf 49102491) (lf 16518888349726) (lf 49102491) (lf 49102491)) (node (lf 8809174868251802) (lf 27681397812) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114331) (lf 8386818101245960) (lf 114331) (lf 114331)) (node (lf 32946899156) (lf 8601364872617002) (lf 32946899156) (lf 32946899156))) (node (node (lf 43862665) (lf 14039999593496) (lf 43862665) (lf 43862665)) (node (lf 5840189336935760900) (lf 7262026287585352) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 5851895635134484) (lf 30724709) (lf 30724709)) (node (lf 9024756338244798) (lf 7331843665856572) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 70277) (lf 211265) (lf 70277) (lf 70277)) (node (lf 14914708015) (lf 11840970053662) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485732878) (lf 16795916888106) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408721101) (lf 7330466055086116) (lf 32408721101) (lf 32408721101))) (node (node (lf 14179607584394) (lf 199555) (lf 14179607584394) (lf 14179607584394)) (node (lf 32529540770) (lf 15416280793132) (lf 32529540770) (lf 32529540770)) (node (lf 8600134121530516) (lf 6202638236395528) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17343750705) (lf 8316453383075878) (lf 17343750705) (lf 17343750705))) (node (node (lf 25677344399) (lf 30107549748) (lf 25677344399) (lf 25677344399)) (node (lf 49640620) (lf 28486707254) (lf 49640620) (lf 49640620)) (node (lf 59095757) (lf 9023160460562440) (lf 59095757) (lf 59095757)) (node (lf 125657) (lf 8597929704060976) (lf 125657) (lf 125657))) (node (node (lf 61170313) (lf 17477865592856) (lf 61170313) (lf 61170313)) (node (lf 54366919) (lf 8459670142369870) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 6696732888421396) (lf 64342693) (lf 64342693)) (node (lf 67494625) (lf 8601229849581628) (lf 67494625) (lf 67494625)))) (node (node (node (lf 18632199) (lf 218445) (lf 18632199) (lf 18632199)) (node (lf 25682075303) (lf 12803045880862) (lf 25682075303) (lf 25682075303)) (node (lf 107089) (lf 17622162800688) (lf 107089) (lf 107089)) (node (lf 15195741743) (lf 8316453114640420) (lf 15195741743) (lf 15195741743))) (node (node (lf 39660179) (lf 30107549763) (lf 39660179) (lf 39660179)) (node (lf 8470160935) (lf 14042147094574) (lf 8470160935) (lf 8470160935)) (node (lf 114327) (lf 8596275067897864) (lf 114327) (lf 114327)) (node (lf 34557254353) (lf 8597104265027626) (lf 34557254353) (lf 34557254353))) (node (node (lf 83491) (lf 27691621440) (lf 83491) (lf 83491)) (node (lf 17062196783) (lf 8952248670928954) (lf 17062196783) (lf 17062196783)) (node (lf 34553051857) (lf 6626363338413070) (lf 34553051857) (lf 34553051857)) (node (lf 17346917997) (lf 8389847126954032) (lf 17346917997) (lf 17346917997))) (node (node (lf 25144678027) (lf 34124359704) (lf 25144678027) (lf 25144678027)) (node (lf 28104298121) (lf 15349711927304) (lf 28104298121) (lf 28104298121)) (node (lf 119401) (lf 7330601346556948) (lf 119401) (lf 119401)) (node (lf 211225) (lf 8599306777960516) (lf 211225) (lf 211225))))) (node (node (node (node (lf 5639) (lf 199979) (lf 9023998516062316) (lf 5639)) (node (lf 23801976485) (lf 30089969688) (lf 23801976485) (lf 23801976485)) (node (lf 54367883) (lf 15348108648484) (lf 54367883) (lf 54367883)) (node (lf 29153899) (lf 8601224480872468) (lf 29153899) (lf 29153899))) (node (node (lf 87691) (lf 200035) (lf 87691) (lf 87691)) (node (lf 8386960926002318) (lf 16513913380894) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32401366733) (lf 15352412020804) (lf 32401366733) (lf 32401366733)) (node (lf 34288291503) (lf 9021514951204900) (lf 34288291503) (lf 34288291503))) (node (node (lf 3361483273) (lf 42792984) (lf 3361483273) (lf 3361483273)) (node (lf 25416259227) (lf 26862452788) (lf 25416259227) (lf 25416259227)) (node (lf 63069) (lf 9019312169836552) (lf 63069) (lf 63069)) (node (lf 8813030826419378) (lf 8317003675764778) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10347922430116870) (lf 17484854656096) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 17070641) (lf 27681397824) (lf 17070641) (lf 17070641)) (node (lf 120551) (lf 7331837491841038) (lf 120551) (lf 120551)) (node (lf 34560931575) (lf 8387373494208562) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 83595) (lf 219445) (lf 83595) (lf 83595)) (node (lf 62216869) (lf 27681397784) (lf 62216869) (lf 62216869)) (node (lf 31864494789) (lf 14523476500522) (lf 31864494789) (lf 31864494789)) (node (lf 16805844557) (lf 6696735035905060) (lf 16805844557) (lf 16805844557))) (node (node (lf 20725263) (lf 205711) (lf 20725263) (lf 20725263)) (node (lf 63267501) (lf 14041878659116) (lf 63267501) (lf 63267501)) (node (lf 124627) (lf 5780013451320328) (lf 124627) (lf 124627)) (node (lf 15195755057) (lf 6274935152992294) (lf 15195755057) (lf 15195755057))) (node (node (lf 49624725) (lf 26217578540) (lf 49624725) (lf 49624725)) (node (lf 16794286651) (lf 24981304374) (lf 16794286651) (lf 16794286651)) (node (lf 128715) (lf 7331424369671176) (lf 128715) (lf 128715)) (node (lf 126707) (lf 6697286402335792) (lf 126707) (lf 126707))) (node (node (lf 61170343) (lf 21238922264) (lf 61170343) (lf 61170343)) (node (lf 30791799493) (lf 8459669337063496) (lf 30791799493) (lf 30791799493)) (node (lf 28625445) (lf 6625951826855956) (lf 28625445) (lf 28625445)) (node (lf 17347443313) (lf 8598481070491708) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 76421) (lf 222127) (lf 76421) (lf 76421)) (node (lf 14910510631) (lf 11978409008158) (lf 14910510631) (lf 14910510631)) (node (lf 28105873039) (lf 12942908880944) (lf 28105873039) (lf 28105873039)) (node (lf 32408717997) (lf 8597103459721252) (lf 32408717997) (lf 32408717997))) (node (node (lf 12852745) (lf 213919) (lf 12852745) (lf 12852745)) (node (lf 8201201189) (lf 12805191788590) (lf 8201201189) (lf 8201201189)) (node (lf 36375) (lf 8595175556261896) (lf 36375) (lf 36375)) (node (lf 32409246441) (lf 7331840713066534) (lf 32409246441) (lf 32409246441))) (node (node (lf 15281266961550) (lf 42762294) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740697631) (lf 13768878751802) (lf 8740697631) (lf 8740697631)) (node (lf 113357) (lf 9023985094289416) (lf 113357) (lf 113357)) (node (lf 17625267687640) (lf 8386960908909616) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 7931189803) (lf 14179586563096) (lf 7931189803) (lf 7931189803)) (node (lf 54365831) (lf 8952252160589908) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 8315214016566292) (lf 29151847) (lf 29151847)) (node (lf 201607) (lf 7331843934292030) (lf 201607) (lf 201607)))) (node (node (node (lf 52236935) (lf 221519) (lf 52236935) (lf 52236935)) (node (lf 32128197295) (lf 13765120655390) (lf 32128197295) (lf 32128197295)) (node (lf 21274189) (lf 16797529598002) (lf 21274189) (lf 21274189)) (node (lf 6597218146260130862) (lf 6909215659555876) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 7400970914441363) (lf 26217568280) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10915272581729302) (lf 16516057694254) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8670640303869078) (lf 9018624975064072) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34557252273) (lf 8315766725174314) (lf 34557252273) (lf 34557252273))) (node (node (lf 26147) (lf 30089971264) (lf 26147) (lf 26147)) (node (lf 17062194719) (lf 14045636759616) (lf 17062194719) (lf 17062194719)) (node (lf 17622443342040) (lf 6274931931766798) (lf 17622443342040) (lf 17622443342040)) (node (lf 17346910781) (lf 8601228238968880) (lf 17346910781) (lf 17346910781))) (node (node (lf 8245948290520738) (lf 27400367128) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 31329718981) (lf 16247762769928) (lf 31329718981) (lf 31329718981)) (node (lf 24753131276360) (lf 9019451219403796) (lf 24753131276360) (lf 24753131276360)) (node (lf 220441) (lf 9023443391535172) (lf 220441) (lf 220441))))) (node (node (node (node (lf 34315) (lf 216365) (lf 34315) (lf 34315)) (node (lf 45438629) (lf 14045636759576) (lf 45438629) (lf 45438629)) (node (lf 14654151237) (lf 15349719267364) (lf 14654151237) (lf 14654151237)) (node (lf 62773995) (lf 5992772710976548) (lf 62773995) (lf 62773995))) (node (node (lf 53288587) (lf 201065) (lf 53288587) (lf 53288587)) (node (lf 12869165) (lf 12804923353132) (lf 12869165) (lf 12869165)) (node (lf 30253882057) (lf 15972903735376) (lf 30253882057) (lf 30253882057)) (node (lf 8953355324476590) (lf 9023164218658852) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 79387) (lf 34142485528) (lf 79387) (lf 79387)) (node (lf 33738815147) (lf 30089969716) (lf 33738815147) (lf 33738815147)) (node (lf 63003) (lf 8315762161771528) (lf 63003) (lf 63003)) (node (lf 15733664309) (lf 8388197054193706) (lf 15733664309) (lf 15733664309))) (node (node (lf 5299825684776764422) (lf 17487010528368) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 35395) (lf 28486707264) (lf 35395) (lf 35395)) (node (lf 124651) (lf 9021511998414862) (lf 124651) (lf 124651)) (node (lf 34560929471) (lf 9023990731434034) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 6836920372497540) (lf 214327) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6589011495) (lf 28486707224) (lf 6589011495) (lf 6589011495)) (node (lf 31867640517) (lf 15349720840234) (lf 31867640517) (lf 31867640517)) (node (lf 16806894157) (lf 8315216164049956) (lf 16806894157) (lf 16806894157))) (node (node (lf 27829018251) (lf 216433) (lf 27829018251) (lf 27829018251)) (node (lf 15449483827) (lf 16515789258796) (lf 15449483827) (lf 15449483827)) (node (lf 6128983214411523140) (lf 7328125834763272) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195230801) (lf 9019316196368422) (lf 15195230801) (lf 15195230801))) (node (node (lf 58030741) (lf 26217609260) (lf 58030741) (lf 58030741)) (node (lf 8740170285) (lf 27400372278) (lf 8740170285) (lf 8740170285)) (node (lf 113245) (lf 8316999112361992) (lf 113245) (lf 113245)) (node (lf 66973415) (lf 8597242509288496) (lf 66973415) (lf 66973415))) (node (node (lf 90789) (lf 23099627544) (lf 90789) (lf 90789)) (node (lf 30789700229) (lf 17481623730248) (lf 30789700229) (lf 30789700229)) (node (lf 62247653) (lf 8314801699702804) (lf 62247653) (lf 62247653)) (node (lf 17347437121) (lf 8388199470112828) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 51718789) (lf 206149) (lf 51718789) (lf 51718789)) (node (lf 8468057615) (lf 11978427882526) (lf 8468057615) (lf 8468057615)) (node (lf 27836386959) (lf 15352406777904) (lf 27836386959) (lf 27836386959)) (node (lf 16524545476780) (lf 7330603494040612) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 21258767) (lf 221565) (lf 21258767) (lf 21258767)) (node (lf 15717393957) (lf 23370689582) (lf 15717393957) (lf 15717393957)) (node (lf 114393) (lf 6274106492733448) (lf 114393) (lf 114393)) (node (lf 32409244369) (lf 6274935689863210) (lf 32409244369) (lf 32409244369))) (node (node (lf 25443865) (lf 25007259706) (lf 25443865) (lf 25443865)) (node (lf 17062723127) (lf 15418152484922) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 5992632319232014) (lf 48671) (lf 48671)) (node (lf 33355379) (lf 8317004481071152) (lf 33355379) (lf 33355379))) (node (node (lf 5372023466279846922) (lf 23386414104) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14114132549) (lf 8953353282838624) (lf 14114132549) (lf 14114132549)) (node (lf 62771943) (lf 6626776460582932) (lf 62771943) (lf 62771943)) (node (lf 209815) (lf 9021518440865854) (lf 209815) (lf 209815)))) (node (node (node (lf 43855495) (lf 217429) (lf 43855495) (lf 43855495)) (node (lf 32123999911) (lf 15414394388510) (lf 32123999911) (lf 32123999911)) (node (lf 29663823) (lf 14527776202812) (lf 29663823) (lf 29663823)) (node (lf 34288819947) (lf 8386959298296868) (lf 34288819947) (lf 34288819947))) (node (node (lf 9716666117399556) (lf 51145752) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8202774059) (lf 14179598638126) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 7330049980126216) (lf 23374361) (lf 23374361)) (node (lf 9023792654438576) (lf 7331291494119466) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 91811) (lf 42793024) (lf 91811) (lf 91811)) (node (lf 34275686047) (lf 16519547359296) (lf 34275686047) (lf 34275686047)) (node (lf 54885) (lf 8597100506931214) (lf 54885) (lf 54885)) (node (lf 6849983639570143292) (lf 6697973865543730) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 88621) (lf 32533528) (lf 88621) (lf 88621)) (node (lf 8177645701663940) (lf 14527764144142) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63296231) (lf 8175713477752852) (lf 63296231) (lf 63296231)) (node (lf 199973) (lf 8389851421921360) (lf 199973) (lf 199973))))) (node (node (node (node (lf 75397) (lf 201009) (lf 75397) (lf 75397)) (node (lf 62216875) (lf 26876088344) (lf 62216875) (lf 62216875)) (node (lf 11688645606021706) (lf 16247770109988) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65920747) (lf 6907566392101924) (lf 65920747) (lf 65920747))) (node (node (lf 105099) (lf 199021) (lf 105099) (lf 105099)) (node (lf 17064493) (lf 23117981740) (lf 17064493) (lf 17064493)) (node (lf 15421268400328) (lf 17623383081064) (lf 15421268400328) (lf 15421268400328)) (node (lf 8953285932850350) (lf 8601364067310628) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 79499) (lf 26213908510) (lf 79499) (lf 79499)) (node (lf 8809175004832938) (lf 15420031537204) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128733) (lf 6909074462504968) (lf 128733) (lf 128733)) (node (lf 6705727163172169780) (lf 9023165023965226) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 31050256007) (lf 21220047896) (lf 31050256007) (lf 31050256007)) (node (lf 100933) (lf 17484844941376) (lf 100933) (lf 100933)) (node (lf 124579) (lf 8390117441460238) (lf 124579) (lf 124579)) (node (lf 34291441343) (lf 8316593774820412) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 18092549) (lf 199997) (lf 18092549) (lf 18092549)) (node (lf 8468586023) (lf 17484844941336) (lf 8468586023) (lf 8468586023)) (node (lf 8318658068976836) (lf 15971283161130) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6561611630829422668) (lf 6274934884556836) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 27829026447) (lf 202101) (lf 27829026447) (lf 27829026447)) (node (lf 5516420680164066322) (lf 7895341231806508) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 29181184661) (lf 8594763239398408) (lf 29181184661) (lf 29181184661)) (node (lf 15195218481) (lf 6697972254930982) (lf 15195218481) (lf 15195218481))) (node (node (lf 16530959) (lf 16518892544046) (lf 16530959) (lf 16530959)) (node (lf 11122667829094444) (lf 32241647670) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 24422989) (lf 8388192490790920) (lf 24422989) (lf 24422989)) (node (lf 126697) (lf 7331292299425840) (lf 126697) (lf 126697))) (node (node (lf 119461) (lf 14179318126616) (lf 119461) (lf 119461)) (node (lf 8036632260609156) (lf 15420575760460) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 6274245542300692) (lf 64346853) (lf 64346853)) (node (lf 17346904641) (lf 8389848737566780) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 6033927) (lf 211277) (lf 6033927) (lf 6033927)) (node (lf 23802500775) (lf 15414394382366) (lf 23802500775) (lf 23802500775)) (node (lf 7825252091006094) (lf 16247773255728) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16524543891628) (lf 6697971986495524) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 41521) (lf 215423) (lf 41521) (lf 41521)) (node (lf 15719492117) (lf 7894104549651502) (lf 15719492117) (lf 15719492117)) (node (lf 126675) (lf 7329637663262728) (lf 126675) (lf 126675)) (node (lf 32409232049) (lf 7330466860392490) (lf 32409232049) (lf 32409232049))) (node (node (lf 33305) (lf 17479754382394) (lf 33305) (lf 33305)) (node (lf 8471211567) (lf 13768892387386) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 8314800894396430) (lf 114335) (lf 114335)) (node (lf 66975419) (lf 8388197859500080) (lf 66975419) (lf 66975419))) (node (node (lf 23533541003) (lf 26862446616) (lf 23533541003) (lf 23533541003)) (node (lf 5911824443228325896) (lf 14522662278152) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 8597101312237588) (lf 62770855) (lf 62770855)) (node (lf 208137) (lf 8390123883911230) (lf 208137) (lf 208137)))) (node (node (node (lf 19149321) (lf 213335) (lf 19149321) (lf 19149321)) (node (lf 25681546895) (lf 7895339352758302) (lf 25681546895) (lf 25681546895)) (node (lf 15192072781) (lf 16247776401468) (lf 15192072781) (lf 15192072781)) (node (lf 32409243343) (lf 8176265381054500) (lf 32409243343) (lf 32409243343))) (node (node (lf 28493292676) (lf 27700010008) (lf 28493292676) (lf 28493292676)) (node (lf 5660817894048293914) (lf 8952247060316206) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59093717) (lf 9018899852973064) (lf 59093717) (lf 59093717)) (node (lf 9023792384942256) (lf 8597928898754602) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 10280715586651140) (lf 17482438736974) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 34141467806) (lf 14595931543616) (lf 34141467806) (lf 34141467806)) (node (lf 58987) (lf 6697969033705486) (lf 58987) (lf 58987)) (node (lf 6849983638762731580) (lf 8597929972496434) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 8199099941) (lf 15418152481816) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701663880) (lf 14523470733332) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 63296229) (lf 8598063384919060) (lf 63296229) (lf 63296229)) (node (lf 208165) (lf 9023445002147920) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 5637) (lf 207143) (lf 9023585662327912) (lf 5637)) (node (lf 14645748269) (lf 27400372248) (lf 14645748269) (lf 14645748269)) (node (lf 54368971) (lf 14522669618212) (lf 54368971) (lf 54368971)) (node (lf 63296201) (lf 9021512803721236) (lf 63296201) (lf 63296201))) (node (node (lf 11279883) (lf 218465) (lf 11279883) (lf 11279883)) (node (lf 8386960926004390) (lf 8951420279105566) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29672017) (lf 17617452580412) (lf 29672017) (lf 29672017)) (node (lf 34288293583) (lf 8317827504185380) (lf 34288293583) (lf 34288293583))) (node (node (lf 41758355) (lf 32241649176) (lf 41758355) (lf 41758355)) (node (lf 25416263339) (lf 15418152481844) (lf 25416263339) (lf 25416263339)) (node (lf 111305) (lf 8174887233413128) (lf 111305) (lf 111305)) (node (lf 64349875) (lf 9020278805920810) (lf 64349875) (lf 64349875))) (node (node (lf 15691169481860) (lf 30107564128) (lf 15691169481860) (lf 15691169481860)) (node (lf 17331158589) (lf 14596199980096) (lf 17331158589) (lf 17331158589)) (node (lf 124645) (lf 8386818906552334) (lf 124645) (lf 124645)) (node (lf 6886012574026480702) (lf 8598067411450930) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 83591) (lf 202035) (lf 83591) (lf 83591)) (node (lf 62218925) (lf 27412961304) (lf 62218925) (lf 62218925)) (node (lf 53843653) (lf 14522670142502) (lf 53843653) (lf 53843653)) (node (lf 8812479994762410) (lf 6204153822991396) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 73231) (lf 197999) (lf 73231) (lf 73231)) (node (lf 46489261) (lf 7894104281216044) (lf 46489261) (lf 46489261)) (node (lf 43603) (lf 17624188387438) (lf 43603) (lf 43603)) (node (lf 15195757105) (lf 8315216432485414) (lf 15195757105) (lf 15195757105))) (node (node (lf 49100435) (lf 26213939230) (lf 49100435) (lf 49100435)) (node (lf 96829) (lf 15421642156084) (lf 96829) (lf 96829)) (node (lf 108235) (lf 8597924335351816) (lf 108235) (lf 108235)) (node (lf 33353331) (lf 9023577340828714) (lf 33353331) (lf 33353331))) (node (node (lf 61165221) (lf 14177439071256) (lf 61165221) (lf 61165221)) (node (lf 28642218693) (lf 7895344989902920) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 5992633124538388) (lf 27576901) (lf 27576901)) (node (lf 9024755801373886) (lf 8176268602279996) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 39129733) (lf 213313) (lf 39129733) (lf 39129733)) (node (lf 14911036943) (lf 11840973199390) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485730830) (lf 17620550615082) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408721069) (lf 8174890991509540) (lf 32408721069) (lf 32408721069))) (node (node (lf 14179607584390) (lf 201607) (lf 14179607584390) (lf 14179607584390)) (node (lf 32527697042) (lf 8952246791880748) (lf 32527697042) (lf 32527697042)) (node (lf 8600133718083732) (lf 6273006981097480) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6633810031209914416) (lf 8386822127777830) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 15277104901262) (lf 30089971252) (lf 15277104901262) (lf 15277104901262)) (node (lf 97855) (lf 30097326134) (lf 97855) (lf 97855)) (node (lf 115421) (lf 8601222870259720) (lf 115421) (lf 115421)) (node (lf 131817) (lf 9020142172272688) (lf 131817) (lf 131817))) (node (node (lf 119433) (lf 23367539736) (lf 119433) (lf 119433)) (node (lf 60658375) (lf 17482429036622) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 6907839122527252) (lf 60132005) (lf 60132005)) (node (lf 34560663776) (lf 9023442317793340) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 37556871) (lf 210255) (lf 37556871) (lf 37556871)) (node (lf 23802498703) (lf 7894102402167838) (lf 23802498703) (lf 23802498703)) (node (lf 10892384841) (lf 15349722937394) (lf 10892384841) (lf 10892384841)) (node (lf 17074789935) (lf 8386821859342372) (lf 17074789935) (lf 17074789935))) (node (node (lf 47000211) (lf 21918923800) (lf 47000211) (lf 47000211)) (node (lf 8470154775) (lf 14179586572334) (lf 8470154775) (lf 8470154775)) (node (lf 126663) (lf 9018487536109576) (lf 126663) (lf 126663)) (node (lf 34557254321) (lf 9019316733239338) (lf 34557254321) (lf 34557254321))) (node (node (lf 18979) (lf 27700010048) (lf 18979) (lf 18979)) (node (lf 17062196767) (lf 16517671477306) (lf 17062196767) (lf 17062196767)) (node (lf 34553049809) (lf 7330050785432590) (lf 34553049809) (lf 34553049809)) (node (lf 17346917949) (lf 8600953361059888) (lf 17346917949) (lf 17346917949))) (node (node (lf 31590276779) (lf 24979729432) (lf 31590276779) (lf 31590276779)) (node (lf 29180138181) (lf 14527762571272) (lf 29180138181) (lf 29180138181)) (node (lf 12674084653025352) (lf 8175026282980372) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 213273) (lf 9021519246172228) (lf 213273) (lf 213273))))) (node (node (node (node (lf 9735) (lf 203051) (lf 9735) (lf 9735)) (node (lf 46488235) (lf 32241647640) (lf 46488235) (lf 46488235)) (node (lf 8247326714725514) (lf 14523743364132) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28628523) (lf 9023436949084180) (lf 28628523) (lf 28628523))) (node (node (lf 104075) (lf 202083) (lf 104075) (lf 104075)) (node (lf 8386960790473870) (lf 8953344424468510) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 30253883081) (lf 16246167885892) (lf 30253883081) (lf 30253883081)) (node (lf 32138698415) (lf 8319476771639332) (lf 32138698415) (lf 32138698415))) (node (node (lf 6564361) (lf 32540184) (lf 6564361) (lf 6564361)) (node (lf 33738290859) (lf 27400372276) (lf 33738290859) (lf 33738290859)) (node (lf 47643) (lf 6626912288924680) (lf 47643) (lf 47643)) (node (lf 125557) (lf 9020691122784298) (lf 125557) (lf 125557))) (node (node (lf 10351222040579618) (lf 17484863044704) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 33849917) (lf 17482429013056) (lf 33849917) (lf 33849917)) (node (lf 124647) (lf 8177087061991438) (lf 124647) (lf 124647)) (node (lf 34560931567) (lf 8599304362041394) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 99979) (lf 220469) (lf 99979) (lf 99979)) (node (lf 62225069) (lf 17482429013016) (lf 62225069) (lf 62225069)) (node (lf 54893253) (lf 15348110221354) (lf 54893253) (lf 54893253)) (node (lf 16805844525) (lf 6907841270010916) (lf 16805844525) (lf 16805844525))) (node (node (lf 20733455) (lf 209263) (lf 20733455) (lf 20733455)) (node (lf 32258743468) (lf 14179318136876) (lf 32258743468) (lf 32258743468)) (node (lf 108179) (lf 5850382196022280) (lf 108179) (lf 108179)) (node (lf 17343766065) (lf 6626778876502054) (lf 17343766065) (lf 17343766065))) (node (node (lf 96923) (lf 15416291016748) (lf 96923) (lf 96923)) (node (lf 8202775085) (lf 15418152481846) (lf 8202775085) (lf 8202775085)) (node (lf 104091) (lf 8175849306094600) (lf 104091) (lf 104091)) (node (lf 130807) (lf 7330605104653360) (lf 130807) (lf 130807))) (node (node (lf 85641) (lf 17475986537496) (lf 85641) (lf 85641)) (node (lf 28641168005) (lf 15420038889544) (lf 28641168005) (lf 28641168005)) (node (lf 30722629) (lf 6696320571557908) (lf 30722629) (lf 30722629)) (node (lf 17347443297) (lf 9020693538703420) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 84613) (lf 200005) (lf 84613) (lf 84613)) (node (lf 8468059663) (lf 11978409532446) (lf 8468059663) (lf 8468059663)) (node (lf 32132931271) (lf 15349722413104) (lf 32132931271) (lf 32132931271)) (node (lf 32408705709) (lf 9019315927932964) (lf 32408705709) (lf 32408705709))) (node (node (lf 21241353) (lf 215421) (lf 21241353) (lf 21241353)) (node (lf 8201201173) (lf 23370688558) (lf 8201201173) (lf 8201201173)) (node (lf 60951) (lf 9017388024473608) (lf 60951) (lf 60951)) (node (lf 34557255405) (lf 9020690585913382) (lf 34557255405) (lf 34557255405))) (node (node (lf 7824008685366414) (lf 51150902) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062723131) (lf 14043757707322) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 6273007786403854) (lf 49759) (lf 49759)) (node (lf 128635) (lf 9020279611227184) (lf 128635) (lf 128635))) (node (node (lf 7930664459) (lf 14591904996376) (lf 7930664459) (lf 7930664459)) (node (lf 60657287) (lf 16521161138260) (lf 60657287) (lf 60657287)) (node (lf 27577895) (lf 8385582761268244) (lf 27577895) (lf 27577895)) (node (lf 201987) (lf 8176268870715454) (lf 201987) (lf 201987)))) (node (node (node (lf 39657095) (lf 211285) (lf 39657095) (lf 39657095)) (node (lf 32124526223) (lf 14039999610910) (lf 32124526223) (lf 32124526223)) (node (lf 15187877449) (lf 17620552712242) (lf 15187877449) (lf 15187877449)) (node (lf 6597710796860988462) (lf 7331428127767588) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 76309) (lf 26218093592) (lf 76309) (lf 76309)) (node (lf 95803) (lf 23386423342) (lf 95803) (lf 95803)) (node (lf 111193) (lf 6204150064894984) (lf 111193) (lf 111193)) (node (lf 32407659185) (lf 9019454172193834) (lf 32407659185) (lf 32407659185))) (node (node (lf 84643) (lf 30115938368) (lf 84643) (lf 84643)) (node (lf 17062190623) (lf 14183076237376) (lf 17062190623) (lf 17062190623)) (node (lf 17622443342032) (lf 6626775655276558) (lf 17622443342032) (lf 17622443342032)) (node (lf 17346902589) (lf 9023440707180592) (lf 17346902589) (lf 17346902589))) (node (node (lf 8245123388097674) (lf 27669326872) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31325522569) (lf 16797518587912) (lf 31325522569) (lf 31325522569)) (node (lf 24754071587912) (lf 6697969839011860) (lf 24754071587912) (lf 24754071587912)) (node (lf 210207) (lf 9023580830489668) (lf 210207) (lf 210207))))) (node (node (node (node (lf 4650039322884967428) (lf 219437) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31855040165) (lf 14183076237336) (lf 31855040165) (lf 31855040165)) (node (lf 5984586550283113540) (lf 14526159292452) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65919723) (lf 6274247689784356) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 202089) (lf 44906123) (lf 44906123)) (node (lf 17064495) (lf 23102253100) (lf 17064495) (lf 17064495)) (node (lf 32401365705) (lf 16248990390376) (lf 32401365705) (lf 32401365705)) (node (lf 8460704723606702) (lf 8390120394250276) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 15482395) (lf 13423424854046) (lf 15482395) (lf 15482395)) (node (lf 25145726619) (lf 32241647668) (lf 25145726619) (lf 25145726619)) (node (lf 114397) (lf 8597237140579336) (lf 114397) (lf 114397)) (node (lf 16807938613) (lf 9021515756511274) (lf 16807938613) (lf 16807938613))) (node (node (lf 45960839) (lf 34142485628) (lf 45960839) (lf 45960839)) (node (lf 101059) (lf 17483234322496) (lf 101059) (lf 101059)) (node (lf 120515) (lf 8319473818849294) (lf 120515) (lf 120515)) (node (lf 34560925375) (lf 6909218880781372) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 68101) (lf 220471) (lf 68101) (lf 68101)) (node (lf 8468586027) (lf 17483234322456) (lf 8468586027) (lf 8468586027)) (node (lf 58038981) (lf 14525355555882) (lf 58038981) (lf 58038981)) (node (lf 16806894125) (lf 8385584908751908) (lf 16806894125) (lf 16806894125))) (node (node (lf 23529856647) (lf 218023) (lf 23529856647) (lf 23529856647)) (node (lf 15450532403) (lf 23117987884) (lf 15450532403) (lf 15450532403)) (node (lf 6128138514200037396) (lf 8172550771186696) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 15195230769) (lf 6626916315456550) (lf 15195230769) (lf 15195230769))) (node (node (lf 113341) (lf 23396646958) (lf 113341) (lf 113341)) (node (lf 16794286645) (lf 27669332022) (lf 16794286645) (lf 16794286645)) (node (lf 25475669) (lf 9020686559381512) (lf 25475669) (lf 25475669)) (node (lf 67497717) (lf 9019454977500208) (lf 67497717) (lf 67497717))) (node (node (lf 46484105) (lf 23102248984) (lf 46484105) (lf 46484105)) (node (lf 8036632798268098) (lf 7895482965728332) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 8596276678510612) (lf 64344805) (lf 64344805)) (node (lf 17347428929) (lf 8599305704218684) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 51726981) (lf 209221) (lf 51726981) (lf 51726981)) (node (lf 14914706983) (lf 8948808938970142) (lf 14914706983) (lf 14914706983)) (node (lf 32132404879) (lf 15971284734000) (lf 32132404879) (lf 32132404879)) (node (lf 8460567284127916) (lf 8315765919867940) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 25097) (lf 210303) (lf 25097) (lf 25097)) (node (lf 15717393941) (lf 15416541867054) (lf 15717393941) (lf 15717393941)) (node (lf 111303) (lf 6625950216243208) (lf 111303) (lf 111303)) (node (lf 32409244337) (lf 6626779413372970) (lf 32409244337) (lf 32409244337))) (node (node (lf 33311) (lf 26221248570) (lf 33311) (lf 33311)) (node (lf 8740691487) (lf 16517668307002) (lf 8740691487) (lf 8740691487)) (node (lf 115423) (lf 6203738553337870) (lf 115423) (lf 115423)) (node (lf 33355323) (lf 9020691928090672) (lf 33355323) (lf 33355323))) (node (node (lf 5372024290913567754) (lf 17478134029336) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10890807817) (lf 17484844955744) (lf 10890807817) (lf 10890807817)) (node (lf 61197991) (lf 6697145205284884) (lf 61197991) (lf 61197991)) (node (lf 220075) (lf 8319480261300286) (lf 220075) (lf 220075)))) (node (node (node (lf 70153) (lf 218453) (lf 70153) (lf 70153)) (node (lf 25681548943) (lf 16513910210590) (lf 25681548943) (lf 25681548943)) (node (lf 13040392777) (lf 15971287879740) (lf 13040392777) (lf 13040392777)) (node (lf 32409245391) (lf 8598065532402724) (lf 32409245391) (lf 32409245391))) (node (node (lf 9716666118187524) (lf 42762264) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8471209515) (lf 7895891256059950) (lf 8471209515) (lf 8471209515)) (node (lf 25473609) (lf 8174474916549640) (lf 25473609) (lf 25473609)) (node (lf 8495820645179568) (lf 8175716430542890) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 10277415978025988) (lf 51181632) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 34275679903) (lf 26876088384) (lf 34275679903) (lf 34275679903)) (node (lf 58981) (lf 9019312975142926) (lf 58981) (lf 58981)) (node (lf 6849983639570135100) (lf 7331292567861298) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 6588487205) (lf 34124360728) (lf 6588487205) (lf 6588487205)) (node (lf 7614145052117128) (lf 15352397864974) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61198025) (lf 8316450967156756) (lf 61198025) (lf 61198025)) (node (lf 202021) (lf 9023170124238928) (lf 202021) (lf 202021))))) (node (node (node (node (lf 83589) (lf 203057) (lf 83589) (lf 83589)) (node (lf 46488229) (lf 17481623703576) (lf 46488229) (lf 46488229)) (node (lf 11688645606021700) (lf 16795915315236) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772939) (lf 7329778860313636) (lf 62772939) (lf 62772939))) (node (node (lf 88709) (lf 200045) (lf 88709) (lf 88709)) (node (lf 15183667757) (lf 23102254124) (lf 15183667757) (lf 15183667757)) (node (lf 16520780028104) (lf 16386966215788) (lf 16520780028104) (lf 16520780028104)) (node (lf 123505) (lf 9023576535522340) (lf 123505) (lf 123505))) (node (node (lf 95899) (lf 14044987168798) (lf 95899) (lf 95899)) (node (lf 8809175004832922) (lf 26876088372) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 113307) (lf 7331286930716680) (lf 113307) (lf 113307)) (node (lf 13097123361892404) (lf 8390121199556650) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 15828877395078) (lf 21220572184) (lf 15828877395078) (lf 15828877395078)) (node (lf 11428729413) (lf 32244817984) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 8601223675566094) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34290392767) (lf 8386962519522364) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 9710085) (lf 203069) (lf 9710085) (lf 9710085)) (node (lf 6589009423) (lf 32244817944) (lf 6589009423) (lf 6589009423)) (node (lf 106063) (lf 16246161070122) (lf 106063) (lf 106063)) (node (lf 6561611630829422636) (lf 6626778608066596) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 11978432910470) (lf 205173) (lf 11978432910470) (lf 11978432910470)) (node (lf 5516420955041973266) (lf 7895890987624492) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32939281045) (lf 9016975707610120) (lf 32939281045) (lf 32939281045)) (node (lf 17343763025) (lf 6909078489036838) (lf 17343763025) (lf 17343763025))) (node (node (lf 5155429569463331854) (lf 23396677678) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5696917197384345644) (lf 32538678) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 32815701) (lf 8599298724896776) (lf 32815701) (lf 32815701)) (node (lf 131829) (lf 8175717235849264) (lf 131829) (lf 131829))) (node (node (lf 61164169) (lf 15416273426456) (lf 61164169) (lf 61164169)) (node (lf 8036632797480068) (lf 8952251086848076) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 6626089265810452) (lf 62245573) (lf 62245573)) (node (lf 17343758913) (lf 8600954971672636) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 10228231) (lf 212301) (lf 10228231) (lf 10228231)) (node (lf 25682075307) (lf 12803044305950) (lf 25682075307) (lf 25682075307)) (node (lf 8389164252632206) (lf 16383601597488) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 122479) (lf 6909078220601380) (lf 122479) (lf 122479))) (node (node (lf 18702447680520) (lf 217471) (lf 18702447680520) (lf 18702447680520)) (node (lf 15717386773) (lf 12805209093166) (lf 15717386773) (lf 15717386773)) (node (lf 108183) (lf 8174062599686152) (lf 108183) (lf 108183)) (node (lf 34557254377) (lf 8174891796815914) (lf 34557254377) (lf 34557254377))) (node (node (lf 49689) (lf 26886312000) (lf 49689) (lf 49689)) (node (lf 8471211551) (lf 14181209250874) (lf 8471211551) (lf 8471211551)) (node (lf 115297) (lf 8385169639098382) (lf 115297) (lf 115297)) (node (lf 65922747) (lf 8599304093605936) (lf 65922747) (lf 65922747))) (node (node (lf 31587130027) (lf 30089963544) (lf 31587130027) (lf 31587130027)) (node (lf 28104298181) (lf 14523467587592) (lf 28104298181) (lf 28104298181)) (node (lf 64868007) (lf 9019313780449300) (lf 64868007) (lf 64868007)) (node (lf 216337) (lf 8601367556971582) (lf 216337) (lf 216337)))) (node (node (node (lf 9293625257364484) (lf 218455) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32128196263) (lf 8950870523287582) (lf 32128196263) (lf 32128196263)) (node (lf 25469517) (lf 16383604743228) (lf 25469517) (lf 25469517)) (node (lf 32409243311) (lf 8317002870458404) (lf 32409243311) (lf 32409243311))) (node (node (lf 77335) (lf 30107549720) (lf 77335) (lf 77335)) (node (lf 25685227187) (lf 16516060864558) (lf 25685227187) (lf 25685227187)) (node (lf 56994505) (lf 6626774849970184) (lf 56994505) (lf 56994505)) (node (lf 124531) (lf 9020141366966314) (lf 124531) (lf 124531))) (node (node (lf 5263726381305709572) (lf 15421659725908) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17480431525022) (lf 15420568410176) (lf 17480431525022) (lf 17480431525022)) (node (lf 54851) (lf 6909075267811342) (lf 54851) (lf 54851)) (node (lf 130687) (lf 9020142440708146) (lf 130687) (lf 130687))) (node (node (lf 14641550885) (lf 16517668303896) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701662856) (lf 14526155098132) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61197001) (lf 9020275853130772) (lf 61197001) (lf 61197001)) (node (lf 197927) (lf 9023582441102416) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 9733) (lf 208167) (lf 9023997979191400) (lf 9733)) (node (lf 14645746213) (lf 27669331992) (lf 14645746213) (lf 14645746213)) (node (lf 61709003) (lf 15347303339044) (lf 61709003) (lf 61709003)) (node (lf 119497) (lf 8600949602963476) (lf 119497) (lf 119497))) (node (node (lf 73355) (lf 220075) (lf 73355) (lf 73355)) (node (lf 8385998717799566) (lf 8459663699918878) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 28105874121) (lf 17622165946428) (lf 28105874121) (lf 28105874121)) (node (lf 34288293551) (lf 8388196248887332) (lf 34288293551) (lf 34288293551))) (node (node (lf 41758343) (lf 32263430168) (lf 41758343) (lf 41758343)) (node (lf 25416263323) (lf 16517668303924) (lf 25416263323) (lf 25416263323)) (node (lf 47699) (lf 8315624722817032) (lf 47699) (lf 47699)) (node (lf 64874163) (lf 7331841249937450) (lf 64874163) (lf 64874163))) (node (node (lf 85543) (lf 30097326147) (lf 85543) (lf 85543)) (node (lf 17071665) (lf 15420836846656) (lf 17071665) (lf 17071665)) (node (lf 117443) (lf 9020137608869902) (lf 117443) (lf 117443)) (node (lf 6886012573489609790) (lf 9020279879662642) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 99975) (lf 205107) (lf 99975) (lf 99975)) (node (lf 49633957) (lf 17482160576536) (lf 49633957) (lf 49633957)) (node (lf 62233291) (lf 15348109172774) (lf 62233291) (lf 62233291)) (node (lf 121453) (lf 6274522567693348) (lf 121453) (lf 121453))) (node (node (lf 8134151) (lf 201071) (lf 8134151) (lf 8134151)) (node (lf 32392961709) (lf 12804940657708) (lf 32392961709) (lf 32392961709)) (node (lf 109267) (lf 17624990548084) (lf 109267) (lf 109267)) (node (lf 17343766121) (lf 8596691411293222) (lf 17343766121) (lf 17343766121))) (node (node (lf 49100427) (lf 17480961031198) (lf 49100427) (lf 49100427)) (node (lf 8740173365) (lf 30097326132) (lf 8740173365) (lf 8740173365)) (node (lf 128723) (lf 9020136803563528) (lf 128723) (lf 128723)) (node (lf 33353271) (lf 9023989657692202) (lf 33353271) (lf 33353271))) (node (node (lf 90791) (lf 15414394371096) (lf 90791) (lf 90791)) (node (lf 30789702341) (lf 8458294947518536) (lf 30789702341) (lf 30789702341)) (node (lf 27576869) (lf 6203739358644244) (lf 27576869) (lf 27576869)) (node (lf 8989227831901374) (lf 8317006091683900) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43324037) (lf 215361) (lf 43324037) (lf 43324037)) (node (lf 8468059687) (lf 7893140329486366) (lf 8468059687) (lf 8468059687)) (node (lf 28105873095) (lf 12942905735216) (lf 28105873095) (lf 28105873095)) (node (lf 31871310509) (lf 8315628480913444) (lf 31871310509) (lf 31871310509))) (node (node (lf 7259959083209862) (lf 211325) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16655124874386) (lf 16515792429100) (lf 16655124874386) (lf 16655124874386)) (node (lf 61017) (lf 6624850704607240) (lf 61017) (lf 61017)) (node (lf 6633810031208865840) (lf 8597928361883686) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 15281266963606) (lf 34134096948) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740697655) (lf 17484844941366) (lf 8740697655) (lf 8740697655)) (node (lf 58043085) (lf 9023435338471432) (lf 58043085) (lf 58043085)) (node (lf 131801) (lf 8175854674803760) (lf 131801) (lf 131801))) (node (node (lf 15966584522888) (lf 23368064024) (lf 15966584522888) (lf 15966584522888)) (node (lf 52792967) (lf 8459670947676244) (lf 52792967) (lf 52792967)) (node (lf 8601235784829092) (lf 7330051590738964) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 197891) (lf 9023579756747836) (lf 197891) (lf 197891)))) (node (node (node (lf 39654023) (lf 216399) (lf 39654023) (lf 39654023)) (node (lf 32124526247) (lf 8457052359783454) (lf 32124526247) (lf 32124526247)) (node (lf 13040393805) (lf 14526162962482) (lf 13040393805) (lf 13040393805)) (node (lf 6597710796861000782) (lf 8597928093448228) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 47001235) (lf 26213891096) (lf 47001235) (lf 47001235)) (node (lf 15988452903) (lf 14591905005614) (lf 15988452903) (lf 15988452903)) (node (lf 102039) (lf 6626087655197704) (lf 102039) (lf 102039)) (node (lf 32408707761) (lf 6626916852327466) (lf 32408707761) (lf 32408707761))) (node (node (lf 20003) (lf 30089969699) (lf 20003) (lf 20003)) (node (lf 8470158879) (lf 8953348182564922) (lf 8470158879) (lf 8470158879)) (node (lf 9022690991124688) (lf 8315213211259918) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17346914925) (lf 9023165829271600) (lf 17346914925) (lf 17346914925))) (node (node (lf 31590274699) (lf 16804888) (lf 31590274699) (lf 31590274699)) (node (lf 31327621829) (lf 15352396292104) (lf 31327621829) (lf 31327621829)) (node (lf 24754071587940) (lf 8315763772384276) (lf 24754071587940) (lf 24754071587940)) (node (lf 214297) (lf 8319481066606660) (lf 214297) (lf 214297))))) (node (node (node (node (lf 34311) (lf 204075) (lf 34311) (lf 34311)) (node (lf 31856089771) (lf 32538648) (lf 31856089771) (lf 31856089771)) (node (lf 105037) (lf 15348377084964) (lf 105037) (lf 105037)) (node (lf 29152811) (lf 9023574388038676) (lf 29152811) (lf 29152811))) (node (node (lf 40705675) (lf 209251) (lf 40705675) (lf 40705675)) (node (lf 90673) (lf 17475986585630) (lf 90673) (lf 90673)) (node (lf 32401366729) (lf 16795923703876) (lf 32401366729) (lf 32401366729)) (node (lf 34288279215) (lf 8389845516341284) (lf 34288279215) (lf 34288279215))) (node (node (lf 23343637) (lf 51181592) (lf 23343637) (lf 23343637)) (node (lf 25684698795) (lf 27669332020) (lf 25684698795) (lf 25684698795)) (node (lf 42571) (lf 6908387267732488) (lf 42571) (lf 42571)) (node (lf 16807945813) (lf 8177090820087850) (lf 16807945813) (lf 16807945813))) (node (node (lf 10351220965000198) (lf 32255047792) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 33849905) (lf 15421642156096) (lf 33849905) (lf 33849905)) (node (lf 118467) (lf 8317824551395342) (lf 118467) (lf 118467)) (node (lf 34560931519) (lf 8601228507404338) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 83603) (lf 210231) (lf 83603) (lf 83603)) (node (lf 8316454742348964) (lf 15421642156056) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 58041037) (lf 14523744937002) (lf 58041037) (lf 58041037)) (node (lf 14657821229) (lf 7330053738222628) (lf 14657821229) (lf 14657821229))) (node (node (lf 23529856651) (lf 211313) (lf 23529856651) (lf 23529856651)) (node (lf 91699) (lf 14591636570156) (lf 91699) (lf 91699)) (node (lf 109141) (lf 6624438387743752) (lf 109141) (lf 109141)) (node (lf 15195742769) (lf 7330466323521574) (lf 15195742769) (lf 15195742769))) (node (node (lf 96917) (lf 15419380383788) (lf 96917) (lf 96917)) (node (lf 16793237045) (lf 17479744648246) (lf 16793237045) (lf 16793237045)) (node (lf 128667) (lf 8316586795498504) (lf 128667) (lf 128667)) (node (lf 126695) (lf 8175030041076784) (lf 126695) (lf 126695))) (node (node (lf 119463) (lf 11980286482456) (lf 119463) (lf 119463)) (node (lf 30788651653) (lf 8952250549977160) (lf 30788651653) (lf 30788651653)) (node (lf 30722597) (lf 7329639273875476) (lf 30722597) (lf 30722597)) (node (lf 17347443265) (lf 8177093236006972) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 100997) (lf 202053) (lf 100997) (lf 100997)) (node (lf 14914706987) (lf 6556271619103774) (lf 14914706987) (lf 14914706987)) (node (lf 28105870991) (lf 14526162438192) (lf 28105870991) (lf 28105870991)) (node (lf 31869737645) (lf 6626916047021092) (lf 31869737645) (lf 31869737645))) (node (node (lf 25103) (lf 217469) (lf 25103) (lf 25103)) (node (lf 15719492147) (lf 16516057688110) (lf 15719492147) (lf 15719492147)) (node (lf 6165082517612825622) (lf 5992631513925640) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32409246417) (lf 9023164487094310) (lf 32409246417) (lf 32409246417))) (node (node (lf 15897) (lf 30107549750) (lf 15897) (lf 15897)) (node (lf 8740695599) (lf 14181197185082) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 9017388829779982) (lf 48719) (lf 48719)) (node (lf 33356411) (lf 7331842055243824) (lf 33356411) (lf 33356411))) (node (node (lf 5370334616419582986) (lf 15416541862936) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8106588688450694) (lf 17483234342996) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 9018901463585812) (lf 29150759) (lf 29150759)) (node (lf 203659) (lf 8177093504442430) (lf 203659) (lf 203659)))) (node (node (node (lf 43851399) (lf 212309) (lf 43851399) (lf 43851399)) (node (lf 25681548967) (lf 14177439088670) (lf 25681548967) (lf 25681548967)) (node (lf 21274185) (lf 17622163324978) (lf 21274185) (lf 21274185)) (node (lf 6597710796859939886) (lf 8175853064191012) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 11422413333) (lf 42756120) (lf 11422413333) (lf 11422413333)) (node (lf 8471737907) (lf 17478134038574) (lf 8471737907) (lf 8471737907)) (node (lf 25473621) (lf 6626362533106696) (lf 25473621) (lf 25473621)) (node (lf 34557239985) (lf 6697972791801898) (lf 34557239985) (lf 34557239985))) (node (node (lf 85667) (lf 32255041600) (lf 85667) (lf 85667)) (node (lf 25684696735) (lf 14595394670656) (lf 25684696735) (lf 25684696735)) (node (lf 17622443339984) (lf 7330463102296078) (lf 17622443339984) (lf 17622443339984)) (node (lf 16807942717) (lf 9023578146135088) (lf 16807942717) (lf 16807942717))) (node (node (lf 8245948021818506) (lf 30089964568) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31329723081) (lf 14522663851022) (lf 31329723081) (lf 31329723081)) (node (lf 24754071586888) (lf 6909076073117716) (lf 24754071586888) (lf 24754071586888)) (node (lf 217375) (lf 9023993147353156) (lf 217375) (lf 217375))))) (node (node (node (node (lf 69253) (lf 220463) (lf 69253) (lf 69253)) (node (lf 49633963) (lf 15420031537176) (lf 49633963) (lf 49633963)) (node (lf 11687544482993220) (lf 15971281588260) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62248651) (lf 6626091413294116) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 207209) (lf 53302923) (lf 53302923)) (node (lf 15183667759) (lf 15416273430572) (lf 15183667759) (lf 15183667759)) (node (lf 32405562061) (lf 16386429344872) (lf 32405562061) (lf 32405562061)) (node (lf 8953355324464302) (lf 8601226628356132) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 81563) (lf 13425303909406) (lf 81563) (lf 81563)) (node (lf 33737762475) (lf 32538676) (lf 33737762475) (lf 33737762475)) (node (lf 113363) (lf 9019449608791048) (lf 113363) (lf 113363)) (node (lf 16807930421) (lf 8319477576945706) (lf 16807930421) (lf 16807930421))) (node (node (lf 60645031) (lf 11840967949336) (lf 60645031) (lf 60645031)) (node (lf 102083) (lf 16522768597056) (lf 102083) (lf 102083)) (node (lf 120483) (lf 8389842563551246) (lf 120483) (lf 120483)) (node (lf 34291445487) (lf 7331431348993084) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 5509637) (lf 210235) (lf 5509637) (lf 5509637)) (node (lf 6589011471) (lf 16522768597016) (lf 6589011471) (lf 6589011471)) (node (lf 62233285) (lf 14526160865322) (lf 62233285) (lf 62233285)) (node (lf 15195216429) (lf 8596691142857764) (lf 15195216429) (lf 15195216429))) (node (node (lf 27824823943) (lf 219505) (lf 27824823943) (lf 27824823943)) (node (lf 5514450355327091730) (lf 17477865603116) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523092) (lf 8313288260590600) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17343765073) (lf 8597241167111206) (lf 17343765073) (lf 17343765073))) (node (node (lf 29577262228) (lf 26218102830) (lf 29577262228) (lf 29577262228)) (node (lf 16794286637) (lf 28476211254) (lf 16794286637) (lf 16794286637)) (node (lf 25475661) (lf 8177086256685064) (lf 25475661) (lf 25475661)) (node (lf 126709) (lf 6697973597108272) (lf 126709) (lf 126709))) (node (node (lf 61170341) (lf 13766999693336) (lf 61170341) (lf 61170341)) (node (lf 7473132551373956) (lf 8458432923343948) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 9018489146722324) (lf 61196997) (lf 61196997)) (node (lf 17346912865) (lf 9021518172430396) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 69127) (lf 211273) (lf 69127) (lf 69127)) (node (lf 14910508559) (lf 21220583454) (lf 14910508559) (lf 14910508559)) (node (lf 32132402831) (lf 15972895346736) (lf 32132402831) (lf 32132402831)) (node (lf 16524545464492) (lf 8597240898675748) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 41481) (lf 211867) (lf 41481) (lf 41481)) (node (lf 8201194005) (lf 17478134033454) (lf 8201194005) (lf 8201194005)) (node (lf 111255) (lf 6696318960945160) (lf 111255) (lf 111255)) (node (lf 34557255377) (lf 6697148158074922) (lf 34557255377) (lf 34557255377))) (node (node (lf 49695) (lf 15418170064954) (lf 49695) (lf 49695)) (node (lf 17062723119) (lf 24997036090) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 6625951021549582) (lf 114383) (lf 114383)) (node (lf 66975475) (lf 8177091625394224) (lf 66975475) (lf 66975475))) (node (node (lf 5372024291182003210) (lf 24979728408) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112033289) (lf 17486992439408) (lf 14112033289) (lf 14112033289)) (node (lf 64872167) (lf 7330463907602452) (lf 64872167) (lf 64872167)) (node (lf 222127) (lf 8389849006002238) (lf 222127) (lf 222127)))) (node (node (node (lf 19141127) (lf 221525) (lf 19141127) (lf 19141127)) (node (lf 32128196267) (lf 21238939678) (lf 32128196267) (lf 32128196267)) (node (lf 15187876425) (lf 15972898492476) (lf 15187876425) (lf 15187876425)) (node (lf 32409245359) (lf 9020278000614436) (lf 32409245359) (lf 32409245359))) (node (node (lf 55913107) (lf 51150872) (lf 55913107) (lf 55913107)) (node (lf 5658706694147429402) (lf 8459665847402542) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473561) (lf 8315212405953544) (lf 25473561) (lf 25473561)) (node (lf 9023792654426288) (lf 8316453919946794) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 10280715588487714) (lf 34134096960) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 25684434078) (lf 17481623703616) (lf 25684434078) (lf 25684434078)) (node (lf 54887) (lf 8386131711779854) (lf 54887) (lf 54887)) (node (lf 6849983639568037948) (lf 8316454993688626) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 8200149547) (lf 24981304344) (lf 8200149547) (lf 8200149547)) (node (lf 8177095005538440) (lf 14521860114452) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 119527) (lf 8597925945964564) (lf 119527) (lf 119527)) (node (lf 204069) (lf 8390126299830352) (lf 204069) (lf 204069))))) (node (node (node (node (lf 99973) (lf 208177) (lf 99973) (lf 99973)) (node (lf 31856089765) (lf 14595931543576) (lf 31856089765) (lf 31856089765)) (node (lf 28105348805) (lf 16797525927972) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 8174203796737060) (lf 62772907) (lf 62772907))) (node (node (lf 105093) (lf 203117) (lf 105093) (lf 105093)) (node (lf 29647405) (lf 15416273431596) (lf 29647405) (lf 29647405)) (node (lf 16522794081484) (lf 16799283079276) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195757161) (lf 9023988852385828) (lf 15195757161) (lf 15195757161))) (node (node (lf 41760403) (lf 14594742986782) (lf 41760403) (lf 41760403)) (node (lf 8809175004828826) (lf 15420568410164) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 114379) (lf 8175711867140104) (lf 114379) (lf 114379)) (node (lf 64349909) (lf 8601227433662506) (lf 64349909) (lf 64349909))) (node (node (lf 46485157) (lf 12803044293656) (lf 46485157) (lf 46485157)) (node (lf 5840188786643076100) (lf 17486992433216) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117349) (lf 9023436143777806) (lf 117349) (lf 117349)) (node (lf 9024756340350174) (lf 8598068753628220) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 18098693) (lf 205117) (lf 18098693) (lf 18098693)) (node (lf 14911036967) (lf 17486992433176) (lf 14911036967) (lf 14911036967)) (node (lf 14919441935) (lf 16247771682858) (lf 14919441935) (lf 14919441935)) (node (lf 6561189211801688108) (lf 6697147352768548) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14177456166022) (lf 203659) (lf 14177456166022) (lf 14177456166022)) (node (lf 32664020627) (lf 8458840945240108) (lf 32664020627) (lf 32664020627)) (node (lf 8600134121530564) (lf 5780425768183816) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17343762993) (lf 7331290957248550) (lf 17343762993) (lf 17343762993))) (node (node (lf 21381328527) (lf 26218133550) (lf 21381328527) (lf 21381328527)) (node (lf 11126790997698604) (lf 34124365878) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 32815693) (lf 9021511193108488) (lf 32815693) (lf 32815693)) (node (lf 64344793) (lf 8316454725253168) (lf 64344793) (lf 64344793))) (node (node (lf 90761) (lf 16515789248536) (lf 90761) (lf 90761)) (node (lf 101959) (lf 16520087396428) (lf 101959) (lf 101959)) (node (lf 62245541) (lf 8596414117465108) (lf 62245541) (lf 62245541)) (node (lf 67501809) (lf 9023167439884348) (lf 67501809) (lf 67501809)))) (node (node (node (lf 18616839) (lf 215373) (lf 18616839) (lf 18616839)) (node (lf 23802500751) (lf 21223205918) (lf 23802500751) (lf 23802500751)) (node (lf 8389164252630158) (lf 16795918460976) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330639) (lf 7331290688813092) (lf 17075330639) (lf 17075330639))) (node (node (lf 75283) (lf 219519) (lf 75283) (lf 75283)) (node (lf 10840916898629652) (lf 8949635720180782) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 114375) (lf 8314800089090056) (lf 114375) (lf 114375)) (node (lf 32408720081) (lf 8315629286219818) (lf 32408720081) (lf 32408720081))) (node (node (lf 25461273) (lf 27423184960) (lf 25461273) (lf 25461273)) (node (lf 17062196791) (lf 8459667458015290) (lf 17062196791) (lf 17062196791)) (node (lf 33866321) (lf 9018488341415950) (lf 33866321) (lf 33866321)) (node (lf 65918651) (lf 9021516561817648) (lf 65918651) (lf 65918651))) (node (node (lf 25144153739) (lf 32241641496) (lf 25144153739) (lf 25144153739)) (node (lf 31325523653) (lf 15348101308424) (lf 31325523653) (lf 31325523653)) (node (lf 60657319) (lf 6626913899537428) (lf 60657319) (lf 60657319)) (node (lf 198933) (lf 9023580025183294) (lf 198933) (lf 198933)))) (node (node (node (lf 52761223) (lf 207763) (lf 52761223) (lf 52761223)) (node (lf 32123997839) (lf 14177451154462) (lf 32123997839) (lf 32123997839)) (node (lf 29663821) (lf 16797532219452) (lf 29663821) (lf 29663821)) (node (lf 34288819919) (lf 8387371615160356) (lf 34288819919) (lf 34288819919))) (node (node (lf 8139287) (lf 30115938328) (lf 8139287) (lf 8139287)) (node (lf 25685227179) (lf 17478134069294) (lf 25685227179) (lf 25685227179)) (node (lf 111317) (lf 6697143594672136) (lf 111317) (lf 111317)) (node (lf 30729779) (lf 7331428933073962) (lf 30729779) (lf 30729779))) (node (node (lf 45435525) (lf 15421642156099) (lf 45435525) (lf 45435525)) (node (lf 34141461662) (lf 16520084232256) (lf 34141461662) (lf 34141461662)) (node (lf 6381115388755739682) (lf 7331287736023054) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347436095) (lf 7331430006815794) (lf 17347436095) (lf 17347436095))) (node (node (lf 14645746219) (lf 24997032984) (lf 14645746219) (lf 14645746219)) (node (lf 104011) (lf 16246155302932) (lf 104011) (lf 104011)) (node (lf 119525) (lf 9020688169994260) (lf 119525) (lf 119525)) (node (lf 200999) (lf 9023994757965904) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 34309) (lf 197931) (lf 9023586199198828) (lf 34309)) (node (lf 10562741395806762) (lf 28476211224) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 61710027) (lf 14523474927652) (lf 61710027) (lf 61710027)) (node (lf 120427) (lf 9023162071175188) (lf 120427) (lf 120427))) (node (node (lf 79499) (lf 197987) (lf 79499) (lf 79499)) (node (lf 8386960926004366) (lf 15414401744926) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30253883085) (lf 14527778299972) (lf 30253883085) (lf 30253883085)) (node (lf 34288291535) (lf 8599302482993188) (lf 34288291535) (lf 34288291535))) (node (node (lf 21246059654) (lf 32523800) (lf 21246059654) (lf 21246059654)) (node (lf 33738290867) (lf 24997033012) (lf 33738290867) (lf 33738290867)) (node (lf 47691) (lf 8597099701624840) (lf 47691) (lf 47691)) (node (lf 65922739) (lf 8176266186360874) (lf 65922739) (lf 65922739))) (node (node (lf 13838868007) (lf 30115952736) (lf 13838868007) (lf 13838868007)) (node (lf 17331158577) (lf 16520352668736) (lf 17331158577) (lf 17331158577)) (node (lf 117411) (lf 8386956345506830) (lf 117411) (lf 117411)) (node (lf 6885977045520137278) (lf 7331842323679282) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 75403) (lf 212277) (lf 75403) (lf 75403)) (node (lf 31859235493) (lf 15420836846616) (lf 31859235493) (lf 31859235493)) (node (lf 29717011141) (lf 15349719791654) (lf 29717011141) (lf 29717011141)) (node (lf 16806894187) (lf 6626366291203108) (lf 16806894187) (lf 16806894187))) (node (node (lf 12336655) (lf 203119) (lf 12336655) (lf 12336655)) (node (lf 63267503) (lf 13766999703596) (lf 63267503) (lf 63267503)) (node (lf 108227) (lf 17624993693812) (lf 108227) (lf 108227)) (node (lf 15195755089) (lf 9018903879504934) (lf 15195755089) (lf 15195755089))) (node (node (lf 79509) (lf 23128211500) (lf 79509) (lf 79509)) (node (lf 8740173357) (lf 34124396596) (lf 8740173357) (lf 8740173357)) (node (lf 108187) (lf 6909211901459464) (lf 108187) (lf 108187)) (node (lf 31247927) (lf 6626917657633840) (lf 31247927) (lf 31247927))) (node (node (lf 46485129) (lf 16513910193176) (lf 46485129) (lf 46485129)) (node (lf 27567426181) (lf 8458432386473032) (lf 27567426181) (lf 27567426181)) (node (lf 28625477) (lf 6274108103346196) (lf 28625477) (lf 28625477)) (node (lf 131713) (lf 8387374836385852) (lf 131713) (lf 131713)))) (node (node (node (lf 51712645) (lf 220481) (lf 51712645) (lf 51712645)) (node (lf 6319525391) (lf 11840988928030) (lf 6319525391) (lf 6319525391)) (node (lf 32132931275) (lf 14525088692272) (lf 32132931275) (lf 32132931275)) (node (lf 32408718029) (lf 8385997225615396) (lf 32408718029) (lf 32408718029))) (node (node (lf 7689) (lf 212349) (lf 7689) (lf 7689)) (node (lf 16655124874386) (lf 17477865633836) (lf 16655124874386) (lf 16655124874386)) (node (lf 60999) (lf 7328538151626760) (lf 60999) (lf 60999)) (node (lf 6633810030940430384) (lf 9020140830095398) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 15281266963598) (lf 25007256630) (lf 15281266963598) (lf 15281266963598)) (node (lf 8740697647) (lf 34124396598) (lf 8740697647) (lf 8740697647)) (node (lf 113365) (lf 9023572777425928) (lf 113365) (lf 113365)) (node (lf 119513) (lf 8316592164207664) (lf 119513) (lf 119513))) (node (node (lf 87595) (lf 23370685464) (lf 87595) (lf 87595)) (node (lf 60661447) (lf 15421649502292) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 8174476527162388) (lf 118375) (lf 118375)) (node (lf 199555) (lf 9023992073611324) (lf 199555) (lf 199555)))) (node (node (node (lf 43848327) (lf 218447) (lf 43848327) (lf 43848327)) (node (lf 25682075279) (lf 8949633572697118) (lf 25682075279) (lf 25682075279)) (node (lf 15187877453) (lf 16246163167282) (lf 15187877453) (lf 15187877453)) (node (lf 6597710796861000750) (lf 9020140561659940) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 47003283) (lf 23128201240) (lf 47003283) (lf 47003283)) (node (lf 10915272581735446) (lf 15416541872174) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 126615) (lf 7329775102217224) (lf 126615) (lf 126615)) (node (lf 34557252305) (lf 6908391831135274) (lf 34557252305) (lf 34557252305))) (node (node (lf 22051) (lf 30107549760) (lf 22051) (lf 22051)) (node (lf 17062194735) (lf 17479744682042) (lf 17062194735) (lf 17062194735)) (node (lf 15491736383696) (lf 9018900658279438) (lf 15491736383696) (lf 15491736383696)) (node (lf 17346914877) (lf 8390122004863024) (lf 17346914877) (lf 17346914877))) (node (node (lf 6556273527833738) (lf 26862447640) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28104297097) (lf 16246152157192) (lf 28104297097) (lf 28104297097)) (node (lf 12674084653025352) (lf 8597238751192084) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 218393) (lf 8600956045414468) (lf 218393) (lf 218393))))) (node (node (node (node (lf 9739) (lf 208171) (lf 9739) (lf 9739)) (node (lf 25412589221) (lf 34124365848) (lf 25412589221) (lf 25412589221)) (node (lf 14651005509) (lf 14525085546532) (lf 14651005509) (lf 14651005509)) (node (lf 28087851) (lf 9023986704902164) (lf 28087851) (lf 28087851))) (node (node (lf 44899979) (lf 199017) (lf 44899979) (lf 44899979)) (node (lf 8737021485) (lf 11980288056364) (lf 8737021485) (lf 8737021485)) (node (lf 32405562063) (lf 15971293122640) (lf 32405562063) (lf 32405562063)) (node (lf 8953355324476622) (lf 8600951750447140) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 9857674860046344) (lf 34134096920) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25684694683) (lf 28476211252) (lf 25684694683) (lf 25684694683)) (node (lf 63051) (lf 7330599735944200) (lf 63051) (lf 63051)) (node (lf 16807945781) (lf 8317828309491754) (lf 16807945781) (lf 16807945781))) (node (node (lf 10351222038742022) (lf 32263436400) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11267803901884464) (lf 16521157978176) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 118435) (lf 8388193296097294) (lf 118435) (lf 118435)) (node (lf 34560929519) (lf 9023440975616050) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 99987) (lf 213303) (lf 99987) (lf 99987)) (node (lf 89647) (lf 16521157978136) (lf 89647) (lf 89647)) (node (lf 62235341) (lf 14525087119402) (lf 62235341) (lf 62235341)) (node (lf 15195228749) (lf 8174478674646052) (lf 15195228749) (lf 15195228749))) (node (node (lf 27824823947) (lf 213361) (lf 27824823947) (lf 27824823947)) (node (lf 7933291059) (lf 15416273436716) (lf 7933291059) (lf 7933291059)) (node (lf 15725791765) (lf 6905913366551560) (lf 15725791765) (lf 15725791765)) (node (lf 17343765097) (lf 8315628749348902) (lf 17343765097) (lf 17343765097))) (node (node (lf 113301) (lf 23128242220) (lf 113301) (lf 113301)) (node (lf 16793237037) (lf 26862452790) (lf 16793237037) (lf 16793237037)) (node (lf 8811378329097370) (lf 7331836686534664) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66973427) (lf 8315767530480688) (lf 66973427) (lf 66973427))) (node (node (lf 61165193) (lf 23099103256) (lf 61165193) (lf 61165193)) (node (lf 30791801541) (lf 16519550525512) (lf 30791801541) (lf 30791801541)) (node (lf 26511909) (lf 8174064210298900) (lf 26511909) (lf 26511909)) (node (lf 17347437153) (lf 8317830725410876) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 43330181) (lf 204101) (lf 43330181) (lf 43330181)) (node (lf 14910510607) (lf 11978412153886) (lf 14910510607) (lf 14910510607)) (node (lf 32132931215) (lf 14527773057072) (lf 32132931215) (lf 32132931215)) (node (lf 16524545476812) (lf 6697284791723044) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 41487) (lf 219517) (lf 41487) (lf 41487)) (node (lf 7126927893) (lf 12805191789614) (lf 7126927893) (lf 7126927893)) (node (lf 111315) (lf 6203737748031496) (lf 111315) (lf 111315)) (node (lf 32409246385) (lf 9023439365003302) (lf 32409246385) (lf 32409246385))) (node (node (lf 17055257) (lf 34134096950) (lf 17055257) (lf 17055257)) (node (lf 8740695583) (lf 14593515618362) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 5851894829828110) (lf 65119) (lf 65119)) (node (lf 32831035) (lf 8176266991667248) (lf 32831035) (lf 32831035))) (node (node (lf 5372024291182269986) (lf 16516057685016) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102985) (lf 16522771751008) (lf 102985) (lf 102985)) (node (lf 27037223) (lf 6274932737073172) (lf 27037223) (lf 27037223)) (node (lf 206083) (lf 8317830993846334) (lf 206083) (lf 206083)))) (node (node (node (lf 52240007) (lf 214357) (lf 52240007) (lf 52240007)) (node (lf 23533014671) (lf 14589757521950) (lf 23533014671) (lf 23533014671)) (node (lf 25469519) (lf 14526165583932) (lf 25469519) (lf 25469519)) (node (lf 6597710727469374510) (lf 8316590553594916) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 9714463336047620) (lf 42757144) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8471737899) (lf 8458291457857582) (lf 8471737899) (lf 8471737899)) (node (lf 23374409) (lf 6907837511914504) (lf 23374409) (lf 23374409)) (node (lf 9023792654438608) (lf 6909079025907754) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 87715) (lf 32263430208) (lf 87715) (lf 87715)) (node (lf 34275686063) (lf 15420031537216) (lf 34275686063) (lf 34275686063)) (node (lf 52837) (lf 8315625528123406) (lf 52837) (lf 52837)) (node (lf 6849983639570143324) (lf 9023990462998576) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 8245948290253962) (lf 32241642520) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31327621769) (lf 15349713500174) (lf 31327621769) (lf 31327621769)) (node (lf 63296231) (lf 7331288541329428) (lf 63296231) (lf 63296231)) (node (lf 198949) (lf 8319482677219408) (lf 198949) (lf 198949))))) (node (node (node (node (lf 71301) (lf 198961) (lf 71301) (lf 71301)) (node (lf 31859235499) (lf 16519547359256) (lf 31859235499) (lf 31859235499)) (node (lf 11688643994620996) (lf 16246159497252) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 62248619) (lf 6696460157996068) (lf 62248619) (lf 62248619))) (node (node (lf 88715) (lf 209257) (lf 88715) (lf 88715)) (node (lf 29647407) (lf 16515789252652) (lf 29647407) (lf 29647407)) (node (lf 32405562057) (lf 17623379935336) (lf 32405562057) (lf 32405562057)) (node (lf 8953355323415726) (lf 9023439096567844) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 79507) (lf 21918941214) (lf 79507) (lf 79507)) (node (lf 6697975103968410) (lf 34124365876) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113355) (lf 6697968228399112) (lf 113355) (lf 113355)) (node (lf 13097123365570612) (lf 8600952555753514) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 60640903) (lf 11978407427096) (lf 60640903) (lf 60640903)) (node (lf 104131) (lf 30097326144) (lf 104131) (lf 104131)) (node (lf 124611) (lf 9023161265868814) (lf 124611) (lf 124611)) (node (lf 34291445439) (lf 8175856285416508) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 9703941) (lf 212283) (lf 9703941) (lf 9703941)) (node (lf 14911036971) (lf 30097326104) (lf 14911036971) (lf 14911036971)) (node (lf 62241485) (lf 14527771484202) (lf 62241485) (lf 62241485)) (node (lf 16805829165) (lf 9018903611069476) (lf 16805829165) (lf 16805829165))) (node (node (lf 27829018247) (lf 212339) (lf 27829018247) (lf 27829018247)) (node (lf 5516420955310679586) (lf 7895066353897516) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6128983214008076308) (lf 8383657005292552) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 17343765041) (lf 9019453635322918) (lf 17343765041) (lf 17343765041))) (node (node (lf 81439) (lf 15416559452206) (lf 81439) (lf 81439)) (node (lf 16793233965) (lf 30089969718) (lf 16793233965) (lf 16793233965)) (node (lf 32817757) (lf 8317823746088968) (lf 32817757) (lf 32817757)) (node (lf 131831) (lf 6909079831214128) (lf 131831) (lf 131831))) (node (node (lf 84617) (lf 14041878648856) (lf 84617) (lf 84617)) (node (lf 8036082504795268) (lf 8459669873934412) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 5992770563492884) (lf 61196965) (lf 61196965)) (node (lf 17346912833) (lf 8319479992864828) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 3936775) (lf 213321) (lf 3936775) (lf 3936775)) (node (lf 5444222897855679502) (lf 21223204894) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8389164252632262) (lf 16246162642992) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16317982808236) (lf 9019453366887460) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21258761) (lf 213375) (lf 21258761) (lf 21258761)) (node (lf 15719492133) (lf 12805193364526) (lf 15719492133) (lf 15719492133)) (node (lf 108231) (lf 6907425195051016) (lf 108231) (lf 108231)) (node (lf 34557255345) (lf 6908254392180778) (lf 34557255345) (lf 34557255345))) (node (node (lf 25461279) (lf 25007290426) (lf 25461279) (lf 25461279)) (node (lf 17062723103) (lf 17479744651322) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 7329638468569102) (lf 130783) (lf 130783)) (node (lf 66975467) (lf 8317829114798128) (lf 66975467) (lf 66975467))) (node (node (lf 25144679083) (lf 16803864) (lf 25144679083) (lf 25144679083)) (node (lf 14114132489) (lf 14521856968712) (lf 14114132489) (lf 14114132489)) (node (lf 62770887) (lf 8315626333429780) (lf 62770887) (lf 62770887)) (node (lf 206089) (lf 9023167708319806) (lf 206089) (lf 206089)))) (node (node (node (lf 19141125) (lf 210263) (lf 19141125) (lf 19141125)) (node (lf 32123999887) (lf 17475986554910) (lf 32123999887) (lf 32123999887)) (node (lf 21273161) (lf 16246165788732) (lf 21273161) (lf 21273161)) (node (lf 34288819943) (lf 7331840444631076) (lf 34288819943) (lf 34288819943))) (node (node (lf 55913093) (lf 27431573528) (lf 55913093) (lf 55913093)) (node (lf 5660817894048293930) (lf 15416549228590) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 23368217) (lf 8596687384761352) (lf 23368217) (lf 23368217)) (node (lf 9023792653377712) (lf 8386822664648746) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 10280714512909316) (lf 34142485568) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34141467822) (lf 14183613110336) (lf 34141467822) (lf 34141467822)) (node (lf 58983) (lf 9019450414097422) (lf 58983) (lf 58983)) (node (lf 6849877879488034876) (lf 8386823738390578) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 14642600491) (lf 14043757704216) (lf 14642600491) (lf 14642600491)) (node (lf 8177644761352328) (lf 14522665423892) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63296229) (lf 9020138414176276) (lf 63296229) (lf 63296229)) (node (lf 207141) (lf 8601232533936208) (lf 207141) (lf 207141))))) (node (node (node (node (lf 71303) (lf 197939) (lf 71303) (lf 71303)) (node (lf 49636013) (lf 15420568410136) (lf 49636013) (lf 49636013)) (node (lf 54893259) (lf 17620549042212) (lf 54893259) (lf 54893259)) (node (lf 65918635) (lf 8596416264948772) (lf 65918635) (lf 65918635))) (node (node (lf 105133) (lf 207213) (lf 105133) (lf 105133)) (node (lf 29655601) (lf 23117982764) (lf 29655601) (lf 29655601)) (node (lf 16522794081480) (lf 17623916806252) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343766125) (lf 6204154091426854) (lf 17343766125) (lf 17343766125))) (node (node (lf 41760395) (lf 15415081746462) (lf 41760395) (lf 41760395)) (node (lf 8809037429298330) (lf 17482160576564) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128735) (lf 8316449356544008) (lf 128735) (lf 128735)) (node (lf 64342741) (lf 9023439901874218) (lf 64342741) (lf 64342741))) (node (node (lf 85669) (lf 21223193624) (lf 85669) (lf 85669)) (node (lf 5840189336398889988) (lf 34124396608) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28627557) (lf 8601361114520590) (lf 28627557) (lf 28627557)) (node (lf 9024756340341950) (lf 9020281221839932) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 18106885) (lf 209815) (lf 18106885) (lf 18106885)) (node (lf 8468585999) (lf 34124396568) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485732934) (lf 16383600024618) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6561611424266754092) (lf 6908253586874404) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 14179603649670) (lf 215971) (lf 14179603649670) (lf 14179603649670)) (node (lf 25011504274) (lf 8459665578967084) (lf 25011504274) (lf 25011504274)) (node (lf 7755433910044820) (lf 5991532002289672) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 15194169905) (lf 8175715893671974) (lf 15194169905) (lf 15194169905))) (node (node (lf 25677346447) (lf 42762292) (lf 25677346447) (lf 25677346447)) (node (lf 49641133) (lf 27681397814) (lf 49641133) (lf 49641133)) (node (lf 59095765) (lf 8319473013542920) (lf 59095765) (lf 59095765)) (node (lf 125673) (lf 8386823469955120) (lf 125673) (lf 125673))) (node (node (lf 119473) (lf 23117977624) (lf 119473) (lf 119473)) (node (lf 20746823) (lf 17482160601164) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 6204151675507732) (lf 64342725) (lf 64342725)) (node (lf 67501793) (lf 8390123615475772) (lf 67501793) (lf 67501793)))) (node (node (node (lf 10231303) (lf 216397) (lf 10231303) (lf 10231303)) (node (lf 32124526251) (lf 17475986549790) (lf 32124526251) (lf 32124526251)) (node (lf 8389164117101710) (lf 17620552187952) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075330607) (lf 8175715625236516) (lf 17075330607) (lf 17075330607))) (node (node (lf 13380115) (lf 221567) (lf 13380115) (lf 13380115)) (node (lf 10844766129644564) (lf 13767268139054) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 126687) (lf 8385168833792008) (lf 126687) (lf 126687)) (node (lf 32408720049) (lf 8385998030921770) (lf 32408720049) (lf 32408720049))) (node (node (lf 49729) (lf 27431573568) (lf 49729) (lf 49729)) (node (lf 8471207455) (lf 15418159841338) (lf 8471207455) (lf 8471207455)) (node (lf 6345578553394901072) (lf 6626088460504078) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17488499299514) (lf 8319478382252080) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 31590275755) (lf 32532504) (lf 31590275755) (lf 31590275755)) (node (lf 27030030985) (lf 14525078206472) (lf 27030030985) (lf 27030030985)) (node (lf 8671741968485542) (lf 6697282644239380) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 205077) (lf 8317831799152708) (lf 205077) (lf 205077)))) (node (node (node (lf 52761221) (lf 211297) (lf 52761221) (lf 52761221)) (node (lf 32128196239) (lf 7895889108576286) (lf 32128196239) (lf 32128196239)) (node (lf 25469513) (lf 17617452574268) (lf 25469513) (lf 25469513)) (node (lf 34288819887) (lf 9020690317477924) (lf 34288819887) (lf 34288819887))) (node (node (lf 14430743) (lf 32241632792) (lf 14430743) (lf 14430743)) (node (lf 25685227163) (lf 16804916) (lf 25685227163) (lf 25685227163)) (node (lf 59093705) (lf 6908249828777992) (lf 59093705) (lf 59093705)) (node (lf 6669628066400871474) (lf 8316591358901290) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 60119717) (lf 16522781974624) (lf 60119717) (lf 60119717)) (node (lf 8740698673) (lf 27412961344) (lf 8740698673) (lf 8740698673)) (node (lf 118501) (lf 8175712672446478) (lf 118501) (lf 118501)) (node (lf 6886012574028586078) (lf 8175854943239218) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 8200149541) (lf 17479744648216) (lf 8200149541) (lf 8200149541)) (node (lf 20748875) (lf 17620544847892) (lf 20748875) (lf 20748875)) (node (lf 63296201) (lf 8317825356701716) (lf 63296201) (lf 63296201)) (node (lf 202023) (lf 8390129521055848) (lf 202023) (lf 202023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e19a6e697872280799e282a8c160c58afa3fe9186444601f8079116006a19717582d604483d9835e182445801a17582d68356183445801a0b5a182687a162175858215f8e060719a7616c998d860c4226789116006a16f178a16184ed9e20d8833e0dc99ce82a9a6a2e5831685783a13e8cfa245060df4608ff5445c2ca837441f39f9a69006d116687a1b6006841e1099a361669a760dc8362868456340ba199006e1b684e837269a833e6738b96865911668799e285ba16a15890123e48ffa0c6801a86e9a6e2cfa18186ec45286dc09686d617385c8ff586dd11668782d60c18b8269d859a169a1b368da1af096998d86acf9a3ff618385d8c16407911b2be8fa2446613b0d89a020b583e284ea182678613b0f8837269a833e6738b968659116687836268082d6044a13a69c80960c18b022ce8b7a2e18b820f69a6e6979a761018c121c88dfa68d8afa17e91126948f921708ffa0c5613b04483e20cf99ce865911668782d630e83d613b84ea6589a5202f85c20c48ff63e3911e84e837269a833e6738b960d89a022ce8b7a69ba1a73598bc9865d1166878362865833e82a6197117836268082d68659a520cf8372673847a11d9a726588c3a04783de0f585fa68d859a69d8426868da3669a9a0269b8d661c49a6e68d8e7669e8df23b49735867c72a03788aa2eb8799865c3626808472837c33e67351170b5a0de663809e44583062c1a019862c3ee101a0f383c99e185dcc160e75117837998e071809e0d89a020b583e285d99e2862833e0dc99ce82a9a6a85a8b96806900e40490162c58b222cb8df63818eb63e38f923e69a7640b8ffa4458b420c68fd600680aa6588afa0188c1a305824a69c9a6e1139a3618e84fe865a19b1c48541865cd3635e8d223c99a79864cc9e863cc2630a8a5d85ac3e285a618b837998e07182d615f42630988a5d85bd9e20f8836285b6177837998e07182d615f842669b841e68d83e2071809e0d89a020b5861a0ee9a521bfa1762cb806202a833e0dc99ce69a84722e58d660c6854285ecff6460902d85dc2d680660df0d89a0283799e285d83e2107842668d9a6e16c9a760cf83726739a6a2e58b3e359a17a1869a5211c86fe1509036861cf9a4498bc985ece060b5858185dc2d685d8b022c18b8269d85b268d8606162804e0f661770b5830600b803285d858a2c883d985dc60668d85b285e9a7584ac60684a60df0d89a020b5a176837a1830fba17f69ba123025a121837e1760dc9a6a0e383620cfa0aa68082d684f8b060c0a0de161881a013814185ec2d62e08e060c1803216161770e3836268083e20cf8372673a0aa69a8b961149a6e3058b3e359839e403a1733e3911e2f2616f0cf8372673a0aa69a8b960c58ffa3e4901285ac39e859cc161149a6d858c44a68d615f3fea15b4619011855c1be15a61530b5802e0c1614f08d8635852cb8284f61470b58305850cb8210da13f0b5a13b025830584dc4ce15560db0b5a0d984cc7260298b861db612f1c980a62e1877184acc2e0f66127460900d848cb7a0c1611f0c5856e846cffa845d186410611327da10f2a38981426d17a426610b3818589841c4b60f3610344ea0ff45e8fe583ecb5201d82f583dcc4204a83d983cc60668d60ef66399b2830859e68786061a060eb3e691162be60e711d847a6589a72047a0e330e83d5837cb3a2de9a6e3058d660e78c7a403918244c60db17da0d715f858200c8b060c160d32e48bc9833ca7e27c8acd32cc45632accaa2c08cb13f5c2ce02f848e0c6418746a8fd5060c18200f8185830d9b268d85aa663574383097425d288d25d3574323e88e25d060cb0b8822e08d8589830c90223b88da5da5b5f8309b5e16c9cbd831c5ae16d9989830c5ae16d9be182fc0b62e5831982ec9a2267823282dc12a29760b30488a5d82bc11e30b83dd82ad9ce680846267860a7012802a2df8771828c53e149939d827caa625289f227459932a98a023e08ad165ed97a664859e670597b16985a265e609b2a9890e20188b1816c22a0a147d32aaa0591eec7d21ee89d1825cc3a3496093186858e2c883dd823cc3e0f5608b81c8d1d821c63e820ceba3ad8b3581fc23e01847f72e5831d1fac7f626987e981ec72625d8b7e1dd60770b58b860c1606b117814e81a607330d8c32297606f2038a5e30c88bd81ad32e0559345819c22e08c8061818d1022f6d1924364bd72f68ade2f5605f1ff8829204c81222f50cf2ab89d23c48a5d3cbcaae2748f2e2974fa73e990cd569c6da569605b1e088b9815ceb23d06053201887134bcc3a0f74d2b34b8b1234a604f0f383d608d8c3e3108a5d18cc61204983d918bc632296862d812cc1631d60472e48c1a3346043081823a0a5603f13e833580ec2420a260371a2a03315785cd80bc1fe076821d80acd4e3509f6d809c22a0a25efb1a2855e7be602369c9a6e3519a01043c10e0458a5d807cb2a2c0809e0c1449b0b3849a177839d806c1c616160170b182ed) (ReplayFast.packedGroup 6 0x10b9a6e078801a66c8b5a5f197ca256895e69787721dd87ba2069a6a3598c7938cc01a66c85b62d6a1ba69b8eda38c8c7d86ec01a66c85b601d97c65f281e2256895e697a1832108775520c01a66c80760b185b62d682f23fa91523ef900e3fd9a02678a13a0e783a22e58b9a004810669a9a720c49962520a182116a1ba078618300699b201d82c616d8b5a0bc8fe645e913a3f8918640c845669ba1d2150a04a1a28eca6949a7a13fa181874cd6e3a19a79520d7ca54784fe69486b60a29481865c01a66c83e20f983da678467300699b219ca17f0ff83e683c4673175801a66c998e01d82c60e799e218686066949a3683086fe19c82e5582c01a66c81c666380764038ff66739a020b18ae22ba83160c6801202f996258285d685899e218686066949a3683083fe1bf82f219ccfe645e907619c61630b183e60e6560b00681c666381ca0139a020b885822c58e0a3819a768589a6e5828389858cc0e305a16285bc3de678560b00699b216d8c0e5f197ca85b83de6788c1a69c8d9234988aa582616f00699b20b18c0e5f2a16a6788c1a0f99a720e684fe694868a1ada02652b616b10c83d9859cd3632761633058c1267884ee69c611f010857d836c9f6274560b3a389d1411d04669751272ee89d1411c01a66c859e168998e69d8f9b028a0793e4c2da00699b268da0c216485ae6879a76381a019006c33e0064f8f04281752b9c3a20088af9158d17a449444f3088ca10c1c24a0918061006c362680801a68d8712847856267899ce0d8a0aa0dc9a6a2e5844e84e8f8e40b9a021508d6669b84520dc9a6a0d89a02847856267899ce82a8b96113a13a3e3902e1508d5269c8d6669b8c222de8d36328401b847801a11295260c1a0da0d89a021c29a51113e17e158a16667843076739a1e15899e20b3836282a837269a8b960c190123e48ffa0c585c26948fd6658900e3e3902e8479a02582844e13f9a7235485421c4a161113c5620d8a0aa67882ce673837269a8b9668783064048f923fe831a00580124058f9a411900e3e3911e0069a021139a3617885762b98dfa69d8e762f28d7a69e560b158836282aa11e006951e673856267882ce0d8a0aa0dc9a6a2e583064048f923fe83161709a523f599620c68016000900e3e3902e3eea11e0069a0213f9a7235485421c482b268d81de86b4307673837269a8b96158836282a99e20b3a11e00682d685aa16e17885e65829a36694a1d23fd8f8e3eea17e0e88006007809609683066638b862e081e28659a5d85fc56267882d6305a17d874d9ce0dc9a6a2e585620d8a0aa67882ce847831a3f5801265883a213fa12185bc2ce0e7839a2bc8012007831a846857585ac56267882ce85ba169865c95e69d613b0b38ff6403831a00483a1566d01686a8fd5113c37269a85620d8a0aa67399e20b3a11e0069a021139a6e8748c16359a13a56685c237c9a523c9867e1bb61233069a71839cb22348560b847801a547559313780da0f58b120cd552f1208541158c42254b8c3a865856154bc37269a83626809a723548562175a11e00682d6108952e3798b7a30b830600b83d9548ce0669d45630cf99ce158952256484268745523158837269a83626809a72354801a54884260eb8de658255230dc9a6a0d89a021589a72354a11e00682d654ba12237945631589a1e0dc9a6a0cf99ce2e582ca847801a0d89a0230ea1d665880be11d831a3fd8f8e40ba0e613a9a5210895221819a361bf854234d8d6669ba1db2de8ca1875cc3a0b5811e13b84220f561d30d89a020dc9a6a69b8d660cf99ce0069a72379847a56645630cf99ce0dc9a6a2e585623e38ff6862a0e71089593847801a0d89a020b5a0e654745630cf99ce15885c2694837269aa11e006836268082d6564809604483062c08b7a0f59a6e13a8d66379952d564d11e0cf99ce0dc9a6a2e583625649a01872e1ca69d4563158833e67382ca00682d615ba15637e998e69d809e2e084220c145630dc9a6a0cf99ce2e582ca0d89a024108f923fe856269484721708315158c33e673837269a8b964108f923fea18a40f8f8e447836268082d6158847611e996269c811e30e83d6564c42669b8d662cf8bc9158c33e673837269a8b964108f923fea18a40f8f8e847801a0d89a02564951e17e842668d9a6e3598561873c28205d61cb3b68679862c2ca11783160c685c202f9a521399961847c01a0d89a020b583e28708b022db8b7a2e09a6a69b9a760fb84066789a3604483d60f6845e175a18a17e9a1e69482d237e833e6738b96170a11d871cc3e29761c30f8a13d86fc19a65861bb256895e697a1b71c9a1a321a8775218c7222d5895e1d0484321888422974fd3460903d3eacfaa3f461833c986ed38cce32206a181866c4f66946183256895e1dd9a5d835c7261dd601f4549175445d18640c456739d9a79006e1828529a76006a0d6687401b0dc9a6a2d0833e6738b96860911600683620b5856615785a6663809e0c18b7a)) (q (ReplayFast.packedGroup 6 0x830a0aa69b814a19d84166788c161c1a19a69d843e68d8eda548801a66c8b5a16085d60b882c600180760e9998e405a01a45e8df645c8e2d19de0aa69b87068669a7600699b219d8076663825a68d95223b6953119dc7068669a7600699b219d952252a467782a9a6e00699b21c1a19a69d8b5a16085d60b182f63f9917a41d949267886061869a366948eda1c08675524cfe645e913a3f79182403a0aa69b801a66c87068669a762d68582175814a0b1a176117949269485f668d85563b68d3681261838498fdd82ac582860823682a619b0b88e0616161831c1a12b0b88e0e16160ab5f197ca3e2a0a9428d0fa42860ab052844682a55230b8801a66c85ae5488585847cb6232760fb8378fdd830c2f63f9917a41d867982ac7060b88586547cb062c88cad1c1c58200699b25f197ca013803207387060f8a0aa68d860618399e20fd951e69b60ab0f8858200699b25f197ca0fc840a6789a6e18a951f0508f8b212886e297470700681c6663858215e81ce06e805e00c814a0b8951e830870669ba0aa69d8b7200699b201d82c63e260ab00699b201d82c62d682f63fa91523ef81e2256895e82a9a5e3098b761dc8b36281837e1e187f11c1c1c6006951e8309a36663858217599b20b1a0fa3f9917a41da1ca071801a547a0c266c82c6663a0fa3f9917a41d913a68d801a66c8b5216085d639f8e7669a9a7a3578ed219da04a1c199e21869a51547c01a66c81c66638076160857a07385d605282c65f197ca868860617d860e6789a52524951e16d9a768479a6e85d901645e8fe60bb611f1108b723908e822a3897e297884230a8cad547c01a66c82c60bd8fde460900e85d839e0e69a6e30681061109a7265884d654760ab5f197ca256895e6978b76860549312294830d299cd3e4c8462974f8b390895a0788fbe4548fea86882f5160cf8a05282e200699b20b1858215f8b062cb8e0600c81ba0719a766638b5a01d85b60bd8fe23fa918645491223ef81e2256895e69787720df834a1e79a6a6738b962f44f8b05282e200699b20f8877667883f23e247770f887763e2c68268d477700699b21029a6e0448c2e1dd4ae702f83211ddc4160f6448334e877511fc78a01844731c8895e1cf414b680801a66c82c611c814a175847e117848267883e63e4948282a9a360d6a1a269a949237d8e0669d8f8a3f79182403910e8588ae60419a7213e99613e2c01a66c82c63e282e9524c01a66c83e611782e20b1a01a524998e69c807613e82ee6588fde04191824038399520c01a66c8b162ec8ba669c9a6a2d294913e4c5d60368f926588e065209a75120da0211c814a11f845e00699b213884da1819a726949a360ffa19a354835a69a447f17582e200699b211f8f920cd835a2ec9a6a69c8b4a354949267886061869a3669483fe120a199524c2e200699b20b183e611b8c1a0e7901645e8fe60bb8076806998d3e4c2e2010858511fc5d60b897ca2c58e060cd9a7603880da6589482678860618686263e49a520a5847e09c9491520c01a66c8b5a0b1846a0f981060e6901645e8fe652082ea52ada363e2c5b686b414b11c82e20528af62c5a11e0cd4af70b8858119cc2e22c48b220cd8042163414b680847219c82e200699b20b197ca0d69a6a2d2a12a67883e6160857e37d8e0606e81ce07281c669d998e01d85b60b98fde4608f8a403910e2b99a7213d84fa694829665881060e8a1622bd802652a814a52b54ab1a4868a52a4ae73068b922b960ab00699b20f982e25208fde460900e82a8106658a03e13c9a72694849b306849984ada6a680847284a867200699b213884da69c9a52354a1ba68d83fe86661bb0b885822c8842a0f6619b52086fe85bcfe2445854184ac2e2013857d82ac01a66c83fe0b183a28588c1a177a19a69c46730b8845e19c960b00f804e0cd8b16163467311782e219c833601080da16399622c8846a85b46731178b122ec83de69c846e678447368082e26738672117847682a847a11c996269c9a520478c3a18683dd19cda0200699b20b186724608fde5209a3684aa1a258282ed868c01a66c8b5a8689a7584ac2e200699b20f883e610099e269b811284a61a300699b2865cb4a107617f00699b2582c07686b54830b8801a66c82c619183fe38c9a76381960a69b8b5252082e9582c2e2381801a66c82c645d82e6520e01a83051772dc801a66c806601f8076697998e1c989768684e330b18b5a16b82e91ddcc1231d46736739a020b8801a66c867215f85862c18b223819a7685f801a66c8b5a175900e0b187ba678861a1819a5268d86fe16b82ea3f88fe6461917a40c9076150877634d9a6e10c8ca11eed00e3fd839e0e68aea00483191ddc5d600699b20b1a176678861a1819a5268d86fe3b6867519cd00e6739a020b8801a66c82c6013803201781ba07381ca071998e01d960a19c85822c18b2237d8e0e3828e0669d8b5a16d82f23f98fea45e915244e8fbe45da19652083da38c9a36) (ReplayFast.packedGroup 6 0xbbc07e0bb456b27d8a8e25f444304484e2838441f30e8d210c8cb422f2405f8668e060178b350b9ce5a44940172c88b2a0738589002c14a687801a66c82c65f197ca0029a020c880160f883e610083fe6789a6e68d82de30ba0aa18c86163e2825a663807616781be0b982f23f7918240f857637ea13a69d42e75f297c60029a0200699b2005840269b83e667883fe68d83e20b78c2e18ca0aa1858f8a2ce8cad005c3220029a02117814a687801a66c82c6107801667382e63f79182403903e1108576007a16215a4443107800a680801a66c844269a82e63f8918640c8fde460914640f900e00599ce0c887ba694845e0529a1e0b18af22bb839e67884e269c8d5233385421a886fe855a1b115ad9e2137a1bd159d10a3f3444310780160d699cd10bc70e35e8541107c14a687801a66c85925489a35005c01a66c814a68787ba69485c20c8845e0b182e63f791823fd903e0c4801615a439b2b78ae233343231ee9a520529a1e17999e21769a36175842a1a0400b1ee9a52117814a687801a66c82c60e69a761688b5a37e841e17585e667882de12e84b212f99626739a7202f85c22e683223fd8ffa46091863f7904215c800a1dd82f5107d48210799e20529a1e0e69a7637e801a66c85a21ee9a5211782c6170856e4129152400901a10b99621359a723068b9a38c442f04180be19d83a9107c14a687839a69d8dfa00699b216887ba694845e0b184ba12c84be65899ce69c85c202f8b9a15ba11a0c8439b00699b20e6a196107439b1ee9a52117814a687801a66c82c63038aea11099ce170842e69c84be1358566678996269b85e602f81062dc8d9e0c88ffa46190120e6849b0f88ca110bc14a68787ba6948c1a30499e269b849a17585da10b9a35126c45e00699b20b184426738aea0529a1e1ee9a521708c1a67884ba65880be0c88ffa46190423049a6e1068af215b85923f99a35110c4b2132a122678441f110849a69c84ca6738b96107449b2e4841d110c44269b85661269a71159c7ba694845e0529a1e00699b20b184be13284d667899ce65887f617080be405a1aa0c8449b1109a6e1ee9a52117814a687801a66c82c6159918640487f667884ba12c996267380be17083223ff917a45384993f9c01a096a0ed1fdc2c617983f685d45671109a6e1ee9a52117914a126ce7669e8efa34f8ccd110c7ba694845e0529a1e00699b20b191762dc8fe669a849a68d84421fd99e2179904667384ca1319a7265881060ea9012461914a1598efa3528ccd411c7ba694814a6878fe669a91761269a36117801a66c82c617083163fd91823f795220bc47f71ee9a52117814a687801a66c82c612e84b212f8c2e65899ce69c8ca202f85c234d8dc61fd9a7a2b9cffe3be917a4538ccd126c7ba694814a687801a66c82c6164849a0fc99e212e84b265899ce02f85c22b987f53f9d1761ee9a52117814a687801a66c82c63f99a36164849a0fc99e212e84b265899ce02f85c20c88ae73fd91823f782f1126c14a687801a66c85921ee9a52176845e0b182f63f791823fd900e0e7849a67899ce12e85c22b999613f9c44236f8b723288c2632a97c65f282563e24e330c880120ea47bb0529a1e00699b20b187ba67384c213684f613c9a026789a7265883e6306a04a405901e45e907e3f991420b985a269da1960529a1e00699b20b985a269d859e66382c60bb806601f91766979a6e808a07a2068c791eec14a687801a66c9046678a1a268d87ba69b83f686047bb8689a3641199e2117801a66c82c686285d61ee83e668084ce134996269c81063068b9a56683a91eee1a268da18a18085fe1759046678845e0529a1e00699b20b190761ee859e16891826639a763f78e3245d82ed868d046678814a687801a66c85920fc9075862c14a687801a66ca16a860d076548c59e86b507741199e200699b20b995223f7996246084fe41d9a7185ac3e21a050470529a1e00699b20b784b613a9a0269c8b9a8628ff646091323f790460ff840268d9a6e17ea0a9411da720529a1e00699b20b182e61649a3617e842e69ba0222d48c1231e82ee206807e411442f10b868182acc2e044a169445d1163f84ba72e9a0a985fc45684ecb7232b4e3300699b25f197ca38c41270498a5d841c112841560b0b89609126c45e12c849a6784e332d78b526979a6e028884281e42e700699b20b18e320b9a17e68d60f38328a5d830cb2232860ab036833541dcc1a41d604b306849e04183a138cc01a66c82c638c552302f848e0b195220c68ade2ba82ea8609171548c2c63fd8ffa46091863f790120ba8ae245c4e330ba8e320b98b5269d917669b54ab05d949303589d141ed15241e457f0b8857d45cc10612383a141dc4922e6a1391c1ca7e260449b00699b20fc82c6126839a69c8106135996119dcaea0c845830448141052c58200699b282a9a6e052840a0fda0f1052e0aa69b801a66c87068669a762d68582175814a0b1867610f9a365488eda))) (q (q (ReplayFast.packedGroup 6 0x8afc10a050626b246a2698aeca8627f8acd8adc8322878edd8acca760768e2a25a62af02381018aac9f638f875246362a7302a04d8a8c0c6040629f1b8a29b3ac8f3d892c2363aca2493f6d0ca3f6514303591418a5c85e050629332f8f058a3ca1e3bf628b043814145bc9f245b62872cda2832038ce622b627f31ea27b443912189dc62a2976273090829589bc08604048a781c88a6205626b1e088b1899cbca43c9121898c08e1da625f2dc8ca1896c80a29762572808f822b660638188961894c7362598826893d0be438624b3ce888e2976247221a0ce3c14fa73e99169890c206018623f3a68aa188ec28609086ed88dcc62361623326aa05988bd0fa2f261772df876d841c80622b60932808a862b360772d2a01581bc206074604f2da876d80fc7fe21f602f2878ee9564c0a21db51ab32f86ce3c251931e087e1461c086023897d460c0d2274475f1d7918d45ece6e27451732dc8b763a489c61f8516f29f8ac9459c82621f915743190b11bfce3a1bf51530b7a04d1ddcf7a1dd405f0b8805d451caaa81b5137025a07544bc2e28245113278a02d0bbcb5e0bb510b0b79591120cb3e1205093105a1053c0c2ca45c4abf0b3a1750c4c2ca0c4456f0b6a03d0b4c2d215b45770b485750c6c2ca0c643170b283150e8c2ce0e843a70b383a50e7c2ce0e743ab0b383a91cec7221ce473f1c8873d1d0c7221d042eb0b182e90bdc2c60bd496b2518969258c946258496f251896d2a5ca962af4aa32a78f0109dcaa209d4f072a78f053bfca9e3bf4f0f2a78f0d221ca9a221487f2a6887d220ca9a22042f30b182f1415d092415499b4428999009d17a00950f346190f1425d186425507346190713f8d1863f8510f461913542fd16642f502345990213edd1663ed4dff4648dfd42dd19242d504f464904d41ad1aa41a507f41f915543ed07e44b50a741f90a53ebd0fa3eb4fbf4548fbd2bed1822be50f7460914537fd16e37f4afb4438af943cd1122be499b43d89993e5d0f226640273e580250c7c2ca0c7622b18683d22c883ce013858d842ce06072858525ec9f62a289793c2ca9e3c2456b2528569218c07a2184ba70b68ba5110c2de110605b2aca05982bc2de82b608f0b8a109815c2de82359b32aba055204caaa2044d2f0b78d2d1d9c7261d947731c98771384c95238441d325581d10cdc2da0cd43cf0b783cd2b5caa62b54acf2a98acd2b2caa62b24987252898525fc94a25f48171cb88151dac7261da476f1c9876d22ccaaa22c4adb2a98ad91e6c72a1e643df0b783dd0f4c2de0f443db0b783d90f5c2de0f548b72aa88b522bcaaa22b48bb2aa88b922fcaaa22f4f4b2ab8f493cecaae3ce4f432ab8f41006c01a66c458f0b8858d161c2e2161601b0b8a0190a4cab20a442872ac82850a2cab20a24f3f2ab8f3d3d1caae3d161ef27fa1ed5f2ce5e5f260ab0b7a0a983dc2de83d60432aca041889ca862b4caa627f8ad1888cf4e400621f2a98a022b442972ac8295809cab2809621b28c8269885c04207c62132ff8e91883c2421b6828f2ac828d882caaa1e089d162ec95e62e61ef2a9a1ed881caa632d8cba555878224588ae28b8acd87ccaa62818f8287c62033df956987fd19e430d10a43061fb439919d3f3c77e81787b23f390b587dce2a54961f324b8ad987bca822488acd87aca82243887119dc6761c761e73948e91469d1aa2a791a63c061e33a98a9e1ae8e4a3c049672518965877caa62b44f9f00990fa3e761d32409ea9439d10a43950c746a90c5410c2de41061cb40f915925ec94a25e5163459916186fce5a2f78e9186ec9d23a48bfe1e6603b2aca03940ad09240a61b324687d186bcff642161a32018a5d865c7c2274618b1968ee5860c89e060505f089905d844c94a844505f17385f2417906f464906d858c9461cd8961855ce9a40461230208141416d1aa416611b342a0ed843c77e43bd1aa43b899983bce5e3988b35838c94a843508f424908d833d1b6432d166432607b27187ed812cab21b8a039808c9522975a770568061400caa628090011c1c94a1c15a7316b9cad45fc5ce418d17e4184fcb45f8fc969ace5a3948b35697c15a05981ea0185a1f2668fc246a90ed673d1a614f91aa673467719d91a5673d0821c7598f3ab8eaa2cd57cb2548eaa38457c71279e7d548caae3ac86e23d24983252898125ec74625e54832d88ca1463c94a25e5107442910545dcaae1b98cfe3d151431e289d11ddcbee1dd51273428d122cd50df2d98e41436ce9e1948ee541dc55e7b850673388cee2cd504b2a18269411d092419504330b83d540fd1aa469501b2a78e4a1a88f01404ca9e39286d23c0500f39286a218c50032a18ad13ffc7821fc4ff7464918d3f9d0de3b9917e46545bf15785bd3f3d19242b4e3345f90dd18cca9e3a68f5a18c8f021fdd18e46491ad1eed0da4648fc51ddce562ab8bde2cd8eae3388f391bfc94a38fa0722cd467746a908118ccf5a162ce9a3b945732a9a0cd) (ReplayFast.packedGroup 6 0xf5644f9139de672f83e679d644f91383ea0ff9c5d913dc860fc9db5912cc3a8bc644733e893237c64431e7873990fc1c6163643b08580f590dc85e24e5c7b76a9c7a0fc9e69531d4c690d9cde1019cb190dc3fe1009f31531dc7a7a3840a79a533b53182b64ce5c6b71a9d2a0fb9c9190cc5a2707642f30e83d1712dc4a90b9e5e0f99ca590bc3ee0fd9c71712ddd27688402712456f2ec856d90aca7e27ca1dd909c8f624194411f9c7e20e187e5908cf423d18e626636317301a315907c16a0578061906c932905cdf22278de1904c2da0b58389903c09e029897d902cb1a2c98d25901cb0234964032a3918d8ffc9f68c563fb2f88cf637b63f7287887d558c7fe32e88325588efd8fccaf63838e0a3cf5a778e3a3c2809822a0a381ee0829a758fbca3228d86398facc061fc63e70ca8bbd8f8c78222787f18f7c2e60cd63db30a88158f5c9f61fc63d3024809a25f63cf19796498dfd05a40fa37e174620318ea20218b63cb2d8838981fe38e0a4828e082a07d8f1e0ee3d163c32a3a0268e3822a26a820a0a3897e042809a0186337025a3358efc10a05f62ff23ea2fd8eed98e846cf3e8468f418edc91a33e8ded8eccbce8ebd0fa3fc63ab08a8a9209a63a78e380618e8ca5221c639f090828d8e6c9aa27287ed8e5cb4a805a0fa0c6533b0aa93398e4c596173638f08e82060a2638b16685cd8e1e2061ce606f08ea06d8e0c22a09a637f11e8f0d8dec89e24e63771ff88818dcc3ae18b636f2948f41091c2461616243082a2418dac5926ef610f020a2a12a6ca9a843636733f8de18d8ce9e3188ee93f6c22e2058a5d09dcfda09d556729c8736559635f31b8ee9414d05216f635b0f984020ff9de98d5c3f20fd9e798d4c1c2083621700aa2158d3c09e8d2cb82851634700b804e07c634305182758cfc0a2835633b29c89690b3c2ce0f982ed8cbc3f20ff9dc569ce32e8ce9a727bd633b16685a2733632f74ea32e7e351a74698a958cdcb7a8cd54c7531829a4fc6337114a1455a0d4b20a693b5540d68254086d25e649671cd896563ee1fa16258d3382a019631ce06806583b18da05618b581b60698fa60885a2631581b60e98d216b981960ec59a16498398ccc432410632f1649f218cac3ae18e63270ef8b358c8c09207c504741191bd414d0e641445bf19685bd8c7c9ee03c90a98c6ce4a45fd17e46c63171e0891a1fc62bb08da2b98c4c75607b85698c3cfa231e630b33f8f45469d1a643f630700b8101894c9de894510b04791098c0c17222f62ff31888318becc0a25061db30ba1d98bdcdca2b24fdb3f688858bcc1120f562ef340a2eb24488b58b9c586013803205062e31cb8a5d8b7ccfe66c62db33e88ad8b5ce2a86262d31cd9f418b3cba266362cb27382958b1d98e3ce618b3a7a1898aeceb218d623f0f18639881d0a63fc4d0f3d3a051341cd0e3418b3587dcb761db609739da1dd814ca86877556b020a2bd559c9628938835455d15620c556343091b9557ceb23d2555b1e088ad555c4ee8254e133948e11554c09a1da554f0268b7e1dc55431dfa03d059c15a059806115bc0da15b55372a4a06609a5527244a051521ce563ce5367392a23d494cbfa2cd524f2e1a0d542bca2a09a4fc728788312b5c78224e4a0b40f90c63a68cba3bf898e22149d727188bd264c94a297897e02688468a247b3463873220a45674d982b65578a8615988c28ae8ad63e09561159d3660ad955e2a1856627589e227b8ace556954e24ba205159d3660ad955e2a1999287d955a881954e4d982b65578a8627ca1de3d3857255895663df956a3a685662828a7a554890e555877e32e899a54d45674d982b65578a8687d955a27ca1de1ec8e6638f8e165598f7e55a8e9a549a20655380f23d395620a6948626495523188ede46785663f181d654d90ab07f821d3f1c97e3b9c09a1db49933a68a8627ca1de3d3857208a890e55590aa1cc897e07b81ea2648ee68b19189264c572252822a2a18aa64939252196954204c883e0188a5e082a0821e5a09d1ecd5664d982b65578a8687d955a27ca1de3df956a3a6a20655380f23d38572558829a521822a260918e075873242a9556243955231887b229ea2c91ecd0ae3f187b2264821d42ac77e1ec90aa8b1d0c640fa2cd881d3660ad955e558a1ee32a93660ad955e87b955215c891655587fe5598c6229e8a8627ca1de3d3894a2a98f7e55a95263a6a2068b18ede3ba8e1616685ae260918e07b91360509ca6043a203383a01987dd3660ad955e280a1f6553956629d95624d9829a521822a0ad955e2a18ace8778f4e5498e2a8ac90d638c90c640f91968808e9a8b38ede5558c6224395518b3c77e32e88863c181461a1828d8b2d0b620d499b2a781fe392899a46e8efd87dd5624d982b6557a1ee5548a8627f8ace24595561ffa1de3d395663188a763df956a3a6a2068b1a1f63b762c7462919a4319162220819a36162bb2308906240955e8ae954d8b0c87e8338efd)) (q (ReplayFast.packedGroup 6 0x2cb8b261cba5898cfcafe8cf66b700a81419acc8be36a88b19abc10a9aac0c605d66a7610980216798d9493c0a649366a330b83dd9a7cd9a3ce64f32dca4f19a6cb022c18ebd9a5df827b483fe74a669327c870685da5559a3c24e29765cf346a5cd9a2c12a0f766870ff9d2d20dcc2e0f6482f20b8a0e20d667799d8b762978eba327604f1f2a04d9a0e5c2205667f08d8eb218e667b2248a5d99dcb7630a8c9d99ccb12327409f02781f199bceda800666b3808ebd999c78a03e87ed998c416160665f2df809a835665b1118ca9995c9a229766532aba0f60448a5e3ab83d9261cb722dd8985993cb062c88c9d8ddccc6055a375992c78a1fc664727da315990cb7a851663f0ee863998ecc6e19b8ee198dca8e96de11296d663377d9dc60ff9c6d98bc79222f662b2a38a5d989c36673366232aa8782836661f0eb850505bc16e018661b0e49df5984ce9e98466173218b35911e4463786613197a35d983cc6e20c65db246a5d996ec22a809828e042a5b92b5c7ee2b587e9469ce9a469606323987368188a95982c8b622f878225066072ab8eb282d86398adcff642d8a7a31ba2b596de132261565b1a7869259664e3938a5b653366031c7a1ae3b84fa7330a5fa3e98d8597fc8fa330a5fa3e9a23597eccc28dd65f700a802e05d4aa3456915e40f90b62a88fc72848fc597cc1ea07b806154cc64a194864e54c516b43091698c8e32209a5acb722a35676e59371b78eb26b2592762b9926354993597bd4ea0a694196b2c23619fa3296acdb026ac83f26b25eeb0a69231774ddd277f9f021789f31774deea77a85da7745eeb17985de7ba5e3b0f68b028514fdb01389563f65dc331a8d8571adc6a77084020f99e39770ded20fd9dc197ade6e71f840a7a865e779b9e822579ba1978df327c9881e7ca65b71a4a5b5977c2a653fc2be53f54b30a982be52c506f46b906e17c4d8b8dd8fa636265db3409559975cf0a974e0ce8dd65cf0588811972c3c20eb8141971c6da80e65c327f89162b365bf0a993514cac2a64ca496729c896596ec20a070806196dc68a1a594bd95ac2a60af93498d8ca7a8d84a0b3d48a09229ca2e22951732d8917193ccc2e95a64d71a8a4d51b5c6d693c51ab39291a996cc2060a163570f9a355956ca669564a233a68a2191bc0e291b645330ea4518acc9e28ac42ef0b182ed424c2de4244e0b3828b222c58d263838f49955c9f295565af827916e226a19e2eb892e34963f732ea3f63c14e633988e5e66390663d060db252a0d996ac94a2a3a5a729788a704888a5459c7fe45965a3194a361967de1e7ab83ea7d74fe738a8fe625a659b29ea2b5965c9fa90065932cb8b0a3905563233956187ac7261cba1e9963c9f229f918d962cebe297658704f8ca17f8dfde7aa8d467f8640b9029485187c61e297658323b956595fe456116657b08a8a5d8b6c72e1caa2d995dc9fa95cca8e25f656f27e897d95ac41a329420f08389d1959c5f616365633de9485957e4663278c263ce655b2768a9588dc8fa88d51932469191955ca7e25f4a233d6901917bc6de8a645eb17b8a2217a52532fa92513bcc53a9544ee33b88a123bc65533198d8591dc11e30ea47594ee55294e98620ff980994ec3ea94e655362598120fc9855953c02a00f814194ce53295383fe10298b1953d812101983186dc09a2dda1b5952d84264283fe630643733d8cea2cd527b2aa8aa690d527749d927a2cd54fb05594f9650d942642840a6106333044a331951c2e20b7863d950d81262c83f661560bf0b2a0bd94fe3ae2f2653b0f9982194de5361c487166306537625871a642653363c9896100982194bc1120f3652b0a7948915dcdfa15d65275608f66563652343d911d947cfae3fb651b2ab8aa63768f855ead7aa3d9979d945ca4228fa329944c0ce0318509937caae2aca4de944a4d6933e4ce53b65139378aae2ac94ba59ea50f1b19651942cc160e865075cb82aa53a650332e95e193fc6d65ab64fb05495c593dcc1231e64f31ab86d256864ef3dc8f5a57c64eb5738f5657664e783e8f95937cab2937a4e31ab86a21a594b5937caae2aca4de596869252f64df2ab8ab21a2869e53364db2908a3e2ab8ab21bc86fa0eb863d935c6d21ae94c1062c4de06264d302da4ad933c6b65ab42d337e82d1932cf763d88f6e5e964c702d831d930c7ae2f364bf2aa8ab2042a48992ecc1a0e863b32d28d522e4a3b20ba64b7354a4b32e48bcd3e5c0be12aa4ad37fcdfe3e564af2e6831992acd369194c8b3228b35929c10a05e64a302f8b960c6649f36a8d29926c11e34b64970c6a4932f3a48f43e9009922c0c605e418b2aa8ab204780da062648704784de0f5648301ba01591fe10231e647b1f3a13191dc4ee0f54adf2b78aea31e64733318f0591bc9ce3ce8f3e91acbb213d8335919cc22327646333c878e22b55672779565917cb622dc8e91916c9e629b8a9525ed40225e9405915c1120f747d70238b6a1f5876d914c4be) (ReplayFast.packedGroup 6 0x2bfa7451e6c7c203487991add5ae52786b6568559f179848a170959d7e0c9d281c9f8132cc85e32c68cf81c888e20568cb376855599ec27e99e60b708d862282d535b4d68565a31c9fa1dc602ba31a02a7d68d3a7d768c77d89f723589f7d8d5e8c68d6a35676968c771d9cc20fb9c4da30c23e0a1666f99ba00998fc0620c1a63d09dc77e236815209d68bf368a4e501ac06a2d087aa257873ea2ee7762f464c701ba4c683ea015a2dc47a33468b332e88e23a6a236456a03f431903e80f898e3bf557b31b8c6255e65bb024a5b99c7ca829c768afa14a32141bc55e41ba1e18a4ce9a8a468ab2a19991a29e25a2cd64e71dd8eaa95862cb199871d88ec6da18d5ef37e19cce0fd9df572ae2ca3d25c9b3238b356faceb21a04f1f135a37a2278ac68ef8d2a24d8f1e450559b5668f013d1ce563d15bcf3c984fe34a4f5f3d7972a5cc8f525cb5bbb3dc957d0e9cc160e95b6793982f16d4e23a1be5b4f6d39ef26ee85ae1649bcd6d3db4e6d49cca1699c996d4c59616c9ca96d3db4e6d4859a6d95bbb7bc9bba1689be97bcc5b616a859e7bc5bfb01f80766fe68a3351a4f5a27cd4293d5bdba27807601f9bd9a27db5201e9cb5a26cb5a16d80760bc68972d282f1407d00a40780130c680120e868933d6a7b1a23ccfa83ba2c5a22c9fe2b2628f40f90c632ea28e09ca3f5a21c0c68ef68830ac935d4cac2b24ca687f06f81dda1ed4b252b82aa58868774ed82be4eb6873a168ad6250656b95a933e0aa9411a1be86ea1c9b6a1659cada1cc5aa1649bd1a1bdcce6fb859e7bd686b69287aa7d568671e187ed00ec05600e8141a18c05200d8141a17cb7e3b9685b2818a02250685720388bda14c042013817da13cd52359a00da12ccba8a3684704783dda10d19e441a559a0fc11e0f3683ba0e9eca3539eb9a0ecd5a3549fe5a0dce062bd68332cf8b961eb8d622f3682f2d1a0bea0ac73a4258ff99fdcb5e3f890969fd82f1a09c0c6040802e05f66073ac8aae9816823969a2c9a07cc3e0f6574f237974da06cab208aa2e1a05e7ae635628f431903e8a368132808ad922dc8ae22d879205d680f95b8e41a02c0be11d8319a01c22a0a3680339285d10f4cc3e0f467ff2528952390628f2218882263a28d9feceb23ce67f7076873d9fcc7aa1ce67ef109a6419fac0d603789d227ea2159f9c57e2bd80422c583359e1e7865b789025ca67e30ac85654d6c2b24d667df2808f7e8774c4331083d59f6ca023dfa0519a2d5d63da95d197ed6723da967596cd6ae32e96a55e6e5b23d98f725e665b35c88f565c957635d88f563dc96e91d7ce3e27e875d938c8ce97e565b596a4e1968cf6e96848a729588a545cca0645c4967277896508ec23a96c560b310a68919cc4da186960a19c83dd86ee1be86e49932a38991892caaa8924fcf2318fcd968ca7a968574f24188fe5d349d72758f459f5c78e22f67d33b69a0d9f3ce0639055ab1a786a656a67cb5e58f765c857635b98f665d867c71b7955d9f0ccfe95867bf2e08e419eece2a9ca409f071809d9edcb7239067b33a68ee99ebc95625485858fdcf0a263a3f59eacf7a3958c023a467a73a68f059e8ce6e9e7ce8a2744f5f3d7973e3da97393d7cf5e3d597359e6cf565066797025a6f51afc6be59467933ac82362ab863a82da44a26c955d8b8c94e8b8678f29b8ee99e2c8de5b5678723f89065b85f832eb8d2577cdf8277c83ee7a0669f370a69d9e0c6565aa509f3ef909d9cfce9e319a73d8bac8068ba61a32aaa1a1976c806976677f2aa8806244a4625498c8e320a0218bbc8068bb416f7da8eda7fc4163058816d9decbce1cea7774259121770c53a7706773201890a55660232cda08280857cb5f29065398ce623cf676f2dda0d5951c236951676b01b8b520bc67331a7a7319d9d07e402497f25fa176260565b1ab96599d8e5f2844675f0b882de18b675b28c8f3d9d5cb762dc918d9d4cf3e3ce8cfe1ba674f1af95d99d2c2a250167472c48ca19d0cb2a328672b19ba7299cfc65e3ba4fe729d8fe5524c0de524673b03180610eac49e0ea67372159551578c15257867331a9959d966d0b63fda59924aca8224a8acd9cbc10e205672b3198ee19b4c0da05d4827209a6d23b75543231954189be21689b67271d187e99c8c52a1c7671f2438acd9c6c80a0f18c459c5c13e1a0671341f8ff19c3ca5e81c88159c2c536954489722589d19c1cc6e3f1a35d287ca7a3ba8a1e209670345891999bfcd02378650f1b4a50d9bec67e09a66079818a5d9bdc42216066f30f8a2899bbcb761d961af86b871d9bac0da0e2635f29e866a8d7539305381524e466e727f89162b266073aca60618ea6e331088159b7c8d281762df1b7a2dd1c1c9f21c1447f1ca847d3e9c8fa14b8fa59b6c9f28f4a6919b5c8fa31a88319b4c732385a58d9b3cf162974fe70768fe59b2c3e673366c73a68e9e5ab60b782d9151984ca7a98466c30c983899afcf9e40166bb1e58bbd99ccafe99c658b)))) (q (q (q (ReplayFast.packedGroup 6 0x280932281469d347ca9d2a7a82b248669eb3d88cba14f88e2a2ca9ea0ac91e21a8813e56291d2456a709a7ac2b247b69d32a199920ac92094b1d2c6a78536f3d4936d4b1e8aa280a99647c92a64a592de23892e64b1a0523a58eb23d392eea748cba46d9162a79cef2159813e45592bda78e9d64b569df3958f7a9fe69db28187eda75c2b60af91e917bce563de85eda74ccba3928efda73ce5617b5327a738f663dc9325a73d2e63d592eda72ce563dea29da71c58619069c31fd8ee9a6fddee76f83fe71969bb7789db20ff9c59a6dc2b247e69b30ac9221472c2a647269af1fda891a69ddf67a183ee7e1699b0ad92d5a65e996a69a999a6ac4fa05f69a70ad91e9818c9da818699ba66a9964b542630948261a66e996a6985d6a669231a69e9960a691e9a67ce569d453233df8f824c86997a6782a6a65699f0af82b2a6769a338a900da67c5d647ea99b2808ab22538a8608aa0523dfa589a65c2b2472492b28089293c1cea632e8f05a64c7261cb8a9221c698f3958f7a45d62e33ac92c72a98a8608da2e147cd2c60ac91f1a10c2361bc67f32928a3e27461033048b5231da10292066bf30ba4859add5f21a396c1336d71633095d9335ccd62ba8cd95b2c6925b266172a08ac994acc9298565278639481455cc6229e87fe233a5264558881949cc6229e819a88d916a20c640f2e0a7cd8fdca6ea10a2d58d2d9f68b3c19a656629b042a6b68ef628760e83d62c88585382ce0a16150471ae8e4a411a1e1550d1b643295414e0c2b24e06033297883e8a25eef81c8d31411d046772c1fe80c5d670af85656eeca068c5537f15982b24df558b40f90c632e88e28fd558727ea0e1560c4d615555772338c623a6a89232e954780f91894dbce9a29e8c6223e87fe32ea03e42c88314dad36e9f893694dcc172883536f551a7e287b936e15985be2a18ad2970937214f937ea2c8f7e4e0554b13584d2a01554787c85660ac937954fcf4e877553b903a34954cc9c6394a28554ac7de250548f84082ed522c0729fc505338a90514d7ce563d1a2ce3cf52637559ad61239da53f3c7363f3525f2929485496dd3e75585e27545257255894a293a32141dc08607c47bb1ee821d417c1826b550571a2907516fe22216f469f39282021a7864a3a9855e41745bf159905616fa6be4d7505741595823dd9589415cf6e6ee45bf3d3905616f8e568a6a3f21a085663d18cfe4d6925a4978f72199937654e925655d869a38a9f39497d53e552869a54c9075496d05616f8f4e3d18cfe4d68e563cf8eaa8a6856627ea7aa38f925a3dc92624979065496d3764959581415d58615945bf159a98e88885be0ae958116fc566523a222561a98e3d38f6e3dc957e54a953a496a7aa26a89fa55d81da38aa2b20a790ea522905681285be551525b15992561b8a529495ce16159952a199953a495925a1a095461579d6655d905307690528ac5d671178e3e38e90662bd94867bb83d2772849211b9d660d29e4d561e5263dc8f5a561698f1598f4e4df8f7240093759afc2ba54a558f9afa4ad523d35a3d38566a63937e523958e3d99002560548f5238565a63cf4e3dc8f5a40095864dd86e694a548f1b9829e523698b2d88d923284bc717d8af517fc5fe1808f8922de7762f1411b09f811a22d8181a61d5d257a8f7257d604f215a04da60cb6a3b94fd72e58fd5a5fcb922f3911e837849282f4fd72f3a48e3f54f930268f928a2649343d8cd111ccb961ea80722d3a82e82f8c6a924407b01e8471a5ecb6e84f509f218807a257909d925cb9602fa495a5dc7ce040457706f8575844c09a1dba1128356973448912a9fd8fae03d696f2e5a171a5ac08e87d69672c88b721a08e422a3823686369632718e91a57ce92a56ce52161695732b8b2239069539dd8bd5427d09e079694f1e78101a52c4c69b469472d7873e881e2060bb69430208101a4fc2b24ed693b89089d1a4dcc6e20b48871df88da2216933421871d891ccc6891660f1ffa60d9c5d1428ef64e73958f7a9398e918eae7168ea592b3518d6664a692f395a299a4ac2422976277189a275a49d2523a469238eb8bd58dbce568a749d78db89d5a47cc0aa40691b3318f0da45ce563dfa29da44ca5a0a1690f38e8e3e44956733df85ed4f7d6720ac93dd30dcc36205690b2bf8ba23908e91a41ce02297690328187f1a3fc89e34a675b395a75a9f767f32d1a7f1a3ec2423ac86e218e40132e68c1a12480113c0e0de8498fd62ba8f01a3ddde675f848e6bf617385c8319658d9626c55fd76a3a0061ea9fd5658d9621ea9b11678de0a1ea99e1a3cc7aa73b68ef9398ddda3adf8a77d849276368e71b981723d28a5229688be2728295a38c166139a38da37e0f630b81260f668db011805205f68d7254858d87fe63a87fa60d9bec2369be68d30639a099ccc12205f5e9329ea60d52de7327a494b61a394957a4c68a1a694997a2de8a7a48d3a7a367331a4a7319cbe72e2976747046822a05e55a3) (ReplayFast.packedGroup 6 0x3f7a0de313835a6114c4f11ea4d12b2d7b201b85760df85460d28aee61c98463fc8b9643e8aca61ba8321c44acb313806e2bb8ff243e8b4a2b2857611198763868a4e2928a4628a8bce34e818e61f97da2279bce59c8181313c06e2bb8ff243e8b4a15d98862f28d5e1c44acb01b8d3661998762d48c4e61c8aee3fc90fa2b28dae376987e61b8b929304acb313987261998762d48d3628a899e2b28db2834987d313ca2a2678dd23758ac92bbc5760f8a0162d68b4a6208e7e61c4713111987515dc57601b80765ec8c4e5fb45778bd871215d8e8661c8aee155837a0d2845e5ec984682f8ffa3f8a896168a7ae6164aef2bba2f615d8a2a2678dda2b34e1b252a9a9313c94a25590752bbcc4e759a2f615d8e8661c8e1a2bb986e61d8d625918712a24985e2d692852bbcaee8bd857626b8dda3e1809a2158556050a5ce24e4aef386987615da2f63a1987259187122d6986a2bb956e3f4985e31a928794fa6d9386c5768bd8e8661c8dc63e18caa2068e1a61a8fd315d96461c48b5a4a190a244a8bd21ea8fd14a1d48a3f4c37a5ec4e1b8bd85763718caaa7496461c48b5a29289b22dd8852328986e308987e3d28d4e2f291223f882f216b85a2617a5666164c4f15da2f63a1987259187122d682c62528c4e3718caa3f48e1a4a18b762148ca261b8c0e308a266353987d4a1e2f63a1986a61c871215d895225589ae267837a5ec87ee16187aa58c85a26164e1b2528e1a5e38e225924fd34a19309313c5768bd8e8661c96461c498763f48eda6178e1a31392faa3956472e58c570d29845313cc4e3048c5661f8dae55f4e1b2528e1e38696454bec7122d682c62528afa4a1d2fa38a9285a39c7123f7a6dba26a8e53f4d37ea24985e1c48fd259262f71c489b215d8e16267837e3a460971eaa6d9619ca2a2678dc68bd4713620a7f66208712a24985e39f8576619825a9ff8e762df98860de986a61c97ee26b899e5ec87ee08587aa50c94023dc9429619ca2a267a0951c4c712620556f61a807e61c857615989ae267a0160de834a3fb97b21fb98463eb87aa02d956e0ae80f515dd85215d98829fd9876100871316f8e766214577614a9e610098761c485763f4c5b6a394577252a1b661aa9d22d6871225482f23f78fd209686825fb85d62578576587985a1c28bc661969e761487122d6895225585861a0985a17585a20ba8fde3f48576a39471361783fe1c48565a74c94a01fa1b661a69b3215a65da6ac79e1ea87ae61aa73661b69a32b78bc9a65c18e5f6698b06997b1a51c1ae61b6567254895695968e709697ed9cec0822538956042a739a2ce89260b83fa601689310283f261d6657267a655a13cb9a3e5a82f9d98cd19fdcb729ff4d232bf8b0234867e723f89065d2662b252a629858c9de858574723e89065d14f372718f3622b48a32aa89ae2288a5d9c2c79e87d67030bba08e7d2615f3068492857625739586f9857e4d285783a1187c622187601f13ca7e569bc52614f95e9578c7a28b8527349c9ec23579ecd49ccd3e3529ebd49ac14e57851d7247a25538dd26a0ac91d538bc7aa69b4c7f31f92de14b926931fc53e14992712d5c7aa1cf4af336fa6592bbc07e16ba8963fc90fa3e88fea8078b561028eda38b8e362bc8aee31f87362f4627b042889e036a9a9120cb3e2e4848289e8bcd9b8cdb28de46b752d86b59b6c072a0b660f01da7f5926c52e92662e301fa2e1490ca7a49065ff01fa945962cd7aa13606329aa0611d0cb5e1d0460b0fb8609876c42687645771698575955cc22a62407b2d58079229ca46229412b04aa6e1310c12a310475f2a2875d8b6e2da28261eb87a8a09943c526148856586eca0a86e649b055a5fd362c8ce36264273dba709770c8fa7704fa70558fa5894ca7289462d729da2d529fca7e9b663d71aba50d1d0c07e1d060cf3bfa0ce221552f1c3952d8e1ca922a3a0d58b8cb5e8e182ed8a4c09a86d886a8f5a1f5823cb52805460b11a810694241cf18281ce8235cab16785a674e56732ac8a5e26d8289548cb222c08e414c8e42651a88fa50f52c70b7802e015811e81f423fa0f83ce08f828d4a9c8f623b9429492cb5292052470859ba9490c8d2983523b13ba49948dcf6e1aaa29148ccd1aa394f131b98d1a05c89d6a398f1272a522b7f99ff234e9ff5489c94e96251f354889ce8124a0b2829322a65922a4b191f22c9a8aa59c8b1a347924a491924248c8f6232e88e214fa8b248d923a4a9866a04f92254a9c13e49192422c98b0a4898ca2319825a7df523b4918f621c9a55604f923a4898a7619a8c669c2a702a244a0b4b182a64a98a0a8b892ed282d2c62a182a64b191f2a688f4e3e092e64b78cba05488e2282915aa7969a388792c54a9c2a6a6592a559cd2c62c98b1a3958f7e9fe96723494f0b32e8f623c2675b14f871d902ca7690252c7a7592c5902c666a685323a7593224b1d1fa0ac92c54c8d2c6a74932234da9b23dfa7de9d68a321b9a4094c8e9d2)) (q (ReplayFast.packedGroup 6 0x5e2e45661f577b5e28f763dc97795e2d76e3db97715bcd6f25e28f6e5e36a3b22c8a09a8dcf6e5926a335ae8f6e5af67272ffa725a8bc2da0b78501a8ace5a394a5291b5c6aa1b56a271a88696595630390d872e8c08a09a88ca4e0a56a1f2ff9191959c9aa932c9ce3a4632b2ff8a0646455b31aa869656c568f5a38f5a3d996855a3d68e3dc968952fd47e3dc947114ac6aa3d8852a19d91a9525c6a61a694bd1b5c6a21b594955eacbae822558b2388cba562a5655e8c2421b6a329326e4ca3264f0b3c29451326d7aa3dc8f5a5e84c8b3268c892fcc5522fc6a1b03f8389a85e0421616a131b992328e38a0aa0252331b9923205c89ce0a457c76b597c67696a0f1b899b189ce29e1b889ce89c6a0b1b882421906a0720f885a29755132c59511449cd1a2829125a80d98e52169ff2818e91544cb22349550b5449509a7ecf763dc9475544cf763dc9511542d50e3db9509a7dcf763dc96c580bd3de3dd8f6e5a14bf33248bf237c4887055888545ac6e28e745d3770916a9b5430f0c385d1220cd86456915e4318ff680b8881203c80e3114aa32a8a235a7ccc6a4df579755e8c6a5e569ef395a9eb917a55d982e60a24e50673539e75398d06639860cf32ea0cd591c3d252145f31a2864a157871e59185f1a79e38e0598291726cc8272669d30fd9ed59f2e33271864bb22f8a098e2cc9637862c33958f495bce7ca3dc8f6a5c7543b5bc82b250e57873ac82422ac86e28a7a4ba66c501304a861d3b7c2368084a1b3a68e4a08086d240491ae46c8ff64188ede8e28ee9266e2c22868999209ccba3a68a7a31887fe80f90b246288253c1c6c63c155fb940978633095f9940ccbe9406733185861204a8a5d228c0de26b8a5e228a731881e2061d0692b00d804628181019ebcab2161857e9eb8e0ea4a69bb1619b4da6ac2e20b59b4d593cf663dc964d9e6d41e9e69411a65d79a5c66357096a0e18cbca3618f5e63a6e9e620fca32d798e35672e581716d9e615fad7ea60585a660d698b0fc9dad9b2cb42601663377b84866b0635b90d85058d5e9ba0fa9c818cbdde20f99e71718e632718a6ca7a15c638cb83ea7255c471ca872e22b8a096b2e3566b29c460fa84067185c4772283fa7115acb8d5a35a1029ac9a58c1120f66947a3588ada39c9a6a5868d791d8d0231088b1858ca7285864373408a0a90d5b936e49b49a25c4767506893771840278f682771ba68a7256823022a641a02c16681f48eb23a873620b66db201a46154ed53a463668b0f983ee74b5b936d183ee6d85b7f0fd9bad6d1db926df84026d165cf0fba336705481390a81f1057c15e20460e72c5a0e5959d15a361612b18ba12a18e65233958f3d93dc9aa80964c32948f3222f4a8b2a289fa4636247055a24552dca022b346bf95a86be0ad86cb0a694e11afc2b295a46b752d86b61af86b21b294c11afc6be52e64bb26ca821884ca063958f7a884646726ca07269a63cb96395921c14ee33188f6e3b863c713b80c6227a2f58eecd3a93d62f7047817d898c89e24d61cf5dd8f5a5dc61a79ff8e9185cc09a8e1588762195ce57a8f6e57b5bcf27e89d1645c0d687358879a28f723dd95f5620ca0a349a3ba347587f116a35616f58773aa8eae449a3c561ccb96566586f6919a4a3b29a3d61ac2da0b78505419ceaa3ab90668f158673189729617e756327585b9d58de22da8b6646358531a29f3d611cb3e3048bca9488ccd601c0be2e5847685c57ef15b9d8d5f6c48e1279d855eccb7a8f2564741a90814c2c956a3552fb19d93654a1c4e6a0f513fa09828544ac4dea0f4aef11e8aed42bc7ce89850775fe993a25799153f4c89e36a9bcd315cd9a9194aef2e683152b7c46e92e494f254894a9ef4713428913e44a8ade2f341bf1c49852a6281be0db98051c4c1be0d8980506fc94a255871206f90765fb47733708c9d15dcb96a0241bf06f988201d8c5661c8b4a1c48aee3fc90fa0de835661498462e5a7f686998750bdc5aa07741bf15d83e201d8c5661c8b4a16d82f61c481be61a894e611837a31598722e587120238ff243e8fde837894a614a80a5f68fd21dc879e1f38e1a35f986d3f4cb0e9ce494f25389561c4808e0b680ce018812e15d4e1b2d281e32e58bcd06fc5760f8807631598722d285b60bd8fea3ef8952255895e07881be1619859315c3861c44acb29390ad1c4cfd2614837e5ec987238698725ec806e2bb8ff243e8b4a3f4985215d8c5661b8aca61f8b922f38d3a1c44c575ec806e2bb8ff243e8fd261485761119876a0c8c552b2d7b2a658fd26148db22b292fa8de4fd35eca9465ec8fd206497d93f4d7b24a18e1a61c8fd2368879e2b2889e24f4fd35ec92863868fd261c52875ec81925f68aca4a198724be930a55bcda28de530b61c97b23f4cfd261f52fb15d83e24be528701b8aee06497da3fc90fa3f7a0de2d2a4b661fa27a6118b9682f852e2f34acb2b292865ec52fb20688568b898694a1c1a66144fd301b8aee) (ReplayFast.packedGroup 6 0xdda4153c4cc1677d4dfb0f88ca9329cb763b94b9f1eb87a67dea9827d546d73298c2e718428f400828d0c7c6d656a94950c3c54e9d798765e883ae9878eb633da43694a90910a3cb9e1af828e0c386da9d7987634d854e7a18c027de831e5048dfa96e9bee58881da5c695b22a389fa056a3d20504dfb5bd845e0f88f12150970a40d88d21589f6a2f58c531e789310c7c54e7a186da57c430f2e786be0a3831e573a9ca5cc96f659b86ce392a5d65c2941207f830e9439e860de9a4a03c9bba5b7430f59b86ce7cf8e4a3009f7a4b292d234d85525cb9e8629e93665fb91ae46c9df63fd9062186858a5b29ef62d08c5237e830e899431f2e78c027de8d36aac831e1499e850c7c51a0d2837a0d89d8e6929cce2e580b601b8b4a2f2911e448a0de3f8831e805869a1c7908642d8ff60ac81aa50fa70651b4b9f0a386beaa583e2aa38f122e79a6e7a1837a0d8837e0d29a4a7339f7a763aa562d28b963fc90fa2f4879e1ebaa913c4c2361b681720eba04284a4b9f5ca96f659b95ce3c4852e7da8b9e5cc8cbe46a91b6458a2365cb4b9fa83a37a89c40c32e780c20c6646f15d9d8d57cc70a7cf55b37a19b0a0649a4a02083569728501555c89e55544770669b090a3c28ea7c822a11da052a048a8687c89aa27c891e09aa02681680928a89a4aa2b84ce235c1a67a14477235845e11da9f20a3854e7a195b257c9f3ea89817213f84e613c9f8a77da46e7636a276c2854e986c19a7a1646f3068b9a14c81b2069901e7da9a4a43e89321e787ce1f79f567de8b4692d646b0f88141882c0c6020a3be246a2a1235c47623550930bf845911de9f20a3a98ea7c828e424a20a7a1870a7cf8476aac97ee77d923a91b44776c2a05aaac820a12184767e2a46a763620b424a20aaac82b24fc8552a0fa61a4dd646f30fa561882db0a816a806aac89ca273a20a33ea4c23ce620b0ac8156513509357390927a197ee069819a77d9a4a6c2a84648e80c62c49f8a0cd847a763509357396a259b86b27cf9092154a83eaa850936c28156063970a6928cfa424834ea3a56c3a1a9f790a3d0020a34c3f30fa8450a3ea8ea7c828e5a2d72a51ac2b251a53230679b093c4c8fa5bd428f3c4822a4c881720a395b157cea265a296c10a3c28e1a182b257c568b1a2968957cd3f24f69472673a1e156cd6a259b94125cc904658853233c488d71bb9f3e56c95f223595cd3c4c22a3c493225ca976e69b9e8615583e2882879e23baa91882c37e0de83620d29f7a6929cce7638b4a920a3ae38653238829f6a4c8aaaeaad620b3958942640a85a882822a3c4aab291ba8068de8f4591bc28291b6ab70ac96f591bc9421e0822a6c28286930a46e76384761239e864249df5aacd5ce0ac9399aabc8fa7da6a8f24e9f6aaa3976e2349781aa3c93a7da88faaa355f35b0968a1ac95f1aaaeaaa93ec14e93e6aab53681565276aa3aa89df5aa9e8aa1af6aa35738392159633b07689e28ce57ef118846a11b97edaa7cc2e58281260f740170058a5daa6ce2a7e36a9732a95727e16a932509f69a7ace56a16a9e9aa3c93a5d988e27da6a8b9f686bd5b2ca7a9ec55175358c6253a54cb532aa8a5b29739532d4e654586965326a8b1ab86c65a969f340086bd830c45a95f979f582a1c555cd5725e7a9f25dc586761996f555fcd662cfa96d55cea8a55f8c6255c5b932c1a0c16dfcc3e3af5b476e49b460f99b7d45fc6ce45f6a8b3198c6e5db6a873a68fe5aa0c6ce4d96a7fa9f947631b9441a9fcc6631a9445a9dea76a9ecc6631a96fda9dd73631b96f9a9cd4062099409a9bd6e21cd96f996cc48a76963278c995c732f8cba57163275c38cc6574565796c9699266e0828c948d71b086ce59548cf23589ee3928999209c8ce209499b32e877e26665d733188d2055a5d5a9ad62638a971da99cc6250157ef7e297ee6c2651f799859e725638b01b80f6947aa55152c54a8e26a6330680b62e68492a97c31a9d98ccda96c6aa1a594998d6c32a8d668cf2d782f1a2ddc9a21c63278c986394ccc2a64cc448334e848155dca7a55d671b3dea8cd9adcb9aa2d506f3a9906d8eeca469ad52573aea7193d7cb3e8ee4b572d18b5528aca2a4954c9b3268f5d61dc72a61d6a0b3acaa09a95c06e81d604f026a04d229ca3a2296a53135a181a5cc12e32a4f1f36c8f1d87fca7a87f68ef01da97155dcf5a55d55333969531a33dc46a3b667b2aaa67941bc6ba41b66b728ba8cd56cd5b29ad64972d2a495046ca5604668e30b7a8e13f9c9e23f96a4f11f87f1a92d3fe1a493550b9c2e68d6487b21ea30312aa84d397ce5e9d448878678291203ccc622143bf33983be203611b22689d161dcb0a2cba3015e6d98e3d257971ca872e92e579361da119525c6d652594a5091c62e091863955ed79655e937d5e3d7925e68f5a5e36a471388d31a90e85281068a733ea5619c9e082a296473249a725896ce5a69aa0828965543331954291c6a3f252a75686457935e69791))) (q (q (ReplayFast.packedGroup 5 0x837a126440819242d9b0a20c92ca2009f8a2b78c4e77d9d8e137a33102cc0b20de8475182cff243e9bb911dc0b20a395b27e19e862ad84767da8d72020a6f677da9a6305860a1e783767de8b3e3c48342763460b2ad84767da98760dd8df111dde86020a6f6a69860a1e787de55b8475182c0829bd9df67a19f8625089324249b0a0dd860a7de901686a834291b55b37e19e8673380b20a395b261c990569bc1a26c259077a198ff06c9f6961cc79e10087ce1f79f567de82ee359a92156cdf867a19cce10095b27da987237c987723da7e561cc7d67d5881e23fa2e156ccab625089327e19e86733887656c8ea29869b0956ccd3610087d63689f567e282ee3048fde43da6b6332c35e76340b302c8cca6929f860da9f7a10d8096998814277d810a3059b0a56c833a763848e11c95f344d9f5556cc33a61c9d8d332c0b20a3809633283e2160a9a5391c3e2a5e4ccb7a19a4a2ad8e4602e9e866928cca1e78b9e55bdf867de8b3e7a18d66025810a050842277d8c163c49d8e89e9f8a378a4b62e4846e24e911e21da4913c4c4622e58bce43e901d332de863329a493a8e41a2504e477a19a4a7e180ba7a19a4a2e78ab66928ea21e7a04e7d5807255b9f8a39180b631390063eb95f13a8cb9e250893255b8d3621d9f8a30488d6391c34676348d7313a7669ad40b3692828e02c88d5332c94224ca4162e7c1926c240bb06b9f6902cdf867338f120fd9df604483e29149f8a2d49a4a02c879e99880920269bee7d5837e7dea39a6ee9122a3b8fe202b80b69da9b0a763a86ea5284ba88aa02502cdf86044a4527e28c122d4806e0b18ab663f99062e79f6a998894224c80920268d3637588766fb9f567de872256c87aa2e4911e448a8ee2be90f63f8909602c80ba332a76aa26873e3918ea216789da37f4b9f044a4522e79f565d2c09a9984b9f2e79f8a7e18d42230881e5d2837e3774f137338b526928ab63c49f6a49298763fca04e43e9f7a7bd879e69b5ef77da8ab62508d3636ca0d27e25a6f6ee9f8a9b89a6d6eecd3a92c58777d59f6a2ad9a4a2d482ee3fc90fa56c89421e798767de9f6a2ad818e6c2a6e20af82b67e28d3a50558770bb8fee3eb806e61d83527635a6f0639b0961dc0b657cc2b603d55b334d8dd636c9f7a7e287aa92c4f1373395b27d5809a2d49a4a4928ff23e888f6241a6623c48c7956cdcce69287a656ac81e8b854970f891354b4cb7a30b842632b52cb366a37946ac3e29905093) (ReplayFast.packedGroup 4 0x424c2da033a06697c8269332cb4a2e58e1a44791228378fe20c68cab000a0150b3cd7ea5a9f561e8a9220b34adf2b78006805483310c9df60f887d67d588327e28d9261d879e1f59f56307c8f68b848330b38fde837a1260048cc90e8dcce7a180822ad83a21609df64249f8a3668ca90e8cab62308c4a0f8843277d90927e28d9a8de89426c2879e1f3846a0419f560b3a5fe8b88fde299a55a84991020e890b63078831424caf27de8b4a424879e1f3a4b67d591223f882cd424c46e2bc9f7a3548932a5a88767d5a0469c482cd2bccdba54a44778cd84751b5c446372a97205044777338af27de8b4a1b59f6a6928476111990264290921fa809a2dda3868a28c2632b50931eb8ab661d8ca65d18d9e7d59f8a2e48bce448909623d94892bccaf211d46d711d8dca99644778cd9a4a7a180ba6929e86733806e2ad84767de8b4a1b5879e424aa560bc83e2718858200c80926fba86ea26a19a7e350932d28ff243e819292d9b0a4b29f891b5dcce2d29a4a7a189423669f8a3299f56a1aa4b644791228378fe20bb81920f89c626c2a6be3139d8d11ddcce7a18b6236e84760f886d511de04e7d58b5e2ad8dba250879e2308c4a920a5fe8b88fde299a55a)) (q (ReplayFast.packedGroup 2 0xe7935a0c4856613f98510a3c13e02cc28e02c82ce1118476020814204283a24c89f690e8c2ce11d80821b542cf8cd84760e89f6a7a180820b381420429a6d0b3c4760e89f6a7339e8602083e210c812e77d88327de8d7e0b3879e3079f561c9a1b62dda3864b2909276352cb1188cc9) (ReplayFast.packedGroup 1 0x2c881a7a19f867338b521009a4a01ba08e3fc8fa2a289f8a0a38b9e7339e861009a4a01ba08e3f7a126837a47689e9df67638c1602d8462))))) (ReplayFast.packedGroup 0 0x2cf69280b20b39e8621780b90b3de8669280ba))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(4,10505161318356519),(5,2310084218940549592243),(6,14311925762056),(9,7154040715702963204),(14,53577388),(23,16867739158707),(26,4123800787757577),(30,22280832846357),(39,28501166741),(44,17619615809596),(46,4619017304279114249),(48,39478647847),(67,17209723298955),(70,8388199889581711),(73,4511425704497862283),(74,27702433451),(82,14317711826952),(87,16383070518923),(88,3735818307338051204),(89,3500961729889246852),(91,2365441970768929155664),(96,27694546063),(97,211743),(98,29975465615),(111,55399466),(115,32932980379),(116,12252775786643),(120,12674084652486695),(131,2272956331817457755270),(142,41756302),(143,6697835918612127),(145,8812748686325418),(152,8811376984816277),(157,1984368426289476630),(161,21381065870),(162,25543128214),(163,17617464393788),(164,25543126158),(165,13078081645710),(179,4618312797055418428),(180,10774465836771379),(185,78686528399136379588796372797179030),(186,20079522633765),(187,39209687077),(188,20079522630148),(189,4974122781161825284),(193,6838640511356036),(195,2226262024134830935199),(197,20217230548007),(198,20217228447238),(199,17478142427711),(200,24754744513126),(205,30915776134),(230,12886153900116526),(231,10492234943715371),(233,10492441101620746),(234,5372203513187933706),(239,4512095310435940013),(243,12805221734026),(244,17273598859435),(245,16103756617354),(246,16105367230090),(247,16105367754378),(263,8953355323399339),(267,5480923154895625260),(272,32123213479),(275,16524814698668),(284,1967268544432590345),(287,7085755747341444),(288,4370504658227244),(294,16524545476653),(330,4476189296061999),(338,4620181838528601773),(344,203625),(345,45121580),(346,28641167508),(347,62738063),(348,59091664),(349,20217631886863),(351,48850578),(352,27425592964),(353,63530642),(354,6849983777411741756),(355,32529540754),(367,45154860),(372,2309826414770426925),(378,11052161512006698),(379,34288793263),(380,1182791668381598900250),(383,4277237836005866171),(386,10316663541254216),(391,4006951489216804523),(395,13081982624938),(396,1173624208233972661308),(412,25682597543),(413,13484419343480880),(423,4472889954560543),(429,25010191423),(431,114846),(434,15414394388505),(447,1159188325357606077547674),(449,32808217236),(452,2999617366936408592428),(462,11406618723912196),(463,11406619797654020),(464,22276404709925),(471,60140237),(473,15696548434117),(474,14595962014340),(475,15695473642116),(476,9058701609640652),(477,8988677403673762),(486,15833585258121),(492,1570080145871860851055178),(494,12003921557465096),(500,16383207117454),(501,31326309001),(505,14871377054916),(506,15970888681608),(509,196477),(515,22969371628079),(516,17622424167556),(517,16108059989642),(521,2079100287518652014157),(523,22829382801988),(525,16311525660298),(528,4511953607518947994),(536,22280833894933),(542,3948291784199695),(543,11759150178276422),(544,158759091127364618314132250638),(545,8422835583794838),(549,2273262788112292355734),(552,4511425703014118543),(553,32131618447),(555,16383207118022),(556,14321487285390),(557,11442631629916232),(558,16383207115918),(559,16383071587470),(563,1182883749597433589273),(565,2021525393110224393),(570,11688991352199753),(586,63292109),(595,64333477),(600,11970670340647492),(601,23376050819604),(602,11970670340647444),(603,11970670339852308),(606,8599634257674264),(607,3970782161138690180),(608,16797136956052),(609,16317309627028),(612,4511425430014735508),(614,586208347414856227787981978),(629,9024754719489166),(642,105667),(646,1182883854808692582943),(647,1797563733255189152696380),(648,26267918565943),(650,108220),(671,15490524221588),(674,32805067460),(677,12393708111573072),(678,7444104398663094806),(680,158763983572918554796940885040),(687,10492441102145579),(690,55408788),(691,30256771280),(692,34418833609),(693,2217796525469534095496),(694,34418831568),(695,2753828983691329689125),(697,2723222556571671756334),(699,20218438509095),(700,8354737942796425),(701,63534259),(702,7011619336587609122),(725,11406963394220548),(745,31318429327),(753,32530856627),(757,48347796040),(758,213845),(764,17624592654509),(781,16451657373322),(783,17273598858895),(784,27291900075),(787,20218437193225),(788,15421268400201),(789,16455824417484),(799,32263461937),(802,4367838968524921506),(806,34154332289),(809,31863181509),(810,20079520532999),(812,32274490045),(818,2021311946119204389),(821,12886153900104750),(822,4582917176188788288),(833,4602202692574348450),(835,59093121),(840,17487022115502),(842,17487022103726),(843,16448965138058),(866,1182631125187361529870),(894,32274487341),(895,295536211217073629822477334),(898,4602130050979814546),(900,33618519730),(902,12674084645129765),(907,2180467588098120782405),(908,215893),(909,51207214),(913,61164077),(919,4620675245857404062),(920,4620674625356528802),(936,1211106722651470253088911),(951,1107159247668909791868578),(952,6849877466760380988),(953,30655221957),(956,6633810856246812717),(959,13449243308649582),(960,26737793322511),(961,6886012572810376735),(962,1805846303295393480604696),(963,13449173917031486),(964,529884618552541965211175),(967,2374719880105242485391),(971,1206236493492571726492822),(973,8989016565060799),(974,17626477227246),(975,17626477227198),(976,17626477223102),(977,34426707134),(978,17557085609150),(983,12814753959548972),(994,8812409389685402),(995,23395376774),(996,4511425704496552090),(997,39489129999),(998,32936921749),(999,7298155903778819076),(1000,208749),(1001,4511379444505135),(1002,221977),(1003,207625),(1005,217873),(1007,204565),(1009,22831403409485),(1010,215833),(1011,1660426739395105288),(1012,17693038444175),(1013,2021313873753951759),(1014,4511848055745124499),(1016,201509),(1017,2310249450925222425),(1021,213885),(1023,8177645703238280),(1024,131297),(1027,2292234641039718455),(1028,2051559162755627710123),(1030,13449243308622391),(1031,7317582353863300647),(1032,217901),(1034,221999),(1039,211839),(1040,16309915047562),(1041,4512334934207001),(1042,30248350868),(1043,213813),(1044,4403895599917593),(1045,1755833661215256374837),(1046,211767),(1047,1903407550939765170190),(1048,215863),(1049,2143215219699798538288),(1050,211771),(1051,2310315555570870810),(1052,201533),(1053,4403831274281687125),(1054,204605),(1055,208751),(1059,222017),(1061,201541),(1062,203589),(1063,4121803489292309),(1064,207685),(1065,208709),(1066,9857678887364616),(1067,14596634151561),(1069,213837),(1071,217933),(1072,219981),(1073,211791),(1074,217935),(1075,1216004116748851499054230),(1078,6849983638758523451),(1079,32946901716),(1081,219989),(1083,7444104811786046486),(1084,7083676930625537058),(1085,199535),(1086,208745),(1089,220001),(1090,23130361487),(1091,201581),(1092,9857472736277000),(1093,156453),(1094,7335878509758284834),(1097,8988677133917858),(1098,12804953034383),(1099,6732539254088842),(1101,51730597),(1103,3718014945941073033),(1104,4439367835581750919),(1105,4241138670512977038),(1108,4006951485453719178),(1109,4512204757442125),(1112,217969),(1113,1016519721563463126084),(1114,34274623118),(1115,34418830032),(1116,17624055783625),(1117,9024755802136223),(1118,9057668396846230),(1119,6903991160680242710),(1120,4439367835568378503),(1121,15147331818117),(1123,16797136956100),(1124,8495405637407428),(1129,605636534014242895994942),(1130,31852922925),(1138,26213909016),(1141,63292111),(1148,34288006815),(1161,8952115813512346),(1162,2365478987762761785936),(1164,34279874207),(1165,13449174318350895),(1166,32126883471),(1168,22831664241197),(1169,3753197520692457993),(1170,20080728492553),(1171,28507736741),(1172,16661581497506),(1173,8390129948653231),(1174,1737206710017479958566),(1175,34426707155),(1176,1737170469836129591343),(1178,14179598614031),(1180,4295746323644473904),(1181,4367733418490394670),(1182,32274497233),(1185,13150429730447),(1193,15420027607576),(1201,25546276491),(1204,31863166629),(1214,1182883851849729863216),(1218,55407795),(1225,34142487137),(1226,23126901292),(1228,21223467032),(1230,30113610810),(1238,23398997036),(1239,4620674075600714914),(1241,13449243309407287),(1242,30244114476),(1243,8744180424269),(1244,27832180383),(1247,45152300),(1248,17477865603628),(1252,14179574231055),(1271,62971958),(1294,28507678796),(1306,16522768597057),(1312,16524545479340),(1313,34426713326),(1314,22279223282185),(1315,49007581221),(1316,8670640303840903),(1317,51726893),(1322,1163753641890540521332362),(1324,30106223156),(1325,59095248),(1327,8952241020502552),(1329,4258096021861596205),(1330,8953348190953535),(1342,7258854982958095),(1343,7895889105420830),(1344,8951420278581311),(1346,8459663704359454),(1348,16731107859630),(1349,7188484778655774),(1351,32677140652),(1352,64345812),(1353,8495681052187332),(1355,5480923642378084908),(1356,4458051561527805090),(1357,3699790403672804484),(1358,7755433906362533),(1359,30256771201),(1360,1182883747260702948399),(1361,3516415065864699682381),(1362,32124526239),(1363,32939020485),(1364,28507738309),(1365,8460704181212815),(1366,16383207118025),(1367,17556546616507),(1368,605636479972149027708493),(1369,4088820295309897),(1370,27425578633),(1372,8459669889669728),(1373,2292234433139606076),(1374,8458840944453709),(1375,3842318691487238),(1376,16524798941327),(1377,64072340),(1378,2310319204286102576),(1379,524792252189823862311940),(1380,15695473642133),(1382,3736558744915471),(1383,6556258866583079),(1384,32274501292),(1385,4041958353100893230),(1386,3840672517085221),(1393,7259954914582080),(1400,3699935565600805),(1404,4618312522309601340),(1406,8951010109219439),(1410,27295046827),(1425,4620674413555701931),(1427,17472086639156),(1429,4584115651915579450),(1430,17479753040447),(1436,8811238468959898),(1440,30106239028),(1442,32271032416),(1443,17484845711926),(1456,2365369490963500667452),(1458,6849983777409636924),(1468,8459670952126529),(1488,16520376848465),(1489,7895344994361928),(1490,27432149675),(1491,16520375747153),(1496,17481624502856),(1502,8459669878380609),(1505,9024752302782111),(1506,1116640152277191303955004),(1507,8952252161370177),(1508,4620673727438872226),(1509,62490254),(1510,2356399801147989785762),(1511,2171499380147937171098),(1512,8809037428513439),(1514,1201699009205055925096090),(1516,16317298068616),(1521,2198555455842092605487),(1522,2356363878522562372770),(1526,4294052922707957263),(1530,4402949392941738532),(1531,4618309484539043371),(1537,3947878653644303),(1541,2253715536025596480021),(1542,8600336512665653),(1550,1755833985655236539530),(1553,2273762504387906606),(1558,2365533101122509712048),(1559,4331810448402918092),(1561,4331350977202667584),(1562,16380783058595),(1563,2365587071120497211400),(1565,16520107311697),(1567,4258024827678425660),(1568,1211143742593697291271330),(1569,16522784866862),(1582,4402949244878872597),(1585,64317077),(1588,64841365),(1598,6147422235541944380),(1599,9021518172420145),(1605,13148813598346),(1609,4295746328354415212),(1610,8389851825363505),(1613,34274631341),(1616,4620004879959654445),(1624,2143576213353649967630),(1630,4401293662086260232),(1635,8989294401258658),(1636,63292124),(1644,17626474052795),(1651,13484425786719292),(1656,1921998196476869644842),(1671,5066204208534424598),(1687,1968079205579957280388),(1690,17005177570466),(1692,4620283948412502069),(1693,7507628380734623),(1708,2180108500249846241806),(1714,8316454741559341),(1745,4257602202086955540),(1747,8597929985124405),(1748,17480428366990),(1751,4185966406041653301),(1753,2003120250418372100),(1759,17488499274923),(1764,32677943980),(1774,12674016471205960),(1779,8670639901215894),(1782,6909078241572869),(1786,34291415724),(1790,9020688169978373),(1809,62496963),(1810,4257672983957496877),(1816,4618312797868064813),(1818,4403828865614538797),(1822,1755833598076016681005),(1830,4367980190407951522),(1834,4620282292405036565),(1881,45138476),(1904,12956660217190957),(1906,5588619562386745881),(1908,4258096022131628091),(1916,2254760801820231104557),(1934,6556135953077380),(1944,3753621669412905005),(1954,2199422118674351553584),(1956,11689812225725485),(1978,26213908505),(1979,1201689623703432484969626),(1980,2365441265849369393197),(1982,1921890387707124543029),(2016,305114664754767349611251709078),(2037,2365478844541708590153),(2040,2199422119911302156368),(2053,20079520532996),(2054,63530645),(2055,13150431563407),(2056,566865534806481813436712090),(2057,49888918),(2058,4295746327954907708),(2059,16522773037622),(2060,2309849960703845282948),(2061,5588619768545176086),(2062,25550470806),(2063,3811562971044052508237),(2066,34274623126),(2067,61186757),(2068,67224280),(2069,17271987721866),(2070,41757838),(2071,11687544483519044),(2072,4511584128113225),(2073,13353362459780),(2074,14177430941711),(2075,23932512403),(2076,8425243860378778),(2077,20080191621636),(2078,8706511868364936),(2079,6838846670838916),(2080,8847113526539938),(2081,1088250721305268557792410),(2082,1201699009486669683989658),(2083,20080728492548),(2084,115408),(2085,3699591022661129),(2086,15489719176334),(2087,16935246204054),(2088,16516045365784),(2089,16864778488455),(2090,62223531),(2091,16311526184591),(2092,4511425704485265035),(2093,2051559161722549393579),(2094,17209454057099),(2095,20217631100425),(2096,292691653196186262622231152794),(2097,3391923568417982984),(2098,63530651),(2099,1182883749945595957774),(2101,15696548432516),(2102,8670639898856598),(2103,199463),(2104,32805857940),(2105,17487425035950),(2106,7155734524663464994),(2107,8989020060222626),(2108,4512129530722882739),(2109,27295045803),(2110,151333),(2111,203557),(2112,2237733707352918537),(2113,16383207119558),(2114,64317079),(2115,52502153),(2116,16798207543956),(2117,201523),(2118,2272956331818946997391),(2119,16524545479372),(2120,27425576073),(2121,199467),(2122,6697975101863058),(2123,28506688165),(2124,27432946341),(2125,16518356490383),(2126,16868142848172),(2127,59857061),(2128,64316069),(2129,30646815364),(2130,64313509),(2131,17205419931314),(2132,30646815371),(2133,13449243309403679),(2134,201515),(2135,3908494740427785),(2136,23380213668425),(2137,16317982808177),(2138,49640493),(2139,10316726206225452),(2140,59882181),(2141,16863704746628),(2142,156455),(2143,16868142848189),(2144,16452052139151),(2145,27296692227172),(2146,6849983638758520373),(2147,8354875116201114),(2148,2217886738614036568218),(2149,2272956331818945424521),(2150,64317074),(2151,32130567823),(2152,8811239547181722),(2153,9024135444410579),(2154,203559),(2155,13414050599303216),(2156,16593392079502),(2157,62236869),(2158,620133976649548905773083782),(2159,17624998465240),(2160,59853357),(2161,4241209726855632538),(2162,196465),(2163,4583552556868868161),(2164,4186670913416106544),(2165,32122948239),(2166,32274470565),(2167,34418833624),(2168,26268053304887),(2169,17624998990040),(2170,31734471363),(2171,59087561),(2172,63292105),(2173,16313948932740),(2174,195413),(2175,1182847507426171185709),(2176,6697975101863061),(2177,5782654703653),(2178,16589491084937),(2179,25144671886),(2180,34289607369),(2181,55650951),(2182,33738011796),(2183,67224284),(2184,115329),(2185,67224265),(2187,27983886994532),(2188,56966798),(2189,6633810856246811184),(2190,4510227163802058394),(2191,4511881036793994906),(2192,6836922120737924),(2193,1182883747329690074159),(2194,2365785583556799864507),(2195,174925),(2196,1948551218563944980),(2197,33201937566),(2198,598288106006883776978568346),(2199,16868546303148),(2200,8460701361344655),(2202,16589230019214),(2203,28506663561),(2205,4006951489215751851),(2206,32132910735),(2207,6507146016273242156),(2208,16592989691590),(2209,898987000514606046717066),(2210,4511425704498387076),(2211,7444458926604590623),(2212,8354667072948872),(2213,16314612651140),(2214,14183638325391),(2215,17626476148383),(2216,26881102468),(2217,31326308996),(2218,30793640649),(2219,26895258246),(2220,23381421615641),(2221,7516516383606217261),(2222,17549017314994),(2223,27425578628),(2224,34291178686),(2225,2365785584796439774370),(2226,5769119721336629808),(2227,6624438387761672),(2228,1921998826287517700668),(2229,13378874286306869),(2230,34288804035),(2231,17626474837679),(2232,5232362018853),(2233,32534259372),(2234,16593392081550),(2235,16589230792334),(2236,31452649643),(2237,14179610992262),(2238,16524005974732),(2239,11689816658844234),(2240,3948291783413263),(2241,26880053894),(2242,9024755802143919),(2243,7335808347709413420),(2244,55939717),(2245,16590439289480),(2246,13484350219510806),(2247,19251265810964),(2248,15146788402322),(2249,8458428900761152),(2250,32400839364),(2251,8811305308611754),(2252,62217387),(2253,121509),(2254,11970669398223385),(2255,15902706862741),(2256,10072565632218134),(2257,55650955),(2258,6626775675205640),(2259,32928516757),(2260,21246061190),(2261,32805857981),(2262,1145039690876509038138530),(2263,6849983639559897645),(2264,6849983638351935547),(2265,4620674626440224943),(2266,1755652461492973095444),(2267,34426680991),(2268,6697975103970989),(2269,11760318409382447),(2270,8460703375923343),(2271,1951510927586486095470102),(2272,29577264788),(2273,30659676804),(2274,1894048146915332614),(2275,49888915),(2276,2861373216079452843029),(2277,970293154027735878660),(2278,15969947823752),(2279,25550470798),(2280,8847524773337796),(2281,3501489495468477572),(2282,27563474580),(2283,185125),(2284,2003297548416342053),(2285,4620674625896813232),(2286,4313266564174263434),(2287,27694538374),(2288,7507628377325204),(2289,16452051345033),(2290,8600685085300936),(2291,7887904620439597),(2292,29584632453),(2293,24997821983),(2294,16314218419850),(2295,4006810747964042374),(2296,4313618889333612168),(2297,8671741968485551),(2298,8494305050463368),(2299,15212555105962),(2300,17626461467827),(2301,2310247732943550005),(2302,9023791707545775),(2303,8495405234754184),(2304,32805857988),(2305,8460704186473646),(2306,4477016615448117),(2307,32939009701),(2308,31184733832),(2309,4620181701090173071),(2311,3735817413582200452),(2312,4620674419198098594),(2313,6633704478086300205),(2314,67224277),(2315,16448965138603),(2316,2365583970761425308180),(2317,8531211577286306),(2318,9293624854711300),(2319,32529540757),(2320,11413562613336580),(2321,1211282129273552777613488),(2322,32123738283),(2323,4185967233640484909),(2325,31455796395),(2326,12393711870976073),(2327,17625265851096),(2328,16592452820682),(2329,2282486371669034747034),(2330,27416660013),(2332,16590036112008),(2333,32123213455),(2334,14389802781321),(2335,5282166917628467244),(2336,20079520533001),(2337,16103487917711),(2338,14177456166025),(2339,185127),(2341,2021311946117892623),(2342,4512204749314607),(2343,9059870506851502),(2344,20217631100431),(2345,27690344070),(2346,16455824414833),(2347,20218436406790),(2349,12674015933009969),(2350,16382399448718),(2351,58531465),(2352,8989291306385038),(2353,1840990801943611913),(2354,17624996098199),(2355,4582212389222514231),(2356,20218436406793),(2357,12803062398519),(2358,15350128272557),(2359,58553407),(2360,11759356201950734),(2361,4602273200102016162),(2362,4583550495292162094),(2363,4583550495292162606),(2364,8636695699350187),(2365,56982687),(2366,14179582885391),(2367,4582205921134403103),(2368,7259954917466735),(2369,30106253376),(2370,10492439491008010),(2371,45113903),(2372,8385998717784711),(2373,7859196958432941),(2374,34552521393),(2375,2364396008106186006549),(2376,34426713278),(2377,2217886914535896995994),(2378,4367980190405057186),(2379,25010198699),(2380,8318861535430701),(2381,17622165971009),(2382,7859057904404525),(2383,20149866646628),(2384,4259256280701493293),(2385,33603810979),(2386,4619545076330201133),(2387,53565575),(2388,3396511158398368112685),(2389,32140284588),(2390,24206461151824),(2391,4620674970575816908),(2392,34291180270),(2393,34423820439),(2394,58801176),(2395,29583837332),(2396,29046966420),(2397,55937172),(2398,8811378329097375),(2399,2180937797416389270180),(2400,7985977137737),(2401,16524545476813),(2402,9023586195264049),(2403,32808217284),(2404,64334019),(2405,64072388),(2406,7516516383613558861),(2407,2180469422367125315629),(2408,13378666515169851),(2409,2310156276534588028047),(2410,4512023976665494671),(2411,1211199082825572800867471),(2412,1737170462747014487591),(2413,8600133716494996),(2414,13357122403989),(2415,21238940184),(2416,30256766665),(2417,25144671894),(2419,2364160833278637790740),(2420,13483184410630670),(2421,2310319543990647855),(2422,16589230805679),(2423,15421658409025),(2424,2180469704806582484028),(2425,2254040225876890908720),(2426,2180253249584195723309),(2427,41482304),(2428,7507624615810182),(2429,23395376773),(2430,16510013964342),(2432,1182847509348702779440),(2433,1206236385265579545687706),(2434,4331844944100693134),(2435,13832415303971349),(2436,13378874284209709),(2437,17622441763021),(2440,16933634019990),(2441,4618312862148884516),(2442,17209721459866),(2443,16383071558791),(2444,2198555242800705986090),(2445,16796194261652),(2446,6849983638754585133),(2447,605380804738976608546262148),(2449,16590036636296),(2450,8177645701632135),(2451,32677944012),(2452,4601426637877237402),(2453,17209454072986),(2454,32274487473),(2455,32939022533),(2456,27426903684),(2457,15971962423431),(2458,17488500085946),(2459,2365587074143080468541),(2460,32274501324),(2461,1135557902012938919966362),(2462,2309813579994122501775),(2463,17549017314986),(2464,4223300880657388170),(2465,2365440418530687476269),(2466,4620000817427274283),(2467,8811378329097365),(2468,7931148401453188),(2469,2254760801819425822765),(2470,34157218490),(2471,8989227832695505),(2472,16311526184586),(2473,4619544387520626741),(2474,11978432910473),(2475,23395376777),(2476,9058972856847502),(2477,6597218146253824551),(2478,8671741968469127),(2480,8174892483678343),(2481,17479744419392),(2482,4124282221514255),(2483,2375008709441831408794),(2484,11979644804746),(2485,11688989202617389),(2486,16592452820685),(2487,22827235056196),(2489,17622442811081),(2490,8174891001778311),(2491,16315023724741),(2492,4511425704498366509),(2493,27425327748),(2494,29577009812),(2495,4620181701090173103),(2496,2697482941874087938564),(2497,3510866666510282424877),(2498,16313948112969),(2499,1182800013585709351908490),(2501,2272956331818542783631),(2502,8988608282337442),(2503,30255718093),(2504,5769118896702912559),(2505,300138674135202012910626620570),(2506,6849983638764022317),(2507,2310066204542041168026),(2508,2051559162755627185835),(2509,28509049029),(2510,28362481289),(2511,6849983638355867181),(2512,16524543875235),(2513,27689557638),(2514,14031812329503),(2515,4581787969412429343),(2516,4620675246260057246),(2517,16317309628629),(2518,11267810345122876),(2519,25550747299),(2520,4403021346264126598),(2522,20080730589705),(2523,16315023723140),(2524,31998188233),(2525,185157),(2526,1034912775659350690308),(2527,1140123200426475392943258),(2528,6552823029590573),(2529,16522791658048),(2530,7261737586036800),(2531,6849983639568040508),(2532,4601425263760071852),(2533,53565093),(2534,17484845711384),(2535,9059318469594262),(2536,17690757008534),(2537,13449243309431870),(2538,34289607384),(2539,15145443868306),(2540,6849983777409644604),(2541,32946903764),(2542,6849983638354029101),(2543,32946890917),(2544,34291180207),(2545,17556546614959),(2546,2365459280661547384877),(2547,32943220915),(2548,2253678104809418547208),(2549,16386294125710),(2550,130785),(2551,66962140),(2552,45111321),(2554,8670639482543751),(2555,31854512772),(2556,17281662946454),(2557,64346835),(2558,17626476174523),(2559,64342227),(2560,10915891057019926),(2561,49888910),(2562,3501490389229839492),(2563,8636831934548116),(2564,67224272),(2565,34415116338),(2566,33612203679),(2567,17273598334602),(2568,31854774921),(2569,2365440843636904319524),(2570,10386271933336068),(2571,5318195852086909998),(2572,12673878489058825),(2573,64320691),(2574,4619863110059090543),(2575,12805221734031),(2576,34141453467),(2577,16105367754383),(2578,7444458926604590606),(2579,2021525393109437967),(2580,27694540431),(2581,16386830994574),(2582,32269247180),(2583,32936923333),(2584,53565603),(2585,8178677567555720),(2586,2364720687567690043964),(2587,4618312934497517621),(2588,4331633837868157064),(2589,58746904),(2590,58801204),(2591,9714466960714244),(2592,23102515244),(2593,27694538377),(2594,17622442811593),(2595,1211282129203047132136610),(2596,2365440843632050721829),(2597,1737062235410834150415),(2598,39222266389),(2599,6561154026619312172),(2600,6561154026617987628),(2601,34291180239),(2602,123617),(2604,8318034482592301),(2605,586260312361920717789430946),(2606,22347949590600),(2607,8988607604163746),(2608,21380013195),(2609,15697218472580),(2610,17689003515052),(2611,20075361880580),(2612,8315624722817039),(2613,4349893427200612523),(2614,27694548623),(2615,2310120247737564354731),(2616,6837817086647940),(2617,34423820487),(2618,2365477294646656792623),(2619,6505735883328852486),(2620,1921997983236976035849),(2621,2143215012239865051183),(2622,17548748608671),(2623,8953355317894287),(2624,15970888682632),(2625,4422092722547561626),(2626,4620358036213313748),(2627,4602308243673931426),(2628,33730407566),(2629,34284598943),(2630,6885977045511994415),(2631,27970079880),(2633,2365623385116521890978),(2634,56968841),(2635,34426682555),(2636,14645503622412336),(2637,11689812225722413),(2638,595841864647958121852769412),(2639,30089970228),(2640,52499078),(2641,4348802642275293355),(2643,18423023689),(2644,43650175560),(2645,8636488335071404),(2646,64841362),(2647,9023998002292370),(2648,31455795371),(2649,4421882509936655020),(2651,3947878652857862),(2653,14388847512708),(2654,61167781),(2655,1035020967602979360265),(2656,31326310597),(2657,8459665851867182),(2658,1810957439385584294437),(2659,34288787103),(2660,31730014915),(2661,8952252161370176),(2662,30115921945),(2663,9024756339012766),(2664,3363796553032767936556),(2665,2365441266262491559981),(2666,16792828061749),(2667,6903991648841138748),(2668,32939025093),(2669,30115938369),(2670,4404040795671307317),(2671,2198555455845058501162),(2672,6904026835096483900),(2673,4512127327259931794),(2674,34288793247),(2675,34426681007),(2676,2365440840735095281189),(2677,99937),(2678,15969948371080),(2679,34288819387),(2680,58820160),(2681,3501490389229841540),(2682,9024754995798732),(2683,9024754995802316),(2685,8457048463540794),(2686,16510013964824),(2687,17625267687625),(2688,4620674419475448994),(2689,8811376986659482),(2690,17548612031647),(2691,17626474051231),(2692,17546997218948),(2693,16655661743758),(2694,8176610605353093),(2695,16590439289540),(2696,14525352717454),(2698,8707133160381090),(2699,13080368858766),(2700,4331349740785533498),(2701,7890179352199732),(2702,14320815146638),(2703,2217886527369828997274),(2704,14181759270547),(2705,4584082397619377831),(2706,4582212389222776344),(2707,1097585026463819270525060),(2708,16452052925583),(2709,20080191621641),(2710,3356811078247153182),(2711,1164166402040032415238),(2712,4440942374047241),(2713,7186217035923480),(2714,8458834638331968),(2715,4330647013131848256),(2716,545024386581523594874224664),(2717,16520083439661),(2718,14033968463917),(2719,16520083429912),(2720,13449243309403695),(2721,2310320025827830297),(2722,130718),(2726,2365585378145981462581),(2727,2310120247737564355755),(2729,123550),(2730,14179607543823),(2732,30110433326)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35070,get4 s35070 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35070 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a090fa6ee879e1eaa85e79b428f02c987e044828e37a95b21b585be94c9a6e79c9e7a6239e7e3508c1221e9ad62b991522a18aba55c5a6f02c828e56c86d669b9ef706b9f5d69bc0b216f8402614c1ae72e46d70f8985279c9c7679e9e7e35086d5614d8523138ffa3f881ae72e924a7d755b356c835a75559072079e6d63fc1966b555b30a395b261cc1ae0649af9614c1ae7d855b302c828e61f8ba606b9d792e9c4de2e94c077df8402731428f0a380b681380b261f95b23019c7679b9e7a79f8d3e30498526b58f9612aa84e3fe900621d8fae300806e1608936024879e6e8a60e03d58533019e7a79f8c1234f988e16fa53261f81121608c022b9a52e454a5f6a838a863264ae72e6845e139a4d22b994c557ccb9aa0ba4d1335c2de820a81d301d1163018cd6578c1926c04cd716f840202e4c0761f8112160802a0248cd621d95e230187da8148939335c5be61f95f27df8c4e11e88d64028c0e41f83d633584e63be94c557cc4027318c1223555e324ca74641255b381383e20699c7679e9e7e01ba7022d48d3e3fc8fa239f831155bcffa402a0de443907e40b948331d8cce3d685413c0cf0270a53230639ad50a3c35a0a3511735b8d567df50934008c993d7dad61009b013c0dd561009d811b5e1023b28e7e7a043830bb911654b431379e9e7e7a08c123b28c750a3c1a675540bb0649aa902cc0ba02c837a69240b302c81aa7da40b30c4828e02e80b27e183827de86d67338f5e1b59cce10d881a0ce9d8e4248f027da50932139df620688567d5a0961238be26c24f03a0c9122425948a57c4be31358db215546d72139df6305881a0fd8be2692834e7638b962139df60fd8c162cf959a6c284d6031a3be2279f6a35886d631e4be32cf881aa958fee3fc90a23e8948a31e9f5635888567da43830a380ba02c8be27639f860da9cce2139df60fd90926c28f023f7924a0e050934249f6a06a8381424c4d62e88da6640990aa3f885a227aa52282a8da3498b0281c827e4d7484f12f8c3a4b2428f02e80b27e2828e21383664249f7a2e49a4a206885e21a9f6a7d5a86a3538b46437c8b6522509302e836a213df8a2139f7a2e49cce2d2828e02c881a217886a7da9f56353807e1e8a779213dcce0a39f8a02e80b22068352763884ea3a885e21a9f6a7d58382307cb5e01f80b61e9a82a92b484f02e828e36f884e30b9481213c28e11180b90a3df8a02e80b27e1884e0a38c1e77d83f69894c1f0d983e27e199026429cce2d481122a4915211784ba12c9b0a76380be3079f7a34ea96d307dcce2a483e20449902642915212c9d8e12e9b0a11780be2d48c12206a4ae3fe8c1e7d593222158d427da4c1f4258b9a0b1872201f874243c90de6d9428f21383e27e29f8602e80b22069a4a307909277d836a7de8b3e34e828e0da9f7a215833a7da9d8e54ac7aea5f50937e18c1202e80b2206833a76390927de8b3e34e828e4c8d9026429321307c84e0f89f8a7e18c1202e80b220699026429cce2d483f677d952a7638c1e7de8d3a0a3932321593227da887a6c250df2568e2237d90de7e3532312e81124c8552b7e1884e73383f677d81122d483e27e280ba02c881a640990a12c8be27de93220a3da4a0a39f554c8c866454484f7e180ba3079f7a4c8884e3d7c366692484f4c89f8a02c881a3d7913a426856244ca0de02e9902642948a7d5952a763a83282f8f967da845ea3a84a66c2883a21384127cf861ea0f552b0ce80b94c8df8a02c881a3d7913a83f9ccea959a4a15891328378d3a4c89d8e3868f960bb879e6c29f56031a2ad4c8dccea959a4a0d380b94b2c4168bc50930da80b90e0c3826924c1f0df80b92f8c35202ecc1e02e43a3447912283790960c680021ce40bb02e90927da83a27a180b273392ca7de8d7e4c883e2718844291d886a8cc9d8e6c29f5611787a292548330f8a55502ed0927da83a202e80b271188320f8a8220f89f8a7a1881a640990a7339c6221a9f5601f8b5e2f89f7a1e8873a9dda4b52f8c86e212a0aa1878c2e0b7a3320208b620d7851203183068088be252048334249f6a7a19f8a35683a202e80b24c888327de952a77d8c1a21a9f560d087a22d18f12763552b4c883a202e808a9fb53234249f6a0e880b22069cce4b29f7a21a95e27d552cb0e180b9424c3120e8c3a2307c36e02e4b9f2e0a43520cc37602e471330584628c3901d0e8de860e898fd1b5e18644e44771008b52a27847a44c913a837a0fe92b800282343a37e19e8673384022d480ba02c881a2159f5601f83867de8d668238ff23e890faa6842cfa54948902ec0ba8cd82cd0c4c85e02c40bb7e182ce69280ba0f8a9a60e89f6a0c4a44a110845e763a97a7dea0be923a8310c4df8a44d83110e8da4a02c881a2159f560c49f8a91284421179d8e825a97a7de43137d58b4e69280b2206a97a7de828fa1a948a9dd9bb902eda4a7a180ba7e182ce6929e8602c881a2159f562d3828ea5e9f7a359a86a1c49489) (ReplayFast.packedGroup 6 0x121e04e0d79e6e3e59d550a3cb52206885631e948e79b418b02e800e67d80c60209e7a79f9c762d4a97679b82ee3fc90fa8a8879e1f79bba79d400f02e80b261f91160629c4637a800e0a388223018c7e6079cba2e9848531fc82230180b261f80ba0628dea003828e711911610098ee32a8ba794c83e202081120b780c62a4a0d281984e65318efa1c3973a66ca651208c0b2614800d0a3c822614400f02c80ba61f800e0f88c7d003c18a003828d121c1a26aa428f06c9cb9003c0b2062800e0a384867d881a26c1448702c818a003828e445835632a81b22d4848675e9afa2e680be52082ee7d087d62e94cab7d781a26c0428f0208dea445987e04480c60a39f7e7d883567618aee7d387d67dca10e1e78cca117a6aa05f955a28b95e25824aef44c95a90a3c08261f9c4637a91160d5828e1f58caa2bb9f6e76091323324cab11e81b275e4aef2d48c121f5956e03181120b79482823800201d8ba62bb84e632a817a21d8cd245390f686a902e92b952e75c4cab05ca5ba5d09b766f8879e3324aef2bb95dd2e9df5aa5b9d790a3c28e0e0c1b27d7428f0a38ba675d9f4211e83821398aefa048aed2e9cb520bb881e44a9d79003c18a02e9a3600381a2656400f02e80b2445818a68d9a3e690800e67285be711987e2e99a3a11d9a3204495b203682de04d80628e384de03682de19ca06e0cda5f28cf4aef23d95e911dc7a256a400f2d48c120b18b9a11e8476520881e82382ea68c8002003807692b998a3fe8f9a44390f26918e1e31d418b02c818a81180b2062911602e8caa44e99a63b08aed5e1d4c62e48efa6114ec361f811294c83e2607a0d21179cc2216883e13986d65319c2a3be83862e6984672f4dff3b08dfd44ee5320f8885a20f8856445987e044840263b9a3e7d2808201f8b5e834913a0d595533d7a5320f881123c085126d9861ea0783da80c8b022c8824e832a80e6d3513b61f811294c83e210098ee02088567d2885a20f881a1b58f020e19f6e40e91331e7a2a140ecb5e01f873a9dd8e1940cc9268a84cab02c9852062428f0a3913244ea0de83f82ee8239d76000839b11ea4ad062c39a062819a6c1418b02c80ba0e69a4261f808230185be63d9cc6445818a761a2a21e787de1f39f727d39bda386418b2b981890e6c0b202e987e0e68c7f16f85820208823669840268f439b0e688222bbc19a6aa48230e69cc230480ba669981e60883e202c911661f8aee0629c2a2e6847a31f84e672c8efa54b88223334aef02e839a2bb99a5208d07e40e439b0f880b244580ba0e688223789032492848655b8b525208ca9121c47a1219abd32ac2ee8b38caa1f3955290a894155bcb922e69d7d492c19a6c050330d5a2cd208e04e0d6882240c9b027d28f973e5a0fa0bb503311e8b9a8138b5252082ee32ac19a6bd482375d9abe0bb84863f890321c685410e6c3e202c911602e987e0b7978620898f268f924a55b9d8211e8c7e1399f323be952e40d902e83fa1aa43da4ae0e68ca931fc0c6044a6aa05f889231f8a86a61556f03198f20f8987e04484de56c835e05f9f6e2248b4a31f8a8609789426f9879e1f3807692da3ae9c0524b02e9a3e2bbc386378482302c987e0b780ba5e181360f891163048b522b9818a208845e13983821cc8aee2e69482823800255ba4ad0e0cb520e0482361f91160b797860628b5204d83e22088a8609789421e7924a830847aa6160c375f8aee92d9bdb8eb82ed492cb5281387de6f699ca9c0912b2e6847a520482361f91160b797860628112208838a9aaa4be031817e2248c7d2bbdd7667287ce8a848232d48c1204d83e2813924a0bb8fde3fc8fe283790f63e890320a38c762088eca2bb912a672418b044818a13795b2036817e2248c7e28c8a863268f3a2ed833531fc22a0b7a0c209a861e31fa5b95e1e73a5ef55e35e190910e0c3822e694820bba08e7c9800254ba17a92b54833048fde3fc8fe243d8fa240c94810e0dd760e09d71492da3244ac7de8a84aef2e6847a2bb85424038ccd2b9cc0237840bb02c80ba44a95e22069c7679e9e7e79c8d42304924a0f8988e625987e04498fe2b9a0d32a491512b9de7a304987e1378ae675558ff63f9e71811cc06614c13e16f55e344a985244a80b202e813e57885bd44ac0b202e883e21681a62069c7679e9e7e3048d3e492912a4c85ef7136861e94b5a6f1caa4b944ac3e279e8d3e304988e625987e04486d644a9d55492cb5291f924944acae645446d744aa48656c8242871428f2d4a8a102ec0b20a386d602e55e31009ef502ec5be378987e02e9c7679f9e7a2d49e7616080920269ba279b87aa6ee9122983aa7d02ec5be378987e4458c065789a6e02e60431e7876d69bdcc272f8b3e160809a72d87aa92d911e8378c4e4428f01578c5be61f84027db95e22d2840216080920269be67d287aa92da8ee02d8f0214c852213795d156cc4de9b446d702c828e0f881a671d9e7a79f9e7649c8b52840924a3b28ff2)) (q (ReplayFast.packedGroup 6 0x3c085ca3e59092346893a43c836e02e50f302582d604284fe05082fe5e45093a6185265ca96fa23d833e11aa37a778846275e4f979e5842f10b8f0335b8d822bba2fa7d7442f61f811230e82de1728f02117a9ce13884ea13b8d1a34483da62083e22fe911610b4f0361f8c3a5e285778db86bd10bc9365d09f5a75e9afa7ca842e85e85753bedee672e859e6f74ec302c82464244cab7d69d7a7d08b46a5b4c0735b8d827d7441f839987e1078baa3be8c992bbcd6e35e9f6d091c00e02c82462bb892a2a4813e04e8c0237c85be33fa44a6b28c063958aae8528e9226a8c7a2968f320a286bd31ee03208a86bd2bbcc0237c891204f8d362158aee31e836e0c44c7b04f85be24a8c0237c891204e813234d88562bb8caa3018c7a0b58a0a2a48cca13f86be890a9e5332e18244e822a7bb4cab0b58a0a30e909a91d83da13a823643c4aef16f987e32a8cca0c5a4762d18f026018aed338c60a1cda9950a3d7163d59711091c00e09180b23b08cfa2828e5633b8ce233f8aae368930e0b580964268f96281a2122e0a14a663812e0178c360a38c72453a7514c3cce233f987e915a36e3e5892e1af4f97368a8aa9114ba769a8b363a48952a4142470918ec115ac8ee8b44247003824636880b215a8ba63e5923b28191368528e920dba0793e5c56a3688ce704b8a063408a0a33a8cf602582d60bfa43669a8e920db8e020178e3a997a39a1fba66626e847e8198fda09781d12e9c00e3e5824700380b215a8ce6246923a246812e30d83e224b8cd2281879e4268da202582d60bf8ba62c88c32091a1822ac8c71091d14e1be871a091aaaa1ad9af131ce1828ef822a999a62a4934ba73348d3634c9a6a2ec8bae86993020608ba631c53032aca93948ed13a34c8b0284f513b2bfa13d339e8aa02c800e3688ea224c8aaa2238cf2339913a452c5be1c685220c8513b334856a42680960b5812e4538cd20bf913a1bd9149453e242816514ba0186bd44ec2d669a8236808828e2a3a3ee9038e9226a9b51334d3264c5930e3d68cd1426c422912456b3b0856a3408a0a61f84ee13a84e204482de368909a24b911544ace0e2bd51170e2aa1a03ea06643cc2961af509b15a8f973408f5fa2a893115ac56a3b0cc0237c456b61f8c3a04482de3688ec22468a06282831634ca1be2bf8b1615a4297890829515ac38a15a8e413b0cda261fa44a04d8c3a91581120b78f5e905891e3b08a8e37f86fa6d489aa273a2429648e913d7cd3224c8b162ea8efb280a42aa424ec3368987e30ea4562aaa416223891e28a861e37fe39e1af4cd34c992d5332dcb61009f4932ac0c272f4c7f060a29e48e446b11a9ac21189abd31ed8f20fb986131cdafe6b09b026af8c1630fcb3e3c4446b11aa895301d8ee0fb81bd2e9c71aaaa4aef3d79aa915ac0fa1f3a5f215a40bb61c80b92b9dc2a6aa9cbe9b29cc90c5cc3a2ecaa45003c0b200383162b9900279e9e7e34f8c9a52185ca3aa8eae3ac8ef60b5925279d8b92611845e0db833e67d9d56a9884aa7698c3e6b545cb4b7931e3dc9301171c5ca171487b2e6aa5d0c5c31600380b221e8a928878a92445809604fa14a16fa1461d78c9a521925e2968eb29949df21c6aa6a5cd487b0c5800e3788b6e04fa13d1d0cbbe8b146d704795b1182d7625b745cb8738f723d9977d171d6fe5c08f565bd45637629d762579b750c5c3160db800d0c5c31600380b2025a6f6171818a14291160dc8de257d8de2062850a44595d214c8f5a15881926b09b06a989abd171c0969bd810a05083e20dc81a6158d1166769a3e6909a3a67284922cf8c162e4a22e40744875218eaa395998e97c8bbe39084832698e910d7c35e5cd44772cf80b6a5b401384980110d7e5965c7aa6aa9b9f510c8e4ea57543170cf800d0c4c1a68b3428f08da085068d6fa23da8125ca418b98c846e11a9b05030c4027db40bb65681a268d400f02c80ba0039e7a79f99f63048d3e06280c279c828e6b5887a0d58f010a3c3e20a39e7a79f8d3e71d8b52304988e625987e044a0d211784e613794c67558efa2e68cce45385620e18bca79d40c30f8828e206808279e9e7e34f9c762d4988e625987e044885620f885a8349e6e117807e03095520d79ef65e19e75030dc7601f872211783e279e8d3e2d48c120b1988e625988a624987e04486d61399d565318b9a3be8cce453914a83fa1aa426a0ea44382f203083161ce874231c85c217185ca2778e2237f428f020858261f418b00380b202e99f616f818a79c813e79e9e7e34f8c1271d828e6b5887a75583120d79e750c4de7a79f8d3e2d48b9211d9e6e0c491220c89bba7a0879ea17431379e9e7e34f8b523f8910e823831201d8f9a6e8428f0208b522bb9e6e1f5a10e79d879e1209bba3b291227a08fe23e6a08e01d9ba1062c0b202e800e67d808279e9e7e34f8c1271d828e0629ad61218de279d860a0339d5612aa84e332882321d87df1e78935182cb52a5d810279b879e18282ed) (ReplayFast.packedGroup 6 0x834930f2ac86bd437c9b28694aef33282462bb91422e587aa437523ba8486bd44ed7c25efa0d244550930658879417dcc60fd9ded3b2c0da8ef4aef2bb9f4922ac8aa7d187ae68c4497125905d22ac7a21e99a3901dceca01d414f0918cca450887a44e909101dc0b201d814e154854e95388aa2ec833522ac84e15485be36c86d615388aa33ea29a0678879450cb3e2d29cc1332ccca7db4a632aeaab122ac5522138db21538da60de832216f86d644e810a8a6814222a8092026a91e298513b091887a123819667644971259abe1229ac1125c4a21259d41445d9a668f83f667650f307081f1417daf275c848e77650277139c2a1239aa91b5c6d67d75023063819e0024fc77769cb20fd9f313e8d78ea65414f3b2814d3e5cbee0c84ecb0d880753a8cb9231f4da322f8931344cf3a9fe83d1342e9de591414f01d854e0534ce31338f45091c2467604ccb72f83f67794a6395d8a612b8d26a528487b3399b01053c0b201d8c0233285be0538ce2342837a3bd8d360d28da22fb8ce60918d1202f8ae22cf887a7dc4da37df9dea68faa627604d132fb8ce609180bea5b9f7268eaa627794d0b0c8834a2fb4ce33008dde95385be042a29a3e38142246822a0248082026a576298a21a5214a631718a627db9a3e7d287aa3388aeb5d88aea3d69759298caee31b8a61339daaa0fd9ac1332c55201d4c7f2d2a53ea954c7345386bd316c4926724a6331e8ae9103c94a6f343230c8a4ee0af95ed053c0b201d8c02377a662026808202484160448d36103845e12e84b612c8a623169f6e7309a3e7d29b020539d81316c5c616f8d363168c6e31c8a2e04aa56e86c85c624c88762ba8c7a6bd9f4ea139d7531ecce21cd978d31ccc7224ca39a0a44c7322f89ca0a4c2921af4a638b7a81e3d0440f3008dde998809a0208092105803a16f81120e382de230851a4b28b022c4aa021718c7263b98f27df9f6e1039be668f9f4a4548b92409902201a8a62430919a0858fc63bba79a0af946d31cd2ca2c48b020b7841600ea662024aa02171a52e08d8b22044a056310803216f8c6e161983a1be8ab298a8e426d3962a59396492fddd7a67281966af4bef2fb9d86750849e6af4bef2fb97da1249b052fbddee12a9ac12bbdcb60fd9ddd1b5dde20fd9cb9091dc2a0fd9d41053c7aa9254077400800f1b5814e02c800e0918aee79d8c9a3469e7a357845e01d8bee79d879e2f5911e0cf836e8379d5682f99f52fbc93e79c8b9f9e1974e3c088da5e04aef1b5814e02c800e09180762e78ba22db8c9a3468d0a62084fe6b58c0a0dd99f624f819679c46d705380b200382463008d0237c9e76117807679e86d624c8ce648e46d704f885616f9e6e0cf836e43c9d55053c0b2003824601d86d6326814e79e41a35de96f9053c37279d8d5ea61909a7698e5662381a22a4813e16f83921db8236a3e8eb23b0a1a2053905d1dbd6baa7d96a5068de762cf8d5e426988e62581a2281833e0db841e8de91423ffa3bd068e1322509e6e0689e711b5cc0202c800e09180764269da602586d633e8a0a37c988e6258b9e1db8a9204fa13e31e8b063ac8f320cf8af679a9d565679e4d2bad7625d546d733480764269e7a79d8b3e37c8d3662398962e7876e2a4891204f8cca1b5476f4269e7a79d8b3e37c8d3662398961db8a06246833e107a1828ef88a631ca29a08a914228c82fe919476f79e9e762cf8df234d8ea21b5dad610783422ba441f6b59d56498909101dc41e326841e61f80761389d5613b9ad602f84ea1179e7a71d8b520448c3a2e7a92e3448d1a0f6988204f893a79c8d6a5d0a96e2fd9e75107d87e01d84e275584ee6b580be1179e7a71d8b522e78d36a5b9e763408a0a33f8cf613b84ea0448c3a2fb8da22ff8b3679c841e2a4813a1b5813e0f646d779a8112623989608d83ae8208636381857a7a08eca3e4829679ba596540895e07c9ba1107c5c6a60990501dd87e79e8aee01d841e8db876e79d8d5ea618ec20539ad61b5a6ae0e2476f912813e04d8c0a8a9894279b9e7235a81a3068881e5de441f107807761fa44a04f8aee71d988e625807633e8e568dba92e31f812a3e5861e6b59e4e097aaaa6e8859e52c407761fa44a04f81362bb9e7a171876e01d8df12bac18e67d407708d9896912813e044a3ba79d8d3604d83e271d8b526238aea755838a2e5a3c62f29ad644880be3f8a96e80584a201d9e6a6e8825e1874aeb34d8b5289e83160d5a26a67daa563fc8fa243e8bd62f287aa2ba9e6e31da176445476f2fb8da22ff9e721db9905445ceca7a050f311c99f5424c0bea5b4f9761f861a2bb4b9f0b582de61f4aef61f8c3a5e2442f0b58b9d091c00e02c82462bb842d3b0d50a5394aef2a4a21e2bb4c072c58baaa424aef3b0813204f8c9aa738d1a34283da61f8f962bb8c06302893d3e5c2d604f8c9a16f813a14c972aa8482aa5394ec304f85be14ea50ea61442f02c800e0918ec29f6842d3c0d75e3dc975110bc42e))) (q (q (ReplayFast.packedGroup 6 0x107c00e0468d9e3408d9a364838a30885be1078cae21a886e1588b320118f3294e8082a4a81021f989ca271a1baa03824e0a186bd158c00e0468d9e36685be1078f3294e9e62364a44e1408cf690d800e0468c2232b886e212886a1588f8a3ffc22aa104563003811a3678d92366872a0e28d363088a5a3808ba62a28a063e8860a89b87a2158a5e62b9daf69b29f51107c00e0468d9a3679e62364a44e34d8b3a2dd8b7245c841e1828ae61e8872f0f99ddd1cac72a1cbaa39046cffe003811a395a7fa82a4fff3268d4a4098dee046800e3ff84262de8c2e2178cad409c00e0468ffe1098b7a153a1524104fff352800e4098ffe2178ded40dc03e8c15027046800e10c811a3ff8d4a3f583893ffc00e0468c2e15392c93f5c1128484d4b3008c992fbcbee3524f97114810a8a54f378cd800d352de7e3529e752fbcd5635e9f712b7c8ae3cd878e8b1411b003a33604644875b788c65c2411b12194863aa800e3098bee0468ade1258f722179c46494838a020a2a204f91723284f73395a9ee9578a0684397b13cac24e864474383b87412fbc486046800e300a56237b838a21780822fb8f2a8a8a3b6a214f2b2948e564978aae003846a5e58f723ca8a068654f2b0408932316c0d222f4bef020850aa63a512042a2a28ed8179121cc9a121811a0c8846a3008dee8828389121c11a142810a141800e3348c0237b838a2178082944a4bea5d81020508a0624687c228a817a0a089d2a8a8e6a016a59607ca9aa476927e0ae9281046c486046800e1118555121cbee1338f4612144831208bbd2fbc51612186e61af4487326811b0038dca7118dbe15385522fb810a3168aae4978f46395a5620468a32294837a09a80929fa81428ef8c8e91884863ca834d316c00e372854e0c8931e0de8c592fbc00e3729c4636f854e2fb8f963d1a9de9588f721baa9129584f7339589aa272a45e2ef834e6634f3f217a9e93ccd81e62383e606f4f2b4c78c5b06a8c592b7c46a142988511bc46e150903640ba0fe8498add062c18a5f14d6b79b87aa79d40bb02e98fe67d4d130a2a5f5338db020fb9ac12bbcb3ea0c8c1689f43138d283124c84aeb1e78941275c1aa7d7487b032918111ac46a49846b339594861348f3d125d13a2bb435f81c8baa3ca8d1d0d3cb322ca92764998f7249b431b80ba5fa59b40773958d11003c00e0d8831a02c835e04f85be00380760d3849501dc31a02c835e04f807600389d6155449721386b22f88495172df6e34f9f710c6c0b20d7813e16f881a01d800e1558aea11782463268ce221e80be172913a3cc8cca35a91422e58d4a35788560c69cc27df9f4a3fe807e3469096910893d3cccbfa3cc8b2e1cb912669b45cb01d80b2326845e0038aee1728f324244ce315595823384f332fa8bfa4d784d2a80435f4c9835d3c0cd4a3579f7d3b2cb022c880922fde576390435f0d7834a00349d713087273d18c991acd1160638879125c6d606a91150d7c07602c800e3b2835e250893a1558aaa1e0812e04d8416302a85a3268e563a4837aa1c87262dfa65e869a38638ea24a125913a4c0931634186ea27544973268aaa2bba9864c58d062fb435f02c80763c08d6a0038eca15583e210581a2a61835e281837a3ff87f21ac878a8ef435f00380b201d8f0235a8eca155841632681a2a6194823958aae2bb85ca04d812e0f884963cf837a1ac99168678a2a10393161da8e820d7876f0af94691ace8f62fd90264508b9631f9a36676995a23b8fd5125c0b201d8d6a32681a2a6194823958aae2bb85ca2928eb23cc876e125a19e4c589fa4f7876a1aca5e1520d486294931e2348aba23b978255697514c7dd7a77884927d853174c094a944ed13a3db8f764c1513b4b38f6a4b84f030df800d15ac35e5bc856a3c04f4324097453b2ceca01d800e250893a1e080b23268d1a3d19486133a4c13b2c00e02c80762ba845e151a86200e85be09186d63b28f4235a90934c78cc93d0c07602c8c9a2fa8c0a2fe9742346aa013b2c0b602f911655a887935acd6a7d78d5e7d64d6b35a8d767db4aef4c692fe3dc92d92bac84e105811212d8c9a3d099b2a07414f036a2f501dc00e0d2800e0d880b201d813e16f800e4c5884e3698db22ba854e0de8a061b58d36a47814e8c580de8ef4aeb01d800e4c58db22138da602c813e16f81321538aea0ce834e1b58cca44e87ae1828cfa3b290912bac00e0d8800e15380764c58db2a64884e36980b204f85be34d86d62ba8aae33e8e561afa29e0de813e16f86be332813204e881a44e814e2bb87ae867a8da05fa85215fa242103a0a68859b4e58d96123dc96312bac00e4c5884e02c807604f85be3698cca36c86d6153813218287ae0de9139182caea1825317003834a4c542cf1ea82cd4c5d3164c9c3620034c5b6768c5a6905317003837a4c5531f450a96d4c5c00e15380763008dde215883e02c813e16f81322a4881a34d913a2bba52e8158236995813204f83d62c090de) (ReplayFast.packedGroup 6 0x87e8ee13a8ce2a8aca16250d4d8f0ac9465298c6822a194b62308a0208a8aa61918a621e7a5c28aa936a14d8c6635a8ea23b8919e46690c24588d8e2f08a0a87fa93649087fa1cc92f298aa8668204ea3385825a1c14a1f42d8ff62874d830ac93e535ac2b25124cd33df863232ac2b20a993552edc6323e08f7e2ed4c7b2c68bb70ac947919dca8624394b518cc63219f8b563e086462ed8a023d38caa14f82b219d93623198d6a4f5958a31e86864568cd28e74d6b9c793d25b2918a40f92364dc9389334c1462e74cab4f786760ac85324de4c7f32ea28e456a55131eccba2388ef12fbcc625b24bb72ed86312eece2a5594bb71918f822d5867e2ed8f4e4ca853619d82a60ac933519dca221a886752edcf4e4f78a221a891be423871e14c932918ccb5618c86822808f4e1918bba9c786462ed869614f92fa14f869631ea1ae9684bb72fb8c625b2918a40f8a222ed4bef0ac93ed2eecbba1a58bee6738a212fbc13e2fb957631ec2b24f44bef0ac93d52eecbb628886a26734bb70ac93c518ccb563e08ef62a18f4e2a98bb608a92262ee8bee1a5822a2808a861918c7a0ac920282893de288a40a392906e46c945e285906218ca03638581f61c1a3d2697828531ec6461c7908240f8a224f74bef0ac93f52eec2b24ee4bb73e08ba70a982b24d34b9f238a8492d5c2b23e08f4e19194763df947e2d5867e4df853696f93e239286a214a871e4e89082883903e05c8f092d5d47e51d93fa1918b5646f908e1a5a7592d5e1e24f84b1b08a8eb21b891f259c88a6a014ae729c8fcd29fc7fe87f4a630968a7d239ca7a50e48cb0ac947d1c9c2b296f4487507829a53b446f2a1a2322b3434f53694ee331949d02fdfca73c83f678340b302c800f02f834a003430f00c8092a6e400f02f83561c98c020c380be0d380da0b6800e0cf856e0cd8dee2bf8b122c68b8e2ee8bb68cc810a3e3885e8ef8ab232b891a0f88ca611b894a27e81364c5446f3008d3612188aaa77846e23281a679d8c7e71d48cb1c699f511bc46e23296e659796da5a496124149401232c1a635a446f68e99a667d99da6908b4611b48ab15a85c5107c8aa10747270c380be0d380da00383362bf8b122ed8c9a961a55d0c3c0be0d580be0ca834e13c84fa137800e3d1835a0cf8bee042872637b885e23285be050809a024a5760c3860a28187ee271811aa558e91232cf46003885e1718cd20d3810a02f80da0b683e2a8aa52a31c8fa286d84861cd860a246a39a2b9472f0258f951c9c0be0d384fa13c87250d3c0be0d5834d158cafe158434f02f834a0c4430f0d3a44e1ea830d15acc7a182434f0d399f511ac46a5bd45632c48cad121df4e72d9f463a89a3111ac48623988ca5b5434f67683e6669430f72d872e79b41a3669998a1679a1501cc0722d5411b26989c691740bf02f811a0688cfa33f834ea21830e003434f003811a0688d9e02f8cfe8cc846a3cd8d9a0d385be7988cfe298434f3cd811a00381a23648d9e0e2808202f8cfe8cc846a366a2da33b8c920d38561140c8d223d97090c3cd9236785010a4c28227441a302f800e0468c2239581a21118ca291789aa15595821348291068c0be003811a3088f3e0688f7204f8ca25ec917284341a300380be3cf8ba60c38e560468c2202e8082068884a21a813e3288afe45ca45e269810222c80aa3498b9e1178ca9068c00e02f8f3e2e9830e0468c22327a9ee0688b762dc917227e85692e9c00e0468c22847813e9554ae780981792aece56a7f47e7072857d1cac1721af45038cd8389107df5a68d87aa7d0430f0c38d8235d9e750c3de7235e9f5902fcc9a003841e11480be003811a0c3841e1ca80c60038c9622983223348c923668d923678c22042a6ae92f808205f822a040a462281919286da17296a8ba62cc8ebe9be8f9a14085261f945030b89c7679c9e4e7a08aba1689281107c30e02f800e0468d9a3648d9e91d841ea0885be34da44e798810a0208142452881a21a9d5671d9e6e1e890390c3c0be2b980c6046800e1408c963248d0228284fe3648c22042a4be020a48a9d1830e0408a068e98b323afa5aa390a4ca8094ae70038502046872b3648d9e1148389140c11a3408cf602f84ee13f800e3648d9e308841ea0880c616f8a0a003a53a3cc810a020a7460508c8e212886e3e281022818ba62cca75e3af441f003a336003811a3678d920e240bf003a336003811a36780be0c8a33211a40bf003841e10c811a1078d360038d92366872a11780be33d8c221408c8e0b7a0aa212886e3b74503003811a3668d923678d3630885c632b8b762dc9172182a59631e9e6e75d8ae67d1441f0468d020038d9a3648d9e34d8c221078c9232590260148c3614047e74ba92ce3d592e1140cb32011838a020850211780bea4a81024378ffe1af86da3af8a5e8e1828627287e5409c00e0468d9a1ca841e3678d920e280821584c7327e8e3a3a4456304b8c7102fd84e60898ea5f780be2d2a96d)) (q (ReplayFast.packedGroup 6 0x19dc04a1af46336a69aee1679ab909bc73629c826d174cf522fb45172778ae5085ca7a085404b0129001121c2a64d0434f3bba1fa8ac426f1df9165085c7362778e2a63e8961054d6ea3d496e5040d65a298404b3df810201286322a182163d38646501941e2808f0a5068bee462919e466903e4309162054aa7229e918609b810201286325018a860858f4e159a6d61c19dc1054c6463d38632012941e04094065068f0a2fb918a40f815209bc67e28741530128632040940650386463d38bee46790e64eb8e2a858940223e8a86159a5c221f41033df851687b8a862808216461834e09b804a18c8f4e3c28486040a2a205480d282645170d38a0201286323d386463c2941a50793ae5038a7638a858a462903e12193ea3c18995121c04a18c8f0a0d3826e3d3867e19d8b9e159434f012863208588ca4cf404b0a68f7e0d386323d3851652b94ee01294c241194b9012c6463d386320d3848614594ee174804a53595165b2919a458919e430882653688fa2a189f2085918619f856614e9e92954870797087fa32d81028a88c59145ca8627c82163cd94b61f39035121c5d23e0834e01286322a182163d386465ce94e658996fa3a68f3629e94b697088c21f3970e96387fe385a1fe1628566462867e40f8d6a87893dd0d3cf7e174804a0d38f8218c8a860858f4e1918a123bc8f3652da5c223084863188c7e145856619f8d829b18d8e5868eea3cc9545145ccb258b8a7e5c544875ce84865c7434f29d88e5012c6322a182162a988ca3df8a02286894a461875e87b81028a8804601280ce0348f9669aa09a3998e522028706094a62a919a25a6df8a621bc8516aaa9b0e0a6834d286cf7e08588ca17486323d386460a68a1328694ed174c6322ed96fe3e097362d586323df973e23e8a860858f4e3cd85d29708a125c48cba80f915a7708c79174c6325cf8a860858f4e3cda5c25c485d231ec56619f8cd9174c7fe32e85d12edc21623286322d548cb87b8f3518ccf7e18c8caa23286320858f4e1918f3687b8c7a2ed82b24ff944a14fa5a246893e6423868a1c74c7b2a182163cda5c2282a1ee1e788ca3e086323d3867e4da8c7a0ac93c251294563b7a49a3a886da4e95037096a571232c6322324a7f38a8a7d409c1428a2810a26da059345cd168f94fcf1abaa593e5c0ca034a09d3cdcf36012a9413cde94240d802a01180c64534f0b3e094153bfe9ae2884c7f5c98e9a31f4ef35c09616aa1943935ad6ae5a5965680f969931fd72650e8c7e5c14cb321f88e23c24b9f2e788e25024c7f32e95462fb4a0f0a694dd21fce9a3198f323bc915a45790c640f8ff63bfa7b22638a0e29d887e5c14b9f507941a4cf940a14e8c7d054d41e35a941e4fa8ea60544b570a694e9287d3ea87893c9265e71e50242173df8f820858a1e09697365ce8f4e191899639d8705265d6265c7aa865054487aa19625085cf820858a8652d88c23a18e762878f4e191825a32c8706265851a10f85561598682883a5c6051810a05c8a0a3cd8b9e5cf962e507972638a8485265c25a1c18a8652d8cb22d5867e159853a265aa76319a1ee58a972250696e607680f26604b5708a8a862a98682489812e04d844a2d5a4121bb8f3f890a0252d5e4120e28b5613c914d361e8d26b74b9f3cc8d86456915e2e78bda5c4940a586a2b25c14f3332e8f313c2d61aaa19705336d62a220d73e3cf94191b1c4da137a8051b0c6c61b0949d121c1da70442778c98cd9085ce8639d8a1e09d867e096813e115843e1c186f22988216696848667e421706989966e98216089448735981a6695427739d8a1e3d38a8652d825a1c1856614e8f0a121864622082760a694ea286d4aeaa194dd265dbae7b49a0a085941a4eb8e2a503427750693ae4cf93ca5018a7a2864227a999419054d33e500940a0898152265a0cd089d3ea4cf82264cf94025028cba09d4f731fda7b13cfd6aa41196753cdea76319813a4b8a2413ccd40a5c1961aaa19711298ca6293396793c2cc6697b488319da5ee1918e9a3c288c2191829a503940a29d8cba05488813c2d4ae5378fe64cf4ee353a86d259d4d8f58b973e5c9941e360e6c63f94a638f58a6135ad3ea1b1933d334e4768e74b578e3a809298e4d652e4a1f28786323df82b24f04a1f298813e298867e3df8bb618c8b563d3864628782b251294664ff8c624f9853e38a8cd1287ca6219f8a862d58f7e52d88c22ed86323d386462878e160ac93e651293fe14f8c62334c68a9804a1f96587320ac93e651293fe14f8c62287868aa4c4a632a18cd22d58f7e52d88c22808bb618c8f4e1a08a629c78d6a363938238a8a0a9ca919e46690e6458a2b2909921e5158cc24e9813204ea2429714d6b3348a023d38b5618c8bb63df8a629c78a0a1918d6a4e085363198d8298086861a682b23a8d21e69d93a535aca8652d8e16215a595298ca861918a6235a8ea21e7a5c24da8edf363a7ba46790c2439a2b249094553a8cd8e38a8ea2) (ReplayFast.packedGroup 6 0x84e45f381b816517adfea78883f674245bb7359f9e0fd9df9123db8a0fd9b59118c03a014a925016ce561bb405301680520ad91e50b0ce2a81841430f99b6904fc13e159405b0af80530b782da0b88052050805a4a092220a9923ea8292aa4a6855e0b08f4e28784961a0a98e1c6846210f9d51118d26e0b782e230085529049da21239ad2115a416a2142c301682e20b7805205092820a9923ea8292aa4a6855e0b682c214f92fe3dea98e7759d6e118926d0b0c05a0b882de01481424a082a648faa0a4aa93064a6868a1578e9e48891c20b085f21c78a164209086422905a41a904e3fd8fca17aa2d64368eea4bd8e163878e263058a8e27e898247da7aa07581fe77292fe16e898a393a73e087911a3fca481173ceb295141434b3805b9f6805301491fa4869226487805a48b829a479405b05092a201691ca00d88123d3927e4a490464794143050805a47280362048f4e012a75e1b692924a292e24d9857246b8ddaa328ff64b6813e17492b9050c05a47280362048f4e49f804a4b8865a19b92a2159a75e1b6813e4a4928a49992ba15c8aa237692d9014d1fa486922648780520a982b2471405301482b2476405301482b24774053016803647288124a2822a39d805a00d881215c8dda3d38a86392851a0b580522c3a59639b8856050959247b854697087b63a5a49e827901a07d91b246f906242385ce1c7859a164866674ca5024c6528b016822a2a1804a8c8521f4ba82b24875227486804a0b782e21a1862e489928a4ba92b229f929d489c2de0b8921a012868618b92264a886ba4a452270b782e2012868618b86a21a5928d488c6664c151fb47e921b4b382b247d520b72aa4326da51fb0b782d6012845a2a18a0247a51ef2a18aa62ca80522c3a62a9a0a3c947acb2a2c38ace877885e1dc445b1169aca159412f04b8565478d3ba0ac9625472ca86012a381450ce4a4504e372bfa405328d9361594b2f28ca3a12c9ca1e7cf467f19f85652c2db4671285a671a4a0b68287aa7a8403b2c2a9d6328803a4758a092c2d1ea282803a4758b2d00ed1ca2c291ea482803a4868f6e2c98b2f0af91f92c9d21a2828b262cb8a8604fa81a9f791ee47892223af93722a88e35472cb0a47291e92c2cb0a2a1a7de4b58b0a2a18a022828aaa4b7822a81492269c78f4e4dc8e360ac92ee4b992962a892bd4b7c2b27ba52d70ac92dd49dc7a26954ca30ac92d52c2c2b2a66403b2c98b0a328803a87aa9e200ea1ea0afa9b547cc40a72551d371c9c921699b491c5d1f2a699dc60fe9ed51abc71628746ab202a18e21c46a71a9949a56e86ae56b46a71aa86a693f46ab53386aa530468f1a4868e52945677598565473ceb208d8aae8ae863e1b7a0b516fca8e1bfa0e1159c5664df85be199a88116fd2762a1804a16f826a08a932916fd32a4bc85be4d686aa49d804a4da879e3cd91ce47482b22a1804a2809992828a1de2b385564de831232f8fd279f51d396e9a2e03c91d116fd27602492f247385be4bee38e059a80516fca864df8e9a16f86860ac9362664901a6739379473c2b247352f34e0a7da49de7e24dd526319992f9469ca6e469447f8c4847e83652370128ca935bc51a35b8edd47ce9a60fa840678f519b7bc919a74b83fa71b519b0fc840a78f519323888da5b851874619c221279a9d461c4aa1249aa1350cd3a3509fe5460e83a7b6a00635f9ff5459e002351a005458c42a8bc4e0b3829eaa7af8d427b04e0b3828d623539ecd382ce0a7ab4edf7f88d5a35c9ffd35bcd5235f9fe9355cd5635b9ffd11acede11a515b0fe9aa144dd13654e4f4361d8f41452c23618e4f433d0975223b976d2a8cc6223e86ce14b8cbe3928aa1450c6ce97543df5e783dd44ecd6279d499b03ea649092c24a8208306018863615e8999449c8fe91650e734888bd299ca6a2999439334cb020bf8cd1437cfe65414f7f684819a65d4f073c182b63df4f073c1946d3f9ce9e1968fe5424ca1e7de506f7c285e27815057196aa99412ced26a143bb6a49a662579995092c24a01383b925ac9e225a4f7f0a6950d3c1c2aa4d4420308086d28c6a155015c05600f802e0138f053cccdf22158b893c2dcb21679ee13c1e75e98f4ef38cc88713bbcc223474edf23fa7893a8c8de5c34e0b34e9eb1363e38e05943bb0eea129360ea423824d6b39286cea464d0b8a1a129336cf5659e4cab1b88ca9334cc9295f4cb30ca84e25e64cab47c8cd2a3e427734d8275329cd4e54a408f023a9752edc9b22ed4b572e48b5509bc8c609b4c7f2cf9bb90efceba0ef4c7b28ea3b9053c4de0534c733948c71316c04a4124bef21a8ca52edc99e8694b9f26fa4652d5cd3a6114ae79fda965228c9ba2284a7f1929055059c1722828165298ceba88f400f0039e85287cf4e003429f0a794f1286c8de5bb4a1313384fe379497b25e940d1b0c6961b049df0ad82be50649973dea42e34248e727e8e91232c2b251b487f5cb88270ad94191c1c8fe23d96d1)))) (q (q (q (ReplayFast.packedGroup 6 0x557c1be0fd982a60982ce5eb55535a282a20e455479d296f554ee18e2dd8a9933fccfe494451f50b804a4e694721478a223d691be423a2c954dc9fa1bfa0e154cc9fa8d5552f395955d540ea36588542f012942ea4f9621162ca76162547b0148ee9510ca6ea70542f50b944151dc1d2018545f07b894a486914e03792e511fce5601491f61b8a16a11f49831b692f911fca8e27e8ab295b898204f813604ba1764539282988a85211f405b273805a80954430ad93ad50bc2ba012a875078cb3e078541730e83d94fdcb7a126531b4fd931a7a383ea77f531b10193194fddf3277683ee79a539f30e83d54d3cb7a1134edf31085fa3874e0b4a0828535bce0a35b8d663b7531f4a7840d21cd49621c52872879901496cb461e88b929de520701286465bd971a588972e5cc82165b752036ed9e661699edd47fce4a07f9a1e444476f5c48e2a5c1439350583922a1876d0e4c3924c7968911bc9faa8f43930e4a7de51e439751d941619991e10e4d4160e482a64d3439351d931e50583924fd92025a291ca48786da828939e4f786a23d6aa8246f908e8b291e10e4d31e3bd968a48091ca48785d61bb968a472809250592024f7839204b914e05981ea51791e290294750e4d68a47280922a18392510941608a95060a1846e26a88c28778f4e87891ae42d8ff69c194750e4c5d6505920248191fe4c7968a01291ca87b813e487809204c942e3cd864e14c914e4a1950276999f60e5839203a80ee4e7816613c84fe06e81c6496958e79f552b03780614c7c2be50543e30f8931d547c3e2a58530b0f893090d6c3e20d64bf70f88bf5409c3e24094cab0f88ca9113c3e211352370f8951d421c3e242151cf0f891cd1a0c3e21a051370f89235159c3e244d424b0928565334ccd215955178dc8565015c05615945630f88561541c3e28af49970f88995342c3e234255030f8a13553cc3e256854cf0f8a54d01dc3e201d4fd70f88fd52f8c3e22f854bb0f8957152cc3e26e454ab0f8a0d1335c3e233543bf0ef8565152c54a15952b34ac8565322cc8a15954a75e88565410c3e241054a30f895792fccbf2159549b0f8a8d5523c3e2a5154830f8a14908fc3e208f547f0f8a8dd51ac3e294b52870f8928520dc3e220d54670f8a5254a5d29615954570f8a299512c3e280c4f930f88f914f9c3e256053e30f8a0b54f5e6fa15953d30f89be94f0c3e2a3253bb0f8a81d0f4c3e20f453a70f8a83d310c3e2310538b0f8a8614e0c3e2897537f0f8a791160c3e2160537b0f8a6514ddc3e278e536b93685654d8e516159535f0f8a4494d6c3e291d53570f8a34d454c3e28b949930f88991442c3e244244430f8844132bc3e283d4c970f8a055114c452159443b10e85650bec2fa15944571158565112c44a1594423108856510ac42a159443710d856510fc43e1594447111856510cc432159413704d8565109c42615944131048565106c41a159441710585650edc3b615943b30ec85650f3c3e20f345570f88555321cc8615945531548565324cc961594a9b0f88cad0f6c3e20f643d70f883d50bfc2fe15948c73248565151c3e2454451715185650ebc3ae1594213231873629c8946145a05e42c90ba2a68e3208489654cecaf6a0da1e54cdc65619b96c5263c8d2975898e891532ba3080614c9c1be4c983ea0f9981d4c9d88e0fc980d4c8dd7268b9f267cb84727cc531f024824e3e2a2894c6c3fa76a53174c693167af531b0fa840678a53170fe9db5004e0de004530b044a0d295353032879f854bfc25e9a352f77d79cba1009e710d6c4420d68de116fcc3a2cd403b00e85bd092c03a092416300e81614bcc03a9074cb300e8cb11d0c03a1d04adf00e8add4bbc03a9084cd700e8cd54b9c03a4c0514f00e914d0a5c03a0a552df00eaa014b5c03a9c952bf00ea8b54acc03aa8a4c8b00e8c894aac03a5f252a700e9c994a7c03a69a4b9f00e8b9d398c03a398529b00e97914a5c03a94a528f00e95314a2c03aa43528300ea24149fc03aa38526f00ea761494c03a939523f00ea8bd48bc03aa23522700ea77d488c03a808521f00ea5b9486c03a97c51fb00e92510c1c03a0c151f700ea3c147bc03a81f51e700e9a75477c03a54d4d0700e8d051bfc03a1bf477700e8775476c03a83b51c700e998d470c03a81950db00ea081422c03a8214b3700e8b35018c03a01847f71fda611421cb0e9d050834209d160fc9e29420c40a0fe9c5d030d08272f80c279d508342083fe1029ebd420dd161019c8541acf26348504f0fe9dad406dcca74a840672449c300e89c226d80d60c1a0b201846c31b0a74e53b4f3f2dca7cd3bac13204e8e253a7d89a62e97f1393d8be0f9983d389c03a3cf4e1f8e7967209ea039005d30a0054bf72a485612b9e38e17da06d285d2a650f498b287897f4ce865e3c148132c88bf51efc9fa95d897e1ef840d1c7d80a60c83ee604471b1c7871a23488de5db471f23888fa24197651c6d78223d97691a0cae6) (ReplayFast.packedGroup 6 0x8e392f247b423f310823e4b18c963875753a018eea541574f69f9a3a0fe99e55d1cb0287047d3230871a1f48f415b2cc2e126515b4ee8a5d3f1d6ca3f14ce76ac8ce610291591b5c6d65d183fa1029c595d1de1e0fc9d05123c48e6ff574366683fa66e515b4569ab15cade367df83f2749508348791c9049cc421878125332d082332570719b96790f4daa6063999d0f3cc2e2de8a99049cc420f481260f34a832a094b55bcc04e00ca4695bbe5b279a56bb5ae9c615b6c3fe71456cb5b283fa0fc9cdd5b2dc521029dfd5b1c86aa0356078f3960559ed67a565a8aa58856bb8cd871559ed59659e569b49a90d959ee8aaa4f412b04aa3da116560f19a864e58355972ad82b6a1d48eb259a24e23a53875659385596d3268cd94f9595c26a0248581565c2b2565564f13c8741496ca8e1bf4adfa298a523de8cfa9c688ae0468add469cd4e496421327b8211120ce5a12048132c088113d5cf564694cd31548cd10c3c0960c355f7915845949acb1e49a46831a08455350cd3e35055b338395f54bbc2da56c45bf0b785bd0efcc860ef47130fb87112b7cade4bb564b28ca32d591c6fa8805637014a3464535633014921d589d6d603c940953ec1be53e83ea0fe98ad53ed88e0fb98ed49acb162bf854e8d64ae32b8926a53e561381a93924cb560b1e887ae67783f266b55f718a9b7d57bd5ee603982e101981d57bd5ee0ff840a62b55ef63b840262355eba2c81be63b83f660755e360d982e3b6981d412d86e578904a6a455e33b38eda6a255bb56e9ead577d21a9a4442757795e2109999d578c40210199a5577da0a66e83fe68f55bb1029c81109c40a67d43ab20d8425041cc1a04183a956cc10a03680610c1c30618f55af5ee97b62974c7b62998aa2974ba337c8c7a37845bf2e885bd03dc1da03d488f2238c3556ae16a1858261568cc9aa739885567d1da9fe4cdb59d8cda59b51d33de8e6107ec1fa8d04cf34748cf26e785a26ec4cf31679815329ccf232955937489c0e16da009563dc6e6e685b67924bc72f1a38e16141cf8428e060738bc60a255837259bb616d9edd55ec0da8f74a7750b8a76a055577267a7f63a44a7760f85a2652434f50b864638a8a760d3451f012851d55ccf6a5a855676518d5264c48972aa8895557d8da61085a26535553381a80d542cab295e54bb9479bb5482dc82795859e6ea4ec35548ec13b7e3f65064ea353a933e5308fe65374b434829cae2d09f2133cccf273985a67274cf316d859e7c14ca76ef9b561689bf1285ca167439ca21699b59285ca167c5859e7004b8f7449ffa16d9c052d0c5b66f4480b012880a5cb4a1716885b66f042e723182e64a5480b50b804a5a8941259b90525c645eb0ac8a1516ec166453456b16e856a9e145bb23d88fa5a2456b16e856a9dc89065be456b15a8ea116ed68a5bda77215ac9062389709147c2a6542448b97782cf53782aa5c64067019867502fc4ba12da805019c06601280be0a4d68a0ad839102fc43e01980520128c6602f8eea27794b902fc06610f85561b6a169019c43e019a16901adc3e6d085a6709406715382560998ab2014843e0128066816a80626a89b627289ce1a186e2180899204392e604e80be1718c6e01a40bf0a48c6e50e80be0ad82be50140bf50b804a19180beaa197750a4c04a01ac9de5cb82b202f406710f810a01aa46a0258082026854e51594ce09582660df80660a483362bf8b16a0342932b9a19a2c68d362ac804a95d8e763a08e6aa8782920b388a23b786420a089d2557983e15a98250b3c04a18086160b3851e7349cfe70c848a0c8451f22a9cea6719d22710848a11c42cf71b88aa715429350b804a0fd829218582ce1679b9a22a9b850b3ddce22a9dd50a4cab22288ede19081be0a4406710f854e01a945621d810a91a8096020809a01982665338ae634d82560df942e3128b8a20288a23b7851e16e8e1e19088a622485862c583360b383f617a8b8e16d9e422d09d492e3db962d09b6d17ad9ee16d997d0b3cb8e0b399be66d99ae006881e49642cf3058c4a329848a57c9cfa17a82ce7464ca770e9c3670c82cf20782cd2e3dc666669c222d0cc1212995f1202c05218090da8098cf21e389ce0d28bbd16ecae650b8c4a228851e3878642229889216185ba2c583362029ce67369c5266a9c2e7388b42329480b0fd9b8216d9e01147c05250b8c4a17d880a14781bd202c2822aca5a699e8dde4a3a79d01ac10a2b9854e09582662ac837e014843e50b8eea04e86e218085f617e82824bc88a2a21806a52588563e4899e25281bea93954e147c3f65fa406b1538256099843e50b804a0d8806902fc04a51b941214793d901ac13a2068d3695da9da5578a5e512880a9e88d363128dde34c8afe2c58b8e39080be55983f674e9d2255a9b6a01a9cfd559ddd672a9b9902fcc4a3e8860a55983f602f99e21eb87a265e9a1902fc0be6e3895e78b556755a956674087a602f556b65e99a1559c2ce1eb9ced)) (q (ReplayFast.packedGroup 6 0xa018b1a85a83020488e8600b817e08fa2820f5876236588ae8418a5248da9c51d8c13a379856e1d8423f048a80608a828a082830200b817e2c68e763708892244825a8e3823e099a7ad08fe8065fc942e2c2826608f4b1b0488f7a0c0867e04d86ee0148a6704b8e25270ce7654c47070af87050c0ce763a28e6e04889c285a86da2ac80523a1a5c64dca20e47992fa26d89ca0c08a663658b1a18586064428e122ef92a6099a7312c6c22a85a86da88380524be8a66056a5c627289b68e393721538ab250b804a141833e0d587f2096826604ea3da611a7ae11a8a15299c54e379813a13e87635fc986d0c0c9ca39d8e6e1538e860128dc236a8302141835604e809a8e689310c0c05218586060f1910a3848bbe2cd83022e2876242b8389284c1ea56149eb3058f11270c456048854e0148e86012813604b844a04f85ba4be914e25584f22848e6e3a2838a56892e5229c25a3b9a575140c5025bd48432109539228c9ca26da6ce22f483b20ea059048c04a3e1812245aa05a85a805220ec13615ac12e4a04123012856a0a081223e193d2014810a09ec136389412315a828209e89ca26d804a3e18e560148e863d289c219f88a22ac889e24fa37a2a4a3aa297812220e8e26021a9d9228c04a3e1856a0a088a2270867e1f989b62ac8052229810a4a048a70128f863958f4a50b813a22982620be8e7628549c33958f4a014935a27a89c238749eb85aaa0a0148d82a8489c304e8b19228c56a0a0820627289aa0128f8639580522288f4a299871a27a8a9285a813a2704a6723080523a1804a59c8e1e3d080fe8f849eb26d8ab261848a3230804a3e18a523c593d222b813e1c6456b0968569191d8820e4456b22891a20128f86812942e3d3a0263c9880a8ea8a6615a8ede27a98822a591022f68ff662289de50b86468aca3625a7588b50ea2b25bf58835a997363f9971d228c04a3e1822a3958ab22a3840e8098f1a1b988a100ec9fa2eb8039468c04a3e18f4e0af91a201288c9468e04a0ac804a5a2942e51693f28b591a2423804a191a0261a186e69c8939961fea0624c58770af950d169c5a661d9f1a1679c1161dc5b61689bc9169dd2a6d885a672958733549fb153fd4fe5375863095826604b813e9c3584f4bc914d5e6ca1606c8cf14b5c2362a492d54d2d4120a993493b7d42e01293ea5038ede504556b55a997a68985b666151e359e91e1593c4be8b0552b81b829654a92e5164c5926f085aa728459316585926d655a322687c224c528b2e49861363ca5e5de85b65ff4b57014845e39f8e763638c9a568984e3ab8e0261d8b5661c89ca0358b825e6928a593587713984ee3d1587339d8d8e326845e5688052116a16a04d9239363ce7e39d8de213f98720148d8e1af587339d8e7e37884fa025986f02083892d5c45e3a08e6a39d8c9a568984e380a7f20378b564a2c0524a28d1a9ef845a85a810a04daa1205e4b5739d8c9a3bd845e39f8f461b98b55618c7aa2d1a8ba01c58539f6805202492393b0d27e08e4b572d58ec1613d48613fa5211b1c6c61af584750b8682297860e1808cf21c28ca5551d546535583b38aa58160dc9be9175833096806560bcc263af4b5b2d68b5e7f3582b7ec8eda7ed58276099ce61669c9d609c5ae1649f05608d82266999c216699a1608d82268985ae685582316485a2691581f0b582de11655bb2178df94bdd2f656e84060ff9d05464d1925c389025b5402b2a3802a07b97f5605c16298b8061604c12e453580b48e85555fec9c2070a0492c6c26604d8b1a85a49c33ac86e281289c2a0157f709aa3d247046df1b7a67d5fcc096541572b5ca905e0fe840a719574306a86d5445d1165d0840a0fc99e95fac4ce8164ee33b8973d4a1d28660f840a64f57df19ba5055f6ca1e5f6574b21597495f6df864249f56763847269257cb7489cfe71099c611c9d2d4abc64e19a92ad5f1d67a5eec66245957b72879cba3769ccd417d05e5ca428f23f88de23d860a0a3a5da17157b37c785a670557af7759b9a1699e495e8c5f685a579f7dba0967d2579b0b58b824a6516719ba7812d5cb569628d564594b5749c9eda7b58b567b2579779b99f679da096755579319997915acd6b25b9865a5a456b3199864a5ac579319293f95e3d5f65e2cc3a3088459162ce2a162578703180615e0ca4e21e91c118dca4e292863e18d84b64b2577f2cf8b961c44acb2b294962b2894a04f924d5d5c12e018565b5fe993a16998cd41dd91a5fd85a66324acb26b899e41d8aca0da83661fb5077025894a2dbc95607c4acb26b899e2b28c0a1fb4acb2db90761128ac941de7960b5a73a26d965a81686752dbc2d6255899e04f80968708b6e99997553a7d0760fb8e9d5ded83e6108a5d5ddca1e7e34d777189e6235da44d5dbc66e3c1576b66d83f2679576759e858e6d357636d396794b1d2c64e7487346a88715d6cd7e353a9be79f83f2723567380989ca08a8a92201a1063c596715d5c1320184e1f) (ReplayFast.packedGroup 6 0x27389be56a94aa16985c680e8c6e123406b01285fa037a92e0c8867e310860650b8e9223989a228195aa52a8ca601a876622a85c21299f110d6c0de014929e2cd83d63a4848282e834a2fd8359128c3c6118433701285fa037a92e1258616184860650b8e720cd854e0968de237b95863298cf23238fa21c382669e68c360768e9260d89b2297a7321fe891a29d86090cdce722c08afe01285fa037a92e336867e1858612181942e31083220f5803e0478336128a34623989be98a44a3329806a17084a21299ae939ccb3a2c08afe037a8e617e804a125867ea4b8e721538db25268d3139cc5fa19f935a110804a1258d36037a92e336860650b825a5618ca633c806a3e8870e170a79a0769bc66019a9530dc3c250b804a17e80dea4b95863e8860633c8ca61c3a79a07684961858612281a65618287fa29d8d0230d8c8e3cc4a77037804a3788dee3128c8e230a252171446390d929e8f98b35098cebe19f861618180de50b8a762d0955e1188c420984463185860603783c63848e8e39c84613afc5fa352c0de012a92e3524b9f014804a19f8136096812e1af914e38992ee807a06d094c67e281825a3028252014804a2e780fe03e86be81b97552e7c0de50b825a19f8a06302825231c8b4239aa6a63d08052012843e095813e04b8136997838a1af928254a914e99984f28f7475f68a859e6654253037933900ec4562528052037804a3268c7227e8a8e19f803a3a4958626f85520948df2378a0722e78ebe1d7a62a043888d00ec04a32685520128e3e1158c9a037803a37846ff26e86fd00eca8e27e894a014804a096825604b813600e8b9e4b986bd336d68e33646ff2eb86fd3d1e58a7b58d3a3599ed93d0c0de50b98d660f859e5ff4d277059c1a34e9c0d341de724199e7d327cb0e2ca8c9e6074cef565a93d20cc8323dd950130cc85602685812b5cbfa2e2477f58a973e50696e65c4972259d8a9e03c89ee1df894647f4a0f283940d229c12e48697f5221d3324eb47e72dc96c91ddcdca371916d006e8f200646d30968b4100ec9ba00e406b01a86d216d859e75a46d36de85a26dc468b03797b250b455f5cf86d253a451f7fc9fe63599eb9125cc9a046cf4e0468052a4ba16a9f6813604b812338986bd046cf4e3d181220468496395a30aa4b851e154978d147e5223aaa7da0b58e621dd8b82884813e10da445125e7da2878f4e048a92e5f141239f68292048831b3da89dd048cf4ea4b8d2685a813e349851e3d3a5223a5a7da395831a2398e9293d81210c6ce829f68d261478f4e50b84969488eaa2968a4a28c8e563d18aae0c68f9a2df929a4718d0639098862eb9f8284288a624e871a14ba9020db837a482431b3a08d2640d8e82349851e3d3a92e9488e96292a7da3958f462ab81221f98ad650b8f4e202a3f20c68cee14f868a0de855e79447e750b89423d088861f9880a0c69efa33b488722189d1147cf4e9488f469f684963aa8c3247e412314781225cb971a619834d349e7da3d3a92e2879502349856e5cb4d271928cefa7daa31046d226114922611181192aee43e9eda2162aea9425ac80f2608483358a8f6a588456f1969571046e7da4898cee1258f4e9488a523d18c3220c8136327a11ea7ba672a16811a45c923a34988b28a8856e0e24cef4898f4e9488eaa3d1805233b52273d3a92e9f6a5224f48a1e5f18f4e9488f4630ca7da4fd922533bccee4a5528b4599602197962949dd2a219792e1489cdfa20ccf4e326a52204f93d22878f4e326a92e82a885e3d1849620c813a481980a35d52074cd91e1479d1e66949f921ea9f99479d1e669387ae7e551e71e99275456ce6e21e4caf32b9159468c61e456516b94c95ee52a513b044944a36a910b22b8f8542bd92664a98a634e98b541dc66e478501b5f384065ef4f273c98d293c4ddb20fe9e713bcc3ea67a4ee73b98d7244e4ee77d68d6679c4edf79e9f6e3549f7d2cccb323af4e9f2a48ef1387c0da3e34d8336d8d969ae92a518ae0aa18a8f892c6ca5a2908a4e28d862651f49c3832826a071a3211d8c7629a548af3ac93b9005ccae005951d1d8d01a10284027a0470738e958517ade8a17a8d663519fa917ad8727e9448f0128f05037c0de19d42cf50b804a0b382a653f8e2a61d42cf9418e2a0b3408b02291a908fcaaa84641230129349037c12239d8b1a85a823e17d80de37183620c0d42e096806616940df2c6a16a08f860217e85f639d8e8a39b81223de830208a8ab20148e8650b825a099a06e1238b0a025836e87094964098afe2c0813248980624a0914e34c80de37989d220f81be3a7965a41d83ee31e98b64a295ad123d42e370a3365e6423f2c6830208a8122014828aa0189ca082823e4f085ea3ba848d17acc42523a2f5123c22a0a289ca3a1823e0de8e8a2c683024f087f20d8812237189c239d8f7a50b804a3d3825a019848e1c185ea481448f1239d0616d9fed08fe806014823e0428e2508fc22a0a2820a272a38e))) (q (q (ReplayFast.packedGroup 6 0x1291d256c801608da8aa0e28d0a00e86c6116412300e9762116811257ba53260794aa2a4883e33f95b2297862600540df74d840a803406700e86ad012c61a1638b220f6401700e81120f68b225d880165d9885a5bc403b012814200e8c9a0d680dd00ec03a8cd8066037c44a00e406b57293960ae95e5019c06600e8e4652080de01282565fc847e1af406700e80de0198e463788df2012891209686be04c803a8708b062c08afe02580520378bc6453a06e05982ce34c40670d8803b01286be019845601a812e04d804a0508262326867e00e8052389914e04882668078c020e2412309881420128b561bb406b10f806785a8066048804a1af814201480de2aca02626a89ce3528e923ba8681019c122012a16a07386be0df804a05082620f28236096806a01480de47da0268e38fa2959a19a19082b20ad80663a5834e5cb41cf048825a098814201a80520129b461af91f6128412385a804a07381220c086be2ac8e820988ffe096814218083ca26482b20ad8fa25cb97323a680660d343030df80de959830209886f25fa86ed073c1220df83e65e882623ff825a00e814250b804a326a16a1538dca18086fa2ac8f8a1a0956a06a8a15048c1ce5e8826685a804a1af8ab20484267096803a50b8cf20699569073d7a2012806a0998256073825a6d1803a098814201480de50b8b0a39f838a3268de21288bb254d43e703789b255d431b26a8e8e0a184f21338389073e5421c784020f9987900ec25a0c68e7e38580e6098814250b804a073813e00e83ca1718fa207689e28ce90ea3ea90aa33641cf020831a014804a15d81321af914e073a06e1844577099808201295061af8ab2a019026180a1690c6c6760de831a08aa16a01480de2b986120e1847d0c6c67e0e180de08a831a11fe5660a1431b0e18456098814201480de01286128e386ee13f8de232642630d682610b3e36e85a42630c6805219f813604f812e099825a19daa12453847e2e782ce0988c0281b86120e2431b0c685520d6c0de012857685a431b037843e4f486b2155430317d83010b3c04a0a481420c68142012880a3db88c9098caae01480de2bd857e2c18b162c88e0e48b8fd9094c54e8d94123014804a9fd868204e813217f8121050c25a098844a098843e17e80de0d6814206999c5050c35a05082ce094435b0508252037942e012861652e42cf17e80de50b804a1af81ce069875d094c5fa0379a920699edd050c1420988449050ce1601286be050a16a037942e09686322d0a3aa2f1825206981aa5608b8e1548941098e16a050c25a050826219f823601a80de50b9b9a5ff98026da83f6705826686382ce2a68f8a1838eb65b18b410b3c0de098867e01a9b9a0509b6a09983f6705942e2c18b722619c1e2d08bc60b341430508262037825a8cd983270541430968142098867e01a80de6e6a5ce6ed4143098867e01a80de0969b9a0509bb5098c67e08d8052037942e075835a098952218194821698f3e9ed8b7285f8266212a6a62c59221181c26219f94820d6826254881d608d80de50b86063cfa7b69fda17e9a98e023e2460709881d6037942e012983274b86be1678ae68669f1d098c1d619f80de50b826219d860616d868a169983274b468b01a80de50ba1c22c18bc61a297ad181c67e037860660ca011098c266075867e08d80de50b804a8cd8b42183826221292362f186bd0d6c1d656181d6014869a17d83591a6e57619f94822a3894a08d80de50ba6a63e48052012860247d86bd1a2c0de50b8b420d8a336037942e48086060fb8689098c0de50b82622978d8e652463317e80de50b99c666585b66a4460701a80de792a0120fb9edd169c06a037a826169a89117ec60601285fa185c1ce1af45fb01280de0db825a014942e1af837a81b94ba184819a17e4613020810a5e1460718180de50b825a0db8b4201286be2f182523cd460b8e3a489181c36e020825a0de80de50b8b42095806a563958239385a60f9984285a860e3e282669bc45fb037863250b45a701a80dea09a68aa74455f49c8d7a355442b3d1a0068008d467b2406b01a8429098c0de50b994e5de85b6600406b85a806a098855e01280be1af455f310a16a1858612157a62a5489161157cab219d44a350b804a3e881da0f2e79a52f8f5a3d9946d098c26201aa169098c25a85a82620f2948217e860601480de50b804a5488266458849619da6a63d08eea4dca731098c3ca014804a85a952217e84a2098a17d128c0de85a85fa0128e7e378935a37f448f20f888d0f2c25a014a16a17e835b47d867501ac35a037860650b806a1b4435b19f8e460378676959861217e82890cde8e611842633ba86bd01ac26201285fa037a92e336849619f86061858e12014942ea398336128832201a939e4b18c3a4a78b363a488e682ea3462a48bf632985a6171869a31b855d01ac5fa19f80521818616384804a12580dea3983361288c422eda92e336942e0d683ca30b8de20d2806a) (ReplayFast.packedGroup 5 0xf8c03a32a43db00e866638a9f650d6c03a94e93260f8434f00e835a4d5834e37e938294e93262128c264bf435b014803a2dc93560d683a20d3a53a0f6803a4d5a53a2dc835a0e88b3638083e221b8a990e8c03a25493260b78c2e2cd435b00e835a158885e24a93560d39c6228793262c78b120248b724a78bde37b8bae04c8e8259e92e65db435b00e93562dc834e94e93260f68a9a0e88b162c78e660f981320d643e72c78b160cb8d810f6cc2630a92fd0e8c03a4d5834e4c9a53a2dc8a9a21292fe38080522cd434f8cc8c2e2dc87e62a6885e212886e39d834d0d6d21a9ed434f24aa3fa00e951e09381120b79356335805e488a23a952a53659e97de287430f366a7d624c430300e9c7a0fa96d90b3c03a1648ef909ac03a28786ae5f7426700e8ce26b542632e583a22f3425b3e0a5063e08f7a0af96be5a1950e5e9869e59e425700e9941012c03a09a4017300803aa2a804a11681120058de64d6935e505a20e1af404b00e804a0de8f7a3d3a8aa59e8052153801607382565d8981a60880921af975228a825e1bb93e25d04257146855a095825a5cc95ce504966eaa08e4a07f917d096c66e0ad938e50793caaa08e9a46b91ba3fd91069e3858a4498c6e25e42570af82b24f694721a89261073c9de048c8ca5cb404b00ea8aa59e804a0739a71012c03aa2a967a0058c02377884e46686d6287866219b804a281972e23f96e5012c03a0128052a57804200c91de5bc404b02498d207181f230088e5005c03a005a8aa59e80523768db21538c020128e9286f925226c89be04888562a4813220f89122e285464a7919a5ca8c4628790da19b865656d96ce33196b5048c03a3a48e5259e830ea2aa566a39854e91aa66254181164668ce622f8a1e19ba05a2b8404b3008016376a8e636c8a02281804a04c810a0458da1012cc0227e8a069cd8b8a28089a22678016376854e012803a28d822a08d85462629199012c03a2818a02268899e005967a3008dda959a8e636c854e048aa0691a96f224c80925d882564b2804a344a855095c03a280919a073ca1e050c66219b887d048c03a280801659e8dda1538c964668a1e19891660058dda0148db230090da0d28481005c03a300845a94c95ee30c8b8a0058a0228181223a28de1048c112505935e33d82363408cd661f401700e845a04495ee94c981e0058092093825e91aaa066648cae188921e1af401700e845a0448c323008b8a94c981e5d881225bc8fd6)) (q (ReplayFast.packedGroup 4 0x1629e7a1589cc2313a0fa128408f00e858a1648002120981e79e839a7cc847a2e6845a1589cc263b98f20318612a218876224811e023825e7d2a06e0bb861a3f7a8461bb90f63038ef6337439b00e86860699a3e184a38e9ab400300e8592162845a79e85621209cc232d845e13784e67609f321c280023fea0de3f8902e0bb85427d2a04e3b7400300e9e7a1c281a668f8cb60e680020e19f6e3b7a16e81d459300e8482162845a79e981e1588592139827e03186123f580828e3a4a6242a2a1164c03a1208562042845a79e98ee63c93a6325930a3e38242a818fd609fc1a668f411f047827e18783dd162c03a162837a68f85621209cc216484a21058fde3fc9dea43e801276082da03683527db8b4a2e485522f4803a042879e1ea9f4a215809a1da95de250459300e85564f0930224a891e515458b00e9cc2117837a68f84821319d829348ffa3f88562128857640290fa2e6803a7d2837e7db8b4a1ea8bd115dc8560269505158c03a1589a3e0de803a7d781b279e456300e89d5156d1a214444a300eaa560bb9f6e8139f49120c03a120924a79e448300e8457115847f0de9a3d115c0e600e9b020639a3d112c92a4c0443fa0493010f9cd9e3718f39) (ReplayFast.packedGroup 3 0x9f7e2f893e636b843d023c03a11f803a0009f7e63b98f206a818e7d79b0236c813e8dea2623c7a225000c03a0009f5e053808e06a9a3d053c03a79e8382000c03a0009a3e05381a679e42632d18261000c36e000414f00e8002053836668f414f00e8002053839a12e818e6c0439b104a79600e85564f08449053c03a77a803a00080960239a3e0da833a760849200e818e6c0810a10da46a15d881a5e7408f0d9800300e858a116856212098ee63c8592000808e760814e04d92ed053c14e2248e1e8e38672047825e81b408f00e800216484820e69a3e023a6ad0e6c03a))))) (q (q (ReplayFast.packedGroup 2 0x89e9d820429e7a3f49f3277a8466227881a607827e5e79a3e182861109fc03a0239e7a0dd827d0e6c03a0239e7a492803a158808e79e981e0009f7e227839a472921e06984fea219a3d0e6c03a15880027df889e0239e7a042a48a09f43838b89f49053c22e018408f00e845600e808e) (ReplayFast.packedGroup 1 0x7df85620e6930236a808e227a37a24f881a1e7827e730845a4d688560e0427f00e80027dfa1d600e85620009f7e0e6930236aa37a0238856)) (ReplayFast.packedGroup 0 0x300e808e79e924a00e8002)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,61921340),(3,9022617696630832),(4,26746786174503),(5,16799960746029),(6,1921997985370637111844),(10,14872044717189),(14,189),(18,57750676),(20,163),(21,8809175004812844),(22,33200626847),(24,11152187264132),(25,58786369),(26,15421662603310),(28,22279225379337),(29,9024754710828589),(34,31852925485),(44,34418554940),(46,7331292315717692),(47,23802500767),(48,4259573765489348653),(55,2365478983079095204397),(61,2436503978522710379524),(64,34140142655),(65,20493317461519),(70,66944129),(71,1050398291189248260128399),(72,58783840),(73,4006951487735944749),(74,3718157680192342154),(75,71212),(77,68140),(79,105004),(80,30080789037),(83,11153395223684),(84,8950591749656640),(88,7295212712435332),(89,6168419049741956),(98,4294053624691587119),(104,1737206286289160137224),(115,114812),(120,12674085190668327),(126,10072565632218137),(128,4512343792575519),(132,4157607685427737),(133,1182883853226136074293),(137,14033968463896),(143,4439156316899716239),(145,2180108500390225402406),(146,1088250649247672362928172),(148,9024755129766063),(149,9023447024861229),(150,17693300833404),(152,2021312224493329447),(153,4257602199111096846),(154,15414403033645),(155,3877714062514761),(157,8951010106334784),(158,13078485603372),(163,2347085860744494096960),(164,63029360),(165,3428446532183594116),(167,4042413748612268569),(176,2310247732942770741),(179,7330603511881781),(185,78686535812241115565792412303961132),(190,43321900),(191,60115500),(192,3428939870628248109),(193,2309236307865983585412),(195,1140280430766063920713870),(196,12942921240636),(197,17486879217319),(198,3915856739588453512),(200,17484857541166),(205,1211180690371606263979682),(211,16868127615533),(214,2310120174339788712493),(215,1187596491973376590060698),(228,62971928),(229,32241646104),(232,4277520548734519341),(234,16311525395082),(235,25144677932),(236,23533000236),(237,31587128876),(238,2365585660996835387912),(239,16592989419052),(242,34150089240),(243,16313941314093),(244,6203738576412708),(245,16103756338221),(246,4402840187072184885),(247,2051559161377206383754),(248,34274623021),(249,8989227832695473),(259,16934843550870),(261,46487084),(262,31856088620),(263,4186672297880359484),(264,44911148),(265,4258024826865736200),(266,4620076147965755505),(267,8636833684348581),(268,62215724),(269,46484012),(270,31856085548),(272,32122949165),(273,62218796),(275,16524814698541),(276,62212652),(278,16243075667108),(280,2236405752076281929378),(282,7895482992992832),(283,4331809623768406170),(285,3948154201853449),(289,14039999611416),(290,30120426580),(291,32132929162),(293,32271072385),(320,7895482965729856),(325,46489132),(327,2365442816574692057680),(337,4006951485453440045),(338,4620181838528601644),(340,63267372),(341,32258743341),(342,77376397842843925961327847837078573),(343,8390129538368113),(345,15147331832365),(346,11153935501356),(347,2069390561767350893109),(349,28103220781),(352,27425310765),(366,6168419049739396),(367,16662252603563),(369,17484865405516),(370,2199422118530604388412),(371,34274899619),(372,13378805574179388),(378,4295746325535842878),(380,3212731353738059396),(388,21781618313),(394,4277237836002711194),(397,8247668160423089),(401,4330927528190443573),(419,4581790176757710395),(425,8949635728571962),(426,2171499380150898100378),(432,8948808922725947),(437,4258729339753898029),(439,17548748611242),(447,4421951846677824666),(449,63810196),(452,1034984833253382575655),(453,4620002473168928813),(454,16522793293905),(457,41482305),(458,30119124623),(459,31864474255),(464,1211282075159989040270498),(472,4403829691053565997),(475,7473258818994229),(477,16593262586545),(479,8951426740975680),(495,1163753714054096768537220),(500,8460634655104081),(503,16520780027977),(505,16868546270765),(509,13484427400476205),(516,32945047700),(520,16520779439689),(521,32555584),(524,30098645556),(525,16311525381165),(526,21785025580),(528,2310120247737567228973),(531,62743211),(540,3970500136128546861),(542,8670640303837831),(543,58783808),(544,8949629545644085),(545,41445400),(547,16452060026506),(549,4439965969909390998),(552,1216004152918179836407438),(553,3970782158981237804),(555,17557200114733),(561,32408717868),(562,30097326145),(570,3983267178254868),(602,11970670339830292),(607,15418168736301),(608,12874072800900),(611,2310319818868554799),(613,8988601286743597),(614,15971964260999),(624,16659696941235),(634,529912288668652529538599),(642,2180252824615445107248),(643,28495620160),(644,64072339),(646,7262012463945792),(647,30114120252),(664,8281409423498906),(665,13078485600300),(671,3429362619560783413),(672,59089101),(678,16317982808109),(680,2310320029590384175),(686,83238675343704234636699599226825241),(690,55415461),(693,16799287838884),(695,17555867672226),(696,14179607574543),(698,16522794080329),(699,529912288000423666404873),(710,16310585865773),(713,9022617968213052),(715,17280318675652),(716,17488497177763),(717,16661580728482),(726,8600956042267173),(731,28509547140),(739,2365586084310422691893),(744,1211152911850379803702410),(745,32253730881),(749,34420672723),(750,2255605577784005173),(763,62230725),(764,17624592654380),(769,17624324747476),(775,1025256141130255059465),(780,28103235117),(783,529912306858972899464743),(784,27291899437),(790,59061396),(796,34423558357),(798,2310030104134750359600),(799,24753938420296),(801,32408720940),(802,8530935485383724),(804,32408705580),(807,16520104206499),(808,34274631212),(811,2051559161376799265837),(812,2356399446548370247330),(818,4259573764684042285),(820,8495195715361836),(821,8847113520485421),(822,34150089270),(825,4258024414550448654),(827,58753588),(833,2199349216517944539184),(837,8671329511115951),(841,2365478987754708722196),(848,9023170120310381),(858,13449173906779695),(859,8390129546780785),(861,1211069395548848895615533),(865,8315625535494192),(898,5710815382017156),(905,13078485603460),(909,16524812590254),(920,9024755127647394),(935,7332464050658475),(936,3825607652092701214),(944,12048901416580),(946,32945047685),(952,17475986030655),(953,4186671746507921980),(955,8953355325263054),(956,2179783040948846746120),(959,2292234091283904567),(960,4295743293675065916),(961,58801276),(962,1755833668018753268245),(964,1921854294732025389101),(969,9058908433383086),(970,2217886738614036568213),(975,32945580211),(981,2292234779155800126),(983,16589499504840),(988,6904026972938090556),(991,9019312977281032),(997,16935246172807),(1000,17484867502676),(1009,4258096021056289837),(1011,6556271637201471),(1017,4512200985963033),(1023,66682523),(1030,4258834888276597256),(1032,27963232271),(1036,8493823596237444),(1038,2021312224493325861),(1040,16309914768429),(1042,4620287248282221064),(1043,1810957442204025774125),(1045,2365585378145981462069),(1047,2199420569185978710061),(1050,9058908439412398),(1051,2364612251669363194427),(1053,16806607405),(1056,30248879263),(1057,32274466349),(1058,2125489478873190581402),(1060,9023172287451196),(1062,32123737765),(1067,8390129547567217),(1078,17279518602914),(1079,615136917661666646554852377),(1081,2347068024476692733070),(1084,28493818500),(1090,4638548217115251757),(1093,4258024414548875784),(1098,65893555),(1100,19229116489),(1101,17553714658861),(1102,318729516499769849152459573293),(1104,4512337624329775),(1106,17205419931306),(1107,11153933145220),(1108,32534259245),(1110,9057668396814983),(1114,1116372674136140952966189),(1120,4620075869866623089),(1121,3068299641460907556),(1124,16520375738944),(1126,4620002472362049581),(1129,3912691738511876),(1136,21783972996),(1137,17557215627426),(1138,59063956),(1139,4601426638149608493),(1142,17556679805090),(1143,7225737321974916),(1144,57396),(1145,4186672298148794942),(1146,16316772757667),(1147,13078485605508),(1148,2364359554620252774445),(1150,32542151330),(1153,16517668305453),(1158,14659030946950),(1159,25543917205),(1160,1107159247668909790020762),(1165,32677140525),(1167,17555874226850),(1174,4421952535084221594),(1178,16592448085674),(1179,8599651058521222),(1181,12803716971053),(1183,12048901414532),(1184,11153935504516),(1185,2365442535307493834797),(1186,24981305901),(1187,8707131956108962),(1189,8531211309368364),(1191,33213237410),(1193,8531211309390498),(1194,4602273200239371426),(1195,12803717233197),(1196,17006119437356),(1199,1145039672581876401932450),(1202,31453437099),(1205,2236207381896836249250),(1207,9024754725537954),(1209,2272848033490703029380),(1211,22452706948),(1212,7294318956584580),(1213,4258729340559204397),(1214,13080231231108),(1215,17209720673429),(1219,114911),(1221,4259572940034570797),(1222,4258096021863169069),(1223,4223406572419237014),(1224,292715718191314819145861717037),(1225,7436845439338541),(1226,2923937201252797572),(1235,16524814666285),(1237,32926673453),(1238,32122936877),(1239,32123737645),(1240,7859196958432812),(1242,15350128272428),(1245,6556066421213229),(1246,4601426637876966445),(1247,4601425263760071725),(1249,45639726),(1250,53560877),(1262,17273598055469),(1264,17689003514925),(1269,29576996908),(1273,16524798926381),(1277,16524545444397),(1285,16448964334637),(1296,6904026835096486460),(1298,2309849960703840553005),(1303,4439156516737329802),(1305,2217886914535896986669),(1306,25010198061),(1309,1644683983839809834116),(1310,53836959),(1312,64309805),(1315,4348802642275292717),(1318,4349893427200611885),(1320,8458832482179629),(1321,8809037428506156),(1322,4006599298135168045),(1324,32677943853),(1331,53546541),(1340,32274501165),(1342,8318036901712941),(1345,27417970733),(1346,17209452237983),(1349,6697975103970860),(1351,31455794733),(1355,34288008379),(1358,2189946124224068662317),(1361,15420584663104),(1364,8635868781831828),(1369,4620075871867298353),(1371,8175715895529020),(1374,4006810747964042383),(1376,2365584958410515835440),(1379,2365584747304283302442),(1380,2365586928735352836149),(1381,49716),(1383,4620674420012316322),(1390,32274489901),(1400,4403831273212148260),(1402,8318036900137005),(1403,8318036901709869),(1404,2021525393109437961),(1405,4259644135578885284),(1409,7894094071490605),(1410,927154763042372368759341),(1411,12790562842669),(1412,14179607523343),(1417,14183076233225),(1420,49888917),(1421,14589908819076),(1425,2346129795738523743381),(1426,15212286403754),(1427,8989220299693739),(1429,7754605910635565),(1438,123444),(1446,2319415886410015397026),(1452,13768878750261),(1454,9020142183317549),(1458,16524543874605),(1467,1755833598062054366759),(1468,53552685),(1473,32379271725),(1482,4295743299191364653),(1489,61688365),(1490,28103238315),(1491,2180901767514471553544),(1493,11152186214444),(1494,1125660393392670370996781),(1496,8601573463246996),(1498,2142890539893765986824),(1501,9023996921178172),(1503,2021454955378136615),(1504,4439367829127238276),(1506,16455545479332),(1507,4313757699851508900),(1508,12790562843160),(1509,561868901302157415724113966),(1517,2226874512995457726500),(1518,24980515373),(1521,32395262509),(1522,317484360443716570078500117028),(1526,317484360702512265553310145581),(1532,27423743533),(1533,3970782158981245062),(1534,4601425054104627844),(1540,11153933142060),(1541,2198898644553751401604),(1543,31724757155),(1544,4402140152380549640),(1545,4402210521105332789),(1546,2254798520423141637181),(1547,17488499301050),(1550,4405479643320885),(1555,7294318956582020),(1556,66936469),(1570,6132368609097312793),(2064,15695472822345)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14088f628640779f6967a15481ce19b827d01ac076154a7da0468f7a3a38e82aa2a9ca094807601989fa26a967a81681ce052866682b800e4a1868238a8f8e01a425301d89fa3de8e56014917617b82528c240773de8e569f6807645d86bd01dc11a9f680663de826e458917e01da3360e6426f9f686bea72811a9f680663de8e5659e8e820d88016384912a0f9411b9f6811aa7286bd046c11a4a2827d046c13e014826e2b78a069f6846a046426f3a0805248f8a0627e89a63de8e569f6967a154814a2318c929a78d9a3218e6247187422948eaa0c3833e80791fe38481ce2878aba19693e9052ca063dea7da04fa445046ce823de814a28189fa9bb967a154811a1909fc67fe96b20cd873638a96fd052ca063dea7da1548e8e911411b281967a9f6811a01980522b7846a28783365ac89aa3de8e5630082522fca44637b822a45d8c4a32d826e44f814909bc0f2589826e501414b014814a3a092a90cdd69e1969721094cc02104a99e1ba8eae09488c69ed833515bc12e05c81364534497024914d0e5c0660e58292287856e32684961b886bd15bc56e20c43970e5972d25ace562ab84a24b7439728782b60e58f6aa7e94191eec7ba25a51a728c8a5a012517f45f85fd3c0c45617fcf02100c5fe1008b9d17fc5fe9a14f0300385fe7b54bfb01f91a52facbfa2fa90d9095d056095922604494a9341c00218e8d3a2f443d704497460f545cb3c085c900ec03a341441f00e841d2aec03a2ae4ee700e8ee5406c03a406516b00e91693c4c03a3c44c9f00e8c9d229c03a22949c300e89c100ac03a00a45cb00e85c93c0c03a3c0505f00e905d4a1c03a5dd509300e909149cc03a5f6476300e8761498c03a607525300e975918dc03a18d524b00e982148ec03a5e3522f00e95ed35dc03a35d522700e9285482c03a5e5520300e97b547fc03a5d851f700e978947cc03a5fd51df00ea14d1b7c03a1b751d300e95e9473c03a53e51bb00e974d445c03a445504b00e9049468c03a578519b00e972904ac03a04a40bb00e80b9109c03a1094ccb00e8cc91b5c03a1b5517f00ea7c945cc03a595516f00e9645459c03a592430700e83053f1c03a3f1516300e96b9454c03a4c9514b00e9321449c03a5b0510700e92f5426c03a529508b00e9319173c03a17340c300e80c1419c03a4734b2700e8b251c5c03a1c5505700e9199003c03a003503700e905540bc03a99f424b00e8249334c03a334502700e9515015c03a0154a6300e8a61287c03a287418b00e8189068c03a068431300e83113fcc03a9794fd700ea6053e4c03a55b4f8f00e97ed3ddc03a7184a7f00e8a7d3dbc03a7984a2b00e8a293d9c03a6d34f4700ea0293d0c03aa1b4f3b00e937d05bc03a05b4f3700ea75d3ccc03a7744ce700e8ce53c7c03a97a4f0b00ea3213bec03a94e4ef300ea59d3bac03a4da4edf00ea5313afc03a4d84e7300ea44d397c03a5314e4f00e95f5387c03a8fb4e1300e9a71383c03a4774dff00e9b5d377c03a8314daf00e9089368c03a70a4d8f00e98e5360c03a75f4d5700e9f65352c03a7cb4d1700e9f39344c03a75c4d0b00e9f2533fc03a7d54cf300e9a31338c03a7774cdf00e9e6d32ac03a7d14ca700e9d75325c03a7d04c4f00e98dd311c03a6be4c3b00e9f4d30dc03a7d84bf700e9e7d2f8c03a6904bdf00e9f712f4c03a7e24bcf00e9b052f1c03a7cd4baf00e9d852e7c03a7334b9b00e9cc52e2c03a7134b5700e9cb52d1c03a72c4b4300e99a5116c03a1164b1f00e9ba12c6c03a6234b0b00e98952b9c03a79a4a7700e98e1285c03a64249df00e9bed275c03a7b849bf00e97bd264c03a640498b00e97c1261c03a793497b00e9a2d250c03a7d6491f00e9a39244c03a79d48e700e9f7522ac03a7a0480b00e9a451e3c03a755475f00e9c751c7c03a79c470f00e9d791c2c03a72e46d300e9a351b1c03a67246b300e99f51abc03a6bf463f00e863d18bc03a18b469f00e9de11a6c03a750468b00e9de51a0c03a77d467f00e9da519dc03a676467300e9959195c03a6b5464300e9f6918ec03a7de463300e9d8d18ac03a692462700e9f8d185c03a6c2460f00e9e85100c402000460b581866e19596bd181c03a51a9199180c6023bc9a09180c3fa10199d5157cc66000442b157842917fc40647c45fb6789e1917dc03a7d69e1a0fc9d01169c03a09086da18e459700e9149127c49e12a9d45164c13204e85b9162c03a2178459158c78e34540b300e80b1150c03a1508f0a6f545431509b561659c9d150c5aa8da44a31e589d20388bbd120cdae1348f25119c23a133a38d115c03a1199c6230b967a1158a9a2c19151115c03a115446700e8c929f29c6282a884a952886e3238c820b7885e119447f2c68629119e3fa08d9221115da720d3a86d112c43e11287a667c83ea684444b7a983ea785443f7ae83ea78944133aa8e5d0e6c03a42687150e0c03a5bb9d5509fc03a9f68f7a02c424700e8245023d58604b945d) (ReplayFast.packedGroup 6 0x58e764154cfb5258551334c03e229a3450a7c29e50f42a30a895cd329ceda3c142a34e382a25274c9b8b08f852b7cb968e546d33958f85067c6d20678671265c03e04289952b6cada2b74bf31ac8cde06a871e2498dce05487aa244422708983912e0d2ba31892e10a7c29e5bd42bb2ad82ba55146af247818e1ab4b171ea8cdd2b7c71e06a86b12b6c1b206986d12b4c71e24487a2337423308c809608d93752aecd4634e8911298cbe230e87aa2f74a3f1b18ca61ea8d8128cccde4139ea128bcf867e8441f1fa841e05442af4d082ae5014a1b4a297ba58349ff506865e4fa49a727f8ad9265c23a4ca49772a98a2a4bf496b01a83950f8c0fa054405708a804a28c86e217383e20158279229ca8e27e88a5257c6da420494f1e0815124dc2363ce813e3f5488b1598c91210cad2054454b319854920ec9fe05448334728a862a9894a27ca42a3c68f22043945d1e6e88a0544797257961d1dfe1f2054416f05b9ff9159c5662968a562938a3624a950a1af474352584591cad2ae49d45ef281a8c5159d49621a8016219856625d8049159c86a00585662df8e02390456721a8846215809a219a65615989ae255894a16c91d20b78112005806255380fa8fa45b32528aca84b4567211886624a930e29745632a388a5157ca1e44945034008cee140454b19a8001140d00213fd59658844f71fa8151128e1ee05443e7201832b556815305483e60ca43cf04b81290cae7da0f341530ca81520ac9435118cd363e180b1115cc62000432b05482b21158a86280a1de52d84a2118815210b93b20c1866604f942229e8c620ca93cd0c1cc6619a830600044a30548f5a0198f62a2a975d11ac13e217855d118c1520ac9431115c3e60f3442fa2a83910f9c2be054c1520f382b6500434f0758049054c152534829a50041534ad90821a1a8aa5b8a7da28096e65ba81520f9813e9c7853a319958a0d343e7a2a96e29f681525ba96e682492b642096d224d83e631895be1b6856e5a495ba104c65e00043e72a8965d0f3d6de0ac94290e6c1365d5434f50982b25b543379f486b10cacf72288431b39d91fd0c1cdc256e428f3b085b90a0c05e014854e0eb845a2318f8209f86bd09ac9de16d9285050c282094407776687aa765405f01a805230080760178d9aa04814209a828d0c0d14e1af426b020812e1af826a453428f050854e014828e9b0838a13d84fa04d812e47082961af428f050845109ac4fe4be4143050a336153967a115838a28784f613e844219b86625ee859618b83023adaa163b84143366854e022845659e8a1e198866e15380525ee972e08d826a1b6828e3db84ee04480820a5405f01d8d02300854e01a8052017845a0c584ee04484ea0e280820c3aaa5017e8aa1538c0237c805201d8cea340805e0c182fe4a781423a44307300805ea39833e0db8076340845e01a967a525a59649ca9da19b86621df405f520807610b8e3a3808cea33d8b82017894e3a0836e1538c0237c8d02014813604b813e24c924e999a39a1fb91c20c189ba097a72d0c3c22a0a543074709475083c4e21164143281813e24c4077300854e37b8de208380762698a022818142152830628b89321ca88bd0c1c052300854e3788dee0838076269a3e627e8a020509296231830608d83ae36b857a3c243071538c023788dee0838076281806a2808142152893210ca3361ca850e1428ffe1bc83560c6428316b85aa707425374e8b9e16c9b69050c85e153814259e420f153967a0148e5239692b24a9a8aa050c20e0508a1d083d1620f3845501dcc021538de201a80523a4a45e01da0520838c862ed827ea0da66a094854e37b854a3788c860a0812e2ac805204d92fe81b85b90a0c22a2ac8a2e9cb8a2e08a805204b888a4b980323c2427f1b683ae5a69099083c22a300854e37b8de2217820e2a686da298420f1538c0237897c62a68a1e30b916101dc54e01d820e3008de23a4834ea2aa45e37b806a2ed827e08d885e48d8a9a9ed881230b8a8e1598efa210427f04086f25f18b25083c1361538c023788e9201d82529ed8b16917a7ce2ed8c861528dee01a967a014a76e083833e0c9827e0ec80621af8aa62a191d63f6427f153830604086f2150850e8d4823e929420f153806a014820e9fb85063ff8dae1bc420f300854e0e2820e09bca861af420f153820e09b8879083cc86153826e083a32aa50420f1e6820d09bceea477a0aa141420f3f6820d094c54e3008de2321a45e0148a8e31c8b36118879622940771538c02378a45e3a48dee0148a322928a3e3808c269ed8b3611884a2158832a1e1a9420e285661528f5d01ac06a9f09852469406b01aa9caaa2406b09b8cfa3de806a3958c020148aae01d8cd23988bb61ba883a0a089d29c5a19d01dc0763dea7da094426f01a8f7a3958c023a48076014a7daa77a5624978de23aaa45e9ed896a09b82535f18996094426f28c88a5094ca1e45841cf186a40e3cf8459052c23636b411b)) (q (ReplayFast.packedGroup 6 0x40290fa0688d362f241a32d0807a33c807e2d78be201c81061079b6624780f60998dde068880a381a0ca09ca4f20008c1234e8c7e208a30109cc85a012426701c855612d897a04482de024921e91a885e09c800234e8ba653940f701e807203d837e10740f703d885e0678df903dc0f601e8072000911641783f633882661a082ae4f081961178002131824611c837e33242af00083f601c807a44582661a08ce2107869e374881e0d48556091845e30742673d38a1e09988762698151099c00234f8a1e3d38266054892e248855e065426703c847a375839103dcb9a03d81070df807103dc07a2d580f60008b4e2e28b4201c841e33288c21ea8b9234e8152a5f8da231f911e84990f6041892e4804107306855611784c613093de3338ce63f186ba04140f701e8b4206780f656e841d03dc1aa03d870908cc5d690f41df2d8844d067c07a01c8dca36f841d01ec0720778566155885601e84ba06781aa0638c4501ed496077885601e911606a86d5077d4960269506160807a44581970638ce501ec07221a807a37e8dca36fa29101ee1b62fb886a01c878a1e087b637e854e37187768ef8a1e1858642065862901cc072077886a37e8ada01c81de2fb886a01e41e71fb8151077cada01c885e03d86321c4815201e95ba01c40f72178dba37e407b370892e12a40730c481e601c80f6077807a0d182321c48cde00089122cf86b22b697f289e881a2fd81ae5228b9222d42332b685760c441e701c80f6077807a0d18ada18c85762158c32099819219541df2c681a640640f701c8b0a391949618c407b01c800203d82ae0c481a6391878e19f80725fc881a2b685761c4807a054838212489222fd8fd200340f701c80962b692620448c329e5881a2a494aa08c845e0f182365128eb647e807b18c920901cc42606980f648b8ede116807a0778b1e01c8ada30c8cde1d7842600087da05480f239e80161d88ff295d94a216d909d03dd22e3b7845a01e81de2c780722b68c3295c80f63fb90a239f8b1e337800200587623fc94a221841df044825e0c484de15140f7235875d01cc002116807a1108bf63048ada30c8cde1c8875e2d4842601b82c604487120308b9231f911e4488afa3f890960bc80721ce8e2220687625bca46a0248b1e167a19a261407b2b6845a30c807a0548712109878e0448ede48b926203d8092093825e0c491725128cae151935a4958eb647e40f705480f21d78b1e03d85b621c40f72c7875e01b845a000a76a3f78fea8378fbe079a87e0778ff226181ba2d98e0616f8bf6934845e129912e397407b109878e02d80021d78b522b6845a30c8cde044879e19da46a024a3122c7a8ee03d8c6a3868912249807a21c49271d790a23fb88d7a26887339f876103dc06e1ce943a42890a63fb8fb203d82f119dcada1168c32044881a45a845e30292090aeca3a21c42af1ac83ee19d429f0a782ba0ab487733887a61a7409f02790651abc9be31387aa363463314e852214c841e18c92da57481a626f898a1ab885a217883e00084260fb809619d823208d861e21d895e539829a0e4487702c913a54b8f8508cc11208c8cad1abcdfa195c00210983ee9e5867518ce8aa287841e06989be262862a02e8dc200084260fb809619d858204494aa1378311179c926054455f53395062a180920e491ca03ca4a69b9815112aca1e003862a3c081925fc86150e3c45e155a8aa11793c215582ca5338dca36c8a1e15786322f4905605484aa044891a05f86150b2c92624a855e054402300886ad074cf163e1402334e8be22eb847230e400702e81d20e28422114800206b838e1ac89121e3867e02d8b3e0b28b96305959a1958fd20e08ae682f901e3fe90068568fae9428abe001802217585e6446898637da43e2c7813e898879e90e438f074838a114800235981a624741d30e28312025853a1cb950615d800220681ae4828fd24d6838106bcaba2fd8d662f740bb02e8dda0e28f8202580ba3768312042887606b885a0e381a626f898a19d8422151927e1af41af21d80ba3768dc20008daa34da79606b879e06981d121dc0ba3768dc20008daa34d86b2244878e2fd88769e5867e124847521dcdda2158bf11c4c6b22c5891111ec68a1ea8ce10e3c0ba21589260548a3e36a8a6211e8f922068dc20008dda34d838e1c48d4611d8b4e32a470f0fb8c3d074c6b21b1891e19d8b3e0fb89e906bc15284c893228f8a6221d8c123e481ae1ac867611ea6b641f83ee40741af57c88d6124867d02ec99a10780ba026810a33ea3360b58b8637981ae84c924e8ff89f61fcaa4e272878a08b81eaa1481d249b8e0690d41af107a3360008d3620685661088d4606b89121e3871e2bb867d06bc1ae1c389425df869d351c6b21b1891e5df867533ec38a266c41e1548566266809a84ca1f685d8015266c41e1548566266924e86da65e005499b27d87f226e899a10787561d4894a15485664e2a6628e191c254ea1f210785522878cfa) (ReplayFast.packedGroup 6 0x1e9a01123c7a21eb99fd11cc7ea11c815111ec7a21ea800911cdeaa68187a67a7443f3db8e721e88ad2a629c7d0fdc3922e9829a53943d3214a76d0f2c54e1598c423a7401b00585f61fa815267883f200643bf7f987aa7f142af0ab8015063c18e44543bb215a0d50e8e0026a287aa7f4439f7869fde0fe89410e5c9b6a88438f005838e0e587a673c83f278343975da80150e3d60a0054267005826646e82721e983fa783438319380150d6c43e19043573c48ef10d3c916054432f6098d162d185a227543230ed80110c2d88a50142fb01397325a89412411966d0bdc3d2069819a654426b09a81a60639ae109ad9720669a0d073c04e094814209a411b27e81f103ec1a60639ae503dc54e9bf40671738729013c96a3368396287804e15481ce01997065cb404f0738066287839659e972e19696a208d866e3b1973203d804e0c883ca07f82f60c2832e3f090b203e82fa0d381d6046a31e054411b28781ce5cb8ec65cc804e0c88396991a4725c2811a1718156331a5d235a434f0e5967a28781ce019972e2a3866e3b5a56e04f873284c85c69b7a6465c240fb2a3834e03990aa27b815203e88a50cbc6ce392a37d0c2c3ca28781ce019972e3b38ed60e5967a3e889e207681a61ee42f70f281fe0e58c02013832207380665cc86ce3928a1e5cb8ece3b5967a0bd832e3e889e28ac81da43587ba41680e6a00830a0e2432f07380660e58c02287967a5cb865a5a8866e3b38ed203d8f4e31c832e0d5929638f9ed10cbc39659e8a1e07380665cb8a8e27e865a5a8866e03d8e5a4f5812e51786bd0bec3963008f4e31c967a28781ce019972e2a389fa0f281fe19696a201383225cc86ce392866e3b180f60e2830aa00906246c8d6a3c3970a32d83be6168b360cb88a50bdc39630081ce0198a1e59e972e19696a208d866e3b480f60138f4e0be82fe0db8bb60bd89fa31c8356396a1be8cd8a8e27e8de27a386fe1be812e4b9435708d90da4a598b23788df2008a6290bdc3ca0e5967a28781ce019972e5cc8a9e19b8ece3b58fa225189e28ac81da43587ba04f90ee03c924e1de81a1073c2b60f240f74c192ce3d69311013c3963d3805d00cce1214040132c48b2a2c8845a00c929647d80120138c26944839a2558c2a0078c8a0738a5e2a186be03d8b122ca8b2211680324a591f60048c26944839a2558c2a0078c8a07381364bf8af617c40f747d80f6004426f6c8819a7ae41cf2ac8aa62ab927a937a4be0e587d21bc8a2d004c0322ca8b122c8845a32292962c081ce093825e09b801225582f62aca191004c35609b8b2a2c48b221168032322813604b929630a91f660592ee1c6893a00443571168c2a3098976073426f2c8801e073a43e116803209381363098c2a47d850e3ba92fe98a8b6d073c0322ca8b122c8845a322929630a91f60738a8609ba60a1f4800a0d4d0220699ad909bc1ce09b8b122ca8b2211680324a58a8628d813604b8c8a4a081720a2871a24e84f2004426f09b81cd0bdc042255a4a62aaa191073c04a08b822a1af803204d801e47d82f64bb81ce14142f700791f614381cf9f686f1013c08294491c100cd1f62ca8032013861203dc356142404f00791f603d40331168c2630a8b022c483a23be92fe2ca80420138032383a469007c45a309823600782f62a185a61af401f08d801e1b7845a30985a61658b022c48b2a05285d63038b22117929604d83522a38a86097a3860e58f860738502122958e09495820e79bfa06c81a64058b8e0eea0fe2bca07656443532c48b2a2c88b02052a01a4f542f71168c2630a8b122c083a23be8a5d007c45a3098a9204f835a01240132b6845a3098c2a47d800a06998a26279eb276c9c8275692fe01ba15e00492466ea801e3ee82f503dca1a03d42f30e582f10b2cf1e10182c90bccf8617f42cb3c783fe73d42c708d863d0abd9e20fe8e2e7ef427369f87a67f242671eb87a269883fa67742471fa815265887ae1e8995d077d1e613d41ab06a86c21a941af27887b906acfce1a386a5068e9da054419f06b8001045c4da32c41072829ebd01dc076674407b7a687aa7aa407327e9492486401701c83620054023045848d005c07a01c801600884ca0d4841e36c8555008c106008419706a9115041c072005884e36981de44593e6065402301c801601e841e36c95ba01e841e01c838e005884e0009116332824611c8b560fd8ce1005c07a01c80f6041841e005838e008819e12e8555005c07201e810610780f612ca33215592ca4f080160b28eca160402301c807a041841e03d838e068819e56e8072067855612d81120998022442964e3e14023067807201e841e15584b6452800209982de2b090822b180220e480f205489221fb91722718a5a08d8f4a532402301e8021099c0b209985ca34142672a1839203c8841067c07201e841e044854e06780ba49c8aa62a1892e15186ae05441a301e810610780720e38cf22d08be21b1891e19c8b5e3e4a4a2))) (q (q (ReplayFast.packedGroup 6 0x15880da02e8e6e03694924b9818239d845e0ab81a662a98b211d98490abd7d232997d5064c68e19582d615886420f8815101cc12e04f924e2e180a6810865616c82d601c81923e18aae39582ae24894921d242af01c81923e18e562ab898e04f924e2e180a6810865616c82d60ab87eb1fa85610abc0720648f86395812e10d845204f80a616c82d691e82ae0c48e76147c26a3c189a606681a63b69969064c072263821210d845204f842a142a37a064450b013855e24c851d064c072013898e084845204f892e0648002142893291e9ff1064cd6635c9fe66cba47a0649a8124bc072013821210d813e00389327aea47a03e9a1101cc072400450b14281926a28d7a69f450b6ce8d7a6c940732e180a604fa04216ca3864938212263a0920d3a47a9f68aa604b8436108845219582d6158899a06780721428e7696d450b3e6824e24b826a45389a645b894610b40730b5832639d8e6e142807298d499b02a80429f68aa6084812e10d84520b58996927845e16e832639d8e6e98d807209a899a269cd863b687271c9a5ed266c19a0699956659957e65a4997001a27a0c4498f029813e8a9493323e890658e977219996f5218c42e2188931262c6c20844977459842d0cdc336682496b1538211257c13e835448f0138d5e1ed443b10ea1da4b48dca0f2447311c84f5052c14a10b447312384711e0c97a1ea8d09176c5da1e0449b2dd8499251c52e14f938619695d524fc03a2508d5230d43931a386c20e449334eb86524ef400b1c6893a00248a322884f5176d06e17785da77548bb22e842d24bc052249c94a39b8071248c0522528e5601c41df077841d247c0d605d491b04f890244149173b685ae72249136c79b1634e9b19242c6ea1ad8d2e17a48ef2449ec61669e59239cdfe2399c0a16a9d1d235c086a5348bb1b6902522dc3ae10b45fb5028cc24e342af2ba893a185894e4b941df13d81de240880e17e426709982ae0e7438f020a94e00fa469006c01a0e384f522cc63205448a324083bd21dc87619a866e58648775c48662590487358b8cba586486310b97921969419210c42a378821120cc9aa27286fd208c8ee23f96f5207d4b63e1480f1a185de40b842d1fcca823e147ef21a84591fac64221e8151134c4d241a47e314b95c1096c42e59e865a09647db36d892a12a47d32a1883a2b3470f305870d1f3cd6e37982111e0c62e10b47074868705191c68e08445d319d864510bc42e0ac9652174a8aa1f645d31f387d208492a253087e21e09002420a7da4728f4e1a186ee5ab96aa4d991ae2f68ff602492a210b96028ac969e07a859216e96963348a1a17447e30ad842d1e6c59e1e647db10b82b61e047d30a6842d1f3c2b210b477720187751f2c6a6274411747681151e8c92a084442f4fa87a210b93fa4ea87ca9f68a864fa86661f393ee11a94b51f3d3ea4ff8a7a3188efe4f147cb1e893e91f1c06a08447c334082111eecc9208447b7a2a82111ebca1a00547a704fa0411e8c2be1e0478b25386fd1e0d6a20ac93f11dec552084464718c86fd0fdc94e22e4393185894e05442130e482b2084429325786da3cd42130a491e20fd877a5a992da4208392084973a20c93de5cd90525c74213888878a5be83f62a192da420868608495d21e8877a5a98ea647280921e0812e45391e2550970e4bc81ea19147a31de96a63a9883a8778ace3d3834e263970d084d2da0fd91ca024878a1e0812e45396fa0e49082478877a5a986e6059856e5ce81ea4f7970e5c78e4a41182121e7cf4e20ea0511e2c3f647280922a192da1de813e04c92064538016031a94e1e1c57652d47831de96a637eaa7610497351ded3de1de90020a4477b4b683f63d383920ad968a420895ea458686574973a280a0925cd936646c91b63f290ca1de96fa9c78576203970d1dece4a0fd91ca07592da4208686975970e8c7834d1ddc94e22c411f139811d1dacaaa228476741091691d8d7fa015475b26e97a91d5ca562e8475329097811c3cd661c340df0378bd111fc47e10c474f60a8bc51d2ca8e47c4747a92941d0aeca260ae473b00b8995091cbc2091401f0f1801d100c51a10045ff01385fd180c60200543bb02683b900dcb4a2d6402b00d80291cac79e24f47231e787651c2c79e1da41531fc81511bfc7e205446f31d581511b1c90a05446c324681511afc7ca05446bb1f381511acc74605446af1d381511a9c7c2054469f1ed81511a3cbfe05440ff03f81511a2c75205446831d2815119fc75a05446772f9815119cc7c6054465727d8151190c78a05446331e18151185ca0605445cb3d48aa1045c2da04545c719991e10efc3be69e45bf3028151167c92e0544583234a37515dc922054455f3b98001131d31600089120fb8689130c53a87441bf0dd89ae2b281be9ce88b205484c214c83ea4648a75130ca4e292989a62787a231e444b112801512ac04e3c0448f67887a21eb99dd11cde1a78387a6679407b1fa815211c848e) (ReplayFast.packedGroup 6 0x2c8a1216186ee17641174a0891d036c0da4bb957a0818175035c116035813ea6c804602b804e00886ba230800e1cc829e122872629c8162000882e42e90b638c91029568192258896e74a821a16a93b5064c72638a9681058cc6208486c237681820c48eda09a40d70ee8b06a6c800e03589c209781ce14040d7a6c80ae058825a0458046008869e19c819206088921b183ba04b84162c0817603582c61ba823618d91663cb86f90b1c62e0ba842d064c16206480ae058825a045804600886c60b1842e10586ea0bac2123cc829e0b9cc621c942c702b81620968236008869e0ee841618f862e294a4c2439425b058811601180ae00886be1ae8672215893a04b825a2aa8212227817642b842a1b49491058c11602b80221ae800e1b083ba0608b7e058824b15482f5058c5520c48d36058411701180ae00886be1ae800e04583ba2c08b062c38b3a2df867e0b1824a59e804e384924a37681a623b424b092a01a239424b01382e634d82ea3fa907a092909299ba0026a0867a84085d68018db239342e7748824b376845a092811238942c700380221ae86be02b804604583ba2df867e0b18b3a2c38b022bf86c21798d362ac812e205817e03682e61168e4e1758a6609286221b891fe4bf8d3221080ba2f591223f890720c3924a069aa56603430f0ba91a219e42e715481150b1cb0e604424b116861a3934117045813e24e41170ee800e0458b7e2c1804e14081ce8068e11045c02202b869e19c83ba2c3867e045812e1b492e5045cb0e2558a464bc839641a88bd011c02201186c22aa88522dd809a0eea3862528f2a0458b762148e76844411786d844600886f225280461b08aaa2148b761af86ba0038a8e045838a4bb822e864404702b80221ae869e2dd885224e8dca370809a0f481160608ab2321810a05f8046035931d045c04e03e40af003851600886be02b81161ae82e5045c0ae0b783b200886ba00385161af83b60e2824a045867e2dd84da0c38b7e096c51e0c441170b78115092c0ae00886ba1af800e145838a138824a09683ba2dd8f86210425b02680ae003851600886ba1af838a13684e209283ae0ec82de0f4830e210825a0c4424b02b841600886be00386ba0e280221ac82c624e800e1ae86be02b824a013869e13784da22f8a5232680f90b1c0221a280ae1af869e1ae8672003824a0b142e713783890b1c3b20ed82de0b98b360b1929e2ef42c70b782c50b9c54e0b7a6c21c142c70cc8561092c4be138838902bc00e21580ae14582490abe1b611640af14580ae003845a2dd8322215804e00886ba1dc80f902bc00e116a1b62dd80ae21580221af86ba0ab84f20e242af042845a0c8804e141986a036921a1dc8b267a59bf67eb9fba0b19ce902bc00e21580ae14583221168b761dc80b102bc00e21582e602b824b0ab845902bc2e6092800e215845e01380221af86ba15384d6132893a3468f8671b99f278c9ace753806e02b8add0b9c24a1a1804e145800e21580221af8322116850e141986a04b8b7686d80da48687727719c6e7919b9a78c82c716aa3b1092c24a1a185de10b8f363878ebe409800e215802219c82361658a4a3ad8516116850e141a67602692ee07282e5092c5de10b868609242af2dd8c55092cf3600380221af86ba145a6c20e2845a2ec8b760268249064c85624e416309a85ae47840f728a9179008c02200382ae04f8c520b181922a380f608d812e0788b062c388c62df845a0eb804a2a3845a813809a2528aaa34d804e07a921a61391e21e4816289d8e12249a6b1058ca521d58f7a16186fa47740f70b1802204f8c520ab800e026812e0788b022c388c61168e4e0a3809a340830281380f62a3894a10b8aaa34d804a25c81ea48691e20588f06196915a0c44303295822e60542c715482af008813e2ba402b16b8501008c0222dd8852810872227c8029008c0222df81e302687a5008c022064c09a04f8709008c13e014a7da27ca0e2028a0422c1819207887de08481ea2528aa6003974a04b824e0e6a42a61385860aba69a98a8022145842e06a86f60cb8f324e187261d38c6232f963d0abc7920b1862e29484d222f98168959491078cdda90a4193a2aa7da0038856026870a27ca0422dfa0e290a926204b921a07aa04e0648e6e3e54193498812e1f7984e0848b069b08d2206782121c9819207881a61619249078c6660cd891603c82267b441934e1852e0cd80f222140a7031817d01cc67622c403b24f803a35f8d5a2f7400f0298b8616c82d68e1813e493a042114842210d812e01c8d3659e868e064879a1d58df291e86c20138842195856203ea27a0ab80420138842630800e7b59eca7719d6252481e22cf8c162e58baa44890fa443901e31d845e19681829eb842e08a8dad0abc1a66a299f26a0870e67440fb03e8f7d064c1922e180a604fa04201c877e0b5812e0c0419301ca8aa2e180a604fa04201c868e04b8436114924e19585b20b5819291e869e1b08d36)) (q (ReplayFast.packedGroup 6 0x78a1a000810604e80be074845e1628e4613183421c98b3e0838c66a5b821202aa94e179410700787ad027c01e1eb857604e813202f885e498a94e031914e007885e24a821210b821a1c940431b99081007c01e0db801e08d813a02f885e20f885a1628ede48baa0689d861e3ac810602785fe0bc831a39ba94e010811a21e409f02f81d208d892a243a94e03380c6144835e2808101007c236217885602f81d2005809e1098ede48b82ca007aa063ac8eb604187aa030926247e410702f85e615d82f1027c13a02f885e49881d22608e460cf885a02f885e21581d211781e2084810615d809e26789ae079410714e8106090cc661c941e3005967a19b8725027c04e08d804a4d582120788f862a2809d078c0162068726319a66e4129fd28259d9d063c65e1c940bf0d8885e02f81d2153822e41582120638f861b7842e08687261b99479063c0be04e81d2153822e415a51a21691d215d890e2b1a7da0908236078aa06135835e33981020634243074854e084842e086872608a8466a8185922ca8b31078c0be466a7da074854e08b905624382120a487260c181e221c40bf02f822f3d38227400804d086cc6610440bf08680be07484b612f854e2a482269f68c9a2928a5a4de422708680be07484b60b7854e0848f864208a1a11a8725086c85e02f81d20b783c6215821a4a78e662b5421b07480be15384be12da51a08682de3e18ac60898e96292813a420890e15d8212040801621d87260c181e257f962e23393ad089c23628aaa05086c23607483c222ba7c626caa0502fc1d2153821202f872614081e319b8469074c1d21558dca24a8dda01382560d881d3078821a0b581d1086c096078c58a04481e1074c3d646a821a00591ce18088560908a32074822e19a8382084842e08d824a0fe9856a818eb2089890e34a95fa76f424b086860221580160908a3208b821247398b2a818eb2089890e34a95fa7b34243215853a0fa8406084822e78441d3215821a18091ce0058a3208b81d20908aa615daa0603c823627f4243473801601387163e18aaea81823608a897d08bc92a179804e1ea871637384c5074c85628c821a1808016074857603c87aa27f8bea13141d3084804e1c58f860748eb23c6842e422865e20395d676f9dba1298d3a74f834613142270138f861c5421b04c836e078420f000878e0fb8699078c76616241c31e08d49064c6da090aa2e0a540233a3802105dc61617441632688aae26e8f8622286fd040c87aa53400b145800903dd02224440e3460806b37b8211008ce86985400b01a800a141801200884321f3402304f809a8a9400b0028012008809a257400b0048022002813e07887d619587ce10ca5120148561002c06a2a38012008800e0c8838a002845a1fb81e2195868e617400b0048022139813e07883f61a38572002871a0d4406b026812e0b68012008813e835806a0c9921901ac012008813e83581e219582da0c98749008cb762da87cd004c00e00886721ae869e1af804615d859e0d3821201a80120388ac204b80f6058926211690ae0f3809a0eb828e9b0838a470839a136804a17a81c24338101058c51601a40f701a8516003806a00480f600886be1ae838903dc4ca08340e3008804619ca051004c02201185762dd806a003a1b610c844690a80121dc406b00880462a1806a19c953d01ac02219c80462a1a1de04b8aa61a7806a47280a2014928203d406b038806a00880460d3859e15d81629f68d29036cae293e80d9058c1820848726036829a4e4822617e9b31038c06a00886720118a8604b859e084834e15d8aa600380e29a884460abaa3e08b824e993822a1ad86ea16385421c980da04ac29a4eb40db52794d692694d901ac02219c80462a1812e0d3859e15d8aa61ae800e01a80e211180d9038c236a8fa1b5036cb7610ba6a20ab894a864822a0608312194872501ac02219c80462a1a1de04b859e084834e15d8aa61af86ba003806a04a845a03680e242b870217a9012242822a0f740e348e8d2a38d82363c5a62a0ee40db265819d01aca2a01a40d7194845501ac022011859e19c812e084834e15d86be1a786ba003806a02b80d603682b258440db060853e0ac82a64d1932e9388cc24349b2a65b9ab62f3902a8e2870202d84ad035ca86877812e0848aa634a9512223848221389363c5842e297a0ca0b98f3102bc2b2121406b47280a22a1a1de0148e6e4b9404700880d61ac868a02b800e011823608b824e08a86ea15f86b6844854239d8501011c0d6014812e003802219c86ba1a786be02b80461a286f21ac8a8e252804e036806a2aa86c245182124c79282158804a0388f9a0e2a56614684163e1876a1fea87a0a7872629e81628bf800242d866645782a288d918612785ae6cd406b24e855201a967a116838a0c5884239d824a09a85ae0c440db04b80da24e817e154a6e9036c12e01481162a3894a0138aaa2248a5e036838a105840e4c78e5639b8e6a3948eba) (ReplayFast.packedGroup 6 0x1978166255822a2a48ab215d818e06ca3363db418f148803a1598022007881a1f384c600084fa0fb820e0988ce1034c1662558ab22a4803a159801e027963217c830e03485921398421034c0220078a5221285864d687cd018c13a048810e14c81320f891c2018895606c81322a480d20538ab215d8191053c2aa0ad933d034c01e034412314c85220ad938d043c12223f810e066801e019803a41d8c45048c01e00e80ce04385321e8970a236819a31197e604883fe0d09aad048c53200e87a214895ce00781322a4804e6c88c465f884060fa859e6c69ac6078884a0b98559043c0c604ea94d033c532148803a1e880ce04e810e57391320f5410f2a4803a159801e20185da108895204e80ce0cc8aaa04c87a201388fe44c83d60eb85460b98359019c03a1e8806604840cf0078a9200e85660cc87a201383e625383fa0434067007803a15980662a487a201388fe03388060f9894e0fd8332043c2e645840cf01988de0af9711019c01e00e87a21c9947a0198a921598ab2627871e008807a04c80ce0278546034c36e3db40cf1938826167406714c887d00ec53a0198902007803a44180960d5811200887ce132935e4d681920909ead019c01e008803a1f3806602680ce044935e4d684ca0648242033801e008803a1f3811213280664d687764d784ea1108846219855e14e98b27ab98ae7579e8e16488e279785c259f866a59940cf00e8742019c01e008803a157853a0198356238818e2538875019c03a007853a008807a0208b2e1f39262044935e13284ea143806601881c63834067007802201e80d2063403b14e8022007886a01e810e0348066007853a008886a01e810e03380c600ea332117857e0f389021308ad27ad9c827a69ada75685ae01fa4a283ea8cd043c01e14e802221a807a020803a0448482018a94e21a80220078066008801e255803a0c98c2e21b845626e894e11f84760a885ce1e1804e038403b007853a008886a01e808221b8482115803a35d843e3be91523db8e72494818e190894e10b8f16043814e3e2418f008801e019c6161bf403b007853a008886a01e8082212886e111848211584d61368b7a0ae81be1aa803a165822a063402304f837e019802200783720e1891a116910600588e2188406704f87a20088e460df8e8617f402300887ba0958e46084402304f8066187802201381060df83723dd40230078021019ce860198b62092844e04f424b49780662ab8a925218a5a0f1813d019cb620b687ba095824a0c082120db8016019829613842f77b7860e3b69ed50b2caa62ab81050a5c2f61e8804e00783760a5836a0b2813e12b87150ddc2f61e8804e00785a608487ba04c83aa0dd844a191436b1e8804e007829604f935e1c542f71e8804e095896a0bd836a162813d084c2121ee462300786224d6877621d462300783e621d461f2d88579007c01e04f45bf16f861b19081e5175c5d6218442f34d8eed064c19210b42131f68211182cd363c9460734da37917ecd362ba45e734d87dd06fcd3606f43930e48211177cd3624e45db9b68211174cd36326455734d8555173cd3620745b334d87f1126cd3612645a722282110f2c3ca08441ab17581a90bec5d60be459f1758609015c05610b42930a4842d165d2d610b459389d842d02ec0ba0844567159821112ac4aa084458f17588810a0c42e0a08211017c05e084427f10b827e084458b1758605161c5a610b457f34d87e515ecd365b245771758cad154c5d6286454f34d8c9d150c5d61ad451f1d8842d146c5d660b451334d8759143d1de10b45071b7842d139d26a08444e3567842d0eac5d60ea44df45b842d11bcd3611b44db34d934d135cd364fd44d31758ea1132c5d650544af175951d016c5d601644a734d8df9127d3d610b448b4dc842d121c5ce10b444f34d844d120cd364214477419842d11ad13610b445734d94f1111cd3652c443334d986510ac5d6aa7442734d9555108d2be08444131758745103cd36a8f43fb52682110fdd48e08443df34da1910f5e2ee08443d317588350f3cd3687643c734d94650f0d28e08443bb34da8fd0edcd3684743b3488842d0ebe2ea08443973cd842d0e2cd3699c438334da64d0d7cd369964353175a6990d1cd36822433f883842d0cdcca210b433354982110c9c5d682a431b569842d0c5cd3634a430f15e842d0c1ceb210b430332082110bdcdd208442f337182110bacd9e08442e736582110b6cd9208442cb33a82110b1cc0208442af33d82110a8cd36347429737a8211096cc8e084425736f8211092cdb6084423718f842d078c23610b41d3175857d046c5d62bd410734d8f8502fc5d61bd40ab17586ed027c6da10b403f99b863900bc03e00ba94d007c106027804e04e813202f885e49881d2007822a0a3aa12382871640c8f85007c01e041809e04e813202f885e498883e216885607480aa505951e4ee93762c88ede48ba0f232b92fe470830220483e247f872902ac85e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f180d21ed97320068132478805e04d812e03487b65c2804603992ce5bd80a6385808a013972e018971a27881da8ce8fe643590ea4318faa389858242a8319018c01a1ed8132034970a01796f6029804e2a38e3e59b806245095ce22e81226319551018d1e21ed80d201c405f00680d21ed96f65cb8c6e01180a6385804e478866e98e80024678b722a690c230a8c22490970a01d80fd011c0d21ed972e01880a60118e76017404703487b6573966e006804602991e21ed80d21f197325cb96f6022804e07f8e4a450aa821b3970a46c8e760e48fca418862a27ba392087404701189fa03487b64b3808a03c864602e8561011c0a639d801a03487b65cb808a5c691e28ac90d643187c65cc96f6013805e57385825c2839220880f21cd9a7a0119a65033c68602787f64d940a7478801a02280d21ed80f6029971a4b396f65cb804e8ac8e2a3f990ea38c8faa465a63a1de966e0a6911253880e603c80ce0b1839209a80ba04b817d04cc0d21ed86ca02240a703487b603d92ce5cb808a2a380a603980f2195918e19191e20198012054864215841230038281029e596561801a25c91e207a81ee2a3894a03487b603d92ce5bd972e022829a5388ab208a810e003808e04ba95a613914e16e80a6492410f0068c6e19b953a00040ff262832903dc2b602240d30ac8089030c12e4b989560e640bb18583e203d408b1ed82c603480fe022810e04b861681680c20e480ba05f80f719085be011815102ec0c20b180fe022a05a08a828a043805201780ce13c85d602e40c303480fe022822a0a2810e01480c20f888a60af801a1a180f60309406506940e23d89da3d58e4a4f2410f00691e2014808a00580821cea46903fd1e2014808a081820a0e680160208612014808a08282060e691e203d80c201380fe1a182be006940650693ca3a68c6e19b94424d94017008801619b941903fc05247b40d303082be00691e203089e623f80f6022804e03494065068a9643f910240f82c250380fe385958658c93ca1a1936503fc01a3fd941a50180c203491e201480f6022804e8ada18a033938eaa093c903dc0f61f1941d03dc2be03040cf09f82fe0a040c31ed80c21f19471030c01a1ed93da50f946e29e941228891ae42d80ce030900e5138e161ff88d2478a40a5168a8e27e87b1030c01a1ed943e013946e3a694124f68a2246b8ff68d780f60308a7a033900e385a596516a40a47840f701387b651b94124f68a2246f908e1a8939a149a2ca47840df22a81a620240d30068a6e29a96fd033c7b6171946d030c7c2002408b1eda569013c7b60134077006838d01cc7c60be406b006a709019c66e005406341d801500ec01a0c240231988015007c6961a484124379519006c13e00e837a019803a006896a008801e13d868201a807201884b612f857a08b811233584a2174922a0378d42353a001018c06a019801e00884f61cc806221a819501cc066007802213d86ae1a085ee01c406b0078066008949613d406700e801a25a80220078902019836601a84ba12f843a03d406b00e80660d98022007806a525826501ac01e006803a019836625a902208b806a008886a21b88a209185ce13381dd01ac03a019836600582d6006896a240802200780760e7886a21b822e02588a2173aa1201a407700e80660d9801a25a8902008801e12e90226c5406700e801a25a8902008801e019991e250992217d9d0208b840a7f99fde16c847e21b832611d406b00687261978505019c03a007801a019837a11e406700e801a25a8902018806a08b806501ac03a00684be25a80220078c9601d8f45019c03a006896a240806201a806501dcc2e126406b00e801a12f84b625a8902008801e044886621a922a17388ae8b0406700e801a01884b212d84ba25a845e0079cee64399126c49f92764840a9289fbe3fe8c2e15f84ae11fa1167f09f0e16b85c20b4406300786d621a9cee78283f2325401b00e855600783ca0de803a15587a20138566008801e13d801a11c82660ce82ea0bc83be01d9fd623f8492aac403b019803a1598022007806201a90762b4406b014801e00e856600881322a487a202280c209683020f481e2034806a058817603340d3022803a04c80c20f481e2410830209680520188a921e8804e0b982ae63080cf21283b1030c08a007803a1598022018807a019881a1f384420db80c23c791e219b875e40e878d022c01e00e8566008806201e808a0db8459022c03a1598022007806201e808a00e830209680520188a9201985661e88022007881a12a8efa39c8f6e0b9884a033865e07881760ec40cf337875e2fe8bf5018c03a1e8801e14c80620b582de49892ce12a8f6e0b988fe23783e64b04063019803a1598022007806241d841d018c53200e87a201894121b280ce043803a0078566008883281640cf043853200e87a201883e204c80fe14895ce033817a034aa120be91e1018c13a04381220188066033801e04c80c605e80d2) (ReplayFast.packedGroup 6 0x8d1803e01fa21605ea7da82483ba0248a2a8d18e6e3a28f4e43c89d20ed86a602cc51609a831238a859a5c994de080966901fce6e3a28e862a1805242091ca024a09228a807e43c81f258da34688589d2071823e0ed817e22e83ba14584f219686a6001407f08aa596043808d01ed6368d1a21605f403f9f68f4e58b812a52b95fe01490823a6819229e81de392833a098938658680ce15b40370d081ea00cc66e000402b089803e00a8342000866e140402b00f806e02c80320aa802900cc0b200f806e00c802b000a01200a9d2d00cc06e01e80b203580327f68cfe00a9cfd00cc06e01e80b203580e209082ae00d9d2204f9d12026807e806803101fdd3a09487966da403701b807a02c80d603282ae00d807e0bb8fee42880fe1cf895a03e825e270803103fc13603d80faa53a216031809a09b40fb1408e12073a0ca31640cb01e80b201b80ca038c60e7b7802a72540cb03280d72dd801209980e1032c24201b838a02681a66a49a66671862a16b8192587a8e61cd81a102cc06e01e803e003a336a39836e0e881a100fc06e312807a00f813a05b80b2032a0520f040cb01b807a312803e02c8c4a00f813a05b81ea00481fe0bd837aa3981e502cc616312813a05b90020f0409b900a58e0f0865501ec06e01e8c4a07a81de0df82f6058816e0048372116824206483aa22d865a40d8b9e8818cfd01ec50201b807a80486260b182ae0b68b6230b80b101ec06e02682c60ab82da2d88c2e02c8a16264a3363848b9e83285b60c089de08c807902cc052196814a8068372050409b00085ae0dc9d2d01ee01a25d406f01b82aa032807a01b80d639f8e760269522400a1420ae80b203e905621392ca140836a11784b216a97c9026c05239f8e763a08e3e95d8a8e02683c6400874a01280b219081e2154801205440cb0de806d01ece76035806e0d880ca01e40fb0468389032c342415811202483b501ec25601b80d639f8e760de838a400811901bc0d639f8e7601b83422dc8266038801201e80b72dc81be30a8c269ff92fe204407b0d598c101bc0d639f8e7602d806e01e8012032406f100806e725407b39f8e7601e80cba0483cd01ece8239d8e7e39a80d602d845a21091f601e811203280fa03fa7da0eb40fb04d805239a8e821d48e7639f80fa2108aaa225925a84290f23d0850103ed8be64b81fe64f40cb0148afe301a7fe95d921a40080ca22583ad01ec1360448842014807a03e84ee0ca83ca045a5ae30140b7520800e39d8e7e0db80d601e9002520811901ec07a02d84f604f816209c411b0f082c9035ce7608940bf004809a0ed40b70ef84f501bc60e0d0840a7b5402301b802202d80bd01bc64a01b8023008821e0de898501bc64a01b80bf090898501bc5169f6806e02dc1e202d8306105823502dc51640080be0788e760d880b63d940bf0788a862a98052472812e28a8136382928252d8e6e9fa8a0208fa3bd02dc37e145831e1be84de0cb9efe39d841a7c2848e7c040af00080ae077872501bc3d202f81aa192837a0d8837e0d2897a2d18d4a344806e2d28b9602da4c62b78a7e0a9830e04681b254682ae03543d301480aa420427f872827d0b2c3ae004894e06840470b28045086c21a01140db1828045006c04600680d9035c0d601140af00680ad0f3c01a14280450f2c01a18180450f1c01a81043c300685fa01143bb011801a17943b7006a4690ecc01a4e243af011801a17743ab011801a1f8439f00687090e4c556011438f15780450e2c8a2011438717380450e0c01a2e080450a7c01a0a7400700180450ddc462011436b3498045067c19e0114367011801a153435f23a80450d6c512011435755980450d1c046006846d0d0c01a12980450cec5ca011427709d80450ccc01a10c80450cac4260114327011801aa9e431b57180450c5c046006840d0c3c52a011430b57e80450c0c04600683dd0bfd15601142f34db80450bac01a49342e70ee80450b6c01a0ed80450b4c5ea01142c7011801a0e242c33e980450aec01a99742af006838201142ab006835e01142a392680450a5c346011428b0068fd90a0cd8a011427f88d8045099c046006a4a9098d562011425b8d88045095c01a3e6424b0c58045091c53a011424314f8045087c536011421332f8045083cc5e011420731a804507fcd6601141eb3198045077cc6201141bf006a16601141b300694f5066c01a5c04197006943d064c01a585418f00694d505dc01a598416700696f5058cd72011413f35f804504ecd62011413323c8045048c8fa0114107241804503fc2a201140f72408045034c01a5bf40bb0069405029c01a511408b330804501dc52e01140630418045017c01a570404f00680461298549011c08a0ad80d21ed91e201180625c6404703487b602286ca00680a638f8a8e017813604b804e2aa804603487b64b3928201ca56e1ef80120f0407307a984d018c01a02280d21ed804603996f60298e168ce90ea3ea911259b404f)) (q (ReplayFast.packedGroup 6 0x12c0460d38039011e09200ec00a00182be23240370a98009008c702002401b0018725002c03a2808d0e00c801a00ea7da00280225cf81de57692ea280839201282a25c5803653b91ca016802a04b945e5c94037006803600e402b01191c9008c00a00a8516012802221f402b012801a9f6802a008973d00ac00a006a7da4ba8a022a1900252d812e004804e53b822a11991ca00a8f09013c01a00de7da0a6941d002c0061c98032002a7da013972e04c962a0d9804a48c86e68e3aa120eb81d258c80960b3400b002801a01a400b006973e0029726507822e015400b00c8a022a18aa62ad801a5cf81de013804a00d962e19680029d5826600280b6965404f08b801a013806201ad62e006973e012865a0dd406300c801a013973e07795da0128aa62a18a0250780625c9894a58b865a096800246282ae146a7560d1818610a8266088822a062854207e94ed018c04e006941e5cf80570128fe658b404f9f6803b00e8006209404700c81d60d78045012c04a9f6805600e404b00c805600d8052078801a5cc962e5cf8a86280900252d81de507804a04b88c200481360a694ee0a4802a01e97262ee834d00dc01a013a7da58b80365cf404f013972d015c01a01582b650740570158486024825e147814d015c056053403b001972d006c03a0069419017c15200481e500ecef6017822a00e8a8652d91ca024806a0a4806201f806e011831a092808e04b8012382a88616f817d023c3420c98246020c3927b3406f017803a01a829201f806247296322a18ab203c806e816823a26d89ce08280820e683420e48126180407f00c92e2499833a4a4406f2a194b681491ca01483ba05a809204283b62268e6e030406300e805e01a82922a194b608a89aa2b180620a1406b00e805e01b806a011817203ca05a26a8172816820a27389ca26d823a01191ca0248a862ac808201f85ba0e6815e0448342552860101fc2e20b791ea0e09a2200085e267a406b3bd822e01f806a163962901fd666411961901bc05e00e91ca58c8ef602a406300c8ef600e8a8652d805e04280be0b991ca08ba05290a883a0ee80f205a88d66a39a660848736572403b00c806e0778ef608b8062017808e01f82b600e408f01b822e0ad803259b95ce01daa82084827d01fc032048848a027833e0eb83960569ff20d0827901bc2b65cb406b0bc8031019c3ba52d405f0a6801a53a404f00d9621011c34e1f4403b0be962100cc00603480060ac80a500ad45e3998099008c342086401f186817d001c01a0078cee00a8e862a1801a0138e8a0088e6e011805204b813600c9082472963615a8ace28aa21608f89d20ee817e14586a60a484f2194800500cc01a00793320ac8019008c02a3a2801a013806e9008012007802a39b80520238572a1e401f00a8e6e006804e01b801e2a3a5960048386006804e00a8e6e0078e8a01ba5969f680461998e86561801200880520aa808e00081de0a740232a3838e0938315007c02a3a2805200a801a013803228a86660118f4e01b8e86017a7da0078022020803a1f24023014802a3d3801a013866600c8e8601b8046017a7da0078a2a00889d204d90f1008c01204da2162a18a2a090805201b81f247081c600880660d386320a5806a037831206785a21cb875d01ac1f20aa80ae1198079019c9ca09083ba1c4889a0aaa05a02b401f2a18012472804a1278136470801e1d4861a3ff81c1017ca2a01483c20eb811a253887a274803a0e681ca0db8f6500ec08643c4033006806e0afa09200c81220ac819500ce0920af83da0ac9459006c02a0118f4e01b801a0188e863a28e6e017803a13f971a38a81660488a7a0cc8032019806a0f083ae046894e039941228a89d207681f606b406b38a8166048833200c8d567f0865a1cd83361e295ce0b0970900ec01a0178166048806e00a8e863a28e6e13f833200c80460148039017c06e00a801a3a18e8a39b84fe011805204182b602e81de00c805e00ec94a965958607b801200e87e9017c02a3d3801a13f82b602e805e50340670baa1b600080d619b8011017ce2a0778132956a59a44040330d0803100fc0a20e7403b01a83c62e180d5006c01a02ea7da066802a00f8f4e00e805e019829a063406702e8292411817500ec01a02ea7da066806e00a804600f8e6e3a28f4e01482120a6818e420a09228a8686019a7a696391ae2f68039006c0b201b802a011803e01fa7da39b8e8a3d3a09228a806696380ca0d3818200682760929b3e0bf876d032c1de60e8a0d019c0ce004834e020806502cc02a011803e39b8e8a032a09228a834e020806600480b1020c08204040b301ba58e032a0920d3802a011803e01fa7da39b8e8a2a18f4e02c865a134829a507821650340b30198a2a127809243c823e02c40d700080d67fb40cb01b802a00fa7da2a180ca96580ce0e140d716b9d05033c3ba00486ba01940cb077806e00a804600f8a86032804a078865a00082ae8cd89c23d940cb) (ReplayFast.packedGroup 4 0x920801610d8cde0039dad005c0967158b56003c5d60e9400b028803a47280920018072016812e00b8015001c01a007800a00e80060128052003401f002803a001801a08a91ca0a4802204b9632021836638286e6031836e020400f472812ea218495002c00e00280130158061002c056003804200e800a20e8006012806e0288036055808a47280b61f4812e1258bc2004801d010c79e00e400f0038022006403700d8069008c006119812e04d805216e400f003803a20e80060d9832204b802201782da116813601040230038022190803a02082920064083012803a2a98a8600183220d9839a0a2813604b835206f845a010c28e00640230d9804200e400f00e883a2a1a1de020800600382d600e883a2a1804a9f68e86017861a26b813611491c20d6819e015802200685d602782d1010c042006408310d800700683420258002154824601283b200e8a86420883a11a829287780da02080060c24033259803102dc28200c40b31cd803102bc80200c40ab29c8031029c00648340a30019211002c242002409b0838031025c20600c408f20a803101fc006485407b001946101bc006514406b0019351018c0064e8405b00193bd015c2b2002404f1988009))) (q (ReplayFast.packedGroup 2 0x194b60ee805215b400b0028011000c0960d0804e000400b001803a2a18066006805602880a601f803a472809258c81d62a1822a2ac807600180f6011800a00f807a02a802a02c8032025809a438812e3ed90be6138e0a02381ba255814622480ae06d811e03a80ee0098f9e4058fee) (ReplayFast.packedGroup 0 0x600080560164007006800a00e8a86))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z578:=zu 11 0 [9,15,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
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
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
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
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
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
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  intro h8 h16 h70 h78 h84 h90 h92 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u92 (R u84 (zu 27 1 [26,19,59] (by decide)) 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 (zu 27 1 [31,19,59] (by decide)) 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 (zu 27 1 [19,11,59] (by decide)) 84) 92) 124)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35070 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 3 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1108,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u76 76) u96 96),Z1108,Z1108⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,63] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u124 (R u84 Z2672 84) 124),(zp false [9,39,57] [] 0 0 (by decide)),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(zb 47 1 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1195,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1195,Z1195⟩,⟨(R u8 Z2068 8),(zp false [29,63] [40] 1 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2823,(zp false [17,39,51] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1496,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1496,Z1496⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [3,23,39] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z925 84),(zp true [47,55] [32] 0 1 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u16 Z1628 16),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3234,(zp false [24,30,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1136,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1136,Z1136⟩,⟨Z1975,(zp false [17,63] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 53 5 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1223 u20 20),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2101 u72 72),(zp false [53,63] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,(zp false [18,20,29] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1518,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1518,Z1518⟩,⟨bk109.2.1.1.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,54,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u84 Z1018 84),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1756,(zp true [35,37,38] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(zp false [9,17,18] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3261,(zp false [29,33,39] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 31 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1157,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1157,Z1157⟩,⟨Z2020,(zp false [20,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2763,(zp false [17,23,39] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R Z350 u72 72),(m.conC 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2204,(zp false [3,9,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2860,(zp false [18,29,53] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨Z767,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z767,Z767⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u91 91) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u84 Z1034 84),(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨bk107.1.1.2.1.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,20,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨(R u124 Z3307 124),(zp false [29,53,57] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 37 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1179,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1179,Z1179⟩,⟨Z2049,(zp false [23,63] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2797,(zp false [17,29,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [47] [16,32] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1371,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2880,(zp false [20,23,57] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z830,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z830,Z830⟩,⟨Z1587,(zp true [28,47,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2475,(zp false [6,20,29] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3160,(zp false [23,51,54] [] 0 0 (by decide)),Z3160,Z3160⟩⟩,⟨⟨Z1082,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1082,Z1082⟩,⟨Z1870,(zp false [3,29] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨Z2628,(zp false [9,24,39] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3432,(zp false [33,39,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1122,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u96 96),Z1122,Z1122⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 48 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1199,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z2078,(zp false [33,39] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2831,(zp false [17,39,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z567,(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),Z567,Z567⟩,⟨Z1500,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1500,Z1500⟩,⟨bk45.2.1.1.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2942,(zp false [20,33,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z957 u20 20),(zp true [47,62] [16] 1 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1639 16),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3238,(zp false [24,33,54] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 25 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1981,(zp false [20,23] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2742,(zp false [17,20,30] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 3 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1240 84),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,6,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2847,(zp false [18,23,24] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1523,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u91 91) u96 96),Z1523,Z1523⟩,⟨bk109.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [23,24,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1771,(zp true [35,47,55] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3266,(zp false [29,33,57] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 11 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1161,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z2026,(zp false [23,29] [46] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2773,(zp false [17,23,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z359 8),(m.conC 7 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1312,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2867,(zp false [18,33,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [26,31] [16] 1 0 (by decide)) u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1575,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,57,63] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3099 124),(zp false [23,30,54] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1044,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3320,(zp false [30,33,39] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1183,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1183,Z1183⟩,⟨(R u8 Z2053 8),(zp false [24,57] [46] 0 1 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2810,(zp false [17,30,33] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z455,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),Z455,Z455⟩,⟨(R Z1385 u28 28),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2241 107),(zp false [3,18,63] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2884,(zp false [20,24,53] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1591,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨(R Z2484 u80 80),(zp false [6,23,24] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3173,(zp false [23,53,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1090,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),Z1090,Z1090⟩,⟨Z1877,(zp false [3,53] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2652 u20 20) u60 60),(zp false [9,24,63] [] 0 0 (by decide)),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3439,(zp false [33,53,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 21 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u70 Z1127 70),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1960,(zp false [17,29] [46] 0 1 (by decide)),Z1960,Z1960⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 51 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u8 Z1204 8),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2086,(zp false [39,51] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2835,(zp false [17,51,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z618,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z618,Z618⟩,⟨Z1507,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1507,Z1507⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z2956,(zp false [20,39,54] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z962,(zp true [55,62] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [6,39,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3244,(zp false [24,57,63] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1149,Z1149⟩,⟨Z1986,(zp false [20,29] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2748,(zp false [17,20,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z342,(zb 55 3 (by decide)),Z342,Z342⟩,⟨Z1258,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1258,Z1258⟩,⟨Z2176,(zp false [3,6,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2852,(zp false [18,23,63] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u96 96),Z1530,Z1530⟩,⟨Z2329,(zp false [3,33,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,24,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1776,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1776,Z1776⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3273,(zp false [29,39,54] [] 0 0 (by decide)),Z3273,Z3273⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1165,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1165,Z1165⟩,⟨Z2035,(zp false [23,39] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R Z2782 u126 126),(zp false [17,24,39] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z363 8),(zb 61 5 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1316,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1316,Z1316⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2872,(zp false [20,23,24] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1579,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1065,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u126 126),Z1065,Z1065⟩,⟨Z1849,(zp true [47,55,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3328,(zp false [30,39,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1187,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨(R u8 Z2059 8),(zp false [29,39] [40] 1 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,(zp false [17,30,54] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1471,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2888,(zp false [20,29,39] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1614,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1614,Z1614⟩,⟨bk49.1.1.1.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3180,(zp false [24,29,30] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1095,(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91) u126 126),Z1095,Z1095⟩,⟨Z1884,(zp false [6,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u84 Z2661 84),(zp false [9,29,51] [] 0 0 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3489,(zp false [39,51,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u70 Z1131 70),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1967 u6 6),(zp false [17,53] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.2.1.1,(zp false [17,18,33] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 53 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1215 8),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2097 u72 72),(zp false [51,63] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2839,(zp false [17,54,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1514,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1514,Z1514⟩,⟨bk109.2.1.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2971,(zp false [20,51,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z981,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z981,Z981⟩,⟨Z1731,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3252,(zp false [29,30,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1153,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1990,(zp false [20,51] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2755,(zp false [17,23,24] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨Z346,(zb 57 2 (by decide)),Z346,Z346⟩,⟨Z1278,(zp true [21,37,47] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2196,(zp false [3,6,57] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z2856,(zp false [18,29,30] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z732 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1540 u14 14),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u91 91) u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1781,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3280,(zp false [29,51,54] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 37 0 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1175,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1175,Z1175⟩,⟨Z2044,(zp false [23,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R Z2786 u126 126),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 62 2 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1326,(zp true [22,28,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2876,(zp false [20,23,39] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [28,62] [16] 1 0 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1583,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1071,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1071,Z1071⟩,⟨Z1859,(zp false [3,20] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3359,(zp false [30,53,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 42 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1191,(zp true [14,37,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2063,(zp false [29,53] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2819,(zp false [17,33,51] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1489,(zp true [22,47,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2892,(zp false [20,29,57] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R Z907 u20 20),(zp true [38,62] [16] 1 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3184,(zp false [24,29,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1100,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1100,Z1100⟩,⟨Z1888,(zp false [9,23] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u84 Z2667 84),(zp false [9,30,57] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3496,(zp false [39,53,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1110,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u76 76) u96 96),Z1110,Z1110⟩,⟨bk109.1.1.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u84 Z2673 84),(zp false [9,39,63] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1196,(zp true [14,41,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R u8 Z2069 8),(zp false [29,63] [46] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2827,(zp false [17,39,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,55] [32] 0 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1497,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1497,Z1497⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,23,51] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1629,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1629,Z1629⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3235,(zp false [24,30,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u70 Z1137 70),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1976 70),(zp false [18,20] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(zp false [17,20,23] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z300,(zb 54 0 (by decide)),Z300,Z300⟩,⟨(R u84 Z1228 84),(zp true [21,28,47] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [54,63] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2844,(zp false [18,20,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1519,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(zp false [20,54,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z1019 84),(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1768,(zp true [35,37,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3262,(zp false [29,33,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 31 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1158,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨Z2021,(zp false [20,63] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2764,(zp false [17,23,51] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R Z351 u72 72),(m.conC 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1304 u90 90) u91 91),(zp true [21,47,62] [] 0 0 (by decide)),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2206,(zp false [3,9,24] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2864,(zp false [18,29,54] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u91 91) u126 126),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R (R Z3314 u96 96) u126 126),(zp false [29,53,63] [] 0 0 (by decide)),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 38 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1180,(zp true [14,28,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2050,(zp false [24,29] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2807,(zp false [17,29,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1377,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1377,Z1377⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2881,(zp false [20,23,63] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1588,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨Z2478,(zp false [6,20,39] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3162,(zp false [23,51,57] [] 0 0 (by decide)),Z3162,Z3162⟩⟩,⟨⟨Z1083,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),Z1083,Z1083⟩,⟨Z1874,(zp false [3,39] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨(R Z2649 u60 60),(zp false [9,24,51] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3433,(zp false [33,39,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u70 Z1124 70),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u76 76) u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1939,(zp false [17,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 48 2 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1200,(zp true [14,55,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2080,(zp false [33,53] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2832,(zp false [17,51,53] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [11,61] [32] 0 0 (by decide)) u76 76) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1501,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1501,Z1501⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z2946,(zp false [20,33,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z958 u20 20),(zp true [47,62] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1641 16),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3239,(zp false [24,39,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u70 Z1141 70),(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1982 70),(zp false [20,23] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2743,(zp false [17,20,33] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z310 8),(zb 54 5 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,6,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2849,(zp false [18,23,29] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1524,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z1524,Z1524⟩,⟨bk109.1.2.1.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [23,24,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1772,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3267,(zp false [29,33,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 33 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1162,(R (zp true [14,22,26] [] 0 0 (by decide)) u91 91),Z1162,Z1162⟩,⟨Z2028,(zp false [23,29] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z2776,(zp false [17,23,63] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z360 8),(zb 61 2 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1313,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1313,Z1313⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,9,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2868,(zp false [18,33,63] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z776,(R (R (zp true [26,31] [32] 0 1 (by decide)) u91 91) u96 96),Z776,Z776⟩,⟨Z1576,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,9,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3105,(zp false [23,30,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1050,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1050,Z1050⟩,⟨bk107.1.2.1.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3321,(zp false [30,33,51] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1184,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1184,Z1184⟩,⟨Z2055,(zp false [24,63] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2811,(zp false [17,30,39] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨Z459,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),Z459,Z459⟩,⟨Z1466,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1466,Z1466⟩,⟨Z2242,(zp false [3,20,23] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2885,(zp false [20,24,63] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1592,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨(R Z2485 u80 80),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3174,(zp false [23,53,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨Z1091,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u76 76) u91 91),Z1091,Z1091⟩,⟨Z1879,(zp false [3,57] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2653 u20 20) u60 60),(zp false [9,29,30] [] 0 0 (by decide)),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3460,(zp false [33,54,63] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 21 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨Z1964,(zp false [17,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u8 Z1209 8),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2087,(zp false [51,53] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2836,(zp false [17,53,54] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1509,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1509,Z1509⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z2964,(zp false [20,39,63] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R u84 Z968 84),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3246,(zp false [29,30,33] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,(zb 26 5 (by decide)),Z35,Z35⟩,⟨Z1150,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨(R u70 Z1987 70),(zp false [20,30] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,(zp false [17,20,54] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z343,(m.conC 9 (by decide)),Z343,Z343⟩,⟨Z1261,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1261,Z1261⟩,⟨Z2177,(zp false [3,6,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2853,(zp false [18,24,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1532,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u91 91) u96 96),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u124 Z3079 124),(zp false [23,24,63] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u76 76) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1778,(zp true [37,38,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3274,(zp false [29,39,57] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1166,(zp true [14,22,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2038,(zp false [23,51] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2783,(zp false [17,24,53] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 62 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1317,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2873,(zp false [20,23,29] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1580,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,33,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1067,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1067,Z1067⟩,⟨Z1850,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk113.2.1.2.1.1,(zp false [9,23,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3337,(zp false [30,51,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,(zb 41 4 (by decide)),Z141,Z141⟩,⟨Z1188,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1188,Z1188⟩,⟨Z2060,(zp false [29,51] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2816,(zp false [17,30,57] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [11,31] [16] 1 0 (by decide)) u76 76) u96 96),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1477,(zp true [22,41,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2889,(zp false [20,29,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R Z904 u20 20),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1618,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1618,Z1618⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3181,(zp false [24,29,39] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1096,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z1096,Z1096⟩,⟨Z1885,(zp false [6,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u124 Z2662 124),(zp false [9,29,53] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3491,(zp false [39,51,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u70 Z1133 70),(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1969 u6 6),(zp false [17,57] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 53 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1216,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1216,Z1216⟩,⟨(R Z2098 u72 72),(zp false [53,54] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2840,(zp false [17,54,63] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,37] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1515,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1515,Z1515⟩,⟨bk109.1.2.2.1.2,(zp false [3,29,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z2972 u60 60),(zp false [20,53,54] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z988 u91 91),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1742,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(zp false [6,53,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,(zp false [29,30,54] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1154,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),Z1154,Z1154⟩,⟨Z1996,(zp false [20,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2756,(zp false [17,23,29] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R Z347 u72 72),(zb 57 3 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1279,(zp true [21,41,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2201,(zp false [3,6,63] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2857,(zp false [18,29,33] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z750,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z750,Z750⟩,⟨Z1541,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u91 91) u96 96) u126 126),Z1541,Z1541⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u84 Z1031 84),(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,(zp true [37,47,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3284,(zp false [29,51,57] [] 0 0 (by decide)),Z3284,Z3284⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1176,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z1176,Z1176⟩,⟨Z2046,(zp false [23,54] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2787,(zp false [17,29,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 62 3 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1327,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2877,(zp false [20,23,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1584,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨Z2435,(zp false [6,17,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,39,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1072,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),Z1072,Z1072⟩,⟨Z1864,(zp false [3,23] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,23,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3395,(zp false [30,54,57] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 42 4 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1192,(zp true [14,37,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R u8 Z2064 8),(zp false [29,54] [40] 1 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2820,(zp false [17,33,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z512,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),Z512,Z512⟩,⟨Z1493,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1493,Z1493⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2893,(zp false [20,29,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z908,(zp true [41,47] [16] 1 0 (by decide)),Z908,Z908⟩,⟨(R Z1622 u96 96),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.1.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3211,(zp false [24,29,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1102,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z1889,(zp false [9,33] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u124 Z2668 124),(zp false [9,30,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3498,(zp false [39,54,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1113,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u76 76) u96 96),Z1113,Z1113⟩,⟨bk109.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u124 (R u84 Z2674 84) 124),(zp false [9,51,57] [] 0 0 (by decide)),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(m.conC 10 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1197,(zp true [14,47,55] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2076,(zp false [29,63] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2828,(zp false [17,39,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1498,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1498,Z1498⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z936,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),Z936,Z936⟩,⟨(R u16 Z1633 16),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3236,(zp false [24,30,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u70 Z1138 70),(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1979 70),(zp false [18,23] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,(zp false [17,20,24] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z305 8),(zb 54 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1231,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1231,Z1231⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [57,63] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2845,(zp false [18,20,57] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1520,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1520,Z1520⟩,⟨bk109.1.2.2.1.1,(zp false [3,29,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1769,(zp true [35,37,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3263,(zp false [29,33,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1159,(zp true [14,21,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2023,(zp false [23,29] [40] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2770,(zp false [17,23,53] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z352,(zb 61 0 (by decide)),Z352,Z352⟩,⟨(R Z1305 u90 90),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk43.2.1.1.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2865,(zp false [18,29,57] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1573,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z1573,Z1573⟩,⟨bk109.2.1.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [23,30,51] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨bk107.1.1.2.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2574,(zp false [9,20,39] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3317,(zp false [29,54,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1181,(zp true [14,28,55] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2051,(zp false [24,33] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2808,(zp false [17,29,57] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1378,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1378,Z1378⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2882,(zp false [20,24,29] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1589,(zp true [28,55,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2482,(zp false [6,20,53] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3169,(zp false [23,51,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1088,(R (R (R (zp true [11,26,31] [] 0 0 (by decide)) u76 76) u91 91) u96 96),Z1088,Z1088⟩,⟨Z1875,(zp false [3,39] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨(R (R Z2650 u20 20) u60 60),(zp false [9,24,53] [] 0 0 (by decide)),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3434,(zp false [33,51,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 20 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1125,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u96 96) u126 126),Z1125,Z1125⟩,⟨Z1943,(zp false [17,24] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.1.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1201,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z2081,(zp false [33,57] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2833,(zp false [17,51,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z578 16),(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1503,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1503,Z1503⟩,⟨bk45.1.2.2.1.1,(zp false [3,24,33] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z2952,(zp false [20,39,51] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R Z959 u20 20),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1645 16),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3241,(zp false [24,53,57] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1143,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1143,Z1143⟩,⟨(R u70 Z1984 70),(zp false [20,24] [40] 1 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2744,(zp false [17,20,39] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z340,(zb 55 0 (by decide)),Z340,Z340⟩,⟨Z1254,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2155,(zp false [3,6,29] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2850,(zp false [18,23,39] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [21,47] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1526,(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),Z1526,Z1526⟩,⟨bk109.2.1.2.1.1,(zp false [3,30,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [23,24,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1773,(zp true [35,47,62] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3268,(zp false [29,39,51] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 33 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1163,(zp true [14,22,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2029,(zp false [23,33] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2779,(zp false [17,24,29] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 61 3 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1314,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z1314,Z1314⟩,⟨(R u43 Z2225 43),(zp false [3,17,20] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2869,(zp false [18,51,63] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1577,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,9,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1063,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1063,Z1063⟩,⟨Z1833,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3322,(zp false [30,39,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1185,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1185,Z1185⟩,⟨(R u8 Z2056 8),(zp false [24,63] [46] 0 1 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2812,(zp false [17,30,51] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨Z475,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90),Z475,Z475⟩,⟨Z1467,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2886,(zp false [20,29,30] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1612,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1612,Z1612⟩,⟨(R Z2486 u80 80),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3176,(zp false [23,54,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1093,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),Z1093,Z1093⟩,⟨Z1880,(zp false [6,20] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2654 u20 20) u60 60),(zp false [9,29,33] [] 0 0 (by decide)),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3464,(zp false [33,57,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 22 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u70 Z1129 70),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1965 u6 6),(zp false [17,51] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1210,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1210,Z1210⟩,⟨Z2089,(zp false [51,54] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2837,(zp false [17,53,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,28] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1510,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1510,Z1510⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,24,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z2965,(zp false [20,51,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z969 84),(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3248,(zp false [29,30,39] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1151,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨(R u70 Z1988 70),(zp false [20,33] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,(zp false [17,20,57] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z344,(zb 55 4 (by decide)),Z344,Z344⟩,⟨Z1275,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨Z2178,(zp false [3,6,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2854,(zp false [18,24,57] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1534,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u91 91) u96 96),Z1534,Z1534⟩,⟨bk45.2.2.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [23,29,30] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u84 Z1028 84),(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1779,(zp true [37,38,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3278,(zp false [29,39,63] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,(zb 35 0 (by decide)),Z88,Z88⟩,⟨Z1167,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1167,Z1167⟩,⟨Z2041,(zp false [23,51] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R Z2784 u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(m.conC 6 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1324,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),Z1324,Z1324⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2874,(zp false [20,23,30] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [28,47] [16] 1 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1581,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1068,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1068,Z1068⟩,⟨Z1853,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3339,(zp false [30,51,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 41 5 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1189,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1189,Z1189⟩,⟨Z2061,(zp false [29,51] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2817,(zp false [17,30,63] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [11,31] [32] 0 1 (by decide)) u76 76) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,(zp true [22,47,55] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2890,(zp false [20,29,53] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1619 u91 91) u96 96),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3182,(zp false [24,29,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1097,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u96 96),Z1097,Z1097⟩,⟨Z1886,(zp false [9,17] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u124 (R u84 Z2663 84) 124),(zp false [9,29,57] [] 0 0 (by decide)),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3493,(zp false [39,53,54] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1134,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨Z1970,(zp false [17,57] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 53 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1217 8),(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2099 u72 72),(zp false [53,57] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2841,(zp false [17,57,63] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1516,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1516,Z1516⟩,⟨bk109.2.1.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 Z2975 124),(zp false [20,53,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1754,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨Z2522,(zp false [6,53,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3258,(zp false [29,30,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 29 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1155,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z2006,(zp false [20,53] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2757,(zp false [17,23,30] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z348 u72 72),(m.conC 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1299,(zp true [21,41,55] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2202,(zp false [3,9,17] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2858,(zp false [18,29,39] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z761,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z761,Z761⟩,⟨(R Z1544 u14 14),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u91 91) u96 96),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u124 Z3092 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1784,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R u124 Z3295 124),(zp false [29,51,63] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 37 2 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1177,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2047,(zp false [23,57] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2795,(zp false [17,29,39] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z406,(zb 62 4 (by decide)),Z406,Z406⟩,⟨(R Z1328 u28 28),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2878,(zp false [20,23,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1585,(zp true [28,47,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u16 Z2455 16),(zp false [6,17,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨bk109.2.2.1.2.1,(zp false [23,39,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1076,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1866,(zp false [3,23] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3412,(zp false [30,54,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(m.conC 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1193,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨(R u8 Z2065 8),(zp false [29,57] [46] 0 1 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,(zp false [17,33,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1494,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1494,Z1494⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,23,30] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk49.2.2.2.1.1,(zp false [20,30,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z921 84),(zp true [41,47] [32] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1623 u91 91) u96 96),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u49 Z2505 49),(zp false [6,29,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3220,(zp false [24,30,39] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z1104,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1104,Z1104⟩,⟨Z1890,(zp false [9,53] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u124 (R u84 Z2669 84) 124),(zp false [9,33,63] [] 0 0 (by decide)),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3500,(zp false [39,57,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 20 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z1119 u6 6),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u76 76) u96 96),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2681,(zp false [9,51,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 48 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1198,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1198,Z1198⟩,⟨Z2077,(zp false [33,39] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2830,(zp false [17,39,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (zp true [11,61] [16] 0 0 (by decide)) u76 76) u126 126),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1499,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1499,Z1499⟩,⟨bk45.1.2.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z954,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z954,Z954⟩,⟨Z1634,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1634,Z1634⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3237,(zp false [24,33,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1139,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1139,Z1139⟩,⟨Z1980,(zp false [18,29] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2736,(zp false [17,20,29] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z308 8),(zb 54 2 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1234 84),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [57,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2846,(zp false [18,20,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1521,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1521,Z1521⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z1021 84),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1770,(zp true [35,38,55] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3264,(zp false [29,33,54] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1160,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨Z2025,(zp false [23,29] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2772,(zp false [17,23,54] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 61 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1306 u91 91),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2866,(zp false [18,29,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [26,28] [16] 1 0 (by decide)) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1574,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u91 91) u126 126),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,54,63] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [23,30,53] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z1042,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u76 76) u96 96),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(zp false [9,20,51] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3318,(zp false [29,57,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1182,(zp true [14,28,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2052,(zp false [24,53] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2809,(zp false [17,29,63] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1383 u28 28),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2883,(zp false [20,24,33] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1590,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨(R Z2483 u80 80),(zp false [6,20,63] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3171,(zp false [23,53,54] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1089,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u76 76) u91 91),Z1089,Z1089⟩,⟨Z1876,(zp false [3,53] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2651 u20 20),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3437,(zp false [33,51,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1126,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u96 96),Z1126,Z1126⟩,⟨Z1955,(zp false [17,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1203,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1203,Z1203⟩,⟨Z2083,(zp false [39,51] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2834,(zp false [17,51,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1506,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1506,Z1506⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2953,(zp false [20,39,53] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1647 u28 28),(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk113.1.1.2.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3242,(zp false [24,53,63] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1148,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨(R u70 Z1985 70),(zp false [20,29] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2746,(zp false [17,20,51] [] 0 0 (by decide)),Z2746,Z2746⟩⟩,⟨⟨Z341,(zb 55 1 (by decide)),Z341,Z341⟩,⟨Z1255,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1255,Z1255⟩,⟨Z2175,(zp false [3,6,33] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2851,(zp false [18,23,53] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1528,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u91 91) u96 96),Z1528,Z1528⟩,⟨(R u109 Z2328 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk107.2.2.2.1.1,(zp false [23,24,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z1025 84),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1774,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3272,(zp false [29,39,53] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1164,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z2032,(zp false [23,39] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R Z2781 u126 126),(zp false [17,24,30] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 61 4 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1315,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1315,Z1315⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2870,(zp false [18,53,63] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1578,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,17,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk45.2.2.2.1.1,(zp false [23,33,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1064,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1064,Z1064⟩,⟨Z1837,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk49.2.1.1.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3325,(zp false [30,39,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1186,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1186,Z1186⟩,⟨(R u8 Z2058 8),(zp false [29,33] [40] 1 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2813,(zp false [17,30,53] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [11,26] [16] 1 0 (by decide)) u76 76) u91 91),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1468,(zp true [22,37,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2887,(zp false [20,29,33] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1613,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1613,Z1613⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3179,(zp false [23,57,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1094,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),Z1094,Z1094⟩,⟨Z1882,(zp false [6,29] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R u124 Z2659 124),(zp false [9,29,39] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3488,(zp false [39,51,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1130,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1130,Z1130⟩,⟨(R Z1966 u6 6),(zp false [17,53] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 51 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1211 8),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2092,(zp false [51,63] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨Z2838,(zp false [17,53,63] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1513,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1513,Z1513⟩,⟨bk109.1.2.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z2968 u60 60),(zp false [20,51,57] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z972 84),(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3250,(zp false [29,30,51] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1152,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),Z1152,Z1152⟩,⟨(R u70 Z1989 70),(zp false [20,39] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2754,(zp false [17,20,63] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z345,(zb 56 1 (by decide)),Z345,Z345⟩,⟨Z1276,(zp true [21,35,47] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2180,(zp false [3,6,54] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2855,(zp false [18,24,63] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨Z724,(zp true [22,47] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1537,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u91 91) u96 96),Z1537,Z1537⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [23,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1780,(zp true [37,47,55] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,18,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3279,(zp false [29,51,53] [] 0 0 (by decide)),Z3279,Z3279⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 35 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1173,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1173,Z1173⟩,⟨Z2043,(zp false [23,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2785 u126 126),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z372 8),(zb 62 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1325,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2875,(zp false [20,23,33] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1582,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,17,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1070,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u76 76) u90 90) u96 96),Z1070,Z1070⟩,⟨Z1856,(zp false [3,17] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3357,(zp false [30,51,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 42 0 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1190,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨(R u8 Z2062 8),(zp false [29,53] [40] 1 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,(zp false [17,33,39] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1488,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,20,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2891,(zp false [20,29,54] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1620 u91 91) u96 96),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,24,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3183,(zp false [24,29,54] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1099,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1099,Z1099⟩,⟨Z1887,(zp false [9,20] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2665 124),(zp false [9,29,63] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3495,(zp false [39,53,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u70 Z1135 70),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u70 Z1973 70),(zp false [17,63] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 53 4 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1221 8),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u91 91) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),(zp false [53,63] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2842,(zp false [18,20,23] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,47] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1517,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1517,Z1517⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 Z2986 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u76 76) u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1755,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,54,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3260,(zp false [29,30,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1156,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1156,Z1156⟩,⟨Z2017,(zp false [20,54] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2759,(zp false [17,23,33] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R Z349 u72 72),(m.conC 8 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1301 u90 90) u91 91),(zp true [21,47,55] [] 0 0 (by decide)),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2203,(zp false [3,9,20] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2859,(zp false [18,29,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z764,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),Z764,Z764⟩,⟨(R u78 Z1553 78),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u91 91) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.2.2.1.1.1,(zp false [3,51,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R u124 Z3296 124),(zp false [29,53,54] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1178,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z1178,Z1178⟩,⟨Z2048,(zp false [23,63] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2796,(zp false [17,29,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 5 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1330 u28 28),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2879,(zp false [20,23,54] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1586,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨Z2456,(zp false [6,18,29] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨(R Z3153 u126 126),(zp false [23,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1077,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),Z1077,Z1077⟩,⟨Z1867,(zp false [3,29] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨Z2626,(zp false [9,24,30] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3417,(zp false [33,39,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(zb 47 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1194,(zp true [14,41,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R u8 Z2067 8),(zp false [29,63] [40] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2822,(zp false [17,33,63] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,55] [16] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1495,(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u91 91) u96 96),Z1495,Z1495⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2916,(zp false [20,30,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u84 Z922 84),(zp true [47,55] [16] 1 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1627,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1627,Z1627⟩,⟨bk113.1.1.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3232,(zp false [24,30,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1106,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1106,Z1106⟩,⟨bk45.1.1.2.2.1,(zp false [9,63] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 Z2671 124),(zp false [9,39,53] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3501,(zp false [51,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
